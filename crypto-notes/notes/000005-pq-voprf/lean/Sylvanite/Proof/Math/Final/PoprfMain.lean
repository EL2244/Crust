import Sylvanite.Proof.Math.Final.PoprfReal
import Sylvanite.Proof.Math.Final.PoprfIdeal
import Sylvanite.Proof.Math.Final.PoprfRom
import Sylvanite.Proof.Math.Final.PoprfForge
import Sylvanite.Proof.Math.Final.PoprfTwin
import Sylvanite.Proof.Math.Final.PlayedExact
import Sylvanite.Proof.Math.Final.Guess
/-!
Pseudorandomness from the cores: the last-hash step, the bound on refusals by false positives and forgeries, and the
bound `poprf_le`.
-/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Privacy
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  (S : Scheme Q R Leak) (L : S.Last) (X : S.ClientSim)

/-- What the last-hash step needs. -/
structure LastStep (M : Model Q R) (ok : (∀ q, R q) → Prop) (twin : Q → Bool) (exact : Bool)
    (ε : ℝ≥0∞) : Prop where
  avg : M.Pointwise ok
  loc : M.Local (L.parse · |>.isSome) twin
  apart : S.Apart L X twin
  patch : S.Patch L ε
  last : ∀ H, ok H → S.LastLaws L H
  session : ∀ H, ok H → S.SessionLaw X exact H

variable {S L X} {ok : (∀ q, R q) → Prop} {twin : Q → Bool} {ε : ℝ≥0∞}
  {A : M.Adv Srv (Srv.Ans Leak) α} {u qH : ℕ}
section
variable {exact} (h : S.LastStep L X M ok twin exact ε)
include h

/-- **The last-hash step.** -/
theorem LastStep.close (hA : Avoids A twin) (hu : Calls A Srv.wKey u) :
    Close (S.zeroAdv L X A + 2 * S.clashAdv L M u + S.refusedAdv L X .lim false u A)
      ((S.fresh.simulated { X with } exact).real A) (S.ideal (S.simulator L X) A) := by
  have a := real_early h.avg h.last hu false (X := X)
  rw [real_inf h.avg h.loc h.apart h.patch h.last u hA] at a
  have b := a.trans (lim_inf_early h.avg hu).symm
  rw [refused_inf_lim h.avg, ← ideal_world h.avg] at b
  have c : Close _ (M.run (Prod.fst <$> S.world L X (S.late L .real) A))
      (S.ideal (S.simulator L X) A) := fun E => by
    simpa only [Pr_map, Option.some.injEq, exists_eq_left'] using b fun o => ∃ a, o = some a ∧ E a
  exact ((real_world h.avg h.last h.session).trans c).mono (le_of_eq (by ring))

/-- A refusal is a false positive or a forgery. -/
theorem LastStep.refused_le_forger {E : S.Echo X} (hE : ∀ H, ok H → S.EchoLaw X E H)
    (hA : Avoids A twin) (hq : Model.Hashes A qH) :
    S.refusedAdv L X .lim false u A ≤ qH * ε + S.fresh.omuAdv (S.forger L X E u A) := by
  rw [refused_watch h.avg (by simp) false true, add_comm]
  exact (refused_lim_le h.avg).trans (add_le_add (refused_le_omu L X E h.avg h.last hE u A)
    (fp_le h.avg h.loc h.apart h.patch h.last _ u hA hq))

/-- `δ` bounds the change to fresh seeds and simulated clients. -/
theorem LastStep.poprf_le {A : M.Adv Srv (Srv.Ans Leak) Bool} (hA : Avoids A twin)
    (hu : Calls A Srv.wKey u) {δ} (hδ : Close δ (S.real A) ((S.fresh.simulated { X with } exact).real A)) :
    S.poprfAdv (S.simulator L X) A ≤
      δ + (S.zeroAdv L X A + 2 * S.clashAdv L M u + S.refusedAdv L X .lim false u A) :=
  adv_le_of_close (hδ.trans (h.close hA hu))

end

/-! ### With the cores -/

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
/-- When keys are named by their references. -/
theorem FreshCore.name {εN} (hn : ∀ r, L.name r = pure r) (f : S.FreshCore M εN) :
    Pr (M.run (hon (do let a ← S.gen L; let b ← S.gen L; pure (a, b))))
      (fun o => SameName o.1 o.2) ≤ εN := by
  have e : S.gen L = (fun o => (o.1, o.2.map fun k => (k.1, k.2, S.ref k.1))) <$>
      (Comp.coin S.seed >>= S.keyGen) := by
    rw [gen, Comp.map_def]; congr 1; funext ⟨l, k⟩
    cases k
    · rfl
    · simp only [Option.elim, hn]; rfl
  refine le_of_eq_of_le ?_ f
  let c := Comp.coin (R := R) S.seed >>= S.keyGen
  let p : Comp Q R _ := do let a ← c; let b ← c; pure (a, b)
  have e1 : (do let a ← S.gen L; let b ← S.gen L; pure (a, b)) = (fun o =>
      ((o.1.1, o.1.2.map fun k => (k.1, k.2, S.ref k.1)),
        (o.2.1, o.2.2.map fun k => (k.1, k.2, S.ref k.1)))) <$> p := by
    rw [e]; simp only [p, ← show c = _ from rfl, map_bind (m := Comp Q R) _ c, bind_map_left, map_pure]; rfl
  have e2 : (do let k ← c; let k' ← c; pure (k.2, k'.2)) = (fun o => (o.1.2, o.2.2)) <$> p := by
    simp only [p, map_bind, map_pure]
  rw [e1, e2, hon_map, hon_map, run_map', run_map', Pr_map, Pr_map]
  congr 1; funext ⟨⟨_, a⟩, _, b⟩
  rcases a with _ | ⟨_, _⟩ <;> rcases b with _ | ⟨_, _⟩ <;> simp [SameName]

variable (S L X) in
/-- The cores and the remaining laws. -/
structure Cores (M : Model Q R) (ok : (∀ q, R q) → Prop) (E : S.Echo X)
    (cKey cLoad cBlind cEval cFin cVal cName : ℕ) (εK : ℕ → ℕ → ℝ≥0∞) (εS : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞)
    (εZ : ℕ → ℕ → ℕ → ℝ≥0∞) (εN : ℝ≥0∞) : Prop where
  kdf : S.KdfCore M εK
  sim : S.SimCore X M εS
  zero : S.ZeroCore M L εZ
  name : Pr (M.run (hon (do let a ← S.gen L; let b ← S.gen L; pure (a, b))))
    (fun o => SameName o.1 o.2) ≤ εN
  start : ∀ H, ok H → S.StartLaw L X H
  loads : ∀ H, ok H → S.Loads H
  consistent : ∀ H, ok H → S.Consistent H
  echo : ∀ H, ok H → S.EchoLaw X E H
  costs : S.Costs X cKey cLoad cBlind cEval cFin cVal

/-- The statistical terms, without false positives and clashes of names. -/
def statErr (nOut cKey cLoad cBlind cEval cFin cVal : ℕ) (εK : ℕ → ℕ → ℝ≥0∞)
    (εS : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞) (εZ : ℕ → ℕ → ℕ → ℝ≥0∞) (qH qK qU qE qF qV qS qN : ℕ) : ℝ≥0∞ :=
  εK qH qK +
    εS (qH + ((1 + cKey) * qK + cKey * qU + cEval * (qE + qS) + cVal * (qF + qV))) qS qS (qS + qN) +
    εZ (qH + (cKey * (qK + qU) + cEval * qE + cVal * (qF + qV) +
      (cLoad + cBlind + cEval + cFin + nOut * cVal) * qS + (cFin + nOut * cVal) * qN))
      qK (qF + qV + nOut * qS)

variable (h : S.LastStep L X M ok twin false ε) {E : S.Echo X}
  {cKey cLoad cBlind cEval cFin cVal cName : ℕ} {εK εS εZ εN}
  (c : S.Cores L X M ok E cKey cLoad cBlind cEval cFin cVal cName εK εS εZ εN)
  {qK qU qE qF qV qS qN : ℕ}
include h c

omit h [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Cores.first (b : SrvBound A qH qK qU qE qF qV qS qN) : Close (εK qH qK +
    εS (qH + ((1 + cKey) * qK + cKey * qU + cEval * (qE + qS) + cVal * (qF + qV))) qS qS (qS + qN))
    (S.real A) ((S.fresh.simulated { X with } false).real A) :=
  (c.kdf A _ _ b.hash b.key).trans (real_sim (SimCore.fresh c.sim) c.costs.fresh b)

/-- **Pseudorandomness.** -/
theorem poprf_le {A : M.Adv Srv (Srv.Ans Leak) Bool} (hA : Avoids A twin)
    (b : SrvBound A qH qK qU qE qF qV qS qN) :
    S.poprfAdv (S.simulator L X) A ≤ S.fresh.omuAdv (S.forger L X E qK A) +
      (statErr S.nOut cKey cLoad cBlind cEval cFin cVal εK εS εZ qH qK qU qE qF qV qS qN +
        2 * (qK.choose 2 * εN) + qH * ε) := by
  have z := zeroAdv_le h.avg h.last h.session c.start c.loads c.consistent c.costs c.zero b
  have n := clashAdv_le h.avg c.name qK
  have r := h.refused_le_forger (u := qK) c.echo hA b.hash
  have k : ∀ {x d z z' n n' r f o : ℝ≥0∞}, x ≤ d + (z + 2 * n + r) → z ≤ z' → n ≤ n' → r ≤ f + o →
      x ≤ o + (d + z' + 2 * n' + f) := fun a b c d => by
    grw [a, b, c, d]; exact le_of_eq (by ring)
  exact k (h.poprf_le hA b.key (c.first b)) z n r

end Sylvanite.Final.Scheme
