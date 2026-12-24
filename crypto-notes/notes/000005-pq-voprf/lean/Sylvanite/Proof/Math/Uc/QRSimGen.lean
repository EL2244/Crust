import Sylvanite.Proof.Math.Uc.QA
import Sylvanite.Proof.Math.Uc.QRunsDefs
import Sylvanite.Spec.Lemmas.Eqns.Spec.Uc.QWrap
/-! The wrapper steps with the simulation of clients as a bound for the two environments that need it. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Scheme
variable {Q O Leak Cl : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {C : S.ClientSim}
  {L : S.Last} {K : Wrap.Kit S O} {reply : C.St → Comp Q R Bytes} {setLens : List ℕ → C.St → C.St}
  {M : Model Q R} {cKey cLoad cBlind cEval cFin cVal : ℕ}
  {εS : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞} {εZ : ℕ → ℕ → ℕ → ℝ≥0∞} {εK εD : ℕ → ℕ → ℝ≥0∞} {εF ε ε' δ : ℝ≥0∞}
  {lim : ℕ∞} {α : Type} {qH u qU qE qV qL qS qF : ℕ}

variable (S C M) in
/-- `SimFull` with the hash queries counted under a tariff. -/
def SimReads (t : Comp.Tariff Q Cl) (ε : (r qL qS qF : ℕ) → ℝ≥0∞) : Prop :=
  ∀ {α : Type} (Z : Scheme.Env M Leak α) lim r qL qS qF, Reads t Z r → Calls Z Cli.wLoad qL →
    Calls Z Cli.wStart qS → Calls Z Cli.wFinish qF →
    Close (ε r qL qS qF) (S.withClients lim Z) ((S.simulated C false).withClients lim Z)

variable (C) in
/-- For this environment, real and simulated clients are within `δ`. -/
abbrev Sims (δ : ℝ≥0∞) {β} (Z : Scheme.Env M Leak β) : Prop :=
  Close δ (S.withClients ⊤ Z) ((S.simulated C false).withClients ⊤ Z)

omit [Fintype O] [Nonempty O] in
theorem SimReads.sims {t : Comp.Tariff Q Cl} {ε} (h : SimReads S C M t ε) {β} {Z : Scheme.Env M Leak β} {r n}
    (b : EnvBound Z n qL qS qF) (hr : Reads t Z r) : Sims C (ε r qL qS qF) Z :=
  h Z ⊤ _ _ _ _ hr b.load b.start b.finish

namespace Wrap
variable (K lim) in
noncomputable abbrev midEnv (dec : Bool) (Z : Env M (fun _ => False) Leak α) :=
  Prod.fst <$> absorb S.servers (midAdv K dec lim Z) {}

variable {Z : Env M (fun _ => False) Leak α}

theorem mid_sims {dec} (hs : Sims C δ (midEnv K lim dec Z)) :
    Close δ ((midRun K (S.clients ⊤) dec lim Z).map Prod.fst)
      ((midRun K ((S.simulated C false).clients ⊤) dec lim Z).map Prod.fst) := by
  erw [midRun_fst (S := S) (b := S.blind) (f := S.finalize), midRun_fst (S := S)
    (b := (S.simulated C false).blind) (f := (S.simulated C false).finalize)]
  exact hs

variable (h : Setting C L K reply setLens M cKey cLoad cBlind cEval cFin cVal)
include h
theorem real_le_of {good} (hs : ∀ dec, Sims C δ (midEnv K lim dec Z)) (hz : S.ZeroCore M L εZ)
    (hk : S.KeyCore M good εK) (hd : S.KdfCore M εD) (hf : S.FreshCore M εF) (he : EntropyCore S C ε ε')
    (hZ : Bound Z qH u qU qE qV qL qS qF) (E : α → Prop) :
    Pr (real S lim Z) E ≤ Pr (S.real (wrapper K lim Z)) (fun o => E o.1 ∧ o.2 = false) +
      (alienAdv S lim Z + altAdv S C lim Z + realErr O cKey cLoad cBlind cEval cFin cVal (fun _ _ _ _ => δ)
        εZ εK εD εF ε ε' S.nOut qH u qU qE qV qL qS qF) := by
  have a := (mid_sims (hs false) fun o => E o.1 ∧ o.2.m.alien = false).1
  have b := (mid_sims (hs true) fun o => E o.1 ∧ o.2.m.any = false).2
  rw [mid_marked h] at a
  simp only [Privacy.Pr_map] at a b
  have c : Pr (dummyRun K C lim Z) (fun o => E o.1.1 ∧ o.1.2.m.alien = false) ≤
      Pr (dummyRun K C lim Z) fun o => ((((((E o.1.1 ∧ o.1.2.m.rare = false ∧ ¬ Dev o.2.2) ∨ Dev o.2.2) ∨
      (o.1.2.m.other ∧ o.1.2.m.alien = false ∧ o.1.2.m.stale = false)) ∨
      (o.1.2.m.zero ∧ o.1.2.m.alien = false ∧ o.1.2.m.stale = false)) ∨
      (o.1.2.m.stale ∧ o.1.2.m.alien = false)) ∨ o.1.2.m.reused) ∨ o.1.2.m.touched :=
    Privacy.Pr_mono _ fun o _ e => by
      obtain ⟨⟨_, ⟨_, _, _, _, _, _, ⟨m1, m2, m3, m4, m5, m6, m7⟩⟩⟩, s⟩ := o
      by_cases d : Dev s.2 <;> cases m1 <;> cases m2 <;> cases m3 <;> cases m4 <;> cases m5 <;> cases m6 <;>
        simp_all [Marks.rare]
  grw [Privacy.Pr_or, Privacy.Pr_or, Privacy.Pr_or, Privacy.Pr_or, Privacy.Pr_or, Privacy.Pr_or,
    dummy_dec h E, b, mid_wrapper h E, dev_le h, other_le h hk hZ, zero_le h hz hZ, stale_le h hd hf hZ,
    reused_le h he hZ, touched_le h hZ] at c
  grw [real_mid h E, a, c]
  exact le_of_eq (by unfold realErr; ring)

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]

/-- **From pseudorandomness to simulation**, with `δ` for the simulation of clients. -/
theorem qa_of (c : Cores S C L M εS εZ εK εD εF ε ε') (X : Final.Simulator M (rom Q' R') Leak) (v : Bool)
    (hZ : Bound Z qH u qU qE qV qL qS qF) (hs : ∀ dec, Sims C δ (midEnv K lim dec Z))
    {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : Monotone φ)
    (hP : ∀ E, Pr (S.real (wrapper K lim Z)) E ≤ φ (Pr (S.ideal X (wrapper K lim Z)) E)) (E : α → Prop) :
    Pr (real S lim Z) E ≤
      φ (Pr (ideal S (lifted (W := World.rom Q R K.bytes) K X) v lim Z) E +
        (nIdeal S.nOut qE qV qS qF : ℕ) / (Fintype.card O : ℝ≥0∞)) +
      (alienAdv S lim Z + altAdv S C lim Z + realErr O cKey cLoad cBlind cEval cFin cVal (fun _ _ _ _ => δ)
        εZ εK εD εF ε ε' S.nOut qH u qU qE qV qL qS qF) := by
  obtain ⟨good, hk⟩ := c.key
  exact (real_le_of h hs c.zero hk c.kdf c.fresh c.entropy hZ E).trans
    (add_le_add ((hP _).trans (hφ (ideal_le h X v hZ E))) le_rfl)
end Wrap

end Sylvanite.Final.Uc
