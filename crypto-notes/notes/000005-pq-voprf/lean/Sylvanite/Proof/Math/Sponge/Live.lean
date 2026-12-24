import Sylvanite.Spec.Sponge.Live
import Sylvanite.Proof.Math.Sponge.Lazy
import Sylvanite.Proof.Math.Live.EndFinal
/-! Liveness and correctness in the permutation model follow from the random-oracle bounds. -/
open ENNReal
namespace Sylvanite.Sponge
open Final Model
open Sylvanite.Comp hiding pure
variable {M R C α β J Leak : Type} (Z : Sponge M R C)

/-- An honest start, a choice `B`, and an honest end. -/
def between {Q : Type} {R : Q → Type} (pre : Comp Q R (α ⊕ J)) (post : J → β → Comp Q R α)
    (B : J → Comp Q R β) : Comp Q R α :=
  pre >>= Sum.elim Comp.pure fun j => B j >>= post j

variable [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] [DecidableEq R] [DecidableEq C]
  [DecidableEq M]

/-- The program with the simulator built in, over the hash oracle alone. -/
noncomputable def simulated (l : ℕ) (A : Prog M R C α) : Comp M (fun _ => R) α :=
  Prod.fst <$> A.sim (Q' := M) (R' := fun _ => R) (fun
    | .inl q, t => Z.sim l q t
    | .inr m, t => (·, t) <$> ask (R := fun _ => R) m) Z.start

omit [DecidableEq M] in
theorem Bounded.simulated {l q} {A : Prog M R C α} (h : Z.Bounded l A q) :
    (Z.simulated l A).QBound q := by
  refine (Cost.sim ?_ h.1 _).map _
  rintro (e | m) t
  · exact Z.sim_qbound e t
  · exact ((Cost.ask m).map _).mono (List.length_pos_iff.2 (Z.pad_ne m))

omit [Nonempty R] [Nonempty C] [DecidableEq R] [DecidableEq C] [DecidableEq M] [Fintype R] in
theorem Bounded.limited {l q} {A : Prog M R C α} (h : Z.Bounded l A q) : A.Cost (Z.limited l) q :=
  h.1.add (h.2.smul (wide C))

theorem prog_eq (l) (A : Prog M R C α) : (Z.emul l).prog A = hon (Z.simulated l A) := by
  rw [simulated, hon, subst_map, subst_sim]
  unfold Emul.prog
  congr 2; funext q t; cases q <;> rfl

theorem between_le {pre : Comp M (fun _ => R) (Bool ⊕ J)} {post : J → β → Comp M (fun _ => R) Bool}
    {A : J → Prog M R C β} {l q a b} (hA : ∀ j, Z.Bounded l (A j) q)
    (h₁ : pre.Cost (fun m => Z.limited l (.inr m)) a)
    (h₂ : ∀ j x, (post j x).Cost (fun m => Z.limited l (.inr m)) b) :
    mean (fun π => (between pre post fun j => fix π (A j)).eval (Z.hash π) false) ≤
      (rom M fun _ => R).run (hon (between pre post fun j => Z.simulated l (A j))) false +
        (q + (a + b) : ℕ) ^ 2 / Fintype.card C := by
  let P : Z.rpm.Prog Bool := between (hon pre) (fun j x => hon (post j x)) A
  have c : P.Cost (Z.limited l) (q + (a + b)) := by
    refine Cost.bind' (n := a) (m := q + b) (weight_hon (N := Z.rpm) (fun _ => rfl) h₁) ?_ (by omega)
    rintro (x | j)
    exacts [.pure .., (hA j).limited.bind fun _ => weight_hon (N := Z.rpm) (fun _ => rfl) (h₂ ..)]
  have fh : ∀ π {γ} (c : Comp M (fun _ => R) γ), fix π (hon (M := Z.rpm) c) = c := fun π _ c =>
    (subst_subst ..).trans (subst_ask_id c)
  have e₁ : ∀ π, (between pre post fun j => fix π (A j)).eval (Z.hash π) = P.eval (Z.world π) := by
    intro π
    have : fix π P = between pre post fun j => fix π (A j) := by
      refine (subst_bind ..).trans (congr (congrArg _ (fh π pre)) (funext ?_))
      rintro (x | j)
      exacts [rfl, (subst_bind ..).trans (congrArg _ (funext fun _ => fh π _))]
    rw [← this]
    exact eval_subst_of _ _ _ (by rintro (_ | _) <;> rfl) P
  have e₂ : (Z.emul l).prog P = hon (between pre post fun j => Z.simulated l (A j)) := by
    simp only [P, between, Emul.prog]
    rw [sim_bind, Emul.sim_hon, bind_map_left, map_bind, hon, hon, subst_bind]
    congr 1; funext o
    rcases o with x | j
    · rfl
    · refine .trans ?_ ((subst_bind ..).trans (congrArg (· >>= _) (Z.prog_eq l (A j)).symm)).symm
      simp only [Sum.elim_inr, Emul.prog]
      erw [sim_bind]
      simp only [Emul.sim_hon, map_bind, bind_map_left, Functor.map_map, id_map']
      rfl
  have := ((Z.sound l _ _ P c).near false).1
  rw [e₂, show Z.rpm.run P = _ from Z.model_run _ P, PMF.bind_apply] at this
  simp only [e₁]
  exact this

end Sylvanite.Sponge

namespace Sylvanite.Final
open Model Scheme Bridge Cl Sponge
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak)
  (ok : Bytes → List Bytes → Prop)

open Classical in
theorem honest_between (A) : S.honest ok A = between
    ((fun o => o.2.elim (.inl false) fun k => .inr (o.1, k)) <$>
      (coin S.seed >>= fun s => (fun r => (s, r.2)) <$> S.keyGen s))
    (fun (j : Bytes × S.SK × Bytes) x => if ok x.1 x.2 then S.checked j.2.1 j.2.2 x.1 x.2 else pure true)
    fun j => A j.1 j.2.2 := by
  simp only [Scheme.honest, between, bind_map_left, bind_assoc]
  congr 1; funext s; congr 1; funext ⟨_, o⟩
  cases o <;> rfl

variable {S ok} {v : Q → ℕ} {lab cKey cLoad cBlind cEval cFin cVal n}
  (h : S.Prices v lab cKey cLoad cBlind cEval cFin cVal)
include h

theorem Scheme.Prices.checked (sk pk t) {xs : List Bytes} (hx : xs.length ≤ n) :
    (S.checked sk pk t xs).Cost v (cLoad + cBlind + (cEval + cFin) + n * cVal) := by
  have ss : (S.session sk pk t xs).Cost v (cLoad + cBlind + (cEval + cFin)) :=
    cost_of_map (cost_of_map (h.servers (.session 0 t xs true) { keys := [some (sk, pk)] }))
  refine ss.bind ?_
  rintro ⟨_, _, _, _ | ys⟩
  · exact .pure ..
  · refine Cost.bind' (n := xs.length * cVal) (m := 0) ?_ (fun _ => .pure ..) (Nat.mul_le_mul_right _ hx)
    clear ss hx
    induction xs with
    | nil => exact .pure ..
    | cons x xs ih =>
      rw [List.mapM_cons]
      exact ((h.evaluate ..).map _).bind' (fun _ => ih.bind (m := 0) fun _ => .pure ..)
        (by simp [add_mul]; omega)

theorem Scheme.Prices.blinds (x) : (S.blinds ok (.pure x)).Cost v (cLoad + cBlind) := by
  obtain ⟨l, t, xs⟩ := x
  cases l <;> simp only [Scheme.blinds, pure_bind']
  · refine (h.validate ..).bind ?_
    rintro ⟨_, _ | _⟩
    · exact .pure ..
    · dsimp only; split
      exacts [(h.blind ..).map _, .pure ..]
  · refine (h.stored ..).bind ?_
    rintro ⟨_, _ | _⟩
    · exact .pure ..
    · dsimp only; split
      exacts [(h.blind ..).map _, .pure ..]

omit h
theorem slackP_le {q a : ℕ} (h : a ≤ 2 ^ 57) :
    ((q + a : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card Shake.Cap ≤ slack (q + 2 ^ 57) := by
  rw [slack_eq]; dsimp only; gcongr

section
variable {Leak' : Type} {S S₀ : Scheme Bytes (RB Bytes Block) Leak'} {l q : ℕ} {ε : ℝ≥0∞}
  {T : Equiv.Perm Shake.State → Scheme Bytes (RB Bytes Block) Leak}
  (p : S₀.Prices (blocksOf l) lab (2 ^ 56) (2 ^ 45) (2 ^ 53) (2 ^ 38) (2 ^ 20) (2 ^ 22))
include p

theorem honestFails_of (e : ∀ H B, (S₀.honest ok B).eval H = (S.honest ok B).eval H)
    (e' : ∀ (π : Equiv.Perm _) B, ((T π).honest ok B).eval (Shake.sponge.hash π) =
      (S.honest ok B).eval (Shake.sponge.hash π))
    (hok : ∀ t xs, ok t xs → xs.length ≤ 32) {A} (hA : ∀ s pk, Shake.sponge.Bounded l (A s pk) q)
    (H : ∀ B, (∀ s pk, (B s pk).QBound q) → Rom.run (hon (S.honest ok B)) false ≤ ε) :
    Shake.sponge.honestFails T ok A ≤ ε + slack (q + 2 ^ 57) := by
  have := H _ fun s pk => (hA s pk).simulated
  rw [rom_hon, ← ro_eq_of_eval _ fun H _ => e H _, ← rom_hon, honest_between] at this
  simp only [honestFails, e', ← e]
  simp only [honest_between]
  refine (Shake.sponge.between_le (a := 2 ^ 56) (b := 2 ^ 56) (fun _ => hA ..)
    (((Cost.coin _ 0).bind fun _ => (p.keyGen _).map _).map _) fun j x => ?_).trans
    (add_le_add this (slackP_le (by norm_num)))
  split
  exacts [(p.checked _ _ _ (hok _ _ ‹_›)).mono (by norm_num), .pure ..]

theorem blindFails_of (e : ∀ H B, (S₀.blinds ok B).eval H = (S.blinds ok B).eval H)
    (e' : ∀ (π : Equiv.Perm _) B, ((T π).blinds ok B).eval (Shake.sponge.hash π) =
      (S.blinds ok B).eval (Shake.sponge.hash π)) {A} (hA : Shake.sponge.Bounded l A q)
    (H : ∀ B, B.QBound q → Rom.run (hon (S.blinds ok B)) false ≤ ε) :
    Shake.sponge.blindFails T ok A ≤ ε + slack (q + 2 ^ 57) := by
  have := H _ hA.simulated
  rw [rom_hon, ← ro_eq_of_eval _ fun H _ => e H _, ← rom_hon] at this
  simp only [blindFails, e', ← e]
  exact (Shake.sponge.between_le (pre := .pure (.inr ())) (a := 0) (fun _ => hA) (.pure ..)
    fun _ x => p.blinds x).trans (add_le_add this (slackP_le (by norm_num)))

end

open Consts Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) (s : C.Small c k)
  (z : LazyFits c k) (z' : LazySizes C c k) (Good : P.PkWit → Prop) (g : ℕ → Leak) {l : ℕ}
  (hl : 2 ^ 15 ≤ l) {T : Equiv.Perm Shake.State → Scheme Bytes (RB Bytes Block) Leak}
  (ρ : ∀ π, Nonempty ((T π).Refines
    ((scheme (C.wire c k) (attempts (C.wire c k)) Good (bridge h (proofBytes h f))).mapLeak g)
    (Shake.sponge.hash π))) {q : ℕ} {ε : ℝ≥0∞}

include z' hl in
theorem lazy_blocks : (((lazy (bridge h (proofBytes h f)) (C.wire c k) (attempts (C.wire c k))
    Good).mapLeak _root_.id).trim num(digestBytes)).Prices (blocksOf l) (labelPrice l)
    (2 ^ 56) (2 ^ 45) (2 ^ 53) (2 ^ 38) (2 ^ 20) (2 ^ 22) := by
  refine prices_of (lazy_costs_le z' _ Good) (lazy_shortCalls ..) ?_ _ hl
  rintro (_ | st) r
  · intro y e; cases e
  · simp only [lazy, typed, subst_map]
    refine Leaves.bind_all _ fun o y e => ?_
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact List.length_ofFn.le

include s z in
theorem lazy_trim (H) : Nonempty ((((lazy (bridge h (proofBytes h f)) (C.wire c k)
    (attempts (C.wire c k)) Good).mapLeak _root_.id).trim num(digestBytes)).Refines ((scheme (C.wire c k)
    (attempts (C.wire c k)) Good (bridge h (proofBytes h f))).mapLeak _root_.id) H) :=
  ⟨((lazy_refines h f s z H Good).relabel _).trim fun m hm => by
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hm
    simp⟩

include s z z' hl ρ

theorem honestFails_le (hok : ∀ t xs, ok t xs → xs.length ≤ 32) {A}
    (hA : ∀ s pk, Shake.sponge.Bounded l (A s pk) q)
    (H : ∀ B, (∀ s pk, (B s pk).QBound q) → Rom.run (hon ((scheme (C.wire c k)
      (attempts (C.wire c k)) Good (bridge h (proofBytes h f))).honest ok B)) false ≤ ε) :
    Shake.sponge.honestFails T ok A ≤ ε + slack (q + 2 ^ 57) :=
  honestFails_of (lazy_blocks h f z' Good hl)
    (fun H B => by rw [(lazy_trim h f s z Good H).some.honest, mapLeak_honest])
    (fun π B => by rw [(ρ π).some.honest, mapLeak_honest]) hok hA H

theorem blindFails_le {A} (hA : Shake.sponge.Bounded l A q)
    (H : ∀ B, B.QBound q → Rom.run (hon ((scheme (C.wire c k)
      (attempts (C.wire c k)) Good (bridge h (proofBytes h f))).blinds ok B)) false ≤ ε) :
    Shake.sponge.blindFails T ok A ≤ ε + slack (q + 2 ^ 57) :=
  blindFails_of (lazy_blocks h f z' Good hl)
    (fun H B => by rw [(lazy_trim h f s z Good H).some.blinds, mapLeak_blinds])
    (fun π B => by rw [(ρ π).some.blinds, mapLeak_blinds]) hA H

end Sylvanite.Final
