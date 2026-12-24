import Graupel.Keygen.Quantum.Joins.Proof.Forms.Staged
import Graupel.Keygen.Quantum.Proof.Ideal.Join
import Graupel.Keygen.Joins.Proof.Staged.Signing
import Graupel.Turns.Keys.Strong.Main
import Quantum.Proof.HideRulesBase
/-! # The bounds for plain forgery and for lists -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Common Common.Threshold _root_.Quantum _root_.Graupel.Keygen.Joins
open Turns.Keys (terms Player outer machinery core)
open _root_.Graupel.Keygen.Quantum.Ideal (same_advantage same_nma same_run)

/-- A layer that makes no marked call of its own keeps all three counts. -/
theorem acts_free {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} [∀ x, Nonempty (R x)] [Nonempty α'] {L : Layer I R α I' R' α'}
    {o o' k m q d h A} (u : Passes L o o' k 0 m) (a : Acts o q d h A) : Acts o' q d h (L.run A) := by
  obtain ⟨B, b⟩ := u.calls
  have b' := steps_less (a' := onBelow o') (by rintro (_ | _) e; exacts [e, rfl]) b le_rfl
  exact a.run L (c := fun _ => false) (M := 0) (w := 0) u.marked (fun _ => calls_none _) b'.first b'.host b'.last
section
variable {E : Evaluator} {T N : ℕ} {C : Finset Party} {Aux Mark X Y α D : Type} {S : Scheme (terms Aux Mark) Oracle Oracle.Ans}
  {P : Keygen.Joins.Form E S X Y α} {c : Count}
theorem nonempty_call (e : P.oracles = .alone) : ∀ x, Nonempty (Keygen.Joins.Ideal.Call.Ans (P.later T N C c D) x) := by
  rintro ((_ | z) | z | _ | _ | _)
  exacts [⟨none⟩, (show Routing.alone.Z from e ▸ z).elim, ⟨z.dist.support_nonempty.some⟩, ⟨none⟩, ⟨()⟩, ⟨()⟩]
theorem acts_staged [Nonempty α] (e : P.oracles = .alone) (step : P.Staged T N C c) {B : Keygen.Joins.Ideal.Adversary (P.later T N C c D)}
    {q d h M} (u : Acting B q d h M) :
    Acts (Turns.Keys.isOracle .ideal) q d h (P.staged B) ∧ Sends (Turns.Keys.isOracle .ideal) (P.staged B) M := by
  have := nonempty_call (T := T) (N := N) (C := C) (c := c) (D := D) e
  obtain ⟨k, few⟩ := u.1.finite
  refine ⟨?_, fun y => ((step D B).2 k M (fun t => ⟨few t, u.2 t⟩) y).2⟩
  exact ((suits e D).2.1 B) ▸ acts_free (suits e D).2.2 u.1
theorem secure_of [Nonempty α] (carries : Carries) (e : P.oracles = .alone) (step : P.Staged T N C c) {b : Player .ideal S X α → ℕ → ℕ → ℕ → ℕ → ℝ}
    (le : Program.Sized T N C → ∀ D (B : Keygen.Joins.Ideal.Adversary (P.later T N C c D)) q d h M,
      Acts (Turns.Keys.isOracle .ideal) q d h (P.staged B) → Sends (Turns.Keys.isOracle .ideal) (P.staged B) M →
      P.chance C c (P.staged B) ≤ b (P.staged B) q d h M) : Secure T N C P c b :=
  fun R J loads Q L n K₀ κ σ _ _ _ party G Φ A q d h M sized =>
    carries T N C R J loads _ α _ _ _ _ (suits e _).1 (fun B q d h M w => (step _ B).1.trans
      (le sized _ B q d h M (acts_staged e step w).1 (acts_staged e step w).2)) Q L n K₀ κ σ party G Φ A q d h M sized
theorem same_chance {A B : Player .ideal S X α} (e : ∀ y, Same (A y) (B y)) : P.chance C c A = P.chance C c B :=
  congrArg (fun p : PMF Bool => (p true).toReal) ((same_run _ e ()).fixed_eq _)
end

/-! ## Plain forgery -/
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
theorem unforgeable (carries : Carries) : Unforgeable := fun c E F T N C blind fit x hx y hy ε e r =>
  secure_of carries rfl (Signing.staged c E F T N C blind fit).1 fun z _ B q d h M ⟨𝒜, caps, same⟩ s => by
    have ne : ∀ x, Nonempty (IdealKeygen.Reply F T N x) := inferInstance
    obtain ⟨a, b, k⟩ := Ideal.same_terms T N C F (A := (plain F T N C).staged B) (B := 𝒜.shadow) same
    have D : (0 : ℝ) ≤ d * q + calls (q + h) M := add_nonneg (by positivity) (Top.calls_nonneg ..)
    refine le_trans ?_ (IdealKeygen.rises F T N C ((plain F T N C).staged B) hx (Top.key_term hy) D e).2
    rw [a, b, k, same_chance (P := plain F T N C) same]
    refine (Turns.Keys.counts E F T N .ideal C c.ideal ε _ e r).trans (le_of_eq_of_le (by rw [c.error_eq, sub_self, add_zero]) ?_)
    exact (Turns.Keys.agrees_ideal ..).trans_le
      (quantum_unforgeable_after_ideal_keygen E F T N C ε 𝒜 q d h M z.2.1 z.2.2.1 z.2.2.2 e r caps fun y => same_calls (same y) (s y))

/-! ## Lists -/
open Turns.Keys.Strong Turns.Keys.Strong.Plain
instance someList : Nonempty Graupel.Many := ⟨((Classical.arbitrary (Forgery types)).origin, [], [])⟩
attribute [local irreducible] Prog.Same in
theorem same_msis {B B'} (e : ∀ a, Prog.Same (B a) (B' a)) : World.rom.msis65 B = World.rom.msis65 B' := by
  unfold World.msis65 World.msis
  refine Prog.Same.pr (Prog.Same.right _ fun a => ?_) _
  exact (e a).left _
set_option exponentiation.threshold 600 in
theorem same_limit {A B : Caller F T N .ideal Graupel.Many} (e : ∀ y, Same (A y) (B y)) (form n f) :
    limit F T N .ideal C form n (advantage generator) (World.rom.nma65 true) f A =
      limit F T N .ideal C form n (advantage generator) (World.rom.nma65 true) f B := by
  unfold limit terms'
  refine congrArg₂ (· + ·) (same_msis (same_run _ e)) (congr (congr (congrArg f (congrArg₂ (· + ·) (same_advantage _ (same_run _ e ())) ?_))
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (same_advantage _ (same_run _ e ())) (same_advantage _ (same_run _ e ())))
      (same_advantage _ (same_run _ e ()))) (Finset.sum_congr rfl fun _ _ => same_advantage _ (same_run _ e ())))) (congrArg _ ?_))
  · exact congrArg (fun p : PMF Bool => (p true).toReal) (((same_run _ e ()).map _).fixed_eq _)
  · exact same_nma _ _ (same_run (Plain.forging F T N .ideal C (Plain.first F T N .ideal n form)) e)
attribute [local irreducible] Layer.run in
theorem limit_rises {x y} (u : x ∈ generatorTerms) (v : y ∈ Graupel.keyTerms) (A : Caller F T N .ideal Graupel.Many) (form n) {k ε : ℝ}
    (k0 : 0 ≤ k) (e : 0 ≤ ε) : limit F T N .ideal C form n (advantage generator) (World.rom.nma65 true) (quantumBound k ε) A ≤
      limit F T N .ideal C form n x y (quantumBound k ε) A :=
  add_le_add_right (Top.rises k0 e (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)) ENNReal.toReal_nonneg
    (Top.generator_term u _ (generating_asks C A)) (Top.key_term v _)).2 _
theorem lists (carries : Carries) : Lists := fun c E F T N C blind fit x hx y hy ε e r form n =>
  secure_of carries rfl ((Signing.staged c E F T N C blind fit).2.2 form n).1 fun z _ B q d h M ⟨𝒜, caps, same⟩ s => by
    have ne : ∀ x, Nonempty (IdealKeygen.Reply F T N x) := inferInstance
    let ℬ : Plain.Attacker F T N .ideal := ⟨𝒜.S, 𝒜.start, fun y => (𝒜.tree y).mapOut (Keygen.Joins.first n)⟩
    have sh (y) : ℬ.shadow y = Keygen.Joins.first n <$> 𝒜.shadow y := Hiding.shadow_mapOut ..
    have fix (y) : (Keygen.Joins.lists F T N C form n).staged B y = Keygen.Joins.first n <$> (Keygen.Joins.lists F T N C form n).staged B y :=
      (congrArg (· <$> _) (funext fun a => by simp [Keygen.Joins.lists, Keygen.Joins.first, List.take_take])).trans (Functor.map_map ..).symm
    have alike (y) : Same ((Keygen.Joins.lists F T N C form n).staged B y) (ℬ.shadow y) :=
      sh y ▸ (Prog.Same.of_eq (fix y)).trans (Prog.Same.map (same y) _)
    have D : (0 : ℝ) ≤ d * q + calls (q + (h + form.calls * n)) M := add_nonneg (by positivity) (Top.calls_nonneg ..)
    refine le_trans ?_ (limit_rises hx hy _ form n D e)
    rw [same_limit alike, same_chance (P := Keygen.Joins.lists F T N C form n) alike]
    exact c.error_eq ε ▸ (Turns.Keys.quantum_strong form .ideal c.ideal _ (.inl rfl) _ (.inl rfl) E F T N C ε q d h M n z.2.1 z.2.2.1 z.2.2.2 e r).1 ℬ
      ⟨caps.1, fun y => Hiding.caps_mapOut _ (caps.2 y)⟩
      fun y => ⟨same_calls (alike y) (s y), sh y ▸ Hop.leaves_map _ fun a => leaves_first n a⟩
end Graupel.Keygen.Quantum.Joins
