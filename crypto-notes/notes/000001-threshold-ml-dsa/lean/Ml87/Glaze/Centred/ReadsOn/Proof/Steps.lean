import Ml87.Glaze.Centred.ReadsOn.Statement
import Ml87.Glaze.Centred.ReadsOn.Proof.Wire
import Ml87.Glaze.Centred.Proof.Names.Counts
-- A copy of `Glaze.Centred.ReadsOn.Proof.Steps` at the constants of ML-DSA-87.
/-! The calls of H in one step of a party. -/
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace Glaze.Game.Dealt.ReadsOn
open Common hiding Vec
open Common.Threshold _root_.ReadsOn Named
open OnWire (calls_two)
variable {Γ : Setting} (D : Draws Γ.Δ Γ.R)

/-- Marks the calls of H among the calls of a step. -/
abbrev onH {Z X : Type} : (Bytes ⊕ Z) ⊕ X → Bool := Sum.elim Sum.isLeft fun _ => false
def hashOp : Op Γ → Bool | .hash _ => true | _ => false
theorem calls_steer (R k mu x) : Law.Calls hashOp (steer (Γ := Γ) R k mu x) 128 := by
  refine calls_add (n := 64 * 1) (m := 64) (calls_each fun _ => calls_one _) fun y => calls_add (n := 64) (m := 0) ?_ fun _ => trivial
  unfold JointTest.challenges
  exact calls_each (n := 1) fun _ => zero_map (calls_one _)
theorem calls_control (hK : ∀ r, (Γ.row r).K ≤ 388) (k i run x l) : Law.Calls hashOp (control (Γ := Γ) k i run x l) (2 ^ 16) := by
  have d (M) : Law.Calls hashOp (digest (fun x => op (Γ := Γ) (.hash x)) k.pk M) 2 := (Prog.Calls.digest (k := 1) (fun _ => .call_one _) _ _).law
  unfold control
  split
  case h_6 =>
    split
    · split_ifs
      swap; · trivial
      refine calls_le (m := 0) (d _) (fun _ => ?_) (by omega)
      unfold op
      repeat' first | exact trivial | exact calls_sample _ | exact zero_call rfl | apply zero_map | apply zero_each | apply zero_elim | apply calls_ite | apply zero_bind | intro _ | split | dsimp only
    · trivial
  case h_7 =>
    split
    · rename_i p _
      have : p.order.K ≤ 388 := hK _
      split
      · refine zero_bind ?_ fun _ => calls_ite (calls_le (m := p.order.K * 128) (d _) (fun _ => calls_add (m := 0) (calls_each fun _ => zero_bind ?_ fun _ =>
          calls_add (m := 0) (calls_steer ..) fun _ => ?_) fun _ => trivial) (by omega)) trivial
        all_goals
          unfold op; try unfold forMembers
          repeat' first | exact trivial | exact calls_sample _ | exact zero_call rfl | apply zero_map | apply zero_each | apply zero_elim | apply calls_ite | apply zero_bind | intro _ | split | dsimp only
      · trivial
    · trivial
  all_goals
    try unfold forMembers
    try unfold op
    repeat' first | exact trivial | exact calls_sample _ | exact zero_call rfl | apply zero_map | apply zero_each | apply zero_elim | apply calls_ite | apply zero_bind | intro _ | split | dsimp only
theorem calls_operate (k i x s) : Law.Calls onH (D.operate k i x s) (hashOp x).toNat := by
  obtain ⟨s, t⟩ := s
  cases x
  case hash => exact zero_map (zero_map (calls_one _))
  all_goals
    show Law.Calls _ _ 0
    simp only [Draws.operate, operate, ora, ask, masks, forMembers]
    repeat' first | exact trivial | exact calls_sample _ | exact zero_call rfl | apply zero_map | apply zero_each | apply zero_elim | apply calls_ite | apply zero_bind | intro _ | split | dsimp only
theorem calls_adapt (i pair sent x s) : Law.Calls onH (adapt (Γ := Γ) i pair sent x s) (onH x).toNat := by
  rcases x with (x | x) | x
  · exact zero_map (calls_one _)
  · exact zero_map (zero_call rfl)
  · show Law.Calls _ _ 0
    cases h : s x.pool <;> cases x <;> rw [adapt.eq_def] <;> simp only [h, ora₂, ask₂, forMembers]
    all_goals repeat' first | exact trivial | exact calls_sample _ | exact zero_call rfl | apply zero_map | apply zero_each | apply zero_elim | apply calls_ite | apply zero_bind | intro _ | split | dsimp only
theorem calls_next (tr pair i p x) : Law.Calls onH (Round.next (Γ := Γ) tr pair i p x) 0 := by
  unfold Round.next
  simp only [ora₂, ask₂, forMembers]
  repeat' first | exact trivial | exact calls_sample _ | exact zero_call rfl | apply zero_map | apply zero_each | apply zero_elim | apply calls_ite | apply zero_bind | intro _ | split | dsimp only
/-- The steps around the check make one call of H and one step over the check. -/
theorem calls_outer {c : _ → Bool} {a b : ℕ} (ha : ∀ y, (c (.inl y)).toNat ≤ a * (onH y).toNat) (hb : ∀ y, (c (.inr y)).toNat ≤ b) (i x s) :
    Law.Calls c (outer (Γ := Γ) i x s) (a + b) := by
  have pool (id y) : Law.Calls c (Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) ((s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (.inner .refused, s) fun r => (r.1, s.1, Function.update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i y : Calls₂ Γ _)) (a * 1) :=
    calls_via (c := onH) (zero_elim trivial fun _ => calls_add (n := 1) (m := 0) (zero_map (calls_one _)) fun _ => zero_map (calls_next ..))
      fun y => calls_call _ (ha y)
  unfold outer
  split
  case h_8 => exact calls_le (pool _ _) (fun _ => zero_map (calls_call _ (hb _))) (by omega)
  all_goals first
    | exact zero_map (calls_call _ ((hb _).trans (Nat.le_add_left ..)))
    | exact Law.calls_mono (pool _ _) (by omega)
theorem calls_argue (i os y s) : Law.Calls onH (argue (Γ := Γ) i os y s) (onH y).toNat := by
  have pr {α : Type} (p : Code₃ Γ α) : Law.Calls onH (proving p) 0 :=
    calls_through (o := fun _ => false) (fun _ => zero_call rfl) (Prog.Calls.none p 0).law
  rcases y with (x | x) | x
  · exact zero_map (calls_one _)
  · exact zero_map (zero_call rfl)
  · show Law.Calls _ _ 0
    cases x <;> simp only [argue] <;> repeat' first | exact trivial | exact pr _ | exact zero_call rfl | apply zero_map | apply zero_elim | intro _
theorem calls_drawn (hK : ∀ r, (Γ.row r).K ≤ 388) (i run x r s) : Law.Calls onH (D.scheme.step i run x r s) (2 ^ 19) := by
  dsimp only
  split_ifs; · trivial
  refine zero_map (calls_host (calls_argue _ _) (Law.calls_mono (calls_two (o := Sum.elim onH fun _ => false) (o' := Sum.isRight) (w := 2 ^ 16) (fun y t => ?_)
    (calls_outer (a := 1) (b := 0) (fun _ => (one_mul _).ge) (fun _ => le_rfl) ..) (calls_outer (a := 0) (b := 1) (fun _ => Nat.zero_le _) (fun _ => le_rfl) ..) _) (by omega)) _)
  cases y
  · exact zero_map (calls_call _ le_rfl)
  · exact Law.calls_mono (zero_map (calls_host (calls_adapt _ _ _) (calls_host (calls_operate D _ _) (calls_control hK ..) _) _)) (by simp)
end Glaze.Game.Dealt.ReadsOn
