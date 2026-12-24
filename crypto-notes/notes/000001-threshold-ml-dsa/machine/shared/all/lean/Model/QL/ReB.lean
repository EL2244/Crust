import Model.QL.ReA
/-! Writing over old points against stopping, for each table. -/
namespace Skel.Q.Re
open Skel Skel.Dist Skel.Prog
set_option linter.unusedSectionVars false
variable {X Y Q A : Type} [DecidableEq X] [DecidableEq Y] {R : Reg X Y} (S : Re X Q A) (uY : List Y)

theorem hit_le {ω : Type} (d : Dist ω) (l : ω → List X) {p : Rat} (hp : ∀ x, d.Pr (fun w => decide (x ∈ l w)) ≤ p) (τ : Table X Y) :
    d.E (fun w => ind ((l w).any fun x => (look τ x).isSome)) ≤ τ.length * p := by
  have a : d.E (fun w => ind ((l w).any fun x => (look τ x).isSome)) ≤ d.E fun w => lsum τ fun e => ind (decide (e.1 ∈ l w)) :=
    E_mono _ fun w => by
      cases c : (l w).any fun x => (look τ x).isSome
      · exact lsum_nonneg fun _ _ => ind_nonneg _
      · obtain ⟨x, hx, h⟩ := List.any_eq_true.1 c
        obtain ⟨e, he, ex⟩ := look_ne_none (τ := τ) (x := x) fun z => by rw [z] at h; cases h
        have b := le_lsum_of_mem (f := fun e : X × Y => ind (decide (e.1 ∈ l w))) (fun _ _ => ind_nonneg _) he
        rwa [ex, decide_eq_true hx] at b
  rw [E_lsum] at a
  have b : lsum τ (fun e => d.E fun w => ind (decide (e.1 ∈ l w))) ≤ lsum τ fun _ => p := lsum_le fun e _ => hp e.1
  rw [lsum_const] at b
  exact Rat.le_trans a b
theorem E_le_add {α : Type} (d : Dist α) {f f' : α → Rat} {e : Rat} (he : 0 ≤ e) (h : ∀ a, d.Supp a → f a ≤ f' a + e) :
    d.E f ≤ d.E f' + e := by
  have a := E_mono_supp (d := d) h
  rw [E_add] at a
  exact Rat.le_trans a (Rat.add_le_add_left.2 (E_le_const _ he fun _ _ => Rat.le_refl))
theorem ar1 {x n c : Rat} (h : x ≤ n) (hc : 0 ≤ c) : x ≤ 0 + 1 * n + c := by grind
theorem ar2 {x y n c : Rat} (h : x ≤ y + c) : x ≤ y + 0 * n + c := by grind
theorem ar3 {x y i n m c : Rat} (h : x ≤ y + i * n + m * c * n) (hi : i ≤ c) (hn : 0 ≤ n) : x ≤ y + (m + 1) * c * n := by
  have := Rat.mul_le_mul_of_nonneg_right hi hn
  grind
theorem ar4 {x e : Rat} (he : 0 ≤ e) : x ≤ x + e := by grind

attribute [local irreducible] Po So fresh Dist.E lsum in
theorem over_stop {p : Rat} {L : Nat} (hp0 : 0 ≤ p) (hL : ∀ q a, (S.pts q a).length ≤ L)
    (hp : ∀ q x, (S.D q).Pr (fun a => decide (x ∈ S.pts q a)) ≤ p) (g : X → Y) (Z : Nat) (T : RA R Q A) :
    ∀ (ov : Table X Y) (v : R.V) (m : Nat), T.Budget isD 0 m → ov.length + L * m ≤ Z →
      S.Po uY g T ov v ≤ S.So uY g T ov v + m * (Z * p) * R.nrm v := by
  have c0 : (0 : Rat) ≤ Z * p := Rat.mul_nonneg Rat.natCast_nonneg hp0
  have m0 : ∀ m : Nat, (0 : Rat) ≤ m * (Z * p) := fun m => Rat.mul_nonneg Rat.natCast_nonneg c0
  have e0 : ∀ (m : Nat) (v : R.V), 0 ≤ m * (Z * p) * R.nrm v := fun m v => Rat.mul_nonneg (m0 m) (R.nrm_nonneg v)
  induction T with
  | ret f => intro ov v m _ _; rw [ret_PS]; exact ar4 (e0 m v)
  | coin d k ih =>
    intro ov v m hm hz
    rw [Po_coin, So_coin]
    exact E_le_add d (e0 m v) fun b hb => ih b ov v m (hm b hb) hz
  | meas M k ih =>
    intro ov v m hm hz
    rw [Po_meas, So_meas]
    have a := lsum_le (u := M.l) fun o _ => ih o ov (R.app (M.M o) v) m (hm o) hz
    rw [lsum_add, lsum_mul_left] at a
    exact Rat.le_trans a (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (M.le v) (m0 m)))
  | qry u k ih =>
    intro ov v m hm hz
    have a := ih ov (R.orc (over (u ++ ov) g) v) m hm.2 hz
    rw [Reg.nrm_orc] at a
    rw [Po_qry, So_qry]; exact a
  | ask q k ih =>
    intro ov v m hm hz
    cases q with
    | inl x => rw [Po_hash, So_hash]; exact ih _ ov v m (hm.2 _) hz
    | inr q =>
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have : 1 ≤ m := hm.1; omega⟩
      rw [Po_draw, So_draw, Rat.natCast_add m 1]
      have a := E_le_add (S.D q) (e0 m v)
        (f := fun a => (fresh uY (S.pts q a)).E fun r => S.Po uY g (k (.inr a)) (r.2 ++ ov) v)
        (f' := fun a => (if (S.pts q a).any fun x => (look ov x).isSome then 0 else
          (fresh uY (S.pts q a)).E fun r => S.So uY g (k (.inr a)) (r.2 ++ ov) v) +
          ind ((S.pts q a).any fun x => (look ov x).isSome) * R.nrm v) fun a _ => by
        cases c : (S.pts q a).any fun x => (look ov x).isSome
        · rw [if_neg Bool.false_ne_true, ind_false]
          refine ar2 (E_le_add _ (e0 m v) fun r hr => ih _ _ v m (hm.2 _) ?_)
          have l1 : r.2.length ≤ 0 + (S.pts q a).length := pick_len uY _ [] (by unfold fresh at hr; exact hr)
          have l2 := hL q a
          rw [List.length_append]
          rw [Nat.mul_succ] at hz
          omega
        · rw [if_pos rfl, ind_true]
          exact ar1 (E_le_const _ (R.nrm_nonneg v) fun _ _ => Po_le ..) (e0 m v)
      rw [E_add, E_mul_right] at a
      refine ar3 a (Rat.le_trans (hit_le (S.D q) (S.pts q) (hp q) ov) ?_) (R.nrm_nonneg v)
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (by omega)) hp0

end Skel.Q.Re
