import MoulinUnaided.Proof.Names.Num
open Moulin
namespace MoulinUnaided.Proof.Names
open Finset MoulinUnaided.Box
def Basic (U : Finset (Fin 7)) : Prop := U = ∅ ∨ U = {1, 2} ∨ U = {3, 4} ∨ U = {5, 6} ∨ ∃ j, U = {j}
abbrev J1 := Joins {5, 6} {3, 4}
abbrev J2 := Joins {1, 2} {0}
abbrev J3 := Joins {3, 4, 5, 6} {0, 1, 2}
def Low (U : Finset (Fin 7)) : Prop := ¬ J1 U ∧ ¬ J2 U ∧ ¬ J3 U ∧ Basic U
local instance (A B T) : Decidable (Joins A B T) := by unfold Joins; infer_instance
local instance (U) : Decidable (Basic U) := by unfold Basic; infer_instance
local instance (U) : Decidable (Low U) := by unfold Low; infer_instance
theorem j1_low : ∀ T, J1 T → Low (T ∩ {5, 6}) ∧ Low (T ∩ {3, 4}) := by decide +kernel
theorem j2_low : ∀ T, J2 T → ¬ J1 T ∧ Low (T ∩ {1, 2}) ∧ Low (T ∩ {0}) := by decide +kernel
theorem j3_mid : ∀ T, J3 T → ¬ J1 T ∧ ¬ J2 T ∧ (J1 (T ∩ {3, 4, 5, 6}) ∨ J2 (T ∩ {3, 4, 5, 6}) ∨ Low (T ∩ {3, 4, 5, 6})) ∧
    (J1 (T ∩ {0, 1, 2}) ∨ J2 (T ∩ {0, 1, 2}) ∨ Low (T ∩ {0, 1, 2})) := by decide +kernel
end MoulinUnaided.Proof.Names
noncomputable section
namespace MoulinUnaided.Proof.Names
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Layout Shared.Games
variable {Ω : Type} {Z : States Ω} {V : View} {pre : Set Ω} {ω : Ω} {i : Tn} {c : Fin 2} {T : Finset (Fin 7)}
theorem of1 (h : J1 T) : joinOf T = some ({5, 6}, {3, 4}) := if_pos h
theorem of2 (h : J2 T) : joinOf T = some ({1, 2}, {0}) := (if_neg (j2_low T h).1).trans (if_pos h)
theorem of3 (h : J3 T) : joinOf T = some ({3, 4, 5, 6}, {0, 1, 2}) :=
  (if_neg (j3_mid T h).1).trans ((if_neg (j3_mid T h).2.1).trans (if_pos h))
theorem of0 (h1 : ¬ J1 T) (h2 : ¬ J2 T) (h3 : ¬ J3 T) : joinOf T = none := (if_neg h1).trans ((if_neg h2).trans (if_neg h3))
theorem sets_none (h : joinOf T = none) : ∀ n, V.sets i c n T = V.sets i c 0 T
  | 0 => rfl
  | n + 1 => by rw [View.sets.eq_2, h]; rfl
theorem sets_low (h : Low T) (n) : V.sets i c n T = V.sets i c 0 T := sets_none (of0 h.1 h.2.1 h.2.2.1) n
theorem sets_some {A B} (h : joinOf T = some (A, B)) (n) :
    V.sets i c (n + 1) T = V.both (.join i c T) (V.sets i c n (T ∩ A)) (V.sets i c n (T ∩ B)) := by
  rw [View.sets.eq_2, h]; rfl
theorem sets_two (h : J1 T ∨ J2 T) : V.sets i c 2 T = V.sets i c 1 T := by
  rcases h with h | h
  · rw [sets_some (of1 h), sets_some (of1 h), sets_low (j1_low T h).1, sets_low (j1_low T h).2]
  · rw [sets_some (of2 h), sets_some (of2 h), sets_low (j2_low T h).2.1, sets_low (j2_low T h).2.2]
theorem bit_basic {φ : Lin →ₗ[Fp] Fp} (h1 : φ 1 = 1) {x : Box.Num 22 Lin} (hx : Sound φ x) (h : Basic T) : Bit (φ (given x T)) := by
  have hp (j) : Bit (φ (x.pair j)) := hx.2 j ▸ (hx.1 _).mul (hx.1 _)
  unfold given
  split_ifs with a b d e
  · rw [h1]; exact one_mul _
  · exact hp _
  · exact hp _
  · exact hp _
  · obtain ⟨j, rfl⟩ := (((h.resolve_left a).resolve_left b).resolve_left d).resolve_left e
    rw [sum_singleton]; exact hx.1 _
variable (hω : ω ∈ Aux Z V) (hu : V.k.Block i.1) (hx : Sound (Z.φ V.k ω) (V.num (.cand (.try i c))))
include hω hu in
theorem join_eq {A B} (h : joinOf T = some (A, B)) (ha : Bit (Z.φ V.k ω (V.sets i c 1 (T ∩ A))))
    (hb : Bit (Z.φ V.k ω (V.sets i c 1 (T ∩ B)))) :
    Z.φ V.k ω (V.sets i c 2 T) = Z.φ V.k ω (V.sets i c 1 (T ∩ A)) * Z.φ V.k ω (V.sets i c 1 (T ∩ B)) := by
  rw [sets_some h]
  exact both_eq hω (β := .join i c T) ⟨hu, by rw [h]; rfl⟩ (by rw [View.blinded, h]; rfl) ha hb
include hx in
theorem bit_low (h : Low T) : Bit (Z.φ V.k ω (V.sets i c 1 T)) := by
  rw [sets_low h 1, View.sets.eq_1]; exact bit_basic (φ_one Z ω) hx h.2.2.2
include hω hu hx
theorem bit_mid (h : J1 T ∨ J2 T ∨ Low T) : Bit (Z.φ V.k ω (V.sets i c 1 T)) := by
  rcases h with h | h | h
  · have a := bit_low hx (j1_low T h).1; have b := bit_low hx (j1_low T h).2
    rw [← sets_two (.inl h), join_eq hω hu (of1 h) a b]; exact a.mul b
  · have a := bit_low hx (j2_low T h).2.1; have b := bit_low hx (j2_low T h).2.2
    rw [← sets_two (.inr h), join_eq hω hu (of2 h) a b]; exact a.mul b
  · exact bit_low hx h
omit hω hu hx
theorem plays_join {A B} (p : Finset (Fin 7) → Lin)
    (h : ∀ ω ∈ pre, ∀ T, Joins A B T → Z.φ V.k ω (V.sets i c 2 T) = Z.φ V.k ω (p (T ∩ A)) * Z.φ V.k ω (p (T ∩ B))) :
    Plays Z V pre (join A B p) ∅ ∅ (fun T => if Joins A B T then V.sets i c 2 T else p T) (.join V i c A B) :=
  .of (app_nil _) <| (plays_mul (fun T : {T // Joins A B T} => V.sets i c 2 T.1) fun ω hω T => h ω hω T.1 T.2).done
    (funext fun _ => by split_ifs <;> rfl)
theorem plays_hot (hp : pre ⊆ Aux Z V) (hu : V.k.Block i.1) (hx : ∀ ω ∈ pre, Sound (Z.φ V.k ω) (V.num (.cand (.try i c)))) :
    Plays Z V pre (V.num (.cand (.try i c))).hot ∅ ∅ (V.hot i c) (.hot V i c) := by
  have low {U} (h : Low U) : given (V.num (.cand (.try i c))) U = V.sets i c 1 U := by rw [sets_low h 1, View.sets.eq_1]
  refine .of (by simp only [Trail.hot, all_cons, all_nil, app_nil, app_assoc]) <|
    Plays.then (a := V.sets i c 2) (Plays.then (Plays.then (plays_join (V := V) (i := i) (c := c) (given (V.num (.cand (.try i c)))) fun ω hω T h => ?_)
    (plays_join (V := V) (i := i) (c := c) _ fun ω hω T h => ?_)) ((plays_join (V := V) (i := i) (c := c) _ fun ω hω T h => ?_).eq ?_))
    (plays_pure _)
  · obtain ⟨a, b⟩ := j1_low T h
    rw [low a, low b]; exact join_eq (hp hω) hu (of1 h) (bit_low (hx ω hω) a) (bit_low (hx ω hω) b)
  · obtain ⟨-, a, b⟩ := j2_low T h
    rw [if_neg a.1, if_neg b.1, low a, low b]; exact join_eq (hp hω) hu (of2 h) (bit_low (hx ω hω) a) (bit_low (hx ω hω) b)
  · obtain ⟨-, -, a, b⟩ := j3_mid T h
    have e {U} (h : J1 U ∨ J2 U ∨ Low U) : (if J2 U then V.sets i c 2 U else if J1 U then V.sets i c 2 U else
        given (V.num (.cand (.try i c))) U) =
        V.sets i c 1 U := by
      split_ifs with h2 h1
      exacts [sets_two (.inr h2), sets_two (.inl h1), low ((h.resolve_left h1).resolve_left h2)]
    rw [e a, e b]; exact join_eq (hp hω) hu (of3 h) (bit_mid (hp hω) hu (hx ω hω) a) (bit_mid (hp hω) hu (hx ω hω) b)
  · funext T
    split_ifs with h3 h2 h1
    exacts [rfl, rfl, rfl, ((sets_none (of0 h1 h2 h3) 2).trans (View.sets.eq_1 ..)).symm]
end MoulinUnaided.Proof.Names
