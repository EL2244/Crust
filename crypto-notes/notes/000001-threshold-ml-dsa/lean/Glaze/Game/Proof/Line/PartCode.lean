import Glaze.Game.Proof.Line.Plan
/-! # Code for the choice of a part -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Classical Cost Cost.Val
open Cost.Leak (held_lt ex_map)
open Cost.Nilas (lib)
open Data (code)

/-- One of three places, in proportion to three weights. -/
theorem three_made : Cost.Made 200 fun c => ∀ (a b d n : ℕ) u u' w, sized n a u → sized n b u' → sized n d w → Plays (.pair (.pair u u') w)
    ((Common.unif (Fin (a + b + d - 1 + 1))).map fun r => if r.val < a then (0 : Fin 3) else if r.val < a + b then 1 else 2) (sized 3) c (30 * n + 300) := by
  apply Exists.intro
  refine ⟨fun a b d n u u' w p p' p'' Q R J => ?_, ?_⟩
  · have : Has _ a u := ⟨p⟩; have : Has _ b u' := ⟨p'⟩; have : Has _ d w := ⟨p''⟩
    have T := ((inferInstance : Ev lib (.pair (.pair u u') w) (a + b + d - 1) (sized _) _ _)).mono (r' := sized (n + 2)) (fun _ => sized_le (by omega)) le_rfl
    have D (z : Val) (q : sized (n + 2) (a + b + d - 1) z) :
        Ex lib 0 J (.pair (num 0) z) (sample (Common.unif (Fin (a + b + d - 1 + 1)))) (sized (n + 2)) (.draw 0) (n + 3) := by
      obtain ⟨rfl, s⟩ := sized_num.1 q
      exact (Ex.coded (l := Common.unif (Fin (a + b + d - 1 + 1))) (r := sized (n + 2)) (Dice.below (.pair (num 0) (num (a + b + d - 1)))).1 fun x _ =>
        sized_num.2 ⟨rfl, by have := Nat.size_le_size (Nat.le_of_lt_succ x.isLt); omega⟩).mono (fun _ _ => id)
        (by rw [(Dice.below _).2]; simp only [Val.snd, Val.size]; omega)
    have D' := Ex.from ((ev_num 0 1).two T) fun _ ⟨_, z, e, g, g'⟩ => by rw [e, g.1]; exact D z g'
    have M (z : Cost.Held (sized (n + 2) : Cost.Rep (Fin (a + b + d - 1 + 1)))) := 
      have A := (ev_num (E := lib) (v := .pair (.pair (.pair u u') w) z.w) 2 3)
      (inferInstance : Ev lib (.pair (.pair (.pair u u') w) z.w) (if z.a.val < a then 0 else if z.a.val < a + b then 1 else 2 : ℕ) (sized _) _ _).as
        (e' := if z.a.val < a then (0 : Fin 3) else if z.a.val < a + b then 1 else 2) (r' := sized 3)
        fun y q => by rw [q.1]; split_ifs <;> exact ⟨rfl, by decide⟩
    exact (Ex.alike (alike_map _ _) (ex_map D' M)).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)

theorem share_lt (ρ : Row) (h : ℕ) (j : Fin 3) : share ρ h j < 2 ^ 4097 :=
  (min_le_left ..).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))

theorem partCode : PartCode := fun ρ hρ => by
  have T : ρ.T ≤ 20 := (by decide +kernel : ∀ ρ ∈ rows, ρ.T ≤ 20) _ hρ
  have A (j : Fin 3) := values_made (n := 8) (f := fun h => share ρ h j) fun h _ => (held_lt (share_lt ρ h j)).2
  have D := values_made (n := 8) (f := fun h => share ρ h 2 * 2 ^ (640 * (ρ.T - h))) (k := 4097 + 12801 + 1) fun h _ => (held_lt (by
    rw [pow_add]; exact Nat.mul_lt_mul'' (share_lt ρ h 2) (Nat.pow_lt_pow_right one_lt_two (by omega)))).2
  apply Exists.intro
  refine ⟨fun h h7 k w p Q R J => ?_, ?_⟩
  · have : Has _ k w := ⟨p⟩
    have a (j : Fin 3) := ((A j).spec lib h (by omega)).inRound (s := w)
    have m (j : Fin 3) : Ev lib (.pair (num h) w) (share ρ h j * k) (sized 20100) _ _ :=
      have := a j; (inferInstance : Ev lib (.pair (num h) w) (share ρ h j * k) (sized _) _ _).mono (fun _ => sized_le (by decide)) le_rfl
    have d := ((D.spec lib h (by omega)).inRound (s := w)).mono (r' := sized 20100) (fun _ => sized_le (by decide)) le_rfl
    exact (Ex.from (((m 0).two (m 1)).two d) fun _ ⟨_, _, e, ⟨_, _, e', g, g'⟩, g''⟩ => by
      rw [e, e']; exact three_made.spec _ _ _ 20100 _ _ _ g g' g'' Q R J).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

end Glaze.Game.Line
