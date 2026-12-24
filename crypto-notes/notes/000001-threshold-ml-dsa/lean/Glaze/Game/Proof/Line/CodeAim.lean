import Glaze.Game.Proof.Line.CodeVec
/-! # Code for the aimed vector and the reflection -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace Glaze.Game.Line.Chained
open Common hiding Vec
open Classical Cost Cost.Val JointTest
open Finset hiding image
open Cost.Leak (fits abs_lt_of abs_div_le)
open Data (code)
variable {E : Library} {v w : Val} {c c' : Cost.Code} {a b k m m' n : ℕ} {x y : ℤ}

/-! ## Places, squares and cosines -/
theorem held_place (t : Fin 257) : sized 10 t (num t) := ⟨rfl, (Cost.Leak.held_lt (x := t) (k := 9) (by omega)).2⟩
theorem placed_made : Cost.Made 200 fun g => ∀ b E (G : Ints 258) (t : Fin 257) u w, 3 ≤ b → table (int b) G u → sized 10 t w →
    Ev E (.pair u w) (placedBy t G) (table (int b)) g 100000 :=
  ⟨_, fun b E G t u w hb p p' => have : Has _ G u := ⟨p⟩; have : Has _ t w := ⟨p'⟩
    Ev.mono (r := table (sized _)) (by unfold placedBy; infer_instance) (fun _ y i => sized_le (by omega) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem onward_made : Cost.Made 200 fun g => ∀ E (Z : Ints 257) (t : Fin 257) u w, ints Z u → sized 10 t w →
    Ev E (.pair u w) (onwardBy Z t) wide g 100000 :=
  ⟨_, fun E Z t u w p p' => have : Has _ Z u := ⟨p⟩; have : Has _ t w := ⟨p'⟩
    Ev.mono (r := table (sized _)) (by unfold onwardBy; infer_instance) (fun _ y i => sized_le (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem squares_made : Cost.Made 400 fun g => ∀ E (a : Ints 257) (t : ℕ) u w, small a u → sized 12 t w →
    Ev E (.pair u w) (squares a t) (int 80) g 2000000 :=
  ⟨_, fun E a t u w p p' => have : Has _ a u := ⟨p⟩; have : Has _ t w := ⟨p'⟩
    Ev.mono (r := sized _) (by unfold squares; infer_instance) (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem sq_pow (k : ℕ) : ((2 : ℤ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
def ratioBy (x q : ℤ) : ℤ := (x * 4 ^ P / q).sqrt
theorem ratio_le (h : x ≤ y) (h0 : 0 < y) : |ratioBy x y| ≤ 2 ^ P := root_le (by positivity) (Int.ediv_le_of_le_mul h0 (by
  rw [sq_pow, mul_comm]; exact mul_le_mul_of_nonneg_left h (by positivity)))
theorem ratio_made : Cost.Made 700 fun g => ∀ E (x q : ℤ) u w, int 80 x u → int 80 q w → Ev E (.pair u w) (ratioBy x q) (int (P + 113)) g 389000000000 :=
  ⟨_, fun E x q u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ q w := ⟨p'⟩
    rw [ratioBy, four_pow]
    exact ((inferInstance : Ev E (.pair u w) (up (2 * P) x / q) (sized _) _ _).comp fun u q =>
      wideRoot_made.spec E _ u (sized_le (by decide +kernel) q)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem squares_nonneg (a : Ints 257) (t : ℕ) : 0 ≤ squares a t := sum_nonneg fun i _ => by split_ifs; exacts [sq_nonneg _, le_rfl]
def cosOf (a : Ints 257) (t : Fin 257) : ℤ := (a t).sign * ratioBy (a t ^ 2) (squares a t)
def sinOf (a : Ints 257) (t : Fin 257) : ℤ := ratioBy (squares a (t + 1)) (squares a t)
theorem cos_le {a : Ints 257} {t : Fin 257} (h : squares a t ≠ 0) : |cosOf a t| ≤ 2 ^ P := by
  have l : a t ^ 2 ≤ squares a t := le_of_eq_of_le (if_pos le_rfl).symm (single_le_sum
    (f := fun i : Fin 257 => if t.val ≤ i.val then a i ^ 2 else 0) (fun i _ => by split_ifs; exacts [sq_nonneg _, le_rfl]) (mem_univ t))
  have s : |(a t).sign| ≤ 1 := by rcases Int.sign_trichotomy (a t) with e | e | e <;> rw [e] <;> decide
  exact (abs_mul_le s (ratio_le l ((squares_nonneg ..).lt_of_ne' h))).trans_eq (one_mul _)
theorem sin_le {a : Ints 257} {t : Fin 257} (h : squares a t ≠ 0) : |sinOf a t| ≤ 2 ^ P :=
  ratio_le (sum_le_sum fun i _ => by split_ifs <;> first | omega | exact sq_nonneg _) ((squares_nonneg ..).lt_of_ne' h)
theorem angle_made : Cost.Made 3400 fun g => ∀ E (a : Ints 257) (t : Fin 257) u w, small a u → sized 10 t w → squares a t ≠ 0 →
    Ev E (.pair u w) (cosOf a t, sinOf a t) (both (int (P + 5)) (int (P + 5))) g 780000000000 :=
  ⟨_, fun E a t u w p p' h => by
    have : Has _ a u := ⟨p⟩; have : Has _ t w := ⟨p'⟩
    have S := squares_made.spec E a t u w p ⟨p'.1, p'.2.trans (by decide)⟩
    have S' := (Short.ev_fst p).via (inferInstance : Ev E (.pair u w) (t.val + 1) (sized _) _ _) fun u w q q' =>
      squares_made.spec E a _ u w q (sized_le (by decide +kernel) q')
    have R := (inferInstance : Ev E (.pair u w) (a t ^ 2) (sized _) _ _).via S fun u w q q' =>
      ratio_made.spec E _ _ u w (sized_le (by decide +kernel) q) q'
    have C := (inferInstance : Ev E (.pair u w) ((a t).sign * ratioBy (a t ^ 2) (squares a t)) (sized _) _ _).tight (fits (cos_le h))
    exact (Short.ev_both C ((S'.via S (ratio_made.spec E _ _)).tight (fits (sin_le h)))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

/-! ## The aimed vector and the reflection -/
theorem len_le {V : Ints 257} {B : ℤ} (h : ∀ i, |V i| ≤ B) : |len V| ≤ B * 2 ^ 5 :=
  have b : 0 ≤ B := (abs_nonneg _).trans (h 0)
  root_le (by positivity) ((sum_le_card_nsmul _ _ (B ^ 2) fun i _ => sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2).trans (by
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; nlinarith [sq_nonneg B]))
theorem aimed_le {a Z : Ints 257} {t : Fin 257} {G : Ints 258} (h : ∀ k, |G k| ≤ 2 ^ (P + 13)) (k) : |aimedBy a Z t G k| ≤ 2 ^ (P + 19) := by
  have g := (h k).trans (pow_le_pow_right₀ (one_le_two (α := ℤ)) (show P + 13 ≤ P + 19 by omega))
  unfold aimedBy; split_ifs with e
  · exact g
  · dsimp only; split_ifs with l
    · have L : |len (placedBy t G)| ≤ 2 ^ (P + 13) * 2 ^ 5 := len_le fun i => by
        unfold placedBy; split_ifs; exacts [h _, (abs_zero (α := ℤ)).le.trans (by positivity)]
      refine abs_div_le (by positivity) ((abs_mul_le L (toward_le (cos_le e) (sin_le e) _)).trans_eq ?_)
      rw [← pow_add, ← pow_add, ← pow_add]; exact congrArg _ (by omega)
    · exact g
abbrev Aim := (Ints 257 × Ints 257) × Ints 258 × Fin 257
abbrev aim : Rep Aim := both (both small ints) (both ints (sized 10))
/-- On ((a, Z), (G, t)). -/
theorem aimed_made : Cost.Made 10000 fun g => ∀ E (X : Aim) w, aim X w →
    Ev E w (aimedBy X.1.1 X.1.2 X.2.2 X.2.1) (table (int (P + 24))) g 37500000000000 :=
  ⟨_, fun E X w p => by
    have : Has _ X w := ⟨p⟩
    have A := (inferInstance : Ev E w X.1.1 _ _ _); have T := (inferInstance : Ev E w X.2.2 _ _ _); have G := (inferInstance : Ev E w X.2.1 _ _ _)
    have S := A.via T fun u w q q' => squares_made.spec E _ X.2.2 u w q ⟨q'.1, q'.2.trans (by decide)⟩
    have fit (k) : (code (aimedBy X.1.1 X.1.2 X.2.2 X.2.1 k)).size ≤ P + 24 := fits (aimed_le (fun k => (abs_lt_of (a := P + 13) (p.2.1 k)).le) k)
    have g := G.via T fun u w => placed_made.spec _ E _ _ u w (by decide +kernel)
    have y (e : squares X.1.1 X.2.2 ≠ 0) (g : Ints 257) (u : Val) (q : ints g u) := (Short.ev_both (Short.ev_both
      ((inferInstance : Ev E (.pair w u) X.1.2 _ _ _).via (inferInstance : Ev E (.pair w u) X.2.2 _ _ _) (onward_made.spec E _ _)) (ev_snd q))
      ((inferInstance : Ev E (.pair w u) X.1.1 _ _ _).via (inferInstance : Ev E (.pair w u) X.2.2 _ _ _) fun u w q q' =>
        angle_made.spec E _ _ u w q q' e)).comp fun z q => toward_made.spec E _ _ _ _ z q (cos_le e) (sin_le e)
    have L (g : Ints 257) (u : Val) (q : ints g u) := (ev_snd (E := E) (v := w) q).comp fun z q => len_made.spec E g z (widen (by omega) q)
    have more (Y : Ints 257 × ℤ) (u z : Val) (q : both (table (int (P + 6))) (int (P + 113)) Y z) : Ev E (.pair (.pair w u) z)
        (fun k : Fin 258 => if h : X.2.2.val + k < 257 then down P (Y.2 * Y.1 ⟨X.2.2 + k, h⟩) else X.2.1 k) (table (sized _)) _ _ :=
      have : Has _ Y z := ⟨q⟩; inferInstance
    refine ((inferInstance : Ev E w (squares X.1.1 X.2.2 = 0) _ _ _).branch (fun _ => test_zero)
      (fun e => G.as fun _ q k => ⟨by rw [aimedBy, if_pos e]; exact (q k).1, (q k).2.trans (by omega)⟩)
      fun e => (g.keep fun u q => (Short.ev_both (y e _ u q) (L _ u q)).keep fun z q' => more _ u z q').as fun _ q k => ?_).le (by decide +kernel)
    have e' : _ = code (aimedBy X.1.1 X.1.2 X.2.2 X.2.1 k) := (q k).1.trans (by rw [aimedBy, if_neg e]; rfl)
    exact ⟨e', e' ▸ fit k⟩, Sized.out.trans (by decide +kernel)⟩
theorem reflect_made : Cost.Made 1800 fun g => ∀ E (V Z : Ints 257) u w, table (int (P + 128)) V u → ints Z w →
    Ev E (.pair u w) (reflectBy V Z) ints g 12700000000000 :=
  ⟨_, fun E V Z u w p p' => by
    have : Has _ V u := ⟨p⟩; have : Has _ Z w := ⟨p'⟩
    have Q := (inferInstance : Ev E (.pair u w) (up P (2 * ∑ i, V i * Z i) / max 1 (∑ i, V i ^ 2)) (sized _) _ _)
    have more (q : ℤ) (t : Val) (h : int (3 * P + 170) q t) : Ev E (.pair (.pair u w) t) (fun i => clip (Z i - down P (q * V i))) (table (sized _)) _ _ :=
      have : Has _ q t := ⟨h⟩; inferInstance
    exact ((Q.keep fun t q => more _ t (sized_le (by decide +kernel) q)).as (e' := reflectBy V Z) (r' := ints) fun _ h => h).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line.Chained
