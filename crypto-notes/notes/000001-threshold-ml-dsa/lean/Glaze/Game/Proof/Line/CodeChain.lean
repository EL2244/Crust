import Glaze.Game.Proof.Line.CodeAim
/-! # Code for the first vector and the chain of reflections -/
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

theorem startBy_eq (k a : Ints 257) (u : ℤ) (G : Ints 257) : startBy k a u G = fun i => clip (down (P + 12) ((up (2 * P) (squares a 0)).sqrt *
    towardBy (fun i => up P (k i)) u (up (2 * P) 1 - u ^ 2).sqrt G i)) := by
  rw [← four_pow, ← four_pow, one_mul]; unfold startBy up down; rfl
theorem _root_.Glaze.Game.Line.startCode : StartCode :=
  ⟨_, fun E k a u G w p hu => by
    have hu' : |u| ≤ 2 ^ P := by rw [Int.abs_eq_natAbs]; exact (Int.ofNat_le.2 hu).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])
    have hs : |(up (2 * P) 1 - u ^ 2).sqrt| ≤ 2 ^ P := root_le (by positivity) (by rw [sq_pow, ← four_pow, one_mul]; exact sub_le_self _ (sq_nonneg u))
    have K : Ev E w k small (.comp .fst .fst) 3 := ⟨_, _, rfl, p.1.1, le_rfl⟩
    have A : Ev E w a small (.comp .snd .fst) 3 := ⟨_, _, rfl, p.1.2, le_rfl⟩
    have U : Ev E w u (int (P + 16)) (.comp .fst .snd) 3 := ⟨_, _, rfl, p.2.1, le_rfl⟩
    have G' : Ev E w G ints (.comp .snd .snd) 3 := ⟨_, _, rfl, p.2.2, le_rfl⟩
    have Z := (K.once (f := fun k i => up P (k i)) (r' := table (sized _)) fun _ => inferInstance).as (e' := fun i => up P (k i)) (r' := wide)
      fun _ h i => sized_le (by decide +kernel) (h i)
    have S := (inferInstance : Ev E w (up (2 * P) 1 - u ^ 2) (sized _) _ _).comp fun u q => wideRoot_made.spec E _ u (sized_le (by decide +kernel) q)
    have Y := (Short.ev_both (Short.ev_both Z G') (Short.ev_both (U.tight (fits hu')) (S.tight (fits hs)))).comp fun z q =>
      toward_made.spec E _ _ _ _ z q hu' hs
    have Q := A.via (ev_num 0 12) (squares_made.spec E a 0)
    have R := (inferInstance : Ev E w (up (2 * P) (squares a 0)) (sized _) _ _).comp fun u q => wideRoot_made.spec E _ u (sized_le (by decide +kernel) q)
    rw [startBy_eq]
    exact ((Short.ev_both Y R).once (f := fun X i => clip (down (P + 12) (X.2 * X.1 i))) (r' := ints) fun _ => inferInstance).le (n := 2 ^ 47)
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

def peelBy (Z : Ints 257) (Y : Ints 258) (W : Fin 129 → Spec.Words) (t : Fin 257) : Ints 257 :=
  let y := placedBy t Y; reflectBy (fun i => y i + if i = t then Spec.sign (fun _ => W) t * len y else 0) Z
theorem peeled_succ (a Z : Ints 257) (G : Fin 257 → Ints 258) (t : Fin 257) : peeledBy a Z G (t + 1) =
    peelBy (peeledBy a Z G t) (aimedBy a (peeledBy a Z G t) t (G t)) (extendedBy a Z G t) t := by
  rw [peeledBy, show Fin.ofNat 257 t.val = t from Fin.ext (Nat.mod_eq_of_lt t.isLt)]; rfl
abbrev Peel := (Ints 257 × Ints 258) × (Fin 129 → Spec.Words) × Fin 257
abbrev peel : Rep Peel := both (both ints (table (int (P + 24)))) (both pairs (sized 10))
/-- On ((Z, Y), (words, t)). -/
theorem peel_made (hS : SignCode) : Cost.Made 13000 fun g => ∀ E (X : Peel) w, peel X w → Ev E w (peelBy X.1.1 X.1.2 X.2.1 X.2.2) ints g 15700000000000 := by
  obtain ⟨s, hS, size⟩ := hS
  have : Sized s (2 ^ 13) := ⟨size⟩
  exact ⟨_, fun E X w p => by
    have : Has _ X w := ⟨p⟩
    have y := (inferInstance : Ev E w X.1.2 _ _ _).via (inferInstance : Ev E w X.2.2 _ _ _) fun u w => placed_made.spec _ E _ _ u w (by decide +kernel)
    have more (y : Ints 257) (u : Val) (q : table (int (P + 24)) y u) : Ev E (.pair w u)
        (reflectBy (fun i => y i + if i = X.2.2 then Spec.sign (fun _ => X.2.1) X.2.2 * len y else 0) X.1.1) ints _ _ :=
      have S := (inferInstance : Ev E (.pair w u) X.2.1 _ _ _).via (inferInstance : Ev E (.pair w u) X.2.2 _ _ _) fun u z q q' =>
        (show z = num X.2.2 from q'.1) ▸ hS E X.2.1 X.2.2 u q
      have L := (ev_snd (E := E) (v := w) q).comp fun z q => len_made.spec E y z (widen (by omega) q)
      have V (d : ℤ) (z : Val) (h : int (P + 119) d z) : Ev E (.pair (.pair w u) z) (fun i => y i + if i = X.2.2 then d else 0) (table (sized _)) _ _ :=
        have : Has _ y u := ⟨q⟩; have : Has _ d z := ⟨h⟩; inferInstance
      ((inferInstance : Ev E (.pair w u) (Spec.sign (fun _ => X.2.1) X.2.2 * len y) (sized _) _ _).keep fun z h =>
        V _ z (sized_le (by decide +kernel) h)).via (inferInstance : Ev E (.pair w u) X.1.1 _ _ _) fun u z q q' =>
          reflect_made.spec E _ _ u z (widen (by decide +kernel) q) q'
    exact (y.keep fun u q => more _ u q).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- One pass, on ((input, t), (vector, words so far)). -/
theorem pass_made (hW : WordsCode) (hS : SignCode) : Cost.Made 600000 fun g => ∀ E (a Z : Ints 257) (G : Fin 257 → Ints 258) (t : Fin 257) w s,
    small a w.fst.fst → table ints G w.snd → ints Z s.fst → let Y := aimedBy a Z t (G t)
    Ev E (.pair (.pair w (num t)) s) () (fun _ s' => ints (peelBy Z Y (wordsBy Y) t) s'.fst ∧
      ∃ u, pairs (wordsBy Y) u ∧ s'.snd = s.snd.put (num t).path u) g 53500000000000 := by
  obtain ⟨c, hW, size⟩ := hW
  have : Sized c (2 ^ 19) := ⟨size⟩
  exact ⟨_, fun E a Z G t w s p p' p'' => by
    intro Y
    let e := Val.pair (.pair w (num t)) s
    have A : Ev E e a small (.comp .fst (.comp .fst (.comp .fst .fst))) 7 := ⟨_, _, rfl, p, le_rfl⟩
    have G' : Ev E e G (table ints) (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, p', le_rfl⟩
    have Z' : Ev E e Z ints (.comp .fst .snd) 3 := ⟨_, _, rfl, p'', le_rfl⟩
    have T : Ev E e t (sized 10) (.comp .snd .fst) 3 := ⟨_, _, rfl, held_place t, le_rfl⟩
    have y : Ev E e Y _ _ _ := (Short.ev_both (Short.ev_both A Z') (Short.ev_both (inferInstance : Ev E e (G t) _ _ _) T)).comp
      (aimed_made.spec E ((a, Z), G t, t))
    have last (u z : Val) (q : table (int (P + 24)) Y u) (q' : pairs (wordsBy Y) z) :=
      have Z' : Ev E (.pair (.pair e u) z) Z ints (.comp .fst (.comp .snd (.comp .fst .fst))) 7 := ⟨_, _, rfl, p'', le_rfl⟩
      have T : Ev E (.pair (.pair e u) z) t (sized 10) (.comp .snd (.comp .fst (.comp .fst .fst))) 7 := ⟨_, _, rfl, held_place t, le_rfl⟩
      have B : Ev E (.pair (.pair e u) z) () (fun _ x => x = s.snd) (.comp .snd (.comp .snd (.comp .fst .fst))) 7 := ⟨_, _, rfl, rfl, le_rfl⟩
      have Y' : Ev E (.pair (.pair e u) z) Y (table (int (P + 24))) (.comp .snd .fst) 3 := ⟨_, _, rfl, q, le_rfl⟩
      ((Short.ev_both (Short.ev_both Z' Y') (Short.ev_both (ev_snd q') T)).comp ((peel_made hS).spec E ((Z, Y), wordsBy Y, t))).two
        (B.op .put (z := ()) (r'' := fun _ x => ∃ u, pairs (wordsBy Y) u ∧ x = s.snd.put (num t).path u) (k := 20) (T.two (ev_snd q'))
          fun _ _ h ⟨_, x, e, h', h''⟩ => by
            subst h e; obtain ⟨rfl, l⟩ := h'
            exact ⟨⟨x, h'', rfl⟩, Nat.mul_le_mul_left 2 l⟩)
    exact ((y.keep fun u q => ((ev_snd q).comp (hW E Y)).keep fun z q' => last u z q q').as fun _ ⟨_, _, e, h, h'⟩ => by
      subst e; exact ⟨h, h'⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem _root_.Glaze.Game.Line.chainCode (hW : WordsCode) (hS : SignCode) : ChainCode :=
  ⟨_, fun E a Z G w p => by
    have first : Ev E w Z (fun Z s => ints Z s.fst) (.pair (.comp .snd .fst) (.num 0)) 5 := ⟨_, _, rfl, p.1.2, le_rfl⟩
    have all := Ev.upTo (n := 257) (e := ()) (r' := fun _ s => table pairs (α := Fin 257) (extendedBy a Z G) s.snd)
      (fun i s => ints (peeledBy a Z G i) s.fst ∧ ∀ j : Fin 257, j.val < i → pairs (extendedBy a Z G j) (s.snd.get (code j).path)) first
      (fun s h => ⟨h, fun _ e => absurd e (Nat.not_lt_zero _)⟩)
      (fun i hi s h => ((pass_made hW hS).spec E a _ G ⟨i, hi⟩ w s p.1.1 p.2 h.1).as fun s' ⟨h₁, u, h₂, h₃⟩ => ⟨peeled_succ a Z G ⟨i, hi⟩ ▸ h₁, fun j l => by
        rw [h₃, get_put]; split_ifs with e
        · rw [show j = ⟨i, hi⟩ from Fin.ext (Val.num.inj e)]; exact h₂
        · exact h.2 j (lt_of_le_of_ne (by omega) fun e' => e (congrArg num e'))⟩)
      fun s h j => h.2 j j.isLt
    exact (all.comp fun s h => (⟨_, _, rfl, h, le_rfl⟩ : Ev (α := Fin 257 → Fin 129 → Spec.Words) E s (extendedBy a Z G) (table pairs) .snd 1)).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line.Chained
