import NistP.Small.Text.Units
/-! # CHECK and REDUCE of the portable machine for any bound -/
namespace NistP.Small.Text
variable [rt : Routines]
open Isa NistP.Word Isa.Word NistP.Small.Inv NistP.Cert.Inv
variable {F : Calls} {C : Curve} {R : C.S} {X : Format C.p} {x : List W}

def maskAny (sub : ℕ) : Fn := ⟨18, [.app sub (nodes 0 18) 10, o .sub (k 0) (.n 27)] ++
  (List.range 9).flatMap (fun i => [o .xor (.n (18 + i)) (.n i), o .and (.n (29 + 3 * i)) (.n 28), o .xor (.n (18 + i)) (.n (30 + 3 * i))]), (List.range 9).map fun i => .n (31 + 3 * i)⟩
def checkAny (sub any : ℕ) : Fn := ⟨19, [.app sub (nodes 1 18) 10, .app any (nodes 1 9) 1, o .sub (k 0) (.n 29), o .or (.n 29) (.n 30), o .shr (.n 31) (k 63), o .and (.n 28) (.n 32),
  o .sub (k 0) (.n 33), o .and (.n 0) (.n 34)], [.n 35]⟩
def reducing : Lane := ⟨"reduce", [.data 0 (List.range' 9 9), .data 0 r9], [number9], []⟩
def checking : Lane := ⟨"check", [.data 0 [0], .data 0 (List.range' 1 9), .data 0 (List.range' 10 9)], [.data 0 [0] 0], []⟩

omit rt in
theorem maskAny_eval {sub : ℕ} (h : Subtracts (F.fn sub)) {a m : List W} (la : a.length = 9) (lm : m.length = 9) (lt : number a < 2 * number m) :
    number ((maskAny sub).eval F (a ++ m)) = number a % number m := by
  obtain ⟨z, c, e, lz, q⟩ := h a m la lm
  obtain ⟨σ, s, e', r⟩ := opened (F := F) (maskAny sub) (a ++ m) (by rfl) (by simp [la, lm, maskAny])
  rw [r]; clear r
  simp only [maskAny, o, k, List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil, List.map, List.cons_append, List.nil_append, Sat, Stmt.Sat,
    Stmt.width, evC, evN, Nat.reduceAdd, Nat.reduceMul, Op.eval, nodes_eval] at s e' ⊢
  obtain ⟨u, h28, s⟩ := s
  rw [← e', e] at u
  have u := seg_of u (by simp [lz])
  rw [seg_add 18 9 1] at u
  rw [seg_add 0 9 9] at e'
  obtain ⟨uz, u'⟩ := List.append_inj u (by simp [lz])
  obtain ⟨ea, -⟩ := List.append_inj e' (by simp [la])
  have hc : σ 27 = c := by simpa [seg] using u'.symm
  rcases q with ⟨rfl, q⟩ | ⟨rfl, q, -⟩
  · rw [← q, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), uz]; simp [seg, List.range, List.range.loop, s, h28, hc]
  · rw [Nat.mod_eq_of_lt q, ea]; simp [seg, List.range, List.range.loop, s, h28, hc, SmallBase.Words.Modulus.and_ones, ← BitVec.xor_assoc]

omit rt in
theorem top_bit (w : W) : (w ||| 0 - w) >>> 63 = if w = 0 then 0 else 1 := by
  split
  · rename_i c; rw [c]; decide
  · have : w.toNat ≠ 0 := fun c => ‹¬ _› (BitVec.eq_of_toNat_eq c)
    have lt := w.isLt
    apply BitVec.eq_of_toNat_eq
    have up := (w ||| 0 - w).isLt
    have a : w.toNat ≤ (w ||| 0 - w).toNat := by rw [BitVec.toNat_or]; exact Nat.left_le_or
    have b : (0 - w).toNat ≤ (w ||| 0 - w).toNat := by rw [BitVec.toNat_or]; exact Nat.right_le_or
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    generalize (w ||| 0 - w).toNat = u at *
    rw [BitVec.toNat_sub] at b
    simp at b ⊢; omega

omit rt in
theorem checkAny_eval {sub any : ℕ} (h : Subtracts (F.fn sub)) (ha : ∀ y, F.fn any y = (anyFn 9).eval F y) (ok : W) {a m : List W} (la : a.length = 9) (lm : m.length = 9) :
    (checkAny sub any).eval F (ok :: (a ++ m)) = [if 0 < number a ∧ number a < number m then ok else 0] := by
  obtain ⟨σ, s, e, r⟩ := opened (F := F) (checkAny sub any) (ok :: (a ++ m)) (by rfl) (by simp [la, lm, checkAny])
  rw [r]; clear r
  simp only [checkAny, o, k, List.map, Sat, Stmt.Sat, Stmt.width, evC, evN, Nat.reduceAdd, Op.eval, nodes_eval] at s e ⊢
  rw [show 19 = 1 + 18 from rfl, seg_add] at e
  obtain ⟨e0, e1⟩ := List.cons.inj e
  have e1 : a ++ m = seg σ 1 18 := e1
  have e2 : a = seg σ 1 9 := (List.append_inj (e1.trans (seg_add 1 9 9)) (by simp [la])).1
  obtain ⟨s1, s2, h30, h31, h32, h33, h34, h35, -⟩ := s
  obtain ⟨z, c, ec, lz, r⟩ := h a m la lm
  obtain ⟨w, ew, z0⟩ := any_zero (F := F) la
  rw [← e1] at s1
  rw [← e2] at s2
  have s1 : σ 28 = c := by have := s1 9 (by omega); rwa [ec, List.getD_append_right _ _ _ _ lz.le, lz] at this
  have s2 : σ 29 = w := by simpa [ha, ew] using s2 0 (by omega)
  rw [h35, h34, h33, h32, h31, h30, s1, s2, show σ 0 = ok from e0.symm]
  erw [top_bit]
  rcases r with ⟨rfl, r⟩ | ⟨rfl, r, -⟩
  · rw [if_neg (show ¬ (0 < number a ∧ number a < number m) by omega)]; simp
  · by_cases c : w = 0
    · rw [if_pos c, if_neg (by have := z0.1 c; omega)]; simp
    · rw [if_neg c, if_pos ⟨Nat.pos_of_ne_zero (mt z0.2 c), r⟩]; simp [SmallBase.Words.Modulus.and_ones]

theorem reducing_holds {t f sub} (ht : Inlines F t) (c : tie t f (maskAny sub) [] = true) (h : Subtracts (F.fn sub)) : reducing.Holds X (ideal C R) x (r9.map ((f.eval F x).getD · 0)) := by
  refine tied ht c (Lane.named (by decide) ?_)
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [number (words x (List.range' 9 9))] := h1
  have h2 : _ = [number (words x r9)] := h2
  simp only [List.map, h1, h2, ideal, asks] at pre
  have l : ((maskAny sub).eval F x).length = 9 := by simp [Fn.eval, maskAny]
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, Cert.Inv.range_map_getD l, show words ((maskAny sub).eval F x) r9 = _ from Cert.Inv.range_map_getD l]
  rw [Inv.eval_cut, show words x (List.range (maskAny sub).nIn) = words x r9 ++ words x (List.range' 9 9) from rfl, maskAny_eval h (by simp [words]) (by simp [words]) pre]

theorem checking_holds {t f sub any} (ht : Inlines F t) (c : tie t f (checkAny sub any) [] = true) (h : Subtracts (F.fn sub)) (ha : ∀ y, F.fn any y = (anyFn 9).eval F y) :
    checking.Holds X (ideal C R) x ((List.range 1).map ((f.eval F x).getD · 0)) := by
  refine tied ht c (Lane.named (by decide) ?_)
  rintro _ (_ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [number (words x [0])] := h1
  have h2 : _ = [number (words x (List.range' 1 9))] := h2
  have h3 : _ = [number (words x (List.range' 10 9))] := h3
  rw [Inv.eval_cut, show words x (List.range (checkAny sub any).nIn) = x.getD 0 0 :: (words x (List.range' 1 9) ++ words x (List.range' 10 9)) from rfl, checkAny_eval h ha _ (by simp [words]) (by simp [words])]
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, h3, List.headD_cons]
  generalize number (words x (List.range' 1 9)) = a, number (words x (List.range' 10 9)) = m
  split <;> simp [words, number, *]

end NistP.Small.Text
