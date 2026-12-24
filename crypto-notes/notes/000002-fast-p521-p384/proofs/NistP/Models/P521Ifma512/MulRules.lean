import NistP.Models.Link.Code
import NistP.Models.Link.Windows
import NistP.Models.Link.Flatten
import NistP.Scalar.RecodeThm
import NistP.Spec.P521
/-!
# P-521, IFMA on 512-bit registers: the rules for the digits and signs of `[k]P`
-/
namespace NistP.Models.P521Ifma512
open NistP.Link NistP.Sched

variable {C : Curve} {I : Interp C.Point C.F} {x : Nat}

def selOf (b : Bool) : Sel := if b then .one else .zero

/-- Arguments `X, N, Z, o, D, w, y, q, y', κ, r, U, T, c`.  The sum of a window was made without the sign of its upper
digit: `N = c (U D - κ w)`.  The method gives the sign to the two terms one by one: `o = ±D`, `q = ±κ w`. -/
def windowSign (e : Bool) : Link.Spec where
  nArg := 14
  nPt := 1
  nBit := 2
  pre := [{ rep := twId Id.jacN, bits := [.bit 0], pt := [(1, 0)], args := [.var 0, .var 1, .var 2] },
    { rep := 5, bits := [.bit 0, selOf e], args := [.var 3, .var 4] },
    { rep := 5, bits := [.bit 0, .bit 1], args := [.var 5, .var 6] },
    { rep := 5, bits := [.bit 1, selOf e], args := [.var 7, .var 8] },
    { rep := 0, args := [.var 8, .mul (.var 6) (.var 9)] },
    { rep := 0, args := [.var 10, .mul (.var 3) (.var 11)] },
    { rep := 0, args := [.var 12, .sub (.mul (.var 11) (.var 4)) (.mul (.var 9) (.var 5))] },
    { rep := 0, args := [.var 1, .mul (.var 12) (.var 13)] }]
  post := [{ rep := Id.jacN, pt := [(if e then -1 else 1, 0)],
             args := [.var 0, .mul (.var 13) (.add (.var 10) (.var 7)), .var 2] }]

theorem windowSign_sound {e : Bool} (hc : Has I (E.csign C) := by rfl) (hw : Has I (E.tw (E.jacN C)) := by rfl)
    (he : Has I (E.eq C) := by rfl) (h : Has I (E.jacN C) := by rfl) : Lemma I x (windowSign e) := by
  refine .of rfl rfl rfl fun a P y _ _ hpre f hf => ?_
  obtain rfl := List.mem_singleton.1 hf
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := List.forall_iff_forall_mem.2 hpre
  have s : (selOf e).eval y = e := by cases e <;> rfl
  have q0 := hw.elim_tw p0 rfl rfl
  have q1 : Expr.eval a (.var 3) = if parity [y.testBit 0, (selOf e).eval y] then Expr.eval a (.var 4)
    else -Expr.eval a (.var 4) := hc.elim p1 rfl rfl
  have q2 : Expr.eval a (.var 5) = if parity [y.testBit 0, y.testBit 1] then Expr.eval a (.var 6)
    else -Expr.eval a (.var 6) := hc.elim p2 rfl rfl
  have q3 : Expr.eval a (.var 7) = if parity [y.testBit 1, (selOf e).eval y] then Expr.eval a (.var 8)
    else -Expr.eval a (.var 8) := hc.elim p3 rfl rfl
  have q4 : Expr.eval a (.var 8) = Expr.eval a (.var 6) * Expr.eval a (.var 9) := he.elim p4 rfl rfl
  have q5 : Expr.eval a (.var 10) = Expr.eval a (.var 3) * Expr.eval a (.var 11) := he.elim p5 rfl rfl
  have q6 : Expr.eval a (.var 12) = Expr.eval a (.var 11) * Expr.eval a (.var 4) -
    Expr.eval a (.var 9) * Expr.eval a (.var 5) := he.elim p6 rfl rfl
  have q7 : Expr.eval a (.var 1) = Expr.eval a (.var 12) * Expr.eval a (.var 13) := he.elim p7 rfl rfl
  obtain ⟨B, hB⟩ : ∃ B, B = (P ++ (windowSign e).looks.map (Look.val y P)).getD 0 0 := ⟨_, rfl⟩
  have q0 : Rep.jacN (sg [y.testBit 0] • B) (Expr.eval a (.var 0)) (Expr.eval a (.var 1)) (Expr.eval a (.var 2)) := by
    have e : Lin.eval (P ++ (windowSign e).looks.map (Look.val y P)) [(1, 0)] = B := by simp [Lin.eval, hB]
    rw [← e]; exact q0
  refine h.intro (Q' := (if e then -1 else 1 : ℤ) • B) (l' := [Expr.eval a (.var 0),
    Expr.eval a (.var 13) * (Expr.eval a (.var 10) + Expr.eval a (.var 7)), Expr.eval a (.var 2)])
    (by simp [Lin.eval, hB]) rfl ?_
  obtain ⟨u, w, hP, hz, e1, e2⟩ := q0
  rw [q7, q6, q2] at e2
  rw [q5, q1, q3, q4, s]
  revert hP e2
  cases e <;> cases y.testBit 0 <;> cases y.testBit 1 <;> intro hP e2 <;>
    simp only [sg, parity, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, one_smul, neg_smul] at hP e2 ⊢ <;>
    first
      | exact ⟨_, _, hP, hz, e1, by linear_combination e2⟩
      | exact ⟨_, _, by simpa using hP.neg, hz, e1, by linear_combination -e2⟩

/-- A second pick with the same index among the same alternatives gives the same element. -/
def pickAgain (id : Nat) (perm : List Nat) (t : Nat) : Link.Spec :=
  { pickIdx id perm t with
    nG := 1
    pre := (pickIdx id perm t).pre ++ (pickIdx id perm t).post
    post := [{ rep := 0, args := [.var (2 + 2 ^ t), .var (1 + 2 ^ t)] }] }

theorem pickAgain_sound {id t : Nat} {perm : List Nat} (hperm : ∀ j < 2 ^ t, perm.getD j 0 < 2 ^ t) (ht : 2 ^ t ≤ C.p)
    (hi : Has I (E.idx C id perm) := by rfl) (hp : Has I (E.pick C) := by rfl) (he : Has I (E.eq C) := by rfl) :
    (pickAgain id perm t).Sound I x (BitPick 0 t) := by
  intro a g b P y ha hg hb hP hy hR hpre _
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hg
  obtain ⟨o, rfl⟩ := List.length_eq_one_iff.1 hb
  change a.length = 1 + 2 ^ t at ha
  have low : ∀ (r : List C.F) i, i < 1 + 2 ^ t → Expr.eval (a ++ r) (.var i) = Expr.eval a (.var i) := fun r i h =>
    List.getD_append _ _ _ _ (by omega)
  obtain ⟨h, hh, q⟩ := pickIdx_sound (x := x) hperm ht hi hp a [] [o] P y ha rfl rfl hP hy hR
    (fun f hf => by
      have := hpre f (List.mem_append_left _ hf)
      obtain rfl := List.mem_singleton.1 hf
      have e := low [u] 0 (Nat.add_pos_left Nat.one_pos _)
      simp only [Pat.Holds, List.map, e, List.append_nil] at this ⊢
      exact this) (by simp [pickIdx])
  obtain rfl := List.length_eq_zero_iff.1 hh
  have q1 := hp.elim (q _ (List.mem_singleton_self _)) rfl rfl
  have q2 := hp.elim (hpre _ (List.mem_append_right _ (List.mem_singleton_self _))) rfl rfl
  have alts : ∀ r, ((List.range (2 ^ t)).map fun j => Expr.var (1 + perm.getD j 0)).map (Expr.eval (a ++ r)) =
      ((List.range (2 ^ t)).map fun j => Expr.var (1 + perm.getD j 0)).map (Expr.eval a) := fun r => by
    simp only [List.map_map]
    exact List.map_congr_left fun j hj => low r _ (by have := hperm j (List.mem_range.1 hj); omega)
  simp only [E.pick, List.map_cons, List.headD_cons, List.tail_cons, List.append_nil, alts] at q1 q2
  refine ⟨[], rfl, List.forall_iff_forall_mem.1 (he.intro rfl rfl ?_)⟩
  have e := q1.trans q2.symm
  show Expr.eval _ (.var _) = Expr.eval _ (.var _)
  simp only [eval_var] at e ⊢
  simpa [List.getD_eq_getElem?_getD, ← ha, show 2 + 2 ^ t = a.length + 1 by omega] using e

/-- The same for a choice by a mask. -/
def maskAgain (w n : Nat) : Link.Spec :=
  { pickMask w n with
    nG := 1
    pre := (pickMask w n).pre ++ (pickMask w n).post
    post := [{ rep := 0, args := [.var 4, .var 3] }] }

theorem maskAgain_sound {w lo n : Nat} (hw : w < C.p) (hlo : (w >>> lo) % 2 = 1) (hm : Has I (E.mask C) := by rfl)
    (hs : Has I (E.csel C) := by rfl) (he : Has I (E.eq C) := by rfl) : (maskAgain w n).Sound I x (BitPick lo 1) := by
  intro a g b P y ha hg hb hP hy hR hpre _
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hg
  obtain ⟨o, rfl⟩ := List.length_eq_one_iff.1 hb
  obtain ⟨d, s, t, rfl⟩ := List.length_eq_three.1 ha
  obtain ⟨h, hh, q⟩ := pickMask_sound (x := x) hw hlo hm hs [d, s, t] [] [o] P y rfl rfl rfl hP hy hR
    (List.forall_iff_forall_mem.1 (hpre _ (List.mem_cons_self ..))) (by simp [pickMask])
  obtain rfl := List.length_eq_zero_iff.1 hh
  have q1 : o = _ := hs.elim (q _ (List.mem_singleton_self _)) rfl rfl
  have q2 : u = _ := hs.elim (hpre _ (List.mem_append_right _ (List.mem_singleton_self _))) rfl rfl
  exact ⟨[], rfl, List.forall_iff_forall_mem.1 (he.intro rfl rfl (q1.trans q2.symm))⟩

/-- The odd multiples in the order in which the tables hold them: the place of `2 j + 1`. -/
def perm : List Nat := [0, 1, 2, 3, 7, 6, 5, 4, 8, 9, 10, 11, 15, 14, 13, 12]

def window (c l : Nat) : Nat := if c < 6 then 8 * c + l else 48 + l % 4

/-- The five teeth from place `p` on, the top one first. -/
def five (p : Nat) : List Sel := .bit (p + 4) :: (List.range 4).map fun i => .bit (p + i)

def ones : Nat := 2 ^ 64 - 1

/-- The bits of `K / 2` of which word `j` of the 280 indices and masks speaks. -/
def steerBits (j : Nat) : List Sel :=
  let w := window (j % 56 / 8) (j % 8)
  match j / 56 with
  | 0 => five (10 * w + 5)
  | 1 => five (10 * w)
  | 2 => [.bit (10 * w + 9), .bit (10 * w + 4)]
  | 3 => [.bit (10 * w + 9), selOf (j % 2 == 1)]
  | _ => [.bit (10 * w + 4), selOf (j % 2 == 1)]

/-- The word, variable `i`, is a place in the tables or a mask. -/
def steerPat (j i : Nat) : Pat :=
  if j / 56 < 2 then { rep := 21, bits := steerBits j, args := [.var i] }
  else { rep := 8, bits := steerBits j, args := [.var i, .const ones] }

/-- The value of that word. -/
def steerVal (x j : Nat) : Nat :=
  let b := (steerBits j).map (Sel.eval x)
  if j / 56 < 2 then perm.getD (place (b.headD false) b.tail) 0 else if parity b then ones else 0

/-- The element is the number `k`. -/
def E.number (C : Curve) (id k : Nat) : Entry C := { id := id, pred := fun _ _ a => a.headD 0 = k }

def digitSpec : Link.Spec where
  nArg := 1
  nOut := 280
  abs := true
  pre := [{ rep := 23, args := [.var 0] }]
  post := (List.range 280).map fun j => steerPat j (1 + j)

theorem digitSpec_sound {K : Nat} {R : List C.F → List C.F → Prop}
    (hR : ∀ b, R [(K : C.F)] b → b = (List.range 280).map fun j => (steerVal (K / 2) j : C.F))
    (hK : Has I (E.number C 23 K) := by rfl) (hi : Has I (E.idx C 21 perm) := by rfl)
    (hm : Has I (E.mask C) := by rfl) : digitSpec.Sound I (K / 2) R := by
  intro a g b P y ha hg hb _ hy hab hpre _
  obtain rfl := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 ha
  obtain rfl : u = K := hK.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  refine ⟨[], rfl, fun f hf => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
  have e : Expr.eval (([(K : C.F)] ++ [] ++ b ++ [] : List C.F)) (.var (1 + j)) = (steerVal (K / 2) j : C.F) := by
    rw [eval_var, hR b hab, Nat.add_comm]; simp [List.getD_eq_getElem?_getD, List.mem_range.1 hj]
  unfold steerVal at e
  unfold steerPat
  split <;> rename_i h
  · exact hi.intro rfl rfl (by simp only [h] at e; exact e)
  · refine hm.intro rfl rfl ?_
    change Expr.eval _ _ = if parity _ then ((ones : ℤ) : C.F) else 0
    simp only [h] at e
    rw [e]; simp

/-- `k` or `n - k`, whichever is odd, with `n + 18` for `n - 18`; and whether the result is to be negated. -/
def choose (k : Nat) : Nat × Bool := avoid params521.n (params521.n - 18) (makeOdd params521.n k)

def oddSpec (τ : Bool) : Link.Spec where
  nArg := 1
  nOut := 2
  pre := [{ rep := 22, args := [.var 0] }]
  post := [{ rep := 23, args := [.var 1] }, { rep := 0, args := [.var 2, .const τ.toNat] }]

theorem oddSpec_sound {k K : Nat} {τ : Bool} {R : List C.F → List C.F → Prop}
    (hR : ∀ b, R [(k : C.F)] b → b = [(K : C.F), (τ.toNat : C.F)])
    (hk : Has I (E.number C 22 k) := by rfl) (hK : Has I (E.number C 23 K) := by rfl)
    (he : Has I (E.eq C) := by rfl) : (oddSpec τ).Sound I x R := by
  intro a g b P y ha hg hb _ _ hab hpre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 ha
  obtain rfl : u = k := hk.elim (hpre _ (List.mem_singleton_self _)) rfl rfl
  obtain rfl := hR b hab
  exact ⟨[], rfl, List.forall_iff_forall_mem.1 ⟨hK.intro rfl rfl rfl,
    he.intro rfl rfl (show ((τ.toNat : ℕ) : C.F) = ((τ.toNat : ℤ) : C.F) by simp)⟩⟩

end NistP.Models.P521Ifma512
