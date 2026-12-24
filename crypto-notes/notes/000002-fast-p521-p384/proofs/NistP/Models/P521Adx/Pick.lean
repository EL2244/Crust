import NistP.Models.P521Adx.Defs
import NistP.Models.Link.Interp
import NistP.Models.Specs.Rep.Jac
import NistP.Models.Specs.Rep.Aff
import NistP.Scalar.CombThm
/-! # P-521 on 64-bit words of x86-64: rules for the table lookups -/
namespace NistP.Models.P521Adx
open NistP.Sched NistP.Link

/-- The element is the scalar `k`. -/
def scalar (k : Nat) : Entry P521 := { id := 20, pred := fun _ _ a => a = [(k : P521.F)] }

/-- The point is the base point of the curve. -/
def isG : Entry P521 := { id := 21, pred := fun _ Q _ => Q = P521.G }

def flag (τ : Bool) (i : Nat) : Pat := { rep := 0, args := [.var i, .const (if τ then 1 else 0)] }

/-- From the odd multiples of a point over a common denominator (the ghost) to the entries of the windows. -/
def pickMul (τ : Bool) : Link.Spec where
  nArg := 66
  nG := 1
  nOut := 174
  nPt := 1
  abs := true
  looks := (List.range 87).map mulLook
  pre := { rep := 20, args := [.var 0] } :: (List.range 32).map fun (j : Nat) =>
    { rep := Id.jac, pt := [(2 * j + 1, 0)], args := [.var (1 + 2 * j), .var (2 + 2 * j), .var 66] }
  post := flag τ 65 :: (List.range 87).map fun i =>
    { rep := Id.jac, pt := [(1, 1 + i)], args := [.var (67 + 2 * i), .var (68 + 2 * i), .var 66] }

def pickComb (looks : List Look) (τ : Bool) : Link.Spec where
  nArg := 1
  nOut := 1 + 2 * looks.length
  nPt := 1
  abs := true
  looks := looks
  pre := [{ rep := 20, args := [.var 0] }, { rep := 21, pt := [(1, 0)] }]
  post := flag τ 1 :: (List.range looks.length).map fun i =>
    { rep := Id.aff, pt := [(1, 1 + i)], args := [.var (2 + 2 * i), .var (3 + 2 * i)] }

variable {I : Interp P521.Point P521.F} {k : Nat}

theorem val_cast (hk : k < P521.n) : ((k : P521.F)).val = k := ZMod.val_natCast_of_lt (hk.trans P521.n_lt_p)

theorem getD_left {a c : List P521.F} {i : Nat} (h : i < a.length) :
    (a ++ c).getD i ((0 : ℤ) : P521.F) = a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_right {a c : List P521.F} {i j : Nat} (h : i = a.length + j) :
    (a ++ c).getD i ((0 : ℤ) : P521.F) = c.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h, List.getElem?_append_right]

theorem index_lt (x : Nat) (s : Bool) : ∀ l : List Sel, index x s l < 2 ^ l.length
  | [] => by simp [index]
  | b :: l => by have := index_lt x s l; simp only [index, List.length_cons, pow_succ]; split <;> omega

theorem entry_odd : ∀ j < 32, Table.entry ⟨32, [1, 2, 4, 8, 16]⟩ j = 2 * j + 1 := by decide

theorem eval_look {A : Type} [AddCommGroup A] (B : A) (f : Look → A) {l : List Look} {i : Nat} {e : Look}
    (h : l[i]? = some e) : Lin.eval ([B] ++ l.map f) [(1, 1 + i)] = f e := by
  simp [Lin.eval, Nat.add_comm 1, List.getD_eq_getElem?_getD, h]

theorem look_jac {B : P521.Point} {x i : Nat} {X Y F : P521.F}
    (h : Rep.jac ((2 * (index x (x.testBit (6 * i + 5)) (mulLook i).low : ℤ) + 1) • B) X Y F) :
    Rep.jac ((mulLook i).val x [B]) X (if x.testBit (6 * i + 5) then Y else -Y) F := by
  have hlt : index x (x.testBit (6 * i + 5)) (mulLook i).low < 32 := by
    simpa [mulLook] using index_lt _ _ (mulLook i).low
  rw [← entry_odd _ hlt] at h
  simp only [Look.val, mulLook, Sel.eval, Lin.eval, List.getD_cons_zero, one_smul, add_zero] at h ⊢
  split
  · exact h
  · obtain ⟨_, _, h, hz, e, e'⟩ := h
    exact ⟨_, _, h.neg, hz, e, by rw [e']; ring⟩

theorem pickMul_sound (hk : k < P521.n) (h0 : Has I (E.eq P521) := by rfl) (h3 : Has I (scalar k) := by rfl)
    (hj : Has I (E.jac P521) := by rfl) :
    (pickMul (makeOdd P521.n k).2).Sound I (signBits 522 (makeOdd P521.n k).1) PickMul := by
  intro a g b P y ha hg hb hP hy hR pre _
  obtain rfl := hy rfl
  obtain ⟨F, rfl⟩ := List.length_eq_one_iff.1 hg
  obtain ⟨B, rfl⟩ := List.length_eq_one_iff.1 hP
  change a.length = 66 at ha
  have ek : a.getD 0 0 = k := by
    have := h3.elim (pre _ (List.mem_cons_self ..)) rfl rfl
    simpa [scalar, Expr.eval, getD_left, ha] using this
  have tab : ∀ j : ℕ, j < 32 → Rep.jac ((2 * (j : ℤ) + 1) • B) (a.getD (1 + 2 * j) 0) (a.getD (2 + 2 * j) 0) F := fun j h => by
    refine hj.elim (pre _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.2 h)))) (by simp [Lin.eval])
      (l' := [_, _, _]) ?_
    simp only [List.map_cons, List.map_nil, Expr.eval]
    rw [getD_left (by omega), getD_left (by omega), getD_right (j := 0) (by omega)]; rfl
  simp only [PickMul, ek, val_cast hk] at hR
  clear hy
  generalize signBits 522 (makeOdd P521.n k).1 = x at *
  generalize (makeOdd P521.n k).2 = τ at *
  refine ⟨[], rfl, fun f hf => ?_⟩
  have out : ∀ i j, i = 67 + j → (a ++ [F] ++ b ++ []).getD i ((0 : ℤ) : P521.F) = b.getD j 0 := fun i j e => by
    rw [List.append_nil, getD_right (by simp [ha]; omega)]
  rcases List.mem_cons.1 hf with rfl | hf
  · refine h0.intro (Q' := 0) (l' := [a.getD 65 0, _]) rfl ?_ hR.1
    simp only [flag, List.map_cons, List.map_nil, Expr.eval, List.append_assoc]
    rw [getD_left (by omega)]
    split <;> simp
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    have hi := List.mem_range.1 hi
    obtain ⟨e1, e2⟩ := hR.2 i hi
    have hlt : index x (x.testBit (6 * i + 5))
        (mulLook i).low < 32 := by simpa [mulLook] using index_lt _ _ (mulLook i).low
    refine hj.intro (Q' := (mulLook i).val x [B]) (l' := [b.getD (2 * i) 0, b.getD (1 + 2 * i) 0, F]) ?_ ?_ ?_
    · exact eval_look B _ (by simp [pickMul, hi])
    · simp only [List.map_cons, List.map_nil, Expr.eval, out (67 + 2 * i) (2 * i) (by omega),
        out (68 + 2 * i) (1 + 2 * i) (by omega)]
      rw [List.append_nil, getD_left (by simp [ha])]
      simp [List.getD_eq_getElem?_getD, ← ha]
    · rw [e1, e2]; exact look_jac (tab _ hlt)

theorem pickComb_sound (digits : Nat) (looks : List Look) (hk : k < P521.n) (h0 : Has I (E.eq P521) := by rfl)
    (h3 : Has I (scalar k) := by rfl) (h4 : Has I isG := by rfl) (hj : Has I (E.aff P521) := by rfl) :
    (pickComb looks (makeOdd P521.n k).2).Sound I (signBits digits (makeOdd P521.n k).1) (PickComb digits looks) := by
  intro a g b P y ha hg hb hP hy hR pre _
  obtain rfl := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨B, rfl⟩ := List.length_eq_one_iff.1 hP
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 ha
  have ek : s = k := by
    simpa [scalar, Expr.eval] using h3.elim (pre _ (List.mem_cons_self ..)) rfl rfl
  obtain rfl : B = P521.G := by
    simpa [isG, Lin.eval] using h4.elim (pre _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) rfl rfl
  simp only [PickComb, ek, List.getD_cons_zero, val_cast hk] at hR
  refine ⟨[], rfl, fun f hf => ?_⟩
  rcases List.mem_cons.1 hf with rfl | hf
  · refine h0.intro (Q' := 0) (l' := [b.getD 0 0, _]) rfl ?_ hR.1
    simp only [flag, List.map_cons, List.map_nil, Expr.eval]
    split <;> simp
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    have hi := List.mem_range.1 hi
    refine hj.intro (l' := [_, _]) ?_ ?_ (hR.2 i _ (List.getElem?_eq_getElem hi))
    · exact eval_look _ _ (List.getElem?_eq_getElem hi)
    · simp [Expr.eval, show 2 + 2 * i = 1 + 2 * i + 1 by omega, show 3 + 2 * i = 2 + 2 * i + 1 by omega]

end NistP.Models.P521Adx
