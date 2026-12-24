import Refine.Yedoma.Proof.Lines.Folds
/-! # Steps 1 and 2 of the rounding -/
namespace Refine.Yedoma
open _root_.ExactSeeds.Lines _root_.ExactSeeds.Proof
variable {σ W S α β : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n : ℕ} {t : List W}

theorem Reading.Val.congr {a} {f g : ℕ → Bit} (x : V.Val u n a f) (e : V.Each u n fun l => f l = g l) : V.Val u n a g :=
  ⟨x.1, (x.2.and e).mono fun _ _ e => e.1.trans e.2⟩
/-- The digits of a sum of two numbers on k digits and a carry. -/
theorem ripple_bits (k : ℕ) (x y : ℕ → Bit) (c : Bit) : (∀ i < k, bit ((num k x + num k y + c.val) % 2 ^ (k + 1)) i = add x y c i) ∧
    bit ((num k x + num k y + c.val) % 2 ^ (k + 1)) k = carry x y c k := by
  refine ⟨fun i hi => by rw [bit_mod_of_lt _ (by omega), add_eq_bit _ _ _ hi], ?_⟩
  rw [bit_mod_of_lt _ (by omega), ← cast_val (carry x y c k), val_carry]; rfl
/-- A carry meets agreeing digits and a top digit 1 only if Q has all ones. -/
theorem no_carry {k T : ℕ} (h2 : 2 ≤ k) (hQ : T / 2 ^ 23 + 1 < 2 ^ k) :
    let x := fun i => bit T (13 + i)
    let y := fun i => bit T (23 + i)
    agree (add x y 0) 1 (k - 1) * add x y 0 (k - 1) * carry x y 0 k = 0 := by
  intro x y
  by_contra h
  have h := (bit_cases _).resolve_left h
  rw [bit_mul_eq_one, bit_mul_eq_one] at h
  obtain ⟨j, rfl⟩ : ∃ j, k = 1 + j := ⟨k - 1, by omega⟩
  have e := num_ripple (1 + j) x y 0
  have e1 := num_compl j fun i => add x y 0 (1 + i)
  have e2 : num j (fun i => 1 + add x y 0 (1 + i)) = 0 := by
    rw [num_congr (y := bit 0) fun i hi => by
      rw [eq_of_agree h.1.1 (i := 1 + i) (by omega) (by omega), ← eq_of_agree h.1.1 (i := 1 + j - 1) (by omega) le_rfl, h.1.2]; simp; rfl]
    rw [num_bit, Nat.zero_mod]
  have e3 : num (1 + j) y = T / 2 ^ 23 := by
    rw [show y = bit (T / 2 ^ 23) from funext fun i => (bit_div _ _ _).symm, num_bit, Nat.mod_eq_of_lt (by omega)]
  have e4 := num_lt (1 + j) x
  rw [num_add 1 j (add x y 0), h.2, e3] at e
  rw [pow_add] at *
  simp only [ZMod.val_zero, ZMod.val_one] at e
  omega

theorem eq_form {k T top : ℕ} (h2 : 2 ≤ k) (hT : T ≤ top) :
    let H := add (fun i => bit T (13 + i)) (fun i => bit T (23 + i)) 0
    let ς := carry (fun i => bit T (13 + i)) (fun i => bit T (23 + i)) 0 k
    agree (fun i => bit T (13 + k + i)) 1 (9 - k) * agree H 1 (k - 1) *
      ((1 + bit T (13 + k + (9 - k)) + bit T (13 + k + 0)) * (1 + bit T (13 + k + 0) + ς) + H (k - 1) *
        ((if top / 2 ^ 23 + 1 < 2 ^ k then 0 else bit T (13 + k + 0)) * ς + (1 + ς + bit T (13 + k + (9 - k)) + bit T (13 + k + 0)))) =
      (firstSteps k (bit T)).eq := by
  simp only [firstSteps]
  split
  · next c =>
    have z := no_carry (T := T) h2 (lt_of_le_of_lt (Nat.succ_le_succ (Nat.div_le_div_right hT)) c)
    dsimp only at z
    linear_combination (-(agree (fun i => bit T (13 + k + i)) 1 (9 - k) * bit T (13 + k + 0))) * z
  · ring
theorem t0_form {k : ℕ} (h : k ≤ 6) (t : ℕ → Bit) : agree (fun i => t (13 + k + i)) 1 (9 - k) * (t (13 + k + (9 - k)) * t (13 + k + 0)) *
    carry (fun i => t (13 + i)) (fun i => t (23 + i)) 0 k = (firstSteps k t).t0 := by
  simp only [firstSteps]
  rw [mul_comm]
  refine congrArg (_ * ·) (bit_ext ?_)
  rw [bit_mul_eq_one, bit_mul_eq_one, prod_eq_one]
  refine ⟨fun h i hi => ?_, fun h => ⟨(agree_eq_one _ _ _).2 fun i _ hi => ?_, h _ (by simp), h _ (by simp)⟩⟩
  · rcases Nat.eq_zero_or_pos i with rfl | c
    · exact h.2.2
    · exact ((eq_of_agree h.1 c (by simp at hi; omega)).trans (eq_of_agree h.1 (i := 9 - k) (by omega) le_rfl).symm).trans h.2.1
  · rw [h i (by simp; omega), h (i + 1) (by simp; omega)]

namespace Units
variable (C : Units G V n)
include C
theorem place2 {a b c d f g h i} (x : V.Val u n a f) (y : V.Val u n b g) (z : V.Val u n c h) (w : V.Val u n d i) :
    V.Gives 50 u (G.place [(a, b), (c, d)] []) fun r u' => V.Val u' n r (f * g + h * i) :=
  (C.place' (p := [(a, b), (c, d)]) (by simpa using ⟨Reading.fits_cons.2 ⟨x.1, y.1⟩, Reading.fits_cons.2 ⟨z.1, w.1⟩⟩) Reading.fits_nil (by simp)).imp fun _ _ l h =>
    h.congr (((l.each x.2).and ((l.each y.2).and ((l.each z.2).and (l.each w.2)))).mono fun _ _ e => by simp [e.1, e.2.1, e.2.2.1, e.2.2.2])
theorem place4 {a b c d e f g h i j} (x : V.Val u n a f) (y : V.Val u n b g) (z : V.Val u n c h) (w : V.Val u n d i) (v : V.Val u n e j) :
    V.Gives 38 u (G.place [(a, b)] [.One, c, d, e]) fun r u' => V.Val u' n r (f * g + (1 + h + i + j)) :=
  (C.place' (p := [(a, b)]) (by simpa using Reading.fits_cons.2 ⟨x.1, y.1⟩) (Reading.fits_cons.2 ⟨Reading.fits_one,
    Reading.fits_cons.2 ⟨z.1, Reading.fits_cons.2 ⟨w.1, v.1⟩⟩⟩) (by simp)).imp fun _ _ l h =>
    h.congr (((l.each x.2).and ((l.each y.2).and ((l.each z.2).and ((l.each w.2).and (l.each v.2))))).mono fun _ _ e => by
      simp [e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2, add_assoc])
theorem upper' {x f} (h : V.IsWord u n x f) (low : 2 ^ 23 ≤ x.top) (high : x.top / 2 ^ 23 ≤ 17) :
    V.Gives 1300 u (G.upper x) fun r u' => let m l := firstSteps (max 2 (x.top.size - 23)) (bit (f l))
      V.Val u' n r.1 (fun l => (m l).eq) ∧ V.Val u' n r.2.1 (fun l => (m l).σ) ∧ V.Val u' n r.2.2.1 (fun l => (m l).H0) ∧
        V.Val u' n r.2.2.2 fun l => (m l).t0 := by
  have hl : 23 < x.digits.length := h.2.1 ▸ size_ge low
  have hs : x.top.size ≤ 28 := Nat.size_le.2 (by omega)
  unfold Gates.upper
  dsimp only
  rw [List.length_drop, h.2.1]
  generalize hk : max 2 (x.top.size - 23) = k
  have hk : 2 ≤ k ∧ k ≤ 5 := by omega
  refine C.needs (by omega) (C.bind (C.joined' (c := 2) (fun c m => ?_) (by omega)) (by omega) fun r u₁ l₁ hr => ?_)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    exact ⟨Reading.fits_cons.2 ⟨(h.1.get _).1, (h.1.drop 23 i).1⟩, le_rfl⟩
  have sum : V.Each u₁ n fun l => V.digitsAt r.1 l =
      bit ((num k (fun i => bit (f l) (13 + i)) + num k (fun i => bit (f l) (23 + i)) + (0 : Bit).val) % 2 ^ (k + 1)) := fun a l hl => by
    dsimp only
    rw [hr.2.2 a l hl]
    dsimp only
    rw [total_eq (g := fun j => if j < k then (bit (f l) (13 + j)).val + (bit (f l) (23 + j)).val else 0) fun j hj => ?_]
    · rw [Finset.sum_range_succ, if_neg (lt_irrefl k), zero_mul, Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj), add_mul],
        Finset.sum_add_distrib]; rfl
    · split
      · next c =>
        have d1 := (h.1.get (13 + j)).2 (l₁.agrees a) l hl
        have d2 := (h.1.drop 23 j).2 (l₁.agrees a) l hl
        dsimp only at d1 d2
        rw [List.getD_eq_getElem _ _ (by simpa using c), List.getElem_map, List.getElem_range, ← d1, ← d2]; simp [Reading.weight]
      · next c => rw [List.getD_eq_default _ _ (by simpa using c)]; rfl
  have lo : V.Num u₁ n r.1 _ := ⟨hr.2.1, sum⟩
  have digit (i) (hi : i < k) : V.Val u₁ n r.1[i]! fun l => add (fun i => bit (f l) (13 + i)) (fun i => bit (f l) (23 + i)) 0 i :=
    (lo.get i).congr fun _ l _ => (ripple_bits k _ _ 0).1 i hi
  have cy : V.Val u₁ n (r.1[k]'(by rw [hr.1]; omega)) fun l => carry (fun i => bit (f l) (13 + i)) (fun i => bit (f l) (23 + i)) 0 k := by
    have := (lo.get k).congr fun _ l _ => (ripple_bits k _ _ 0).2
    rwa [getElem!_pos r.1 k (by rw [hr.1]; omega)] at this
  have up (i) (hi : i < 10 - k) : V.Val u₁ n ((x.digits.take 23).drop (13 + k))[i]! fun l => bit (f l) (13 + k + i) := by
    have := (l₁.num h.1).get (13 + k + i)
    rwa [show x.digits[13 + k + i]! = ((x.digits.take 23).drop (13 + k))[i]! by
      simp [List.getElem!_eq_getElem?_getD, show 13 + k + i < 23 by omega]] at this
  have uf : V.Fits u₁ n ((x.digits.take 23).drop (13 + k)).tail := (l₁.fits h.1.1).sub fun a m =>
    List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_tail m))
  have first := up 0 (by omega)
  have last := up (9 - k) (by omega)
  have ul : ((x.digits.take 23).drop (13 + k)).tail.length = 9 - k := by simp; omega
  refine C.entries (by rw [hr.1]; omega) (C.bind ((C.equal' uf).more (k' := 252) (by omega)) (by omega) fun same u₂ l₂ hsame => ?_)
  replace hsame : V.Val u₂ n same fun l => agree (fun i => bit (f l) (13 + k + i)) 1 (9 - k) := hsame.congr fun a l hl => by
    dsimp only
    rw [ul, show 9 - k = 1 + (9 - k - 1) by omega, agree_shift, Nat.add_sub_cancel_left]
    refine agree_congr fun i _ hi => ?_
    refine Eq.trans ?_ ((up (1 + i) (by omega)).2 (l₂.agrees a) l hl)
    simp [Reading.digitsAt, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, default, add_assoc]
  refine C.bind (C.mul' (l₂.val last) (l₂.val first)) (by omega) fun ends u₃ l₃ he =>
    C.bind (C.mul' (l₃.val hsame) he) (by omega) fun full u₄ l₄ hfull =>
    C.bind (C.mul' hfull (l₄.val (l₃.val (l₂.val cy)))) (by omega) fun t0 u₅ l₅ ht => ?_
  have L := C.next (C.next (C.next l₂ l₃) l₄) l₅
  have both : V.Val u₅ n (if x.top / 2 ^ 23 + 1 < 2 ^ k then .Zero else ((x.digits.take 23).drop (13 + k))[0]!)
      fun l => if x.top / 2 ^ 23 + 1 < 2 ^ k then 0 else bit (f l) (13 + k + 0) := by
    split; exacts [Reading.val_zero, L.val first]
  refine C.bind (C.place4 both (L.val cy) (L.val cy) (L.val last) (L.val first)) (by omega) fun d u₆ l₆ hd => ?_
  have L := C.next L l₆
  refine C.bind (C.three Reading.val_one (L.val last) (L.val first)) (by omega) fun left u₇ l₇ hleft => ?_
  have L := C.next L l₇
  refine C.bind (C.three Reading.val_one (L.val first) (L.val cy)) (by omega) fun right u₈ l₈ hright => ?_
  have L := C.next L l₈
  refine C.bind (C.place2 (l₈.val hleft) hright (L.val (digit (k - 1) (by omega))) (l₈.val (l₇.val hd))) (by omega)
    fun fits u₉ l₉ hfits => ?_
  have L := C.next L l₉
  have bl : (r.1.take k).tail.length = k - 1 := by simp [hr.1]
  refine C.bind ((C.equal' ((L.fits hr.2.1).sub fun a m => List.mem_of_mem_take (List.mem_of_mem_tail m))).more (k' := 144) (by omega)) (by omega)
    fun below v₁ m₁ hbelow => ?_
  have L := C.next L m₁
  replace hbelow : V.Val v₁ n below fun l => agree (add (fun i => bit (f l) (13 + i)) (fun i => bit (f l) (23 + i)) 0) 1 (k - 1) :=
    hbelow.congr fun a l hl => by
      dsimp only
      rw [bl, show k - 1 = 1 + (k - 1 - 1) by omega, agree_shift, Nat.add_sub_cancel_left]
      refine agree_congr fun i _ hi => ?_
      refine Eq.trans ?_ ((digit (1 + i) (by omega)).2 (L.agrees a) l hl)
      simp [Reading.digitsAt, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, default, add_comm 1 i, show i + 1 < k by omega]
  have M := C.next (C.next (C.next (C.next l₆ l₇) l₈) l₉) m₁
  refine C.bind (C.mul' (M.val (l₅.val (l₄.val (l₃.val hsame)))) hbelow) (by omega) fun both' v₂ m₂ hboth =>
    C.bind (C.mul' hboth (m₂.val (m₁.val hfits))) (by omega) fun eq v₃ m₃ heq => C.pure ⟨heq.congr fun a l hl => ?_,
      m₃.val (m₂.val (L.val (digit (k - 1) (by omega)))), m₃.val (m₂.val (L.val (digit 0 (by omega)))),
      (m₃.val (m₂.val (M.val ht))).congr fun a l hl => ?_⟩
  · exact eq_form hk.1 (h.2.2 (l₁.agrees (L.agrees (m₂.agrees (m₃.agrees a)))) l hl)
  · exact t0_form (by omega) _
end Units
end Refine.Yedoma
