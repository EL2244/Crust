import MoulinHelped.Proof.ByteEncode
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Byte
open Classical Finset Shared.Games MoulinHelped

theorem digit (b : ℕ) (hb : 0 < b) : ∀ (c : ℕ) (a : ℕ → ℕ), (∀ i, a i < b) → ∀ j,
    (∑ i ∈ range c, a i * b ^ i) / b ^ j % b = (if j < c then a j else 0) ∧ ∑ i ∈ range c, a i * b ^ i < b ^ c := by
  intro c
  induction c with
  | zero => intro a _ j; simp
  | succ c ih =>
    intro a ha j
    have e : ∑ i ∈ range (c + 1), a i * b ^ i = a 0 + b * ∑ i ∈ range c, a (i + 1) * b ^ i := by
      rw [sum_range_succ', mul_sum, add_comm]; simp only [pow_zero, mul_one]; congr 1
      exact sum_congr rfl fun i _ => by ring
    have h0 := ha 0
    obtain ⟨-, lt⟩ := ih (fun i => a (i + 1)) (fun i => ha _) 0
    rw [e]
    refine ⟨?_, ?_⟩
    · cases j with
      | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
      | succ j =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h0, zero_add]
        rw [(ih (fun i => a (i + 1)) (fun i => ha _) j).1]
        simp
    · rw [pow_succ']; nlinarith

theorem size_cons (x : Bool × ℕ) (l : Form) : Form.size (x :: l) = Form.size [x] + Form.size l := by simp [Form.size]
theorem span_cons (x : Bool × ℕ) (l : Form) : Form.span (x :: l) = span x + Form.span l := by simp [Form.span]

theorem pack_length : PackLength := by
  intro f
  induction f with
  | nil => intro v; rfl
  | cons x l ih => intro v; rw [pack, List.length_append, le_length, ih]; simp [Form.size]

theorem width_pos (h : Bool) : 0 < 2 ^ width h := by positivity
theorem val_lt (x : Bool × ℕ) (v : Vals) (i : ℕ) : (if x.1 then (v i).2.val else (v i).1.val) < 2 ^ width x.1 := by
  rcases x with ⟨_ | _, c⟩
  · show (v i).1.val < 2 ^ 44
    exact lt_of_lt_of_le (ZMod.val_lt _) (by norm_num)
  · show (v i).2.val < 2 ^ 23
    exact lt_of_lt_of_le (ZMod.val_lt _) (by norm_num)

theorem integer_head (x : Bool × ℕ) (v : Vals) : let N := ∑ i ∈ range x.2, (if x.1 then (v i).2.val else (v i).1.val) * 2 ^ (width x.1 * i)
    integer (le (Form.size [x]) N) = N := by
  intro N
  rw [integer_le, Nat.mod_eq_of_lt]
  have d := (digit (2 ^ width x.1) (width_pos _) x.2 _ (val_lt x v) 0).2
  simp only [← pow_mul] at d
  refine d.trans_le ?_
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  simp only [Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [mul_comm (width x.1)]; omega

theorem unpack_append : ∀ (f : Form) (v : Vals) (e : Bytes), unpack f (pack f v ++ e) = unpack f (pack f v) := by
  intro f
  induction f with
  | nil => intro v e; rfl
  | cons x l ih =>
    intro v e
    simp only [pack, unpack, List.append_assoc]
    have hl : (le (Form.size [x]) (∑ i ∈ range x.2, (if x.1 then (v i).2.val else (v i).1.val) * 2 ^ (width x.1 * i))).length = Form.size [x] := le_length ..
    rw [List.take_left' hl, List.take_left' hl, List.drop_left' hl, List.drop_left' hl, ih]
theorem integer_head' (x : Bool × ℕ) (v : Vals) :
    integer (le (Form.size [x]) (∑ i ∈ range x.2, (if x.1 then (v i).2.val else (v i).1.val) * 2 ^ (width x.1 * i))) =
      ∑ i ∈ range x.2, (if x.1 then (v i).2.val else (v i).1.val) * 2 ^ (width x.1 * i) := integer_head x v

theorem digit_at (x : Bool × ℕ) (v : Vals) (i : ℕ) :
    (∑ k ∈ range x.2, (if x.1 then (v k).2.val else (v k).1.val) * 2 ^ (width x.1 * k)) / 2 ^ (width x.1 * i) % 2 ^ width x.1 =
      if i < x.2 then (if x.1 then (v i).2.val else (v i).1.val) else 0 := by
  simp only [pow_mul]; exact (digit _ (width_pos _) _ _ (val_lt x v) i).1

theorem unpack_pack : UnpackPack := by
  intro f
  induction f with
  | nil => intro v; funext i; simp [unpack, cut, Form.span]; rfl
  | cons x l ih =>
    intro v
    simp only [pack, unpack]
    rw [List.take_left' (le_length ..), List.drop_left' (le_length ..), integer_head', ih, span_cons]
    funext i
    simp only [digit_at]
    rcases x with ⟨_ | _, c⟩
    · simp only [cat, cut, skip, span, Prod.fst_add, Prod.snd_add]
      split_ifs <;> simp_all <;> omega
    · simp only [cat, cut, skip, span, Prod.fst_add, Prod.snd_add]
      split_ifs <;> simp_all <;> omega
theorem pack_congr : ∀ (f : Form) (v v' : Vals), (∀ i < (Form.span f).1, (v i).1 = (v' i).1) →
    (∀ i < (Form.span f).2, (v i).2 = (v' i).2) → pack f v = pack f v' := by
  intro f
  induction f with
  | nil => intro v v' _ _; rfl
  | cons x l ih =>
    intro v v' h1 h2
    rw [span_cons] at h1 h2
    simp only [pack]
    refine congrArg₂ (· ++ ·) (congrArg _ (sum_congr rfl fun i hi => ?_)) (ih _ _ (fun i hi => ?_) (fun i hi => ?_))
    · have hi := mem_range.1 hi
      rcases x with ⟨_ | _, c⟩
      · simp only [span] at h1; simp [h1 i (by simp; omega)]
      · simp only [span] at h2; simp [h2 i (by simp; omega)]
    · simp only [skip]; exact h1 _ (by rw [Prod.fst_add]; omega)
    · simp only [skip]; exact h2 _ (by rw [Prod.snd_add]; omega)

theorem pack_cut (f : Form) (v : Vals) : pack f (cut (Form.span f) v) = pack f v :=
  pack_congr f _ _ (fun i hi => by simp [cut, hi]) (fun i hi => by simp [cut, hi])

theorem pack_inj : PackInj := fun f v v' h h' e => by
  rw [← h, ← h', ← unpack_pack, ← unpack_pack, e]

theorem pieces_flatten : ∀ (ns : List ℕ) (p : List Bytes), List.Forall₂ (fun n y => y.length = n) ns p → pieces ns p.flatten = p
  | [], [], _ => rfl
  | n :: ns, y :: p, .cons h hs => by
    rw [List.flatten_cons, pieces, List.take_left' h, List.drop_left' h, pieces_flatten ns p hs]

theorem cut_sound : CutSound := by
  intro l d p h
  unfold cutBy at h
  dsimp only at h
  split_ifs at h with hc
  cases h
  refine ⟨hc.1, hc.2.imp fun x y hy => ⟨hy.1, ?_⟩⟩
  rw [hy.2]; exact (List.take_append_drop _ _).symm

theorem cut_complete : CutComplete := by
  intro l p h
  have hl : List.Forall₂ (fun n y => y.length = n) (l.map fun x => Form.size x.1 + x.2) p :=
    List.forall₂_map_left_iff.2 (h.imp fun x y ⟨v, e, hy, he⟩ => by rw [hy, List.length_append, pack_length, he])
  unfold cutBy
  simp only
  rw [pieces_flatten _ _ hl, if_pos]
  refine ⟨rfl, h.imp ?_⟩
  rintro x y ⟨v, e, rfl, he⟩
  refine ⟨by rw [List.length_append, pack_length, he], ?_⟩
  rw [unpack_append, unpack_pack, pack_cut, List.take_left' (pack_length ..)]
end MoulinHelped.Byte
