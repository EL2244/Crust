import Refine.OwnKeys.Proof.Scalar
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust Rust.Scalar Classical Finset Seed Seed.OwnKeys own_key_timelock
variable {N : ℕ} [X : Ext]

theorem pack_length (v : Value) : (pack v).length = 32 := by simp [pack]

/-- Entry i of v as a number, and zero past the end. -/
def digit (v : Value) (i : ℕ) : ℕ := if h : i < 21 then (v ⟨i, h⟩).val else 0
theorem digit_lt (v : Value) (i : ℕ) : digit v i < 3329 := by
  unfold digit; split
  · exact ZMod.val_lt _
  · norm_num
theorem sum_lt (f : ℕ → ℕ) (B : ℕ) (h : ∀ i, f i < B) (m : ℕ) : ∑ i ∈ range m, f i * B ^ i < B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have := Nat.mul_le_mul_right (B ^ m) (Nat.succ_le_of_lt (h m))
    rw [Nat.succ_mul] at this
    rw [mul_comm (B ^ m)]; omega
theorem sum_div (f : ℕ → ℕ) (B : ℕ) (h : ∀ i, f i < B) (m n : ℕ) :
    ∃ r, (∑ i ∈ range (m + (n + 1 + 1)), f i * B ^ i) / B ^ m = f m + B * f (m + 1) + B * B * r := by
  have hB : 0 < B := (Nat.zero_le _).trans_lt (h 0)
  refine ⟨∑ j ∈ range n, f (m + (j + 1 + 1)) * B ^ j, ?_⟩
  have h2 : ∑ j ∈ range (n + 1 + 1), f (m + j) * B ^ (m + j) =
      B ^ m * (f m + B * f (m + 1) + B * B * ∑ j ∈ range n, f (m + (j + 1 + 1)) * B ^ j) := by
    have h3 : ∑ j ∈ range n, f (m + (j + 1 + 1)) * B ^ (m + (j + 1 + 1)) =
        B ^ m * (B * B * ∑ j ∈ range n, f (m + (j + 1 + 1)) * B ^ j) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [sum_range_succ', sum_range_succ', h3]; ring_nf
  rw [sum_range_add, h2, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (sum_lt f B h m), zero_add]
theorem pair (v : Value) (i : ℕ) (hi : i ≤ 10) (n : ℕ) (hn : n = ∑ j, (v j).val * 4096 ^ j.val) :
    ∃ r, n / 256 ^ (3 * i) = digit v (2 * i) + 4096 * digit v (2 * i + 1) + 4096 * 4096 * r := by
  have h1 : n = ∑ j ∈ range (2 * i + (20 - 2 * i + 1 + 1)), digit v j * 4096 ^ j := by
    rw [show 2 * i + (20 - 2 * i + 1 + 1) = 21 + 1 by omega, sum_range_succ, show digit v 21 = 0 from rfl, zero_mul,
      add_zero, ← Fin.sum_univ_eq_sum_range (fun j => digit v j * 4096 ^ j), hn]
    exact sum_congr rfl fun j _ => by rw [digit, dif_pos j.isLt]
  have hB : 256 ^ (3 * i) = 4096 ^ (2 * i) := by rw [pow_mul, pow_mul]; norm_num
  rw [h1, hB]
  exact sum_div _ _ (fun j => (digit_lt v j).trans (by norm_num)) _ _

/-- The three bytes of each pair of entries. -/
def Spelled (l : List U8) (f : ℕ → ℕ) (i : ℕ) : Prop := l[3 * i]!.val = f (2 * i) % 256 ∧
  l[3 * i + 1]!.val = f (2 * i) / 256 + 16 * (f (2 * i + 1) % 16) ∧ (i < 10 → l[3 * i + 2]!.val = f (2 * i + 1) / 16)
theorem bytes_eq_le (l : List U8) (hl : l.length = 32) (n : ℕ) :
    bytes l = le 32 n ↔ ∀ k < 32, l[k]!.val = n / 256 ^ k % 256 := by
  have e : ∀ k (h1 : k < (bytes l).length) (h2 : k < (le 32 n).length),
      (bytes l)[k] = (le 32 n)[k] ↔ l[k]!.val = n / 256 ^ k % 256 := fun k h1 h2 => by
    rw [getElem!_pos l k (by simpa using h1), Fin.ext_iff]
    simp only [bytes, le, List.getElem_map, List.getElem_range, byte_val, Fin.val_ofNat]
  constructor
  · intro h k hk
    exact (e k (by simp [hl, hk]) (by simp [hk])).1 (by simp only [h])
  · intro h
    exact List.ext_getElem (by simp [hl]) fun k h1 h2 => (e k h1 h2).2 (h k (by simpa using h2))
theorem bytes_eq_pack (l : List U8) (hl : l.length = 32) (v : Value) :
    bytes l = pack v ↔ ∀ i ≤ 10, Spelled l (digit v) i := by
  obtain ⟨n, hn⟩ : ∃ n, n = ∑ j, (v j).val * 4096 ^ j.val := ⟨_, rfl⟩
  rw [pack, ← hn, bytes_eq_le l hl]
  have e : ∀ i ≤ 10, n / 256 ^ (3 * i) % 256 = digit v (2 * i) % 256 ∧
      n / 256 ^ (3 * i + 1) % 256 = digit v (2 * i) / 256 + 16 * (digit v (2 * i + 1) % 16) ∧
      n / 256 ^ (3 * i + 2) % 256 = digit v (2 * i + 1) / 16 := by
    intro i hi
    obtain ⟨r, hr⟩ := pair v i hi n hn
    clear hn
    have := digit_lt v (2 * i)
    have := digit_lt v (2 * i + 1)
    rw [pow_add, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hr]
    omega
  clear hn
  constructor
  · intro h i hi
    obtain ⟨e1, e2, e3⟩ := e i hi
    exact ⟨(h _ (by omega)).trans e1, (h _ (by omega)).trans e2, fun _ => (h _ (by omega)).trans e3⟩
  · intro h k hk
    obtain ⟨e1, e2, e3⟩ := e (k / 3) (by omega)
    obtain ⟨h1, h2, h3⟩ := h (k / 3) (by omega)
    rcases (by omega : k = 3 * (k / 3) ∨ k = 3 * (k / 3) + 1 ∨ k = 3 * (k / 3) + 2) with c | c | c
    · rw [← c] at e1 h1; exact h1.trans e1.symm
    · rw [← c] at e2 h2; exact h2.trans e2.symm
    · rw [← c] at e3 h3; exact (h3 (by omega)).trans e3.symm

theorem pack_injective : Function.Injective pack := by
  intro v w h
  have hl : (unbytes (pack v)).length = 32 := by simp [pack_length]
  have h1 := (bytes_eq_pack _ hl v).1 (bytes_unbytes _)
  have h2 := (bytes_eq_pack _ hl w).1 ((bytes_unbytes _).trans h)
  funext j
  refine ZMod.val_injective _ ?_
  have hv : digit v j.val = (v j).val := by simp [digit]
  have hw : digit w j.val = (w j).val := by simp [digit]
  have hj := j.isLt
  obtain ⟨a1, a2, a3⟩ := h1 (j.val / 2) (by omega)
  obtain ⟨b1, b2, b3⟩ := h2 (j.val / 2) (by omega)
  have := digit_lt v (2 * (j.val / 2))
  have := digit_lt w (2 * (j.val / 2))
  rw [← hv, ← hw]
  rcases (by omega : j.val = 2 * (j.val / 2) ∨ j.val = 2 * (j.val / 2) + 1) with c | c
  · rw [c]; omega
  · have := a3 (by omega)
    have := b3 (by omega)
    rw [c]; omega

theorem holds_digit {a : Array U16 21#usize} {v : Value} : Holds a v ↔ ∀ i < 21, a.val[i]!.val = digit v i := by
  rw [holds_iff]
  exact ⟨fun h i hi => by rw [h ⟨i, hi⟩]; simp [digit, hi], fun h i => by rw [h i.val i.isLt]; simp [digit]⟩

theorem get_set {T : Type} [Inhabited T] {n : Usize} (a : Array T n) (i : Usize) (x : T) (hi : i.val < n.val) (k : ℕ) :
    (a.set i x).val[k]! = if k = i.val then x else a.val[k]! := by
  have hl : i.val < a.val.length := by have := a.property; omega
  split_ifs with c
  · subst c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem low8 (x : U16) : (UScalar.cast .U8 x).val = x.val % 256 := by rw [UScalar.cast_val_eq]; rfl
theorem wide16 (x : U8) : (UScalar.cast .U16 x).val = x.val := by simp

@[step] theorem encode_spec (a : Array U16 21#usize) (v : Value) (h : Holds a v) :
    field.encode a ⦃ r => bytes r.val = pack v ⦄ := by
  have h := holds_digit.1 h
  have hl : field.encode_loop ⟨0#usize, 10#usize⟩ a (Array.repeat 32#usize 0#u8) ⦃ r => ∀ i < 10, Spelled r.val (digit v) i ⦄ := by
    unfold field.encode_loop
    refine index_loop _ (fun k (r : Array U8 32#usize) => ∀ i < k, Spelled r.val (digit v) i) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' s hi e hs
      have hi : i.val < 10 := hi
      simp only [field.encode_loop.body, e, bind_tc_ok]
      step as ⟨i1, h1⟩
      step as ⟨x, hx⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨y, hy⟩
      have hx' : x.val = digit v (2 * i.val) := by rw [← h _ (by omega), hx, ← h1]; simp_lists
      have hy' : y.val = digit v (2 * i.val + 1) := by rw [← h _ (by omega), hy, ← h2, ← h3]; simp_lists
      have := digit_lt v (2 * i.val)
      have := digit_lt v (2 * i.val + 1)
      step as ⟨i4, h4⟩
      step as ⟨b0, hb0⟩
      step as ⟨o1, ho1⟩
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      step as ⟨pq, hpq⟩
      step as ⟨i9, h9⟩
      step as ⟨i10, h10⟩
      step as ⟨b1, hb1⟩
      step as ⟨o2, ho2⟩
      step as ⟨u, hu⟩
      step as ⟨i13, h13⟩
      step as ⟨i14, h14⟩
      step as ⟨b2, hb2⟩
      step as ⟨o3, ho3⟩
      rw [Nat.shiftRight_eq_div_pow] at hp hu
      have hq' : q.val = y.val * 2 ^ 4 := by
        rw [hq, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp only [U16.size, U16.numBits, UScalarTy.numBits]; omega)
      have hpq' : pq.val = p.val + y.val * 2 ^ 4 := by rw [hpq]; exact or_high (by omega) hq'
      have e0 := hb0 ▸ low8 x
      have e1 := hb1 ▸ low8 pq
      have e2 := hb2 ▸ low8 u
      have get : ∀ k, o3.val[k]! = if k = i14.val then b2 else if k = i10.val then b1 else if k = i4.val then b0 else s.val[k]! :=
        fun k => by rw [ho3, get_set _ _ _ (by scalar_tac), ho2, get_set _ _ _ (by scalar_tac), ho1, get_set _ _ _ (by scalar_tac)]
      refine ⟨_, rfl, fun j hj => ?_⟩
      unfold Spelled
      simp only [get]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hs j c
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
        omega
    · intro it it' s e hs
      simp only [field.encode_loop.body, e, bind_tc_ok]
      exact WP.spec_ok _ |>.2 ⟨_, rfl, hs⟩
  unfold field.encode
  step with hl as ⟨s, hs⟩
  step as ⟨x, hx⟩
  have hx' : x.val = digit v 20 := by rw [← h _ (by omega), hx]; simp_lists
  have := digit_lt v 20
  step as ⟨b0, hb0⟩
  step as ⟨o1, ho1⟩
  step as ⟨x2, hx2⟩
  obtain rfl : x = x2 := hx.trans hx2.symm
  step as ⟨p, hp⟩
  step as ⟨b1, hb1⟩
  step as ⟨o2, ho2⟩
  rw [Nat.shiftRight_eq_div_pow] at hp
  have e0 := hb0 ▸ low8 x
  have e1 := hb1 ▸ low8 p
  have get : ∀ k, o2.val[k]! = if k = 31 then b1 else if k = 30 then b0 else s.val[k]! :=
    fun k => by rw [ho2, get_set _ _ _ (by scalar_tac), ho1, get_set _ _ _ (by scalar_tac)]; rfl
  refine (bytes_eq_pack _ o2.property v).2 fun j hj => ?_
  unfold Spelled
  simp only [get]
  rcases Nat.lt_or_eq_of_le hj with c | rfl
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact hs j c
  · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), show digit v (2 * 10 + 1) = 0 from rfl,
      show 2 * 10 = 20 from rfl]
    omega

theorem reduced_spec (a : Array U16 21#usize) : field.reduced a ⦃ r => r = true ↔ ∀ j < 21, a.val[j]!.val < 3329 ⦄ := by
  unfold field.reduced field.reduced_loop
  have hw := w_val
  have hp := p_val
  refine WP.spec_mono (all_loop _ (fun j => a.val[j]!.val < 3329) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    have hi : i.val < 21 := hw ▸ hi
    simp only [field.reduced_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    have hz' : z.val = a.val[i.val]!.val := by
      rw [hz, show a.val[i.val]! = y by rw [hy]; simp_lists]; simp
    split
    · rename_i h
      have h : field.P.val ≤ z.val := h
      exact WP.spec_ok _ |>.2 ⟨_, rfl, ⟨fun h => (by cases h), fun h' => by omega⟩⟩
    · rename_i h
      have h : ¬ field.P.val ≤ z.val := h
      exact WP.spec_ok _ |>.2 ⟨_, rfl, ⟨fun h' => ⟨h', by omega⟩, fun h' => h'.1⟩⟩
  · intro it it' x e
    simp [field.reduced_loop.body, e]
  · intro r h
    rw [h, hw]
    exact ⟨fun h j hj => h.2 j (by simp) hj, fun h => ⟨rfl, fun j _ hj => h j hj⟩⟩

/-- The two entries that three bytes give. -/
def Read (b : List U8) (a : List U16) (i : ℕ) : Prop :=
  a[2 * i]!.val = b[3 * i]!.val + b[3 * i + 1]!.val % 16 * 256 ∧
    a[2 * i + 1]!.val = b[3 * i + 1]!.val / 16 + b[3 * i + 2]!.val * 16
theorem lt256 (x : U8) : x.val < 256 := by scalar_tac

@[step] theorem decode_spec (b : Array U8 32#usize) : field.decode b ⦃ o => match o with
    | some a => ∃ v, Holds a v ∧ bytes b.val = pack v
    | none => ∀ v, bytes b.val ≠ pack v ⦄ := by
  have hl : field.decode_loop ⟨0#usize, 10#usize⟩ b (Array.repeat 21#usize 0#u16) ⦃ r => ∀ i < 10, Read b.val r.val i ⦄ := by
    unfold field.decode_loop
    refine index_loop _ (fun k (r : Array U16 21#usize) => ∀ i < k, Read b.val r.val i) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' s hi e hs
      have hi : i.val < 10 := hi
      simp only [field.decode_loop.body, e, bind_tc_ok]
      step as ⟨i1, h1⟩
      step as ⟨x0, hx0⟩
      step as ⟨x, hx⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨y0, hy0⟩
      step as ⟨y, hy⟩
      step as ⟨i6, h6⟩
      step as ⟨i7, h7⟩
      step as ⟨z0, hz0⟩
      step as ⟨z, hz⟩
      have hx' : x.val = b.val[3 * i.val]!.val := by rw [hx, wide16, hx0, ← h1]; simp_lists
      have hy' : y.val = b.val[3 * i.val + 1]!.val := by rw [hy, wide16, hy0, ← h3, ← h4]; simp_lists
      have hz' : z.val = b.val[3 * i.val + 2]!.val := by rw [hz, wide16, hz0, ← h6, ← h7]; simp_lists
      have := hx' ▸ lt256 _
      have := hy' ▸ lt256 _
      have := hz' ▸ lt256 _
      step as ⟨p, hp⟩
      have hp' : p.val = y.val % 16 := by rw [hp]; exact and_low (k := 4) rfl
      step as ⟨q, hq⟩
      have hq' : q.val = p.val * 2 ^ 8 := by
        rw [hq, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp only [U16.size, U16.numBits, UScalarTy.numBits]; omega)
      step as ⟨i11, h11⟩
      step as ⟨w0, hw0⟩
      have hw0' : w0.val = x.val + p.val * 2 ^ 8 := by rw [hw0]; exact or_high (by omega) hq'
      step as ⟨o1, ho1⟩
      step as ⟨u, hu⟩
      rw [Nat.shiftRight_eq_div_pow] at hu
      step as ⟨c, hc⟩
      have hc' : c.val = z.val * 2 ^ 4 := by
        rw [hc, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp only [U16.size, U16.numBits, UScalarTy.numBits]; omega)
      step as ⟨i15, h15⟩
      step as ⟨i16, h16⟩
      step as ⟨w1, hw1⟩
      have hw1' : w1.val = u.val + z.val * 2 ^ 4 := by rw [hw1]; exact or_high (by omega) hc'
      step as ⟨o2, ho2⟩
      have get : ∀ k, o2.val[k]! = if k = i16.val then w1 else if k = i11.val then w0 else s.val[k]! :=
        fun k => by rw [ho2, get_set _ _ _ (by scalar_tac), ho1, get_set _ _ _ (by scalar_tac)]
      refine ⟨_, rfl, fun j hj => ?_⟩
      unfold Read
      simp only [get]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hs j c
      · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
        omega
    · intro it it' s e hs
      simp only [field.decode_loop.body, e, bind_tc_ok]
      exact WP.spec_ok _ |>.2 ⟨_, rfl, hs⟩
  unfold field.decode
  step with hl as ⟨s, hs⟩
  step as ⟨x0, hx0⟩
  step as ⟨x, hx⟩
  step as ⟨y0, hy0⟩
  step as ⟨y, hy⟩
  have hx' : x.val = b.val[30]!.val := by rw [hx, wide16, hx0]; simp_lists
  have hy' : y.val = b.val[31]!.val := by rw [hy, wide16, hy0]; simp_lists
  have := hx' ▸ lt256 _
  have := hy' ▸ lt256 _
  step as ⟨q, hq⟩
  have hq' : q.val = y.val * 2 ^ 8 := by
    rw [hq, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp only [U16.size, U16.numBits, UScalarTy.numBits]; omega)
  step as ⟨w, hw⟩
  have hw' : w.val = x.val + y.val * 2 ^ 8 := by rw [hw]; exact or_high (by omega) hq'
  step as ⟨a, ha⟩
  have get : ∀ k, a.val[k]! = if k = 20 then w else s.val[k]! := fun k => by rw [ha, get_set _ _ _ (by scalar_tac)]; rfl
  have h20 : a.val[20]!.val = b.val[30]!.val + b.val[31]!.val * 256 := by rw [get, if_pos rfl]; omega
  have hr : ∀ i < 10, Read b.val a.val i := fun i hi => by
    unfold Read
    rw [get, get, if_neg (by omega), if_neg (by omega)]
    exact hs i hi
  have key : ∀ v, Holds a v ↔ bytes b.val = pack v := fun v => by
    rw [holds_digit, bytes_eq_pack _ b.property]
    constructor
    · intro h i hi
      have := lt256 b.val[3 * i]!
      have := lt256 b.val[3 * i + 1]!
      rcases Nat.lt_or_eq_of_le hi with c | rfl
      · obtain ⟨r1, r2⟩ := hr i c
        rw [h _ (by omega)] at r1 r2
        exact ⟨by omega, by omega, fun _ => by omega⟩
      · rw [h _ (by omega)] at h20
        refine ⟨?_, ?_, fun c => absurd c (by omega)⟩
        · show b.val[30]!.val = digit v 20 % 256
          omega
        · show b.val[31]!.val = digit v 20 / 256 + 16 * (0 % 16)
          omega
    · intro h j hj
      obtain ⟨s1, s2, s3⟩ := h (j / 2) (by omega)
      have := digit_lt v (2 * (j / 2))
      by_cases c : j = 20
      · subst c
        have s1 : b.val[30]!.val = digit v 20 % 256 := s1
        have s2 : b.val[31]!.val = digit v 20 / 256 + 16 * (0 % 16) := s2
        omega
      · obtain ⟨r1, r2⟩ := hr (j / 2) (by omega)
        have := s3 (by omega)
        rcases (by omega : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1) with c | c
        · rw [c]; omega
        · rw [c]; omega
  step with reduced_spec as ⟨r, hr'⟩
  split
  · rename_i h
    have hv : Holds a fun i => (a.val[i.val]!.val : ZMod 3329) :=
      (holds_iff _ _).2 fun i => (ZMod.val_natCast_of_lt (hr'.1 h i.val i.isLt)).symm
    exact WP.spec_ok _ |>.2 ⟨_, hv, (key _).1 hv⟩
  · rename_i h
    refine WP.spec_ok _ |>.2 fun v e => h (hr'.2 fun j hj => ?_)
    rw [holds_digit.1 ((key v).2 e) j hj]
    exact digit_lt v j
end Refine.OwnKeys
