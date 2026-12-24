import Proof.Dsa.C.Sponge
import Spec.Real
import Proof.Twin.Fips202
import Proof.Twin.Sha3
/-! # The loops of c/sha3.inc -/
namespace PQ.Sha3
open NistP.Edge Spec.Keccak Dsa.C
variable [Perm]

c_program text "narrow:domain" "sponge.c"

def loops : Program := ⟨[("word_from", text.word_from), ("add_bytes", text.add_bytes),
  ("absorb_at", text.absorb_at), ("squeeze_at", text.squeeze_at)], []⟩

def at' (c : List UInt8) (i : Nat) : Nat := (c.getD i 0).toNat

/-- `c` is `s` with `d` XORed in from byte `o` on. -/
def Added (s d : List UInt8) (o : Nat) (c : List UInt8) : Prop :=
  c.length = 200 ∧ ∀ i < 200, at' c i = at' s i ^^^ if o ≤ i then at' d (i - o) else 0

omit [Perm] in
theorem at_lt (c i) : at' c i < 256 := (c.getD i 0).toNat_lt
omit [Perm] in
theorem at_far {c : List UInt8} {i} (h : c.length ≤ i) : at' c i = 0 := by simp [at', List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

omit [Perm] in
theorem at_wd (c : List UInt8) (i : Nat) : at' c i = wd c (i / 8) / 256 ^ (i % 8) % 256 := by
  rw [wd, unle_slice, at', ← unle_byte, show 256 = 2 ^ 8 from rfl]
  simp only [← Nat.pow_mul]
  refine Nat.eq_of_testBit_eq fun t => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : t < 8
  · simp only [h, decide_true, Bool.true_and, show t + 8 * (i % 8) < 8 * 8 by omega]; congr 1; omega
  · simp [h]

omit [Perm] in
/-- A word is XORed into word j. -/
theorem at_xor {c : List UInt8} {j x i : Nat} (h : 8 * j + 8 ≤ c.length) (hx : x < 2 ^ 64) :
    at' (splice c (8 * j) (le 8 (wd c j ^^^ x))) i = at' c i ^^^ if i / 8 = j then x / 256 ^ (i % 8) % 256 else 0 := by
  rw [at_wd, wd_splice h (Nat.xor_lt_two_pow (wd_lt ..) hx), at_wd c]
  split
  · rename_i e
    rw [e, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]
  · rw [Nat.xor_zero]

omit [Perm] in
theorem byte_shift {b a t : Nat} (hb : b < 256) : b * 2 ^ (a * 8) / 256 ^ t % 256 = if t = a then b else 0 := by
  rw [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul]
  refine Nat.eq_of_testBit_eq fun u => ?_
  have far : ∀ v, 8 ≤ v → b.testBit v = false := fun v hv => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (n := 2) (by decide) hv))
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow]
  split
  · rename_i e; subst e
    by_cases h : u < 8
    · simp [h, show t * 8 ≤ u + 8 * t by omega, show u + 8 * t - t * 8 = u by omega]
    · simp [h, far u (by omega)]
  · by_cases h : u < 8
    · by_cases g : a * 8 ≤ u + 8 * t
      · simp [far (u + 8 * t - a * 8) (by omega)]
      · simp [g]
    · simp [h]

omit [Perm] in
theorem Added.byte {s d c o n} (h : Added s (slice d 0 n) o c) (ho : o + n < 200) :
    Added s (slice d 0 (n + 1)) o (splice c (8 * ((o + n) / 8)) (le 8 (wd c ((o + n) / 8) ^^^ at' d n * 2 ^ ((o + n) % 8 * 8)))) := by
  have lt : at' d n * 2 ^ ((o + n) % 8 * 8) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (at_lt d n) (Nat.pow_le_pow_right (n := 2) (by decide) (show _ ≤ 56 by omega)) (by decide)) (by decide)
  have sl (k i) : at' (slice d 0 k) i = if i < k then at' d i else 0 := by
    simp only [at', slice, List.drop_zero, List.getD_eq_getElem?_getD, List.getElem?_take]; split <;> rfl
  refine ⟨by have := h.1; simp [splice]; omega, fun i hi => ?_⟩
  rw [at_xor (by have := h.1; omega) lt, h.2 i hi, byte_shift (at_lt ..), Nat.xor_assoc, sl, sl]
  congr 1
  by_cases e : i = o + n
  · subst e; simp
  · rw [show (if i / 8 = (o + n) / 8 then if i % 8 = (o + n) % 8 then at' d n else 0 else 0) = 0 by split; split; omega; rfl; rfl, Nat.xor_zero]
    split
    · simp [show i - o < n + 1 ↔ i - o < n by omega]
    · rfl

omit [Perm] in
theorem Added.word {s d c o n} (h : Added s (slice d 0 n) o c) (ho : o + n + 8 ≤ 200) (al : (o + n) % 8 = 0) :
    Added s (slice d 0 (n + 8)) o (splice c (8 * ((o + n) / 8)) (le 8 (wd c ((o + n) / 8) ^^^ unle (slice d n 8)))) := by
  have lt : unle (slice d n 8) < 2 ^ 64 := Nat.lt_of_lt_of_le (unle_lt _) (Nat.pow_le_pow_right (by decide) (show _ ≤ 8 by rw [length_slice]; omega))
  have sl (k i) : at' (slice d 0 k) i = if i < k then at' d i else 0 := by
    simp only [at', slice, List.drop_zero, List.getD_eq_getElem?_getD, List.getElem?_take]; split <;> rfl
  refine ⟨by have := h.1; simp [splice]; omega, fun i hi => ?_⟩
  rw [at_xor (by have := h.1; omega) lt, h.2 i hi, Nat.xor_assoc, sl, sl, unle_byte]
  congr 1
  by_cases e : i / 8 = (o + n) / 8
  · rw [ite_eq_left e, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), Nat.zero_xor]
    simp only [at', slice, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, show i % 8 < 8 by omega, ite_true]
    congr 3; omega
  · rw [ite_eq_right e, Nat.xor_zero]
    split
    · simp [show i - o < n + 8 ↔ i - o < n by omega]
    · rfl

variable {P : Program} {X : Outside} {ρ : String → String} {γ : Nat → Nat}

omit [Perm] in
theorem word_ran (hP : P.Has loops ρ γ) {m : Mem} {r : Ptr} {d : List UInt8} (hl : d.length = 8) (hd : m.Holds r d) :
    Ran P X (ρ "word_from") [.ptr r] m (.int (unle d)) m := by
  edge_enter hP
  edge

omit [Perm] in
theorem add_call (hP : P.Has loops ρ γ) {m : Mem} {p q : Ptr} {o n : Nat} {s d : List UInt8} (hs : s.length = 200) (hd : d.length = n) (ho : o + n ≤ 200)
    (hp : m.room p 200 8 = true) (h1 : m.Holds p s) (h2 : m.Holds q d) (ha : p.apart 200 q n = true) :
    Call P X (ρ "add_bytes") [.ptr p, .int o, .ptr q, .int n] m fun v m' => ∃ c, Added s d o c ∧ v = .unset ∧ m' = m.write p (bytes c) := by
  have ha := Ly.apart_iff.1 ha
  have start : Added s (slice d 0 0) o s := ⟨hs, fun i _ => by simp [slice, at']⟩
  edge_enter hP
  edge
  edge_loop (fun a : Nat × List UInt8 => [(1, .int (o + a.1)), (2, .ptr { q with off := q.off + a.1 }), (3, .int (n - a.1))])
    (fun a : Nat × List UInt8 => m.write p (bytes a.2)) (fun a => a.1 ≤ n ∧ Added s (slice d 0 a.1) o a.2) (fun a => n - a.1)
  · edge_again ((0 : Nat), s)
    · exact Ly.unwritten h1.2.symm
  edge_turn ⟨j, c⟩ ⟨hj, hc⟩
  have lc := hc.1
  edge
  edge_split h0
  · have : j < n := by split at h0 <;> omega
    edge
    edge_again (j + 1, _)
    have := hc.byte (by omega)
    rwa [← Nat.shiftLeft_eq] at this
  have al : j = n ∨ (o + j) % 8 = 0 := by split at h0 <;> omega
  edge
  edge_loop (fun a : Nat × List UInt8 => [(1, .int (o + a.1)), (2, .ptr { q with off := q.off + a.1 }), (3, .int (n - a.1))])
    (fun a : Nat × List UInt8 => m.write p (bytes a.2)) (fun a => a.1 ≤ n ∧ (a.1 = n ∨ (o + a.1) % 8 = 0) ∧ Added s (slice d 0 a.1) o a.2) (fun a => n - a.1)
  · edge_again (j, c)
  edge_turn ⟨j, c⟩ ⟨hj, al, hc⟩
  have lc := hc.1
  edge
  edge_split h0
  · edge calls [word_ran hP (d := slice d j 8)]
    edge_again (j + 8, _)
    exact hc.word (by omega) (by omega)
  edge
  edge_loop (fun a : Nat × List UInt8 => [(1, .int (o + a.1)), (2, .ptr { q with off := q.off + a.1 }), (3, .int (n - a.1))])
    (fun a : Nat × List UInt8 => m.write p (bytes a.2)) (fun a => a.1 ≤ n ∧ Added s (slice d 0 a.1) o a.2) (fun a => n - a.1)
  · edge_again (j, c)
  edge_turn ⟨j, c⟩ ⟨hj, hc⟩
  have lc := hc.1
  edge
  edge_split h0
  · edge
    edge_again (j + 1, _)
    have := hc.byte (by omega)
    rwa [← Nat.shiftLeft_eq] at this
  · edge
    exact ⟨c, by rwa [show j = d.length by omega, slice_all rfl rfl] at hc, rfl, rfl⟩

/-! ## The sponge on bytes -/

def taken (R : Nat) (a : Spec.Keccak.State) (d : List UInt8) (n : Nat) : Spec.Keccak.State :=
  (List.range n).foldl (fun a i => absorbBlock a (cooked (slice d (R * i) R))) a

omit [Perm] in
theorem wd_bit (c : List UInt8) (k t : Nat) : (wd c k).testBit t = (decide (t < 64) && (at' c (8 * k + t / 8)).testBit (t % 8)) := by
  rw [wd, testBit_unle, at']
  simp only [slice, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  by_cases h : t < 64
  · simp [h, show t / 8 < 8 by omega]
  · simp [h, show ¬t / 8 < 8 by omega]

omit [Perm] in
theorem Added.state {s d c} (h : Added s d 0 c) : state c = List.zipWith (· ^^^ ·) (state s) (state d) :=
  state_xor fun k hk => Nat.eq_of_testBit_eq fun t => by
    rw [Nat.testBit_xor, wd_bit, wd_bit, wd_bit]
    by_cases l : t < 64
    · simp [l, h.2 (8 * k + t / 8) (by omega)]
    · simp [l]

omit [Perm] in
theorem Added.nil {c : List UInt8} (h : c.length = 200) : Added c [] 0 c := ⟨h, fun _ _ => by simp [at']⟩

omit [Perm] in
theorem Added.more {a T c e c'} (h : Added a T 0 c) (k : Added c e T.length c') : Added a (T ++ e) 0 c' :=
  ⟨k.1, fun i hi => by
    rw [k.2 i hi, h.2 i hi, Nat.xor_assoc]
    simp only [Nat.zero_le, ite_true, Nat.sub_zero]
    congr 1
    split
    · rw [at_far ‹_›, Nat.zero_xor]; simp [at', List.getD_eq_getElem?_getD, List.getElem?_append_right ‹_›]
    · simp [at', List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < T.length by omega)]⟩

theorem absorb_blocks {R k n : Nat} (hR : 0 < R) {F e : List UInt8} (hF : F.length = R * k) (he : e.length = R * n) :
    absorb R (cooked (F ++ e)) = taken R (absorb R (cooked F)) e n := by
  have part (l : List UInt8) (o : Nat) : ((cooked l).drop o).take R = cooked (slice l o R) := by simp [cooked, slice, List.map_take, List.map_drop]
  simp only [absorb, length_cooked, List.length_append, hF, he, ← Nat.mul_add, Nat.mul_div_cancel_left _ hR, part, taken]
  rw [List.range_add, List.foldl_append, List.foldl_map]
  congr 1
  · funext a i; rw [slice_right (by rw [hF, Nat.mul_add]; omega), hF, Nat.mul_add, Nat.add_sub_cancel_left]
  · refine Math.Dsa.foldl_same _ _ fun a i hi => ?_
    have := Nat.mul_le_mul_left R (show i + 1 ≤ k from List.mem_range.1 hi)
    rw [slice_left (by rw [hF]; omega)]

/-- The state while M is absorbed. -/
def Takes (R : Nat) (M : List UInt8) (o : Nat) (c : List UInt8) : Prop :=
  o < R ∧ ∃ F T a k, M = F ++ T ∧ F.length = R * k ∧ T.length = o ∧ state a = absorb R (cooked F) ∧ Added a T 0 c

theorem Takes.blocks {R M c e n c'} (h : Takes R M 0 c) (he : e.length = R * n) (l : c'.length = 200) (k : state c' = taken R (state c) e n) :
    Takes R (M ++ e) 0 c' := by
  obtain ⟨hR, F, T, a, j, rfl, hF, hT, ha, hc⟩ := h
  obtain rfl := List.length_eq_zero_iff.1 hT
  refine ⟨hR, F ++ e, [], c', j + n, by simp, by simp [hF, he, Nat.mul_add], rfl, ?_, .nil l⟩
  rw [absorb_blocks hR hF he, k, ← ha]
  congr 1
  rw [state_eq, state_eq]
  exact List.map_congr_left fun x hx => congrArg _ (Nat.eq_of_testBit_eq fun t => by
    have := List.mem_range.1 hx
    rw [wd_bit, wd_bit]
    by_cases l : t < 64
    · rw [hc.2 (8 * x + t / 8) (by omega)]; simp [at']
    · simp [l])

theorem Takes.bytes {R M o c e c'} (h : Takes R M o c) (k : Added c e o c') (l : o + e.length < R) : Takes R (M ++ e) (o + e.length) c' := by
  obtain ⟨-, F, T, a, j, rfl, hF, rfl, ha, hc⟩ := h
  exact ⟨l, F, T ++ e, a, j, by simp, hF, by simp, ha, hc.more k⟩

theorem Takes.full {R M o c e c' c''} (h : Takes R M o c) (k : Added c e o c') (l : o + e.length = R) (l' : c''.length = 200)
    (p : state c'' = permute (state c')) : Takes R (M ++ e) 0 c'' := by
  obtain ⟨hR, F, T, a, j, rfl, hF, rfl, ha, hc⟩ := h
  refine ⟨by omega, F ++ (T ++ e), [], c'', j + 1, by simp, by simp [hF, Nat.mul_add]; omega, rfl, ?_, .nil l'⟩
  rw [absorb_blocks (n := 1) (by omega) hF (by simp; omega), p, (hc.more k).state, ha, taken, List.range_one, List.foldl_cons, List.foldl_nil,
    Nat.mul_zero, slice_all rfl (by simp; omega)]
  rfl

/-- The contract of an absorbing routine for blocks of R bytes. -/
def Absorbs (R : Nat) (P : Program) (X : Outside) (f : String) : Prop :=
  ∀ {m : Mem} {p q : Ptr} {n : Nat} {s d : List UInt8}, s.length = 200 → d.length = R * n → 1 ≤ n ∧ n ≤ 12 → m.room p 200 1 = true →
    m.Holds p s → m.Holds q d → p.apart 200 q (R * n) = true →
    Call P X f [.ptr p, .ptr q, .int n] m fun v m' => ∃ c, c.length = 200 ∧ v = .unset ∧ m' = m.write p (bytes c) ∧ state c = taken R (state s) d n

omit [Perm] in
theorem length_state (c) : (state c).length = 25 := by simp [state, lanes]

def Permutes (al : Nat) (P : Program) (X : Outside) (f : String) : Prop :=
  ∀ {m : Mem} {p : Ptr} {s : List UInt8}, s.length = 200 → (hz : m.Data 0 al (bytes (List.replicate 136 0))) → m.room p 200 1 = true → m.Holds p s →
    Call P X f [.ptr p] m fun v m' => ∃ c, c.length = 200 ∧ v = .unset ∧ m' = m.write p (bytes c) ∧ state c = permute (state s)

theorem taken_zeros (s) : taken 136 (state s) (List.replicate 136 0) 1 = permute (state s) := by
  have : lanes (cooked (slice (List.replicate 136 0) (136 * 0) 136)) = zero := by decide +kernel
  rw [taken, List.range_one, List.foldl_cons, List.foldl_nil, absorbBlock, this]
  refine congrArg permute ?_
  exact List.ext_getElem (by simp [zero, length_state]) fun i _ _ => by simp only [zero, List.getElem_zipWith, List.getElem_replicate]; exact BitVec.xor_zero

omit [Perm] in
theorem data_write {m : Mem} {g al l n a x} {p : Ptr} (h : m.Data g al l) (k : m.room p n a = true) : (m.write p x).Data g al l := by
  have ne := Mem.ne_of_opened (Ly.room_opened k) (Ly.data_opened h)
  rw [Mem.Data, Mem.getElem?_write, show m[g]? = _ from h]; simp [ne.symm]

theorem absorb_call (hP : P.Has loops ρ γ) (hk : Absorbs 136 P X (ρ "fastpq_one136")) (hk' : Absorbs 168 P X (ρ "fastpq_one168"))
    {al : Nat} (ho : Permutes al P X (ρ "keccak_one")) {m : Mem} {p q : Ptr} {R o : Nat} {M s d : List UInt8} (hR : R ≤ 200) (hl : d.length < 2 ^ 64) (h0 : Takes R M o s)
    (hz : m.Data 0 al (bytes (List.replicate 136 0))) (hp : m.room p 200 8 = true) (h1 : m.Holds p s) (h2 : m.Holds q d)
    (ha : p.apart 200 q d.length = true) :
    Call P X (ρ "absorb_at") [.ptr p, .int R, .int o, .ptr q, .int d.length] m fun v m' =>
      ∃ c o', v = .int o' ∧ m' = m.write p (bytes c) ∧ Takes R (M ++ d) o' c := by
  have ha := Ly.apart_iff.1 ha
  have len {M o c} (h : Takes R M o c) : c.length = 200 := let ⟨_, _, _, _, _, _, _, _, _, h⟩ := h; h.1
  have hs := len h0
  have cut (j w : Nat) : M ++ slice d 0 (j + w) = M ++ slice d 0 j ++ slice d j w := by simp [slice, List.take_add]
  edge_enter hP
  edge
  edge_loop (fun a : Nat × Nat × List UInt8 => [(2, .int a.2.1), (3, .ptr { q with off := q.off + a.1 }), (4, .int (d.length - a.1))])
    (fun a : Nat × Nat × List UInt8 => m.write p (bytes a.2.2)) (fun a => a.1 ≤ d.length ∧ Takes R (M ++ slice d 0 a.1) a.2.1 a.2.2) (fun a => d.length - a.1)
  · edge_again ((0 : Nat), o, s)
    · exact Ly.unwritten h1.2.symm
    · simpa [slice] using h0
  edge_turn ⟨j, o, c⟩ ⟨hj, hc⟩
  have lc := len hc
  have lo := hc.1
  edge
  edge_split h3
  · edge
    edge_split h4
    · obtain ⟨⟨rfl, h5⟩, h6⟩ := h4
      rw [Nat.sub_zero] at h5 h6
      rcases h6 with rfl | rfl
      · edge
        generalize hw : (if (d.length - j) / 136 < 12 then (d.length - j) / 136 else 12) = w
        have : 1 ≤ w ∧ w ≤ 12 ∧ 136 * w ≤ d.length - j := by split at hw <;> omega
        edge calls [@hk _ _ _ w c (slice d j (136 * w))]
        edge_again (j + 136 * w, (0 : Nat), _)
        rw [cut]; exact hc.blocks (length_slice_le (by omega)) ‹_› ‹_›
      · edge
        generalize hw : (if (d.length - j) / 168 < 12 then (d.length - j) / 168 else 12) = w
        have : 1 ≤ w ∧ w ≤ 12 ∧ 168 * w ≤ d.length - j := by split at hw <;> omega
        edge calls [@hk' _ _ _ w c (slice d j (168 * w))]
        edge_again (j + 168 * w, (0 : Nat), _)
        rw [cut]; exact hc.blocks (length_slice_le (by omega)) ‹_› ‹_›
    · edge
      generalize hw : (if d.length - j < R - o then d.length - j else R - o) = w
      have : 1 ≤ w ∧ o + w ≤ R ∧ w ≤ d.length - j := by split at hw <;> omega
      have lw : (slice d j w).length = w := length_slice_le (by omega)
      edge calls [add_call hP (s := c) (d := slice d j w)]
      have hc' : Added _ _ _ c := ‹_›
      have lc' := hc'.1
      edge_split h7
      · have ne := Mem.ne_of_opened (Ly.room_opened hp) (Ly.data_opened hz)
        edge calls [@ho _ _ c]
        case hz => simp only [Mem.Data, Mem.getElem?_write, show m[0]? = _ from hz]; simp [ne.symm]
        edge_again (j + w, (0 : Nat), _)
        rw [cut]; exact hc.full hc' (by omega) ‹_› ‹_›
      · edge
        edge_again (j + w, o + w, c)
        rw [cut]; have := hc.bytes hc' (by omega); rwa [lw] at this
  · edge
    exact ⟨c, o, rfl, rfl, by rwa [show j = d.length by omega, slice_all rfl rfl] at hc⟩

/-- The state after k bytes were squeezed. -/
def Gives (R : Nat) (A : Spec.Keccak.State) (k o : Nat) (c : List UInt8) : Prop :=
  c.length = 200 ∧ o ≤ R ∧ ∃ b j, permute b = A ∧ state c = Nat.repeat permute j b ∧ k + R = R * j + o

omit [Perm] in
theorem byte_state (c : List UInt8) {i : Nat} (h : i < 200) : byte (state c) i = (c.getD i 0).toBitVec := by
  have := at_wd c i
  rw [byte, state_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  refine BitVec.eq_of_toNat_eq ?_
  simp only [Option.map_some, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wd_lt c _), Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  exact this.symm

theorem Gives.out {R A k o c w} (h : Gives R A k o c) (hR : R ≤ 200) (l : o + w ≤ R) :
    cooked (slice c o w) = (List.range' k w).map (squeeze R A) ∧ Gives R A (k + w) (o + w) c := by
  obtain ⟨lc, -, b, j, rfl, e, hk⟩ := h
  refine ⟨List.ext_getElem (by simp [length_slice]; omega) fun t h1 h2 => ?_, lc, l, b, j, rfl, e, by omega⟩
  have ht : t < w := by simpa using h2
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by cases j <;> omega⟩
  have q : k + t = R * j + (o + t) := by rw [Nat.mul_succ] at hk; omega
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul, squeeze, q, Nat.mul_add_div (show 0 < R by omega), Nat.mul_add_mod,
    Nat.div_eq_of_lt (show o + t < R by omega), Nat.mod_eq_of_lt (show o + t < R by omega), Nat.add_zero, repeat_permute, ← e,
    byte_state c (show o + t < 200 by omega)]
  simp [cooked, slice, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show o + t < c.length by omega)]

theorem Gives.next {R A k c c'} (h : Gives R A k R c) (l : c'.length = 200) (p : state c' = permute (state c)) : Gives R A k 0 c' := by
  obtain ⟨-, -, b, j, rfl, e, hk⟩ := h
  exact ⟨l, Nat.zero_le _, b, j + 1, rfl, by rw [p, e]; rfl, by rw [Nat.mul_succ]; omega⟩

def ending (R D n : Nat) : List UInt8 := raw ((pad R (BitVec.ofNat 8 D) (List.replicate n 0)).drop n)

omit [Perm] in
theorem endings : ∀ x ∈ kinds, x.1 ≤ 200 ∧ x.1 % 8 = 0 ∧ x.2 < 128 ∧ ∀ n < x.1, (ending x.1 x.2 n).length = x.1 - n ∧ ∀ i < 200,
    (if n ≤ i then at' (ending x.1 x.2 n) (i - n) else 0) = (if i = n then x.2 else 0) ^^^ if i = x.1 - 1 then 128 else 0 := by decide +kernel

theorem Takes.ends {R D M o c} (h : Takes R M o c) (hk : (R, D) ∈ kinds) {c1}
    (e1 : c1 = splice c (8 * (o / 8)) (le 8 (wd c (o / 8) ^^^ D * 2 ^ (o % 8 * 8)))) :
    Gives R (absorb R (pad R (BitVec.ofNat 8 D) (cooked M))) 0 R (splice c1 (8 * (R / 8 - 1)) (le 8 (wd c1 (R / 8 - 1) ^^^ 9223372036854775808))) := by
  obtain ⟨lo, F, T, a, j, rfl, hF, rfl, ha, hc⟩ := h
  have lc := hc.1
  obtain ⟨h1, h2, h3, h4⟩ := endings _ hk
  obtain ⟨h4, h5⟩ := h4 _ lo
  dsimp only at h1 h2 h3 h4 h5
  have e : pad R (BitVec.ofNat 8 D) (cooked (F ++ T)) = cooked (F ++ (T ++ ending R D T.length)) := by
    have m : (F.length + T.length) % R = T.length := by rw [hF, Nat.mul_add_mod, Nat.mod_eq_of_lt lo]
    simp only [ending, pad, length_cooked, List.length_append, m, List.length_replicate, Nat.mod_eq_of_lt lo]
    split <;> simp [cooked, raw]
  have lt : D * 2 ^ (T.length % 8 * 8) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h3 (Nat.pow_le_pow_right (n := 2) (by decide) (show _ ≤ 56 by omega)) (by decide)) (by decide)
  have l1 : c1.length = 200 := by simp [e1, splice]; omega
  have add : Added c (ending R D T.length) T.length (splice c1 (8 * (R / 8 - 1)) (le 8 (wd c1 (R / 8 - 1) ^^^ 9223372036854775808))) := by
    refine ⟨by simp [splice]; omega, fun i hi => ?_⟩
    rw [at_xor (by omega) (by decide), e1, at_xor (by omega) lt, h5 i hi, Nat.xor_assoc, byte_shift (by omega),
      show 9223372036854775808 = 128 * 2 ^ (7 * 8) from rfl, byte_shift (by decide)]
    congr 2 <;> (repeat' split) <;> first | rfl | omega
  generalize splice c1 _ _ = c2 at add ⊢
  refine ⟨add.1, Nat.le_refl _, state c2, 0, ?_, rfl, by omega⟩
  rw [e, absorb_blocks (n := 1) (by omega) hF (by simp; omega), (hc.more add).state, ha, taken, List.range_one, List.foldl_cons, List.foldl_nil,
    Nat.mul_zero, slice_all rfl (by simp; omega)]
  rfl

theorem squeeze_call (hP : P.Has loops ρ γ) {al : Nat} (ho : Permutes al P X (ρ "keccak_one")) {m : Mem} {p q : Ptr} {R D o b n k : Nat} {M s : List UInt8}
    (kind : (R, D) ∈ kinds) (hn : n < 2 ^ 64) (hb : b < 2 ^ 64)
    (h0 : b = 0 ∧ k = 0 ∧ Takes R M o s ∨ b ≠ 0 ∧ Gives R (absorb R (pad R (BitVec.ofNat 8 D) (cooked M))) k o s ∧ 0 < o)
    (hz : m.Data 0 al (bytes (List.replicate 136 0))) (hp : m.room p 200 8 = true) (h1 : m.Holds p s) (hq : m.room q n 1 = true)
    (ha : p.apart 200 q n = true) :
    Call P X (ρ "squeeze_at") [.ptr p, .int R, .int o, .int D, .int b, .ptr q, .int n] m fun v m' =>
      ∃ c o' y, v = .int o' ∧ m' = (m.write q (bytes y)).write p (bytes c) ∧ (Gives R (absorb R (pad R (BitVec.ofNat 8 D) (cooked M))) (k + n) o' c ∧ 0 < o') ∧
        cooked y = (List.range' k n).map (squeeze R (absorb R (pad R (BitVec.ofNat 8 D) (cooked M)))) := by
  have ha := Ly.apart_iff.1 ha
  have ⟨r1, r2, r3, r4⟩ : 8 ≤ R ∧ R ≤ 200 ∧ R % 8 = 0 ∧ D < 128 := (by decide : ∀ x ∈ kinds, 8 ≤ x.1 ∧ x.1 ≤ 200 ∧ x.1 % 8 = 0 ∧ x.2 < 128) _ kind
  dsimp only at r1 r2 r3 r4
  have first := fun h : Takes R M o s => h.ends kind rfl
  generalize absorb R (pad R (BitVec.ofNat 8 D) (cooked M)) = A at *
  edge_enter hP
  edge
  edge_join (fun a : Nat × List UInt8 => [(2, .int a.1)]) (fun a : Nat × List UInt8 => m.write p (bytes a.2)) (fun a => Gives R A k a.1 a.2 ∧ 0 < a.1)
  · edge_split h2
    · obtain ⟨rfl, rfl, h⟩ := h0.resolve_right fun h => h.1 h2
      have ⟨lo, _, _, _, _, _, _, _, _, hs, _⟩ := h
      have em : m = m.write p (bytes s) := Ly.unwritten h1.2.symm
      conv => arg 5; rw [em]
      edge
      edge_again (R, _)
      have := first h
      simp only [← Nat.shiftLeft_eq] at this; exact this
    · have ⟨_, hg, pos⟩ := h0.resolve_left fun h => h2 h.1
      edge
      edge_again (o, s)
      exact Ly.unwritten h1.2.symm
  edge_turn ⟨o, c⟩ hc
  intro _
  have ⟨hc, pos⟩ : Gives R A k o c ∧ 0 < o := ‹_›
  have lc := hc.1
  edge
  edge_loop (fun a : Nat × List UInt8 × List UInt8 => [(2, .int a.1), (5, .ptr { q with off := q.off + a.2.2.length }), (6, .int (n - a.2.2.length))])
    (fun a : Nat × List UInt8 × List UInt8 => (m.write q (bytes a.2.2)).write p (bytes a.2.1))
    (fun a => a.2.2.length ≤ n ∧ (Gives R A (k + a.2.2.length) a.1 a.2.1 ∧ 0 < a.1) ∧ cooked a.2.2 = (List.range' k a.2.2.length).map (squeeze R A))
    (fun a => n - a.2.2.length)
  · edge_again (o, c, ([] : List UInt8))
    all_goals first | rw [bytes_nil, Mem.write_nil] | exact hc | rfl
  edge_turn ⟨o, c, y⟩ ⟨hj, ⟨hc, pos⟩, hy⟩
  have lc := hc.1
  have lo := hc.2.1
  edge
  edge_split h3
  · edge
    edge_join (fun a : Nat × List UInt8 => [(2, .int a.1)]) (fun a : Nat × List UInt8 => (m.write q (bytes y)).write p (bytes a.2))
      (fun a => a.1 < R ∧ Gives R A (k + y.length) a.1 a.2)
    · edge_split h4
      · edge calls [@ho _ _ c]
        case hz => exact data_write (n := 200) (a := 8) (data_write hz hq) (by simpa [Mem.room_iff, Mem.ok_iff] using hp)
        edge_again ((0 : Nat), _)
        exact (h4 ▸ hc).next ‹_› ‹_›
      · edge
        edge_again (o, c)
    edge_turn ⟨o, c⟩ ⟨lo, hc⟩
    intro _
    have lc := hc.1
    edge
    generalize hw : (if R - o < n - y.length then R - o else n - y.length) = w
    have : 1 ≤ w ∧ o + w ≤ R ∧ w ≤ n - y.length := by split at hw <;> omega
    have lw : (slice c o w).length = w := length_slice_le (by omega)
    have out := hc.out r2 this.2.1
    edge
    edge_again (o + w, c, y ++ slice c o w)
    · rw [List.length_append, lw, ← Nat.add_assoc]; exact out.2
    · rw [List.length_append, lw, ← List.range'_append_1, List.map_append, ← hy, ← out.1]; simp [cooked]
  · edge
    obtain rfl : y.length = n := by omega
    exact ⟨c, o, y, rfl, rfl, ⟨hc, pos⟩, hy⟩

end PQ.Sha3
