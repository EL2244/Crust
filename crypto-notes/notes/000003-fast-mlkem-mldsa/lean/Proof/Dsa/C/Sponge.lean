import Proof.Dsa.C.Pack
import Proof.Top.Words
/-! # The helpers of message_state -/
namespace PQ.Dsa.C
open NistP.Edge Spec.Keccak
variable [Perm]

def msg : Program := ⟨[("word_from", helpers.word_from), ("pad", helpers.pad), ("add_bytes", helpers.add_bytes),
  ("short_state", helpers.short_state), ("absorb", helpers.absorb), ("message_state", helpers.message_state)], []⟩

/-- Word k of a string. -/
def wd (c : List UInt8) (k : Nat) : Nat := unle (slice c (8 * k) 8)
def state (c : List UInt8) : Spec.Keccak.State := lanes (cooked c)
def taken (a : Spec.Keccak.State) (d : List UInt8) (n : Nat) : Spec.Keccak.State := (List.range n).foldl (fun a i => absorbBlock a (cooked (slice d (136 * i) 136))) a
def tail (n : Nat) : List UInt8 := if n = 135 then [159] else [31] ++ List.replicate (134 - n) 0 ++ [128]
def padded (d : List UInt8) : List UInt8 := d ++ tail d.length

/-- The routine f absorbs 1 to 12 blocks of 136 bytes into a state. -/
def Absorbing (P : Program) (X : Outside) (f : String) : Prop :=
  ∀ {m : Mem} {p q : Ptr} {n : Nat} {s d : List UInt8}, s.length = 200 → d.length = 136 * n → 1 ≤ n ∧ n ≤ 12 → m.room p 200 1 = true →
    m.Holds p s → m.Holds q d → p.apart 200 q (136 * n) = true →
    Call P X f [.ptr p, .ptr q, .int n] m fun v m' => ∃ c, c.length = 200 ∧ v = .unset ∧ m' = m.write p (bytes c) ∧ state c = taken (state s) d n

variable {P : Program} {X : Outside} {ρ : String → String} {γ : Nat → Nat}

omit [Perm] in
theorem word_ran' (hP : P.Has msg ρ γ) {m : Mem} {r : Ptr} {d : List UInt8} (hl : d.length = 8) (hd : m.Holds r d) :
    Ran P X (ρ "word_from") [.ptr r] m (.int (unle d)) m := by
  edge_enter hP
  edge

omit [Perm] in
theorem length_padded {d : List UInt8} (h : d.length < 136) : (padded d).length = 136 := by
  rw [padded, tail]; split <;> simp <;> omega

omit [Perm] in
theorem pad_ran (hP : P.Has msg ρ γ) {m : Mem} {p e : Ptr} {n : Nat} {d : List UInt8} (hn : n < 2 ^ 64) (hl : d.length = n % 136)
    (hp : m.room p 136 1 = true) (he : e.lo + n % 136 ≤ e.off ∧ e.off ≤ e.hi) (hd : m.Holds { e with off := e.off - n % 136 } d)
    (ha : p.blk ≠ e.blk) :
    Ran P X (ρ "pad") [.ptr p, .ptr e, .int n, .int 31] m .unset (m.write p (bytes (padded d))) := by
  have lt : n % 136 < 136 := Nat.mod_lt _ (by decide)
  edge_enter hP
  edge
  rw [padded, hl]
  have : ∀ k < 136, splice ([31] ++ List.replicate (136 - k - 1) 0) (135 - k)
      [UInt8.ofNat ((([31] ++ List.replicate (136 - k - 1) (0 : UInt8)).getD (135 - k) 0).toNat ||| 128)] = tail k := by decide +kernel
  rw [this _ lt]

omit [Perm] in
theorem wd_splice {c : List UInt8} {j x k : Nat} (h : 8 * j + 8 ≤ c.length) (hx : x < 2 ^ 64) :
    wd (splice c (8 * j) (le 8 x)) k = if k = j then x else wd c k := by
  have l : (le 8 x).length = 8 := by simp [le]
  split
  · rename_i e; subst e
    rw [wd, slice_splice_in (by omega) (by omega) (by omega), Nat.sub_self, slice_all rfl l.symm, unle_le]; exact Nat.mod_eq_of_lt hx
  · rw [wd, slice_splice_apart (by omega) (by omega), wd]

omit [Perm] in
theorem wd_lt (c : List UInt8) (k : Nat) : wd c k < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (unle_lt _) (Nat.pow_le_pow_right (by decide) (show _ ≤ 8 by rw [length_slice]; omega))

omit [Perm] in
theorem wd_far {c : List UInt8} {k : Nat} (h : c.length ≤ 8 * k) : wd c k = 0 := by
  rw [wd, slice, List.drop_of_length_le h]; rfl

omit [Perm] in
theorem add_call (hP : P.Has msg ρ γ) {m : Mem} {p q : Ptr} {s b : List UInt8} (hs : s.length = 200) (hb : b.length = 136)
    (hp : m.room p 200 8 = true) (hd : m.Holds p s) (hq : m.Holds q b) (ha : p.blk ≠ q.blk) :
    Call P X (ρ "add_bytes") [.ptr p, .int 0, .ptr q, .int 136] m fun v m' => ∃ c, c.length = 200 ∧ v = .unset ∧ m' = m.write p (bytes c) ∧
      ∀ k < 25, wd c k = wd s k ^^^ wd b k := by
  edge_enter hP
  edge
  edge_exit
  edge
  edge_loop (fun a : Nat × List UInt8 => [(1, .int (8 * a.1)), (2, .ptr { q with off := q.off + 8 * a.1 }), (3, .int (136 - 8 * a.1))])
    (fun a : Nat × List UInt8 => m.write p (bytes a.2))
    (fun a => a.1 ≤ 17 ∧ a.2.length = 200 ∧ ∀ k < 25, wd a.2 k = if k < a.1 then wd s k ^^^ wd b k else wd s k) (fun a => 17 - a.1)
  · edge_again ((0 : Nat), s)
    · exact Ly.unwritten hd.2.symm
    · simp
  edge_turn ⟨j, c⟩ ⟨hj, lc, hc⟩
  edge
  edge_split h0
  · edge calls [word_ran' hP]
    edge_again (j + 1, splice c (8 * j) (le 8 (wd c j ^^^ wd b j)))
    · rw [show 8 * j / 8 = j by omega]; rfl
    · intro k hk
      rw [wd_splice (by omega) (Nat.xor_lt_two_pow (wd_lt ..) (wd_lt ..)), hc k hk, hc j (by omega)]
      by_cases e : k = j
      · simp [e]
      · simp [e, show k < j + 1 ↔ k < j by omega]
  · edge
    edge_exit
    edge
    refine ⟨c, lc, rfl, rfl, fun k hk => ?_⟩
    rw [hc k hk]; split
    · rfl
    · rw [wd_far (c := b) (by omega), Nat.xor_zero]

omit [Perm] in
theorem short_call (hP : P.Has msg ρ γ) {m : Mem} {p q : Ptr} {n : Nat} {d : List UInt8} (hn : n < 136) (hl : d.length = n)
    (hp : m.room p 200 8 = true) (hd : m.Holds q d) :
    Call P X (ρ "short_state") [.ptr p, .ptr q, .int n] m fun v m' => ∃ c, c.length = 200 ∧ v = .unset ∧ m' = m.write p (bytes c) ∧
      ∀ k < 25, wd c k = wd (padded d) k := by
  have lp := length_padded (d := d) (by omega)
  have e : n % 136 = n := Nat.mod_eq_of_lt hn
  edge_enter hP
  edge calls [pad_ran hP (d := d)]
  edge_loop (fun c : Nat × List UInt8 => [(4, .int c.1)]) (fun c : Nat × List UInt8 => Array.push (m.write p (bytes c.2)) ⟨(bytes (padded d)).toArray, true, 1, none, 0⟩)
    (fun c => c.1 ≤ 25 ∧ c.2.length = 8 * c.1 ∧ ∀ k < c.1, wd c.2 k = wd (padded d) k) (fun c => 25 - c.1)
  · edge_again ((0 : Nat), ([] : List UInt8))
    · rw [bytes_nil, Mem.write_nil]
    · simp
  edge_turn ⟨j, c⟩ ⟨hj, lc, hc⟩
  edge
  edge_split h0
  · have more (x : Nat) (hx : x = wd (padded d) j) : ∀ k < j + 1, wd (c ++ le 8 x) k = wd (padded d) k := fun k hk => by
      have l : (le 8 x).length = 8 := by simp [le]
      by_cases e : k = j
      · rw [e, wd, slice_right (by omega), lc, Nat.sub_self, slice_all rfl l.symm, unle_le, hx]; exact Nat.mod_eq_of_lt (wd_lt ..)
      · rw [wd, slice_left (by omega), ← hc k (by omega), wd]
    edge
    edge_split h1
    · edge calls [word_ran' hP]
      edge_again (j + 1, c ++ le 8 (wd (padded d) j))
      all_goals first | exact more _ rfl | rfl
    · edge
      edge_again (j + 1, c ++ le 8 0)
      all_goals first | exact more _ (wd_far (by omega)).symm | rfl
  · edge
    exact ⟨c, by omega, rfl, rfl, fun k hk => hc k (by omega)⟩

theorem taken_add (a : Spec.Keccak.State) (d : List UInt8) (n k : Nat) :
    taken a d (n + k) = taken (taken a d n) (slice d (136 * n) (136 * k)) k := by
  rw [taken, List.range_add, List.foldl_append, List.foldl_map]
  refine Math.Dsa.foldl_same _ _ fun a i hi => ?_
  have := List.mem_range.1 hi
  rw [slice_slice (by omega), Nat.mul_add]

theorem absorb_call (hP : P.Has msg ρ γ) (hk : Absorbing P X (ρ "fastpq_keccak_one136")) {m : Mem} {p q : Ptr} {n : Nat} {s d : List UInt8}
    (hs : s.length = 200) (hl : d.length = 136 * n) (hn : 136 * n < 2 ^ 64) (hp : m.room p 200 1 = true) (hd : m.Holds p s) (hq : m.Holds q d)
    (ha : p.apart 200 q (136 * n) = true) :
    Call P X (ρ "absorb") [.ptr p, .ptr q, .int n] m fun v m' => ∃ c, c.length = 200 ∧ v = .unset ∧ m' = m.write p (bytes c) ∧
      state c = taken (state s) d n := by
  have ha := Ly.apart_iff.1 ha
  edge_enter hP
  edge
  edge_loop (fun a : Nat × List UInt8 => [(1, .ptr { q with off := q.off + 136 * a.1 }), (2, .int (n - a.1))])
    (fun a : Nat × List UInt8 => m.write p (bytes a.2))
    (fun a => a.1 ≤ n ∧ a.2.length = 200 ∧ state a.2 = taken (state s) d a.1) (fun a => n - a.1)
  · edge_again ((0 : Nat), s)
    · exact Ly.unwritten hd.2.symm
    · rfl
  edge_turn ⟨j, c⟩ ⟨hj, lc, hc⟩
  edge
  edge_split h0
  · edge
    generalize hw : (if n - j < 12 then n - j else 12) = w
    have : 1 ≤ w ∧ w ≤ 12 ∧ w ≤ n - j := by split at hw <;> omega
    edge calls [@hk _ _ _ w c (slice d (136 * j) (136 * w))]
    edge_again (j + w, _)
    rwa [taken_add, ← hc]
  · edge
    exact ⟨c, lc, rfl, rfl, by rw [hc, show j = n by omega]⟩

omit [Perm] in
theorem state_eq (c : List UInt8) : state c = (List.range 25).map fun k => BitVec.ofNat 64 (wd c k) :=
  List.map_congr_left fun k _ => by rw [wd, ← raw_cooked c, ← little_part, raw_cooked]; rfl

omit [Perm] in
theorem state_xor {c s b : List UInt8} (h : ∀ k < 25, wd c k = wd s k ^^^ wd b k) : state c = List.zipWith (· ^^^ ·) (state s) (state b) := by
  rw [state_eq, state_eq, state_eq, List.zipWith_map, List.zipWith_self]
  exact List.map_congr_left fun k hk => by rw [h k (List.mem_range.1 hk), BitVec.ofNat_xor]

omit [Perm] in
theorem state_zero : state (.replicate 200 0) = zero := by decide +kernel

theorem sponge_eq (M : List UInt8) : absorb 136 (pad 136 0x1f (cooked M)) =
    permute (List.zipWith (· ^^^ ·) (taken zero M (M.length / 136)) (state (padded (M.drop (136 * (M.length / 136)))))) := by
  have div := Nat.div_add_mod M.length 136
  have lt := Nat.mod_lt M.length (show 0 < 136 by decide)
  have e : pad 136 0x1f (cooked M) = cooked (M ++ tail (M.length % 136)) := by
    rw [pad, tail, length_cooked]
    by_cases z : M.length % 136 = 135
    · rw [ite_eq_left (by omega), ite_eq_left z]; simp [cooked]
    · rw [ite_eq_right (by omega), ite_eq_right z, show 136 - 1 - M.length % 136 - 1 = 134 - M.length % 136 by omega]; simp [cooked]
  have l : (tail (M.length % 136)).length = 136 - M.length % 136 := by rw [tail]; split <;> simp <;> omega
  have part (l : List UInt8) (o : Nat) : ((cooked l).drop o).take 136 = cooked (slice l o 136) := by simp [cooked, slice, List.map_take, List.map_drop]
  rw [e, absorb, length_cooked, List.length_append, l, show (M.length + (136 - M.length % 136)) / 136 = M.length / 136 + 1 by omega,
    List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, absorbBlock, part, taken]
  congr 2
  · refine Math.Dsa.foldl_same _ _ fun a i hi => ?_
    have := List.mem_range.1 hi
    rw [part, slice_left (by omega)]
  · rw [state, padded, List.length_drop, show M.length - 136 * (M.length / 136) = M.length % 136 by omega, slice,
      List.drop_append_of_le_length (by omega), List.take_of_length_le (by simp; omega)]

end PQ.Dsa.C
