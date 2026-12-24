import Proof.Dsa.C.Base
/-! # unpack_hints -/
namespace PQ.Dsa.C
open NistP.Edge Math.Dsa

def inner (y : Nat → Nat) (first m index : Nat) : Option Nat :=
  if index > first ∧ y (index - 1) ≥ y index then none else some (m ||| 2 ^ y index)

def outer (y : Nat → Nat) (ω : Nat) (s : List Nat × Nat) (i : Nat) : Option (List Nat × Nat) :=
  if y (ω + i) < s.2 ∨ y (ω + i) > ω then none else
    ((List.range' s.2 (y (ω + i) - s.2)).foldlM (inner y s.2) 0).bind fun m => some (s.1 ++ [m], y (ω + i))

def whole (y : Nat → Nat) (k ω : Nat) : Option (List Nat) :=
  ((List.range k).foldlM (outer y ω) ([], 0)).bind fun s =>
    if (List.range' s.2 (ω - s.2)).any fun i => y i ≠ 0 then none else some s.1

theorem whole_eq (k ω : Nat) (b : Bytes) : unpackHints k ω b = whole (fun i => (b.getD i 0).toNat) k ω := by
  unfold unpackHints whole
  simp only [Option.bind_eq_bind, Option.pure_def]
  congr 2

theorem fold_next {σ : Type} {f : σ → Nat → Option σ} {s0 s : σ} {a n : Nat} (h : (List.range' a n).foldlM f s0 = some s) :
    (List.range' a (n + 1)).foldlM f s0 = f s (a + n) := by
  rw [List.range'_concat, List.foldlM_append, h]; simp

theorem fold_stop {σ : Type} {f : σ → Nat → Option σ} {s0 : σ} {a n n' : Nat} (h : (List.range' a n).foldlM f s0 = none) (le : n ≤ n') :
    (List.range' a n').foldlM f s0 = none := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [← List.range'_append_1, List.foldlM_append, h]; rfl

/-- The bytes hold the bit masks, followed by zeros. -/
def Bits (k : Nat) (c : List UInt8) (ms : List Nat) : Prop :=
  c.length = 32 * k ∧ ∀ j < k, unle (slice c (32 * j) 32) = ms.getD j 0

theorem Bits.set {k c ms m b} (h : Bits k c (ms ++ [m])) (_ : ms.length < k) (hb : b < 256) :
    Bits k (c.set (32 * ms.length + b / 8) (UInt8.ofNat ((c.getD (32 * ms.length + b / 8) 0).toNat ||| 1 <<< (b % 8)))) (ms ++ [m ||| 2 ^ b]) := by
  refine ⟨by simp [h.1], fun j hj => Nat.eq_of_testBit_eq fun t => ?_⟩
  have old := congrArg (·.testBit t) (h.2 j hj)
  have sl (c : List UInt8) : (slice c (32 * j) 32).getD (t / 8) 0 = if t / 8 < 32 then c.getD (32 * j + t / 8) 0 else 0 := by
    simp only [slice, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]; split <;> rfl
  have l := h.1
  simp only [testBit_unle, sl] at old ⊢
  have new : ((ms ++ [m ||| 2 ^ b]).getD j 0).testBit t = (((ms ++ [m]).getD j 0).testBit t || decide (j = ms.length ∧ t = b)) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    by_cases a : j < ms.length
    · simp [a, Nat.ne_of_lt a]
    · by_cases e : j = ms.length
      · subst e; simp [Nat.testBit_two_pow, eq_comm]
      · simp [a, e, List.getElem?_eq_none (show [m].length ≤ j - ms.length by simp; omega),
          List.getElem?_eq_none (show [m ||| 2 ^ b].length ≤ j - ms.length by simp; omega)]
  rw [new, ← old]
  by_cases a : t / 8 < 32
  · rw [ite_eq_left a, ite_eq_left a, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases e : 32 * ms.length + b / 8 = 32 * j + t / 8
    · rw [ite_eq_left e, ite_eq_left (by omega), Option.getD_some, UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_or, e,
        decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and, Nat.one_shiftLeft, Nat.testBit_two_pow]
      congr 1; rw [decide_eq_decide]; omega
    · rw [ite_eq_right e, ← List.getD_eq_getElem?_getD, decide_eq_false (by omega), Bool.or_false]
  · rw [ite_eq_right a, ite_eq_right a, decide_eq_false (by omega), Bool.or_false]

theorem Bits.more {k c ms} (h : Bits k c ms) : Bits k c (ms ++ [0]) := ⟨h.1, fun j hj => by
  rw [h.2 j hj]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]; cases j - ms.length <;> rfl⟩

theorem Bits.zero (k : Nat) : Bits k (.replicate (32 * k) 0) [] := ⟨by simp, fun j hj => by
  rw [slice_replicate (by omega)]; rfl⟩

theorem unpack_call {P X} (hP : Program.Extends P plain) {m : Mem} {p r : Ptr} {k ω : Nat} {d : List UInt8} (hk : k ≤ 8) (hω : ω ≤ 255)
    (hp : m.room p (32 * k) 1 = true) (hd : m.Holds r d) (hl : d.length = ω + k) (ha : p.apart (32 * k) r (ω + k) = true) :
    Call P X "unpack_hints" [.ptr p, .ptr r, .int k, .int ω] m fun v m' => ∃ c x, c.length = 32 * k ∧ v = .int x ∧
      m' = m.write p (bytes c) ∧ match whole (fun i => (d.getD i 0).toNat) k ω with
        | none => x = 0
        | some ms => x = 1 ∧ Bits k c ms := by
  have ha := Ly.apart_iff.1 ha
  generalize hy : (fun i => (d.getD i 0).toNat) = y
  have ey : ∀ i, (d.getD i 0).toNat = y i := fun i => congrFun hy i
  have lt : ∀ i, y i < 256 := fun i => ey i ▸ (d.getD i 0).toNat_lt
  edge_enter hP
  edge
  edge_loop (fun a : Nat × List Nat × List UInt8 => [(4, .int a.1), (5, .int a.2.1.length)])
    (fun a : Nat × List Nat × List UInt8 => m.write p (bytes a.2.2))
    (fun a => a.2.1.length ≤ k ∧ a.1 ≤ ω ∧ Bits k a.2.2 a.2.1 ∧ (List.range' 0 a.2.1.length).foldlM (outer y ω) ([], 0) = some (a.2.1, a.1))
    (fun a => k - a.2.1.length)
  · edge_again ((0 : Nat), ([] : List Nat), List.replicate (32 * k) (0 : UInt8))
    exacts [Bits.zero k, rfl]
  edge_turn ⟨n, ms, c⟩ ⟨hi, hn, hb, hf⟩
  have len := hb.1
  edge
  edge_split h0
  · have l1 := lt (ω + ms.length)
    have nx := fold_next hf
    rw [Nat.zero_add] at nx
    have stop (h : outer y ω (ms, n) ms.length = none) : whole y k ω = none := by
      rw [whole, List.range_eq_range', fold_stop (nx.trans h) (by omega)]; rfl
    edge [ey]
    edge_split h1
    · edge
      exact ⟨c, 0, len, rfl, rfl, by rw [stop (ite_eq_left h1)]⟩
    edge
    edge_loop (fun a : Nat × Nat × List UInt8 => [(4, .int a.1)]) (fun a : Nat × Nat × List UInt8 => m.write p (bytes a.2.2))
      (fun a => n ≤ a.1 ∧ a.1 ≤ y (ω + ms.length) ∧ Bits k a.2.2 (ms ++ [a.2.1]) ∧ (List.range' n (a.1 - n)).foldlM (inner y n) 0 = some a.2.1)
      (fun a => 256 - a.1)
    · edge_again (n, (0 : Nat), c)
      all_goals first | exact hb.more | simp
    edge_turn ⟨t, u, c⟩ ⟨h2, h3, hb, hu⟩
    have len := hb.1
    have l2 := lt t
    have l3 := lt (t - 1)
    have nu := fold_next hu
    rw [show n + (t - n) = t by omega, show t - n + 1 = t + 1 - n by omega] at nu
    edge [ey]
    edge_split h4
    · have l4 := (c.getD (32 * ms.length + y t / 8) 0).toNat_lt
      have l5 : 1 <<< (y t % 8) < 256 := by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) (show _ < 8 by omega)
      edge [ey]
      edge_split h5
      · edge
        refine ⟨c, 0, len, rfl, rfl, ?_⟩
        rw [stop (by rw [outer, ite_eq_right h1, fold_stop (nu.trans (ite_eq_left h5)) (by omega)]; rfl)]
      · have sb := hb.set h0 l2
        edge [ey]
        edge_again (t + 1, u ||| 2 ^ y t, c.set (32 * ms.length + y t / 8) (UInt8.ofNat ((c.getD (32 * ms.length + y t / 8) 0).toNat ||| 1 <<< (y t % 8))))
        all_goals first | exact sb | exact nu.trans (ite_eq_right h5) | exact splice_one (by omega)
    · edge
      edge_again (t, ms ++ [u], c)
      rw [List.length_append, List.length_singleton, nx, outer, ite_eq_right h1, show y (ω + ms.length) = t by omega, hu]; rfl
  · rw [show ms.length = k by omega, ← List.range_eq_range'] at hf
    edge
    edge_loop (fun t : Nat => [(4, .int t)]) _ (fun t => n ≤ t ∧ t ≤ ω ∧ ∀ i, n ≤ i → i < t → y i = 0) (fun t => ω - t)
    · edge_again n
      all_goals omega
    edge_turn t ⟨h2, h3, hz⟩
    edge
    edge_split h4
    · edge [ey]
      edge_split h5
      · edge
        refine ⟨c, 0, len, rfl, rfl, ?_⟩
        rw [whole, hf, Option.bind_some, ite_eq_left (List.any_eq_true.2 ⟨t, List.mem_range'_1.2 (by omega), by simpa using h5⟩)]
      · edge
        edge_again (t + 1)
        intro i a b
        by_cases e : i = t
        · subst e; simpa using h5
        · exact hz i a (by omega)
    · edge
      refine ⟨c, 1, len, rfl, rfl, ?_⟩
      rw [whole, hf, Option.bind_some, ite_eq_right]
      · exact ⟨rfl, hb⟩
      · rw [List.any_eq_true]; rintro ⟨i, hi, e⟩
        have := List.mem_range'_1.1 hi
        simp [hz i (by omega) (by omega)] at e

theorem unpack_serves {P X Λ} (hP : Program.Extends P plain) {T s k ω} (hk : k ≤ 8) (hω : ω ≤ 255) (g : Sig)
    (like : Like (unpackHintsC T s k ω).sig g) : 
    Serves P X Λ "unpack_hints" { unpackHintsC T s k ω with sig := g } ∧ Steady P X Λ "unpack_hints" { unpackHintsC T s k ω with sig := g } :=
  steady (cs := [k, ω]) (status := true) hP (like_params like (by simp [unpackHintsC, sig, Param.output, Param.input, Param.free])) like.1 (fun _ => rfl) fun m p r i hp _ hd hl ha _ => by
    obtain ⟨_, _, run, c, x, len, rfl, rfl, h⟩ := unpack_call (X := nowhere) (.refl _) hk hω hp hd (by simp [hl]) ha
    simp only [raw_getD, ← whole_eq] at h
    have hx : x < 2 ^ 64 := by split at h <;> omega
    refine ⟨cooked c, x, by simp [len], hx, by rw [raw_cooked]; exact run, ?_⟩
    simp only [unpackHintsC, List.getElem!_cons_zero, List.getElem!_cons_succ, ite_true, little_word hx]
    split <;> rename_i e <;> rw [e] at h
    · exact h
    · refine ⟨h.1, List.ext_getElem (by simp [masks, (unpackHints_shape e).1]) fun j h1 h2 => ?_⟩
      have := h.2.2 j (by simpa [masks] using h1)
      simp only [masks, List.getElem_map, List.getElem_range, little_part, raw_cooked, this]
      simp [h2]

end PQ.Dsa.C
