import NistP.Small.Extra.Given
/-! # A group of claims: ranges, keys and scalars -/
namespace NistP.Small.Batch
open Classical NistP.SmallBase Expect Expect.Batch Finset
open NistP.SmallBase.Trace (real RTree)
variable [Routines] {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ} {c : Case} {x : ℕ → ℕ} {z : ℕ → Bytes}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R
set_option exponentiation.threshold 600

omit [Routines] in
theorem keyOf_lt (c : Case) (i : ℕ) : c.keyOf i < c.keys := by
  have h : ∀ (l : List ℕ) a, a ≤ l.foldl max a ∧ ∀ y ∈ l, y ≤ l.foldl max a := fun l => by
    induction l with
    | nil => simp
    | cons b l ih => exact fun a => ⟨(le_max_left ..).trans (ih _).1, List.forall_mem_cons.2 ⟨(le_max_right ..).trans (ih _).1, (ih _).2⟩⟩
  rw [Case.keyOf, Case.keys, List.getD_eq_getElem?_getD]
  cases e : c.key[i]? with
  | none => simp
  | some y => exact Nat.lt_succ_of_le ((h _ 0).2 y (List.mem_of_getElem? e))

omit [Routines] in
theorem byte_at {n a b : ℕ} (hb : b < n) (d : List ℕ) : (shown (beBytes n a)).getD (n - 1 - b) d = [a / 256 ^ b % 256] := by
  rw [← beBytes_values, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, show n - 1 - (n - 1 - b) = b by omega]

variable (k : K.Of C R) (g : Given C ι c x z)
include k g

omit k in
theorem sourced (i) : ∀ q < 6, Num C ι (c.source i q) (x (c.source i q)) := fun q hq => by
  by_cases h : i < c.count
  · exact g.claims i h q hq
  · rw [Case.source, if_neg h]; exact g.spares _ (by omega) q hq (by omega)

omit k in
theorem read_source (i) (l : List (ℕ × List ℕ)) (hl : ∀ j < 6, l.lookup (100 + j) = none) (p q : ℕ → List ℕ) :
    Read C (laid l fun h => if h < 1000 then ι (c.source i (h - 100)) else if h < 2000 then p (h - 1000) else q (h - 2000)) 6 fun q => x (c.source i q) := fun j hj => by
  rw [laid, hl j hj, Option.getD_none, if_pos (by omega), Nat.add_sub_cancel_left]; exact sourced g i j hj

theorem ranging_real (i) : vals (ranging (S) K c i) = [[if Ranged C c x i then 0 else 1], [x (c.source i 0) + 1], [x (c.source i 1) + 1]] ∧ Fine C R (needs (ranging (S) K c i)) := by
  refine ran (ι := laid [] fun h => if h < 1000 then ι (c.source i (h - 100)) else if h < 2000 then [0] else [0]) k 0 (Q := (· = _)) (fun r s => (s _ (by rcases g.curve with h | h <;> omega) (read_source g i [] (fun _ _ => rfl) (fun _ => [0]) fun _ => [0])).trans ?_) nofun
  congr

omit g k in
theorem apart_zero {a b c d : ℕ} (ha : a < 2 ^ 576) (hb : b < 2 ^ 576) (hc : c < 2 ^ 576) (hd : d < 2 ^ 576) (z : apartWord a b c d = 0) : a = b ∧ c = d := by
  have xo (a b : ℕ) : a ^^^ b = 0 ↔ a = b := ⟨fun h => by simpa [Nat.xor_assoc] using congrArg (· ^^^ b) h, fun h => h ▸ Nat.xor_self a⟩
  have all (a b : ℕ) : ∀ n, (∀ i < n, a / 2 ^ (64 * i) % 2 ^ 64 = b / 2 ^ (64 * i) % 2 ^ 64) → a % 2 ^ (64 * n) = b % 2 ^ (64 * n) := fun n => by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih => intro h; rw [Nat.mul_succ, pow_add, Nat.mod_mul, Nat.mod_mul, ih fun i hi => h i (by omega), h n (by omega)]
  simp only [apartWord, List.range, List.range.loop, List.foldl, Nat.or_eq_zero_iff, xo] at z
  have e1 := all a b 9 fun i hi => by interval_cases i <;> tauto
  have e2 := all c d 9 fun i hi => by interval_cases i <;> tauto
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e1
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd] at e2
  exact ⟨e1, e2⟩

theorem sorted_real {go : RTree (List ℕ)} {Q : List (List ℕ) → Prop} (bad : (∃ i < c.count, ¬ Ranged C c x i) → Q [[1]]) (h : (∀ i < c.count, Ranged C c x i) → ∃ r, go.Holds (D) r ∧ Q r) :
    ∃ r, (sorted (S) K c go 0 c.count).Holds (D) r ∧ Q r := by
  suffices H : ∀ n i, i + n = c.count → (∀ j < i, Ranged C c x j) → ∃ r, (sorted (S) K c go i n).Holds (D) r ∧ Q r from H _ 0 (zero_add _) nofun
  intro n
  induction n with
  | zero => exact fun i e a => h (e ▸ a)
  | succ n ih =>
    intro i e a
    obtain ⟨v, N⟩ := ranging_real k g i
    rw [sorted, v]
    by_cases ok : Ranged C c x i
    · obtain ⟨r, t, q⟩ := ih (i + 1) (by omega) fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (a j) (· ▸ ok)
      refine ⟨r, ⟨N, 0, by rw [if_pos ok]; rfl, (if_neg (by simp)).mpr ?_⟩, q⟩
      have all : ∀ j ∈ List.range' 1 (c.keyOf i - 1), j < c.keyOf i ∧ j ≠ 0 := fun j hj => by have := List.mem_range'_1.1 hj; omega
      generalize List.range' 1 (c.keyOf i - 1) = l at all
      induction l with
      | nil =>
        rw [List.foldr_nil]
        dsimp only
        split
        · exact t
        have hi : i < c.count := by omega
        have m : c.keyOf i ∈ c.key := by rw [Case.keyOf, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
        have lt : c.key.idxOf (c.keyOf i) < c.count := List.idxOf_lt_length_of_mem m
        have same (q) (hq : q < 2) : c.source (c.key.idxOf (c.keyOf i)) q = c.source i q := by
          rw [Case.source, Case.source, if_pos lt, if_pos hi, if_pos hq, if_pos hq, Case.keyOf, List.getD_eq_getElem _ _ lt, List.getElem_idxOf lt]
        rw [(ranging_real k g _).1, same 0 (by decide), same 1 (by decide)]
        exact ⟨nofun, _, rfl, (if_neg (not_not.2 (by simp [apartWord, List.range, List.range.loop]))).mpr t⟩
      | cons j l ihl =>
        obtain ⟨b, all⟩ := List.forall_mem_cons.1 all
        rw [List.foldr_cons]; dsimp only; rw [(ranging_real k g _).1]
        have lt : c.key.idxOf j < c.count := List.idxOf_lt_length_of_mem (g.keys.2 j (b.1.trans (keyOf_lt c i)) b.2)
        have low (t q) (ht : t < c.count) (hq : q < 6) : x (c.source t q) + 1 < 2 ^ 576 := by
          obtain ⟨y, -, l, e⟩ := g.claims t ht q hq
          have := beNat_lt y
          rcases g.curve with h | h <;> rw [l, h.2] at this <;> omega
        exact ⟨nofun, _, rfl, (if_pos fun z => g.apart i (by omega) j b.1 b.2 fun q hq => by
          have := apart_zero (low _ 0 lt (by decide)) (low i 0 (by omega) (by decide)) (low _ 1 lt (by decide)) (low i 1 (by omega) (by decide)) z
          interval_cases q <;> omega).mpr (ihl all)⟩
    · exact ⟨_, ⟨N, 1, by rw [if_neg ok]; rfl, (if_pos (by simp)).mpr (status_holds 1)⟩, bad ⟨i, by omega, ok⟩⟩

theorem halves_real (ok : ∀ i < c.count, Ranged C c x i) : Fine C R (Batch.halves (S) K c).1 ∧ ∃ half : ℕ → ℕ, (∀ j, nth (S) (Batch.halves (S) K c).2 j = [half j] ∧ half j < C.n) ∧
    ∀ q, 2 * (half q : C.S) = (if q = 0 then 1 - 2 * 2 ^ (8 * C.bytes) + ∑ i ∈ range (7 * (c.all - c.rows)), (weightOf K c z i : C.S) * x (c.source i 4) else 0) -
      ∑ i ∈ range (7 * (c.all - c.rows)) with c.keyOf i = q, (weightOf K c z i : C.S) * x (c.source i 5) := by
  have n0 := C.n_prime.pos
  have odd := n_odd (C := C)
  have two : 2 * (((C.n + 1) / 2 : ℕ) : C.S) = 1 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, show 2 * ((C.n + 1) / 2) = C.n + 1 by omega, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  have sp (i) (h : ¬ i < c.count) : x (c.source i 4) < C.n ∧ x (c.source i 5) = 0 := by
    have := g.spare (i % 7 + 1) (by omega) (by omega)
    simp only [Case.source, if_neg h, show ∀ v, 4000 + 6 * v + 4 = 4004 + 6 * v by omega, show ∀ v, 4000 + 6 * v + 5 = 4005 + 6 * v by omega]
    exact ⟨this.1, this.2.1⟩
  have set' {l : List (List ℕ)} {half : ℕ → ℕ} (h : ∀ j, nth (S) l j = [half j] ∧ half j < C.n) {j a} (hj : j < l.length) (ha : a < C.n) (i) :
      nth (S) (l.set j [a]) i = [Function.update half j a i] ∧ Function.update half j a i < C.n := by
    by_cases e : i = j
    · subst e; simp [nth, hj, ha]
    · rw [Function.update_of_ne e, ← (h i).1]; exact ⟨by simp [nth, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)], (h i).2⟩
  have inv (n) : let s := (List.range n).foldl (weighClaim (S) K c) ([], .replicate c.keys ((S).num 0), (S).num 0)
      Fine C R s.1 ∧ s.2.1.length = c.keys ∧ ∃ (half : ℕ → ℕ) (t : ℕ), (∀ j, nth (S) s.2.1 j = [half j] ∧ half j < C.n) ∧ s.2.2 = [t] ∧ t < C.n ∧
        2 * (t : C.S) = -∑ i ∈ range n, (weightOf K c z i : C.S) * x (c.source i 4) ∧ ∀ q, 2 * (half q : C.S) = -∑ i ∈ range n with c.keyOf i = q, (weightOf K c z i : C.S) * x (c.source i 5) := by
    induction n with
    | zero => exact ⟨nofun, by simp, fun _ => 0, 0, fun j => ⟨by simp only [List.range_zero, List.foldl_nil, nth, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl, n0⟩, rfl, n0, by simp, by simp⟩
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      generalize (List.range n).foldl _ _ = s at ih
      obtain ⟨N, l, half, t, h, e, lt, e1, e2⟩ := ih
      obtain ⟨y, ey, ly, vy⟩ : ∃ y : Bytes, ι (c.random n) = values y ∧ 16 ≤ y.length ∧ beNat (y.take 16) = drawn c z n := by
        rw [Case.random, drawn]
        split <;> rename_i hn
        · exact ⟨_, (g.random n hn).1, (g.random n hn).2.ge, by rw [List.take_of_length_le (g.random n hn).2.le]⟩
        · exact g.blank
      have rn : x (c.source n 4) < C.n ∧ x (c.source n 5) < C.n := if hn : n < c.count then (ok n hn).2 else ⟨(sp n hn).1, (sp n hn).2 ▸ n0⟩
      obtain ⟨⟨a, b, ha, hb, ea, eb, v⟩, M⟩ := ran (ι := laid [(1, ι (c.random n)), (11, nth (S) s.2.1 (c.keyOf n)), (12, s.2.2), (13, [weight0 K]), (14, [weight1 K])]
          fun h => if h < 1000 then ι (c.source n (h - 100)) else if h < 2000 then [0] else [0]) k 1
        (Q := fun r => ∃ a b, a < C.n ∧ b < C.n ∧ 2 * (a : C.S) = 2 * half (c.keyOf n) - weightOf K c z n * x (c.source n 5) ∧ 2 * (b : C.S) = 2 * t - weightOf K c z n * x (c.source n 4) ∧ r = [[0], [a], [b]])
        (fun r s => by
          rw [weightOf, ← vy]
          refine s _ y _ t (weight1 K) 0 (2 * strip K) (by unfold strip stripOf; split <;> decide) (read_source g n _ (fun j hj => by interval_cases j <;> rfl) (fun _ => [0]) fun _ => [0]) rn.1 rn.2 ey ly (h _).1 e (h _).2 lt
            (by rw [← k.n]; rfl) rfl ⟨k.n ▸ Nat.mod_lt _ (k.n ▸ n0), ?_⟩
          rw [weight1, k.n, ZMod.natCast_mod, Nat.cast_mul, pow_zero, one_mul, mul_left_comm, two, mul_one]) (by simp)
      simp only [List.foldl_cons, List.foldl_nil, weighClaim]
      erw [v]
      refine ⟨List.forall_mem_append.2 ⟨N, M⟩, (List.length_set ..).trans l, _, b, set' h (l ▸ keyOf_lt c n) ha, rfl, hb, by rw [eb, e1, sum_range_succ]; ring, fun q => ?_⟩
      rw [range_add_one, filter_insert]
      split <;> rename_i c'
      · rw [← c', Function.update_self, sum_insert (by simp), ea, e2]; ring
      · rw [Function.update_of_ne (Ne.symm c'), e2]
  obtain ⟨N, l, half, t, h, e, lt, e1, e2⟩ := inv (7 * (c.all - c.rows))
  have sm := k.small.1
  have gl : goal K < C.n := k.n ▸ Nat.mod_lt _ (k.n ▸ n0)
  have a : f (S) "add" [f (S) "sub" [[C.n], [t]], [goal K]] = [C.n - t + goal K] := by
    rw [show f (S) "sub" [[C.n], [t]] = [(C.n + (2 ^ 576 - t)) % 2 ^ 576] from rfl, show C.n + (2 ^ 576 - t) = C.n - t + 2 ^ 576 by omega, Nat.add_mod_right, add_real,
      Nat.mod_eq_of_lt (a := C.n - t) (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold Batch.halves
  dsimp only
  generalize List.foldl (weighClaim (S) K c) _ _ = s at N l h e ⊢
  simp only [e, num_real, k.n, a, reduce_real]
  refine ⟨List.forall_mem_append.2 ⟨N, List.forall_mem_singleton.2 (show _ < _ by omega)⟩, _, set' h (by rw [l]; exact Nat.succ_pos _) (Nat.mod_lt _ n0), fun q => ?_⟩
  split <;> rename_i c'
  · subst c'
    rw [Function.update_self, sum_eq_zero (s := filter _ _) fun i hi => by rw [(sp i fun hn => (g.keys.1 i hn).ne' (mem_filter.1 hi).2).2]; simp, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub lt.le,
      goal, k.n, k.size, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.mod_lt _ n0).le, ZMod.natCast_mod, ZMod.natCast_self]
    push_cast
    linear_combination two - e1
  · rw [Function.update_of_ne c', e2, zero_sub]

theorem signs_real {h : List (List ℕ)} {half : ℕ → ℕ} (hh : ∀ j, nth (S) h j = [half j] ∧ half j < C.n) : Fine C R ((stowed (S) K c h).flatMap needs) ∧
    ∀ q, ∀ b < C.bytes, signByte (S) K c (stowed (S) K c h) q b = [bitsOf K c z half q / 256 ^ b % 256] := by
  have sm := k.small.1
  have sh : shift K < 2 ^ 528 := by
    have : 2 ^ (8 * K.size) ≤ 2 ^ 528 := Nat.pow_le_pow_right (by decide) (by rw [k.size]; rcases g.curve with h | h <;> omega)
    rw [shift]; omega
  have one (j) := ran (ι := laid [(10, nth (S) h j), (11, [shift K])] fun h => if h < 1000 then [0] else if h < 2000 then [0] else [0]) k 11
    (Q := (· = [0] :: shown (beBytes C.bytes (half j + shift K)))) (fun r s => s _ _ (hh j).1 rfl (by have := (hh j).2; omega)) nofun
  refine ⟨List.forall_mem_flatMap.2 (List.forall_mem_map.2 fun j _ => (one j).2), fun q b hb => ?_⟩
  rw [signByte, bitsOf]
  split <;> rename_i hq
  · rw [stowed, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]
    erw [(one q).1]
    rw [nth, k.size, show C.bytes - b = C.bytes - 1 - b + 1 by omega, List.getD_cons_succ, byte_at hb]
  rw [drawn]
  split <;> rename_i c'
  · obtain ⟨e, l⟩ := g.random _ c'.1
    rw [if_pos c'.1, ← byte_at c'.2 [], beBytes_beNat' l]
    show ((ι _).map ([·])).getD _ [] = _
    rw [e, values, List.map_map]; rfl
  · split <;> rename_i d
    · have := beNat_lt (z (q - 7 * c.rows))
      rw [(g.random _ d).2] at this
      rw [Nat.div_eq_of_lt (this.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
    · simp [num_real]

end NistP.Small.Batch
