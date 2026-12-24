import Refine.MoulinUnaided.Proof.Program.PlaceSquares
/-! # src/placement.rs: pairs, and the squares that open -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Pl
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout _root_.MoulinUnaided.Proof.Placing
open _root_.MoulinUnaided.Box (Trit Tn)
variable {k : Kind}

/-- The pairs before those of squares. -/
def plainPairs (k : Kind) : List (ℕ × ℕ) := rowPairs k k.stacks ++
  ((List.range (if k.blocks = 0 then 0 else (k.full + 1) * 3)).map fun g => (k.first (g / 3) + 3 + g % 3, k.copies + g % 3)) ++
  (List.range k.twins).map fun g => (k.twinsAt + 2 * g, k.twinsAt + 2 * g + 1)
theorem pairs_eq (k : Kind) : k.pairs = plainPairs k ++ k.squared.map fun j => (j, j) := by
  unfold Kind.pairs plainPairs rowPairs
  split_ifs
  · rfl
  · rw [three_each fun s j => (k.first s + 3 + j, k.copies + j)]
theorem square_facts (hk : k.Valid) : k.squared.Pairwise (· < ·) ∧ (∀ j ∈ k.squares.1, j < k.plainAt) ∧
    (∀ x ∈ plainPairs k, x.1 < x.2) := by
  rcases ten hk with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide +kernel
theorem pairs_spec (hk : k.Valid) {S} (hS : StacksAre k S) {c t e : Usize} (hc : c.val = k.copies) (ht : t.val = k.twinsAt)
    (he : e.val = k.plainAt) : placement.pairs S c t e ⦃ p => twos p.val = plainPairs k ⦄ := by
  have z := sizes hk; have y := twin_sizes hk
  have full : k.full + 1 ≤ k.stacks := Nat.le_add_right _ _
  have whole : (plainPairs k).length ≤ 192 := by have := z.2.2.2.2.2.2.2.2; rw [pairs_eq, List.length_append] at this; omega
  rw [plainPairs, List.length_append, List.length_append, List.length_map, List.length_map, List.length_range, List.length_range] at whole
  unfold placement.pairs
  refine spec_bind (stacks_pairs hk hS) fun p hp => spec_bind (stacks_count hS) fun n hn => ?_
  refine spec_bind (sub_is (n := if k.blocks = 0 then 0 else 3) (by rw [ht, hc]; rfl)) fun d hd => ?_
  refine spec_bind (mul_is (n := if k.blocks = 0 then 0 else k.stacks * 3) (by rw [hn, hd]; split_ifs <;> rfl)
    (by split_ifs <;> omega)) fun b hb => ?_
  refine spec_bind (Pₘ := fun p => twos p.val = rowPairs k k.stacks ++
    ((List.range (if k.blocks = 0 then 0 else (k.full + 1) * 3)).map fun g => (k.first (g / 3) + 3 + g % 3, k.copies + g % 3))) ?_
    fun p1 hp1 => ?_
  · unfold placement.pairs_loop0
    refine index_loop _ (fun i (p : alloc.vec.Vec (Two .Usize)) => twos p.val = rowPairs k k.stacks ++
      ((List.range (min i ((k.full + 1) * 3))).map fun g => (k.first (g / 3) + 3 + g % 3, k.copies + g % 3))) _ _ _ _ (by simp)
      (by simpa using hp) ?_ ?_
    · intro i it it' q hi e hq
      have nb : k.blocks ≠ 0 := fun h => by rw [hb, if_pos h] at hi; omega
      rw [hb, if_neg nb] at hi; rw [if_neg nb] at whole
      have c3 : k.c = 3 := by cases k <;> first | rfl | exact absurd rfl nb
      have s : i.val / 3 < k.stacks := by omega
      have := first_le hk s
      have len := congrArg List.length hq
      simp only [twos_len, List.length_append, List.length_map, List.length_range] at len
      simp only [placement.pairs_loop0.body, e, bind_tc_ok]
      refine spec_bind (div_is masks_val (by decide)) fun a ha => spec_bind (rem_is masks_val (by decide)) fun j hj => ?_
      refine spec_bind (mul_is (n := 16384 * (i / 3)) (by rw [ha, slots_val]) (by omega)) fun v hv => ?_
      have v' : v.val / 16384 = i.val / 3 := by omega
      refine spec_bind (stacks_masks_at hS (v' ▸ s)) fun w hw => ?_
      rw [v'] at hw
      have wc := width_cases (k := k) (i.val / 3)
      refine ite_spec (fun q' => ?_) fun q' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      · have : w.val = 3 := q' ▸ masks_val
        refine spec_bind (stacks_first hS (ha ▸ s)) fun f hf => ?_
        rw [ha] at hf
        refine spec_bind (add_is (n := k.first (i / 3) + 3) (by rw [hf, keys_val]) (by omega)) fun a1 h1 => ?_
        refine spec_bind (add_is (n := k.first (i / 3) + 3 + i % 3) (by rw [h1, hj]) (by omega)) fun a2 h2 => ?_
        refine spec_bind (add_is (n := k.copies + i % 3) (by rw [hc, hj]) (by omega)) fun a3 h3 => ?_
        refine spec_bind (push_is q _ (by omega)) fun q' hq' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [min_eq_left (by omega)] at hq
        rw [hq', twos_push _ (a := a2) (b := a3) rfl, hq, min_eq_left (by omega), List.range_succ, List.map_append, List.append_assoc,
          h2, h3]; rfl
      · have : w.val ≠ 3 := fun h => q' (UScalar.eq_of_val_eq (h.trans masks_val.symm))
        rwa [min_eq_right (by omega), ← min_eq_right (show (k.full + 1) * 3 ≤ i.val by omega)]
    · intro it it' q e hq
      simp only [placement.pairs_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hq, hb]; split_ifs
      · rfl
      · rw [min_eq_right (by omega)]
  refine spec_bind (sub_is (n := 2 * k.twins) (by rw [he, ht]; rfl)) fun a ha => spec_bind (div_is (d := 2) rfl (by decide)) fun m hm => ?_
  have hm : m.val = k.twins := by omega
  have pa : k.plainAt = k.twinsAt + 2 * k.twins := rfl
  have len1 := congrArg List.length hp1
  simp only [twos_len, List.length_append, List.length_map, List.length_range] at len1
  unfold placement.pairs_loop1
  refine index_loop _ (fun i (p : alloc.vec.Vec (Two .Usize)) => twos p.val = twos p1.val ++
    (List.range i).map fun g => (k.twinsAt + 2 * g, k.twinsAt + 2 * g + 1)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' q hi e hq
    have len := congrArg List.length hq
    simp only [twos_len, List.length_append, List.length_map, List.length_range] at len
    simp only [placement.pairs_loop1.body, e, bind_tc_ok]
    refine spec_bind (mul_is (n := 2 * i) rfl (by omega)) fun a1 h1 => ?_
    refine spec_bind (add_is (n := k.twinsAt + 2 * i) (by rw [ht, h1]) (by omega)) fun a2 h2 => ?_
    refine spec_bind (mul_is (n := 2 * i) rfl (by omega)) fun a3 h3 => ?_
    refine spec_bind (add_is (n := k.twinsAt + 2 * i) (by rw [ht, h3]) (by omega)) fun a4 h4 => ?_
    refine spec_bind (add_is (n := k.twinsAt + 2 * i + 1) (by rw [h4]; rfl) (by omega)) fun a5 h5 => ?_
    refine spec_bind (push_is q _ (by omega)) fun q' hq' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hq', twos_push _ (a := a2) (b := a5) rfl, hq, List.range_succ, List.map_append, List.append_assoc, h2, h5]; rfl
  · intro it it' q e hq
    simp only [placement.pairs_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hq, hp1, hm]; rfl⟩
/-- The squared ciphertexts by number. -/
def sqAt (k : Kind) (i : ℕ) : ℕ := k.squared[i]!
theorem squared_eq (k : Kind) : k.squared = (List.range k.squared.length).map (sqAt k) :=
  List.ext_getElem (by simp) fun i h _ => by simp [sqAt, getElem!_pos, h]
theorem sq_mem {j : ℕ} : j ∈ k.squared ↔ ∃ i < k.squared.length, sqAt k i = j := by
  conv_lhs => rw [squared_eq]
  simp
theorem sq_lt (hk : k.Valid) {j : ℕ} (h : j ∈ k.squared) : j < k.cts := by
  rcases List.mem_append.1 h with h | h
  · exact ((square_facts hk).2.1 j h).trans_le (Nat.le_add_right _ _)
  · exact (List.mem_range'_1.1 h).2
theorem sq_mono (hk : k.Valid) (i j : ℕ) (h : i < j) (hj : j < k.squared.length) : sqAt k i < sqAt k j := by
  rw [sqAt, sqAt, getElem!_pos k.squared i (h.trans hj), getElem!_pos k.squared j hj]
  exact List.pairwise_iff_getElem.1 (square_facts hk).1 i j _ _ h
theorem square_pairs (hk : k.Valid) {s : alloc.vec.Vec Usize} (hs : nats s.val = k.squared) {p : alloc.vec.Vec (Two .Usize)}
    (hp : twos p.val = plainPairs k) {f : Usize} (hf : f.val = k.plainAt) :
    placement.Placement.new_loop2 ⟨0#usize, s.len⟩ s p f ⦃ r => twos r.1.val = k.pairs ∧ r.2.val = k.cts ⦄ := by
  have z := sizes hk
  have whole := z.2.2.2.2.2.2.2.2
  rw [pairs_eq, List.length_append, List.length_map] at whole
  rw [squared_eq] at hs
  have hl : s.len.val = k.squared.length := by simpa using nats_len hs
  unfold placement.Placement.new_loop2
  refine index_loop _ (fun i (x : alloc.vec.Vec (Two .Usize) × Usize) => twos x.1.val = plainPairs k ++
    ((List.range i).map fun j => (sqAt k j, sqAt k j)) ∧ k.plainAt ≤ x.2.val ∧ x.2.val ≤ k.cts ∧ ∀ j < i, sqAt k j < x.2.val)
    _ _ _ _ (by simp) ⟨by simpa using hp, hf.ge, hf ▸ Nat.le_add_right _ _, by simp⟩ ?_ ?_
  · rintro i it it' ⟨q, c⟩ hi e ⟨h1, h2, h3, h4⟩
    rw [hl] at hi
    dsimp only at h1 h2 h3 h4
    have lt := sq_lt hk (sq_mem.2 ⟨i, hi, rfl⟩)
    have len := congrArg List.length h1
    simp only [twos_len, List.length_append, List.length_map, List.length_range] at len
    simp only [placement.Placement.new_loop2.body, e, bind_tc_ok]
    refine spec_bind (nats_vec_at hs hi) fun a ha => spec_bind (nats_vec_at hs hi) fun b hb => ?_
    refine spec_bind (push_is q _ (by omega)) fun q' hq' => spec_bind (nats_vec_at hs hi) fun d hd => ?_
    have tw : twos q'.val = plainPairs k ++ (List.range (i + 1)).map fun j => (sqAt k j, sqAt k j) := by
      rw [hq', twos_push _ (a := a) (b := b) rfl, h1, List.range_succ, List.map_append, List.append_assoc, ha, hb]; rfl
    refine ite_spec (fun x => ?_) fun x => ?_
    · have x : c.val ≤ d.val := by scalar_tac
      refine spec_bind (nats_vec_at hs hi) fun d' hd' => spec_bind (add_is (n := sqAt k i + 1) (by rw [hd']; rfl) (by omega)) fun c' hc' =>
        (spec_ok _).2 ⟨_, rfl, tw, by dsimp only; omega, by dsimp only; omega, fun j hj => ?_⟩
      by_cases e : j = i.val
      · subst e; dsimp only; omega
      · have := h4 j (by omega); dsimp only; omega
    · have x : d.val < c.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, tw, h2, h3, fun j hj => ?_⟩
      by_cases e : j = i.val
      exacts [e ▸ hd ▸ x, h4 j (by omega)]
  · rintro it it' ⟨q, c⟩ e ⟨h1, h2, h3, h4⟩
    simp only [placement.Placement.new_loop2.body, e, bind_tc_ok]
    rw [hl] at h1 h4
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [h1, pairs_eq]; congr 1
      conv_rhs => rw [squared_eq, List.map_map]
      rfl
    · have ct : k.cts = k.plainAt + k.squares.2 := rfl
      by_cases x : k.squares.2 = 0
      · dsimp only at h2 h3 ⊢; omega
      obtain ⟨i, hi, e⟩ := sq_mem.1 (show k.cts - 1 ∈ k.squared from List.mem_append_right _ (List.mem_range'_1.2 (by omega)))
      have := h4 i hi
      dsimp only at this h3 ⊢; omega

/-! ## The squares that open -/
/-- The kind of each free value. -/
def freeKind (k : Kind) (v : ℕ) : placement.Square :=
  if k = .keygen then (if v < 30984 then .Opened else .Held)
  else if v < 236544 * k.blocks ∨ (v - 236544 * k.blocks) % 1929 < 764 then .Opened else .Held
theorem in_try {b t o v : ℕ} (e : v = b + 1929 * t + o) (ho : o < 764) : v < b ∨ (v - b) % 1929 < 764 :=
  .inr (by rw [show v - b = 1929 * t + o by omega, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]; exact ho)
theorem sign_free {s : Sign} (h : Loose k (.inl s)) : freeKind k (k.signNo s) = .Opened := by
  unfold freeKind
  rcases s with ⟨i, j⟩ | ⟨⟨i, j⟩ | ⟨⟨i, c⟩ | c⟩, p, a⟩ | ⟨i, j⟩ | ⟨b, g, j⟩ | ⟨b, g, j⟩ | _
  · obtain rfl : k = .keygen := h
    rw [if_pos rfl, if_pos (by simp only [Kind.signNo]; omega)]
  on_goal 3 =>
    obtain rfl : k = .keygen := h
    have : p.val < 22 := p.isLt
    rw [if_pos rfl, if_pos (by simp only [Kind.signNo]; omega)]
  on_goal 6 => exact h.elim
  all_goals obtain ⟨nb, rfl, hb⟩ := id h; rw [if_neg nofun, if_pos]; simp only [Kind.signNo, Kind.tryAt, Kind.blocks]
  · have : p.val < 23 := p.isLt
    exact in_try (t := Tn.no i) (o := 46 * j + 2 * p + a) (by omega) (by omega)
  · have : p.val < 22 := p.isLt
    exact in_try (t := Tn.no i) (o := 676 + 44 * c + 2 * p + a) (by omega) (by omega)
  · exact in_try (t := Tn.no i) (o := 552 + j) (by omega) (by omega)
  all_goals omega
theorem free_sign (hk : k.Valid) {v : ℕ} (hv : v < k.needs) (h : freeKind k v = .Opened) : ∃ s, Loose k (.inl s) ∧ k.signNo s = v := by
  unfold freeKind at h
  rcases k with _ | nb | _ <;> simp only [Kind.needs] at hv
  · rw [if_pos rfl] at h
    split_ifs at h with c
    by_cases a : v < 30720
    · exact ⟨.qm ⟨v / 20, by omega⟩ ⟨v % 20, by omega⟩, rfl, by simp only [Kind.signNo]; omega⟩
    · exact ⟨.bit (.cand (.key ⟨(v - 30720) / 44, by omega⟩)) ⟨(v - 30720) % 44 / 2, show _ < 22 by omega⟩ ⟨v % 2, by omega⟩, rfl,
        by simp only [Kind.signNo]; omega⟩
  · rw [if_neg nofun] at h
    split_ifs at h with c
    simp only [Kind.blocks] at c
    have h8 := hk.2
    by_cases a : v < 236544 * nb
    · have b := MoulinUnaided.Proof.Placing.block_of (show v / 236544 < nb by omega) (by omega)
      by_cases a' : v / 11264 % 21 < 14
      · exact ⟨.e _ ⟨v % 11264, by omega⟩ ⟨v / 11264 % 21, a'⟩, b, by simp only [Kind.signNo]; omega⟩
      · exact ⟨.lc _ ⟨v % 11264, by omega⟩ ⟨v / 11264 % 21 - 14, by omega⟩, b, by simp only [Kind.signNo]; omega⟩
    obtain ⟨t, o, ht, ho, rfl⟩ : ∃ t o, t < 4 * nb ∧ o < 764 ∧ v = 236544 * nb + 1929 * t + o :=
      ⟨(v - 236544 * nb) / 1929, (v - 236544 * nb) % 1929, by omega, by omega, by omega⟩
    have b := block_tn ht h8
    have e : (Kind.batch nb).tryAt (tn t) = 236544 * nb + 1929 * t := by
      rw [Kind.tryAt, no_tn (by omega)]; simp only [Kind.blocks]
    by_cases o1 : o < 552
    · exact ⟨.bit (.U (tn t) ⟨o / 46, by omega⟩) ⟨o % 46 / 2, show _ < 23 by omega⟩ ⟨o % 2, by omega⟩, b,
        by simp only [Kind.signNo, e]; omega⟩
    by_cases o2 : o < 676
    · exact ⟨.nb (tn t) ⟨o - 552, by omega⟩, b, by simp only [Kind.signNo, e]; omega⟩
    · exact ⟨.bit (.cand (.try (tn t) ⟨(o - 676) / 44, by omega⟩)) ⟨(o - 676) % 44 / 2, show _ < 22 by omega⟩ ⟨o % 2, by omega⟩, b,
        by simp only [Kind.signNo, e]; omega⟩
  · omega
theorem opens_iff (hk : k.Valid) (a : ℕ) : ((∃ v < twinCount k, twinKind k v = .Opened ∧ k.twinAt v 0 = a) ∨
    ∃ i < k.needs, freeKind k i = .Opened ∧ Nat.nth k.Free i = a) ↔ ∃ s : Sign, s.Uses k ∧ k.address (.sign s) = a := by
  constructor
  · rintro (⟨v, hv, o, rfl⟩ | ⟨i, hi, o, rfl⟩)
    · have b := (twinKind_opened hv).1 o
      have z := (sizes hk).2.2.2.2.2.1
      unfold twinCount at hv
      obtain ⟨nb, rfl⟩ : ∃ nb, k = .batch nb := by
        rcases k with _ | nb | _ <;> first | exact ⟨_, rfl⟩ | (simp only [Kind.blocks] at hv; omega)
      have bk : (Kind.batch nb).blocks = nb := rfl
      refine ⟨.sg ⟨(v - (Kind.batch nb).blind) / 11264, by omega⟩ ⟨(v - (Kind.batch nb).blind) % 11264, by omega⟩,
        MoulinUnaided.Proof.Placing.block_of (by omega) _, congrArg ((Kind.batch nb).twinAt · 0) ?_⟩
      dsimp only; omega
    · obtain ⟨s, hs, rfl⟩ := free_sign hk hi o
      exact ⟨s, by cases s <;> first | exact hs | exact hs.elim, by cases s <;> first | rfl | exact hs.elim⟩
  · rintro ⟨s, hs, rfl⟩
    by_cases c : ∃ b g, s = .sg b g
    · obtain ⟨b, g, rfl⟩ := c
      have := block_lt hs
      have lt : k.blind + 11264 * b + g < twinCount k := by unfold twinCount; omega
      exact .inl ⟨_, lt, (twinKind_opened lt).2 (by omega), rfl⟩
    · have l : Loose k (.inl s) := by cases s <;> first | exact hs | exact absurd ⟨_, _, rfl⟩ c
      exact .inr ⟨k.signNo s, (needs_lt hk).2 ▸ no_lt l, sign_free l, by cases s <;> first | rfl | exact absurd ⟨_, _, rfl⟩ c⟩
theorem square_at (i : ℕ) (hi : i < k.squared.length) : k.pairs[(plainPairs k).length + i]? = some (sqAt k i, sqAt k i) := by
  rw [pairs_eq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hi, sqAt,
    getElem!_pos _ i hi]; rfl
theorem shown_eq (hk : k.Valid) {l : List ℕ} (rise : l.Pairwise (· < ·)) (mem : ∀ y, y ∈ l ↔
    Shown k.cts (plainPairs k).length k.squared.length (sqAt k) (fun a => ∃ s : Sign, s.Uses k ∧ k.address (.sign s) = a) y) :
    l = shownOf k := by
  have whole := (sizes hk).2.2.2.2.2.2.2.2
  have len : k.pairs.length = (plainPairs k).length + k.squared.length := by rw [pairs_eq, List.length_append, List.length_map]
  have idx (i : ℕ) (hi : i < k.squared.length) : k.pairs.idxOf (sqAt k i, sqAt k i) = (plainPairs k).length + i := by
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 (square_at i hi)
    rw [← e, (listed hk).2.1.idxOf_getElem]
  have at' (s : Sign) (i : ℕ) (hi : i < k.squared.length) (e : k.address (.sign s) / 16384 = sqAt k i) :
      place k (.inr ((placing k).at k (.sign s))) = 16384 * (k.cts + (plainPairs k).length + i) + k.address (.sign s) % 16384 := by
    simp only [place, Placing.at, placing, Pr.sides, Fin.val_ofNat, e, idx i hi]
    rw [Nat.mod_eq_of_lt (show (plainPairs k).length + i < 192 by omega), add_assoc]
  refine List.Pairwise.eq_of_mem_iff rise ?_ fun y => ?_
  · rw [shownOf, List.pairwise_map]
    refine List.Pairwise.filter _ ?_
    rw [List.product, List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, (List.pairwise_lt_finRange 192).imp fun {a b} h x hx y hy => ?_⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange 16384).imp fun {x y} h => by simpa [place] using h
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hy
      have : a.val < b.val := h
      have := x.isLt
      simp only [place]; omega
  · rw [mem, shownOf, List.mem_map]
    constructor
    · rintro ⟨i, hi, c, hc, ⟨s, hs, e⟩, rfl⟩
      refine ⟨(placing k).at k (.sign s), List.mem_filter.2 ⟨by simp [List.product], decide_eq_true ⟨s, hs, rfl⟩⟩, ?_⟩
      rw [at' s i hi (by omega)]; omega
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, hs, rfl⟩ := of_decide_eq_true (List.mem_filter.1 hx).2
      have m := (sides hk (p := .sign s) ⟨hs, hs⟩).2
      rw [pairs_eq, List.mem_append] at m
      obtain ⟨j, hj, e⟩ := List.mem_map.1 (m.resolve_left fun h => lt_irrefl _ ((square_facts hk).2.2 _ h))
      obtain ⟨i, hi, rfl⟩ := sq_mem.1 hj
      have e : k.address (.sign s) / 16384 = sqAt k i := (Prod.mk.inj e).1.symm
      exact ⟨i, hi, k.address (.sign s) % 16384, by omega, ⟨s, hs, by omega⟩, at' s i hi e⟩
end Refine.MoulinUnaided.Prog.Pl
