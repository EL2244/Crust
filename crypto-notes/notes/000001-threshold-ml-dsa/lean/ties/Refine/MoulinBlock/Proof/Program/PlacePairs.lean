import Refine.MoulinBlock.Proof.Program.PlaceSquares
/-! # src/placement.rs: pairs, and the squares that open -/
noncomputable section
namespace Refine.MoulinBlock.Prog.Pl
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout _root_.Block.Joined.Placing
variable {k : Kind}

/-- The pairs before those of squares. -/
def plainPairs (k : Kind) : List (ℕ × ℕ) := rowPairs k k.stacks ++
  ((List.range ((k.full + 1) * 3)).map fun g => (k.first (g / 3) + 3 + g % 3, k.copies + 3 * (g / 3 / 6) + g % 3)) ++
  (List.range k.twins).map fun g => (k.twinsAt + 2 * g, k.twinsAt + 2 * g + 1)
theorem pairs_eq (hk : k = .block) : k.pairs = plainPairs k ++ k.squared.map fun j => (j, j) := by
  unfold Kind.pairs plainPairs rowPairs
  rw [if_neg (by subst hk; decide), three_each fun s j => (k.first s + 3 + j, k.copies + 3 * (s / 6) + j)]
theorem square_facts (hk : k = .block) : k.squared.Pairwise (· < ·) ∧ (∀ j ∈ k.squares.1, j < k.plainAt) ∧
    (∀ x ∈ plainPairs k, x.1 < x.2) ∧ k.squared.length = 373 ∧ k.squared[372]! = 651 ∧ (plainPairs k).length = 352 ∧
    (rowPairs k k.stacks).length = 207 := by
  subst hk; decide +kernel
theorem pairs_nodup (k : Kind) : k.pairs.Nodup := (placingOk k).pairs.2.1.of_map _
theorem pairs_spec (hk : k = .block) {S} (hS : StacksAre k S) {f g t e : Usize} (hf : f.val = 21) (hg : g.val = 6)
    (ht : t.val = k.twinsAt) (he : e.val = k.plainAt) : placement.pairs S f g t e ⦃ p => twos p.val = plainPairs k ⦄ := by
  have z := sizes hk; have whole := (square_facts hk).2.2.2.2.2.2
  unfold placement.pairs
  refine spec_bind (stacks_pairs hk hS) fun p hp => ?_
  refine spec_bind (mul_is (n := (k.full + 1) * 3) (by rw [hf, masks_val]; omega) (by omega)) fun b hb => ?_
  refine spec_bind (Pₘ := fun p => twos p.val = rowPairs k k.stacks ++
    ((List.range ((k.full + 1) * 3)).map fun g => (k.first (g / 3) + 3 + g % 3, k.copies + 3 * (g / 3 / 6) + g % 3))) ?_
    fun p1 hp1 => ?_
  · unfold placement.pairs_loop0
    refine index_loop _ (fun i (p : alloc.vec.Vec (Two .Usize)) => twos p.val = rowPairs k k.stacks ++
      ((List.range i).map fun g => (k.first (g / 3) + 3 + g % 3, k.copies + 3 * (g / 3 / 6) + g % 3))) _ _ _ _ (by simp)
      (by simpa using hp) ?_ ?_
    · intro i it it' q hi e hq
      have s : i.val / 3 < k.stacks := by omega
      have := first_le s
      have len := congrArg List.length hq
      simp only [twos_len, List.length_append, List.length_map, List.length_range] at len
      simp only [placement.pairs_loop0.body, e, bind_tc_ok]
      refine spec_bind (div_is masks_val (by decide)) fun a ha => spec_bind (rem_is masks_val (by decide)) fun j hj => ?_
      refine spec_bind (stacks_first hS (ha ▸ s)) fun f hf => ?_
      rw [ha] at hf
      refine spec_bind (add_is (n := k.first (i / 3) + 3) (by rw [hf, keys_val]) (by omega)) fun a1 h1 => ?_
      refine spec_bind (add_is (n := k.first (i / 3) + 3 + i % 3) (by rw [h1, hj]) (by omega)) fun a2 h2 => ?_
      refine spec_bind (stacks_ciphertexts hk hS) fun c hc => spec_bind (div_is hg (by decide)) fun d hd => ?_
      refine spec_bind (mul_is (n := 3 * (i / 3 / 6)) (by rw [hd, ha, masks_val]) (by omega)) fun d' hd' => ?_
      refine spec_bind (add_is (n := k.copies + 3 * (i / 3 / 6)) (by rw [hc, hd']) (by omega)) fun a4 h4 => ?_
      refine spec_bind (add_is (n := k.copies + 3 * (i / 3 / 6) + i % 3) (by rw [h4, hj]) (by omega)) fun a3 h3 => ?_
      refine spec_bind (push_is q _ (by omega)) fun q' hq' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hq', twos_push _ (a := a2) (b := a3) rfl, hq, List.range_succ, List.map_append, List.append_assoc, h2, h3]; rfl
    · intro it it' q e hq
      simp only [placement.pairs_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hq, hb]⟩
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
theorem sq_lt (hk : k = .block) {j : ℕ} (h : j ∈ k.squared) : j < k.cts := by
  rcases List.mem_append.1 h with h | h
  · exact ((square_facts hk).2.1 j h).trans_le (Nat.le_add_right _ _)
  · exact (List.mem_range'_1.1 h).2
theorem sq_mono (hk : k = .block) (i j : ℕ) (h : i < j) (hj : j < k.squared.length) : sqAt k i < sqAt k j := by
  rw [sqAt, sqAt, getElem!_pos k.squared i (h.trans hj), getElem!_pos k.squared j hj]
  exact List.pairwise_iff_getElem.1 (square_facts hk).1 i j _ _ h
theorem square_pairs (hk : k = .block) {s : alloc.vec.Vec Usize} (hs : nats s.val = k.squared) {p : alloc.vec.Vec (Two .Usize)}
    (hp : twos p.val = plainPairs k) : placement.Placement.new_loop4 ⟨0#usize, s.len⟩ s p ⦃ r => twos r.val = k.pairs ⦄ := by
  obtain ⟨-, -, -, y1, -, y2, -⟩ := square_facts hk
  rw [squared_eq] at hs
  have hl : s.len.val = k.squared.length := by simpa using nats_len hs
  unfold placement.Placement.new_loop4
  refine index_loop _ (fun i (x : alloc.vec.Vec (Two .Usize)) => twos x.val = plainPairs k ++
    ((List.range i).map fun j => (sqAt k j, sqAt k j))) _ _ _ _ (by simp) (by simpa using hp) ?_ ?_
  · intro i it it' q hi e h1
    rw [hl] at hi
    have len := congrArg List.length h1
    simp only [twos_len, List.length_append, List.length_map, List.length_range] at len
    simp only [placement.Placement.new_loop4.body, e, bind_tc_ok]
    refine spec_bind (nats_vec_at hs hi) fun a ha => spec_bind (nats_vec_at hs hi) fun b hb => ?_
    refine spec_bind (push_is q _ (by omega)) fun q' hq' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hq', twos_push _ (a := a) (b := b) rfl, h1, List.range_succ, List.map_append, List.append_assoc, ha, hb]; rfl
  · intro it it' q e h1
    simp only [placement.Placement.new_loop4.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h1, hl, pairs_eq hk]; congr 1
    conv_rhs => rw [squared_eq, List.map_map]
    rfl

/-! ## The squares that open -/
/-- Free value v is the source of a sign. -/
def Opens (v : ℕ) : Prop := v < 4953953 ∨ (v - 4953953) % 1929 < 764
theorem in_try {t o v : ℕ} (e : v = 4953953 + 1929 * t + o) (ho : o < 764) : Opens v :=
  .inr (by rw [show v - 4953953 = 1929 * t + o by omega, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]; exact ho)
theorem sign_free {s : Sign} (h : Loose .block (.inl s)) : Opens (signNo s) := by
  rcases s with ⟨i, j⟩ | ⟨⟨i, j⟩ | ⟨⟨i, c⟩ | c⟩, p, a⟩ | ⟨i, j⟩ | ⟨m, b, g⟩ | ⟨b, g⟩ | _
  · cases h
  · have : p.val < 23 := p.isLt
    exact in_try (t := i) (o := 46 * j + 2 * p + a) (by simp only [signNo, tryAt]; omega) (by omega)
  · have : p.val < 22 := p.isLt
    exact in_try (t := i) (o := 676 + 44 * c + 2 * p + a) (by simp only [signNo, tryAt]; omega) (by omega)
  · cases h
  · exact in_try (t := i) (o := 552 + j) (by simp only [signNo, tryAt]; omega) (by omega)
  · have : m.val < 97 ∧ b.val < 193 ∧ g.val < 193 := ⟨m.2, b.2, g.2⟩
    exact .inl (by simp only [signNo]; omega)
  · have : g.val < 670400 := g.2
    exact .inl (by simp only [signNo]; omega)
  · exact h.elim
theorem free_sign {v : ℕ} (hv : v < 5413055) (h : Opens v) : ∃ s, Loose .block (.inl s) ∧ signNo s = v := by
  by_cases a : v < 3613153
  · exact ⟨.pt (⟨v / 37249, show _ < 97 by omega⟩, ⟨v / 193 % 193, show _ < 193 by omega⟩, ⟨v % 193, show _ < 193 by omega⟩), rfl,
      by simp only [signNo]; omega⟩
  by_cases b : v < 4953953
  · exact ⟨.own ⟨(v - 3613153) / 670400, by omega⟩ ⟨(v - 3613153) % 670400, show _ < 670400 by omega⟩, rfl,
      by simp only [signNo]; omega⟩
  have c := h.resolve_left b
  obtain ⟨t, o, ht, ho, rfl⟩ : ∃ t o, t < 238 ∧ o < 764 ∧ v = 4953953 + 1929 * t + o :=
    ⟨(v - 4953953) / 1929, (v - 4953953) % 1929, by omega, by omega, by omega⟩
  have e : tryAt ⟨t, ht⟩ = 4953953 + 1929 * t := rfl
  by_cases o1 : o < 552
  · exact ⟨.bit (.U ⟨t, ht⟩ ⟨o / 46, by omega⟩) ⟨o % 46 / 2, show _ < 23 by omega⟩ ⟨o % 2, by omega⟩, rfl,
      by simp only [signNo, e]; omega⟩
  by_cases o2 : o < 676
  · exact ⟨.nb ⟨t, ht⟩ ⟨o - 552, by omega⟩, rfl, by simp only [signNo, e]; omega⟩
  · exact ⟨.bit (.cand (.try ⟨t, ht⟩ ⟨(o - 676) / 44, by omega⟩)) ⟨(o - 676) % 44 / 2, show _ < 22 by omega⟩ ⟨o % 2, by omega⟩, rfl,
      by simp only [signNo, e]; omega⟩
theorem opens_iff (hk : k = .block) (a : ℕ) : ((∃ v < twinCount k, k.blind ≤ v ∧ k.twinAt v 0 = a) ∨
    ∃ i < k.needs, Opens i ∧ Nat.nth k.Free i = a) ↔ ∃ s : Sign, s.Uses k ∧ k.address (.sign s) = a := by
  rw [source_iff hk (P := (· = a))]
  subst hk
  constructor
  · rintro (⟨v, rfl⟩ | ⟨i, hi, o, rfl⟩)
    · exact ⟨.sg v, rfl, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := free_sign hi o
      exact ⟨s, by cases s <;> first | exact hs | exact hs.elim, by cases s <;> first | rfl | exact hs.elim⟩
  · rintro ⟨s, hs, rfl⟩
    by_cases c : ∃ v, s = .sg v
    · obtain ⟨v, rfl⟩ := c
      exact .inl ⟨v, rfl⟩
    · have l : Loose .block (.inl s) := by cases s <;> first | exact hs | exact absurd ⟨_, rfl⟩ c
      exact .inr ⟨signNo s, no_lt l, sign_free l, by cases s <;> first | rfl | exact absurd ⟨_, rfl⟩ c⟩
theorem free_squares_spec {t p} (ht : Tk t p) {v : alloc.vec.Vec U32} {n : ℕ} {f : ℕ → ℕ} (hv : nats v.val = (List.range n).map f)
    (fresh : ∀ i < n, ¬ p (f i) ∧ f i < 2 ^ 30) (inj : ∀ i < n, ∀ j < n, f i = f j → i = j) {s e : Usize} (hs : s.val = 4953953)
    (he : e.val = 1929) : placement.Placement.new_loop3 ⟨0#usize, v.len⟩ t s e v ⦃ o =>
      Tk o fun x => p x ∨ ∃ i < n, Opens i ∧ f i = x ⦄ := by
  have hl : v.len.val = n := by simpa using nats_len hv
  unfold placement.Placement.new_loop3
  refine index_loop _ (fun i o => Tk o fun a => p a ∨ ∃ j < i, Opens j ∧ f j = a) _ _ _ _ (by simp) (ht.congr (by simp)) ?_ ?_
  · intro x it it' o lt q m
    rw [hl] at lt
    have yes (c : Opens x) : (do
        let w ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v x
        let w' ← lift (UScalar.cast .Usize w)
        let o' ← placement.Taken.take o w'
        ok (cont (it', o')) : Result (ControlFlow _ placement.Taken)) ⦃ r => ∃ o', r = cont (it', o') ∧
          Tk o' fun a => p a ∨ ∃ j < x.val + 1, Opens j ∧ f j = a ⦄ := by
      refine spec_bind (nats_vec_at hv lt) fun w hw => spec_bind (to_usize w) fun w' hw' => ?_
      rw [hw] at hw'
      refine spec_bind (take_spec m ?_ (by have := (fresh x lt).2; omega)) fun o' ho => (spec_ok _).2 ⟨_, rfl, ho.congr fun a => ?_⟩
      · rintro (c | ⟨j', h1, -, c⟩)
        exacts [(fresh x lt).1 (hw' ▸ c), by have := inj j' (by omega) x lt (c.trans hw'); omega]
      · rw [lt_succ_or, hw', or_assoc]; simp [c, eq_comm]
    simp only [placement.Placement.new_loop3.body, q, bind_tc_ok]
    refine ite_spec (fun c => yes (.inl (by scalar_tac))) fun c => ?_
    have c : ¬ x.val < 4953953 := by scalar_tac
    refine spec_bind (sub_is (n := x - 4953953) (by omega)) fun i hi => spec_bind (rem_is he (by decide)) fun i1 h1 => ?_
    refine spec_bind attempt_signs fun i2 h2 => ite_spec (fun d => yes (.inr (by scalar_tac))) fun d => ?_
    have d : ¬ Opens x := fun o => o.elim c fun o => d (by scalar_tac)
    exact (spec_ok _).2 ⟨_, rfl, m.congr fun a => by rw [lt_succ_or]; simp [d]⟩
  · intro it it' o q h
    simp only [placement.Placement.new_loop3.body, q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ h⟩
theorem square_at (hk : k = .block) (i : ℕ) (hi : i < k.squared.length) : k.pairs[(plainPairs k).length + i]? = some (sqAt k i, sqAt k i) := by
  rw [pairs_eq hk, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hi, sqAt,
    getElem!_pos _ i hi]; rfl
theorem shown_eq (hk : k = .block) {l : List ℕ} (rise : l.Pairwise (· < ·)) (mem : ∀ y, y ∈ l ↔
    Shown k.cts (plainPairs k).length k.squared.length (sqAt k) (fun a => ∃ s : Sign, s.Uses k ∧ k.address (.sign s) = a) y) :
    l = shownOf k := by
  have whole := pairs_few k
  have len : k.pairs.length = (plainPairs k).length + k.squared.length := by rw [pairs_eq hk, List.length_append, List.length_map]
  have idx (i : ℕ) (hi : i < k.squared.length) : k.pairs.idxOf (sqAt k i, sqAt k i) = (plainPairs k).length + i := by
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 (square_at hk i hi)
    rw [← e, (pairs_nodup k).idxOf_getElem]
  have at' (s : Sign) (i : ℕ) (hi : i < k.squared.length) (e : k.address (.sign s) / 16384 = sqAt k i) :
      place k (.inr ((placing k).at k (.sign s))) = 16384 * (k.cts + (plainPairs k).length + i) + k.address (.sign s) % 16384 := by
    simp only [place, Placing.at, placing, Pr.sides, Fin.val_ofNat, e, idx i hi]
    rw [Nat.mod_eq_of_lt (show (plainPairs k).length + i < 728 by omega), add_assoc]
  refine List.Pairwise.eq_of_mem_iff rise ?_ fun y => ?_
  · rw [shownOf, List.pairwise_map]
    refine List.Pairwise.filter _ ?_
    rw [List.product, List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, (List.pairwise_lt_finRange 728).imp fun {a b} h x hx y hy => ?_⟩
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
      have m := (sides (p := .sign s) ⟨hs, hs⟩).2
      rw [pairs_eq hk, List.mem_append] at m
      obtain ⟨j, hj, e⟩ := List.mem_map.1 (m.resolve_left fun h => lt_irrefl _ ((square_facts hk).2.2.1 _ h))
      obtain ⟨i, hi, rfl⟩ := sq_mem.1 hj
      have e : k.address (.sign s) / 16384 = sqAt k i := (Prod.mk.inj e).1.symm
      exact ⟨i, hi, k.address (.sign s) % 16384, by omega, ⟨s, hs, by omega⟩, at' s i hi e⟩
end Refine.MoulinBlock.Prog.Pl
