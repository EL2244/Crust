import Refine.SeedEngine.Proof.Family.Calls
/-! # The sets of f holders that lie in a member so far -/
noncomputable section
namespace Refine.SeedEngine.Proof.Kin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical

theorem bit_one {x y z : U32} {j : ℕ} (h1 : y.val = x.val >>> j) (h2 : z = y &&& 1#u32) : z = 1#u32 ↔ x.val.testBit j = true := by
  have := Covers.bit_of x j y h1
  rw [← h2] at this
  cases c : x.val.testBit j <;> rw [c] at this
  · exact ⟨fun e => by rw [e] at this; exact absurd this (by decide), fun e => by simp at e⟩
  · exact ⟨fun _ => rfl, fun _ => UScalar.eq_of_val_eq this⟩
theorem members_spec (U : U32) : program.members U ⦃ r => nats r.val = (List.range 32).filter U.val.testBit ⦄ := by
  unfold program.members program.members_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range k).filter U.val.testBit) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' v hj e hv
    have hj : j.val < 32 := hj
    have hl : v.val.length ≤ j.val := by rw [← nats_length, hv]; exact (List.length_filter_le ..).trans (by simp)
    have := @usize_big
    simp only [program.members_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have c := bit_one ha (UScalar.eq_of_val_eq hb)
    split <;> rename_i d
    · step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [hw, nats_append, hv]; simp [List.range_succ, List.filter_append, c.1 d, nats]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [hv, List.range_succ, List.filter_append, mt c.2 d]⟩
  · intro it it' v e hv
    simp only [program.members_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

/-- U has f holders and lies in a set of L. -/
def Lies (f : ℕ) (L : List ℕ) (U : ℕ) : Prop := (members U).card = f ∧ ∃ V ∈ L, members U ⊆ members V
/-- The bits and the count hold the set S. -/
def Marks (n : ℕ) (bits : List U64) (count : ℕ) (S : Finset ℕ) : Prop := 2 ^ n ≤ 64 * bits.length ∧ S ⊆ Finset.range (2 ^ n) ∧
  count = S.card ∧ ∀ U < 2 ^ n, ((bits[U / 64]!).val.testBit (U % 64) = true ↔ U ∈ S)
/-- c holds the sets of f among n holders that lie in a set of L. -/
structure Tracks (n : ℕ) (c : family.Covered) (L : List ℕ) : Prop where
  marks : Marks n c.bits.val c.count.val ((Finset.range (2 ^ n)).filter (Lies c.f.val L))
  picks : c.picks.val.length = n + 1 ∧ ∀ s (h : s < c.picks.val.length), c.picks.val[s].val = [] ∨ nats c.picks.val[s].val = sets s c.f.val 0

theorem shl32 (j : Usize) (h : j.val < 32) : (1#u32 <<< j : Result U32) ⦃ r => r.val = 2 ^ j.val ⦄ := by
  have p : 2 ^ j.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) h
  step as ⟨i, hi⟩
  rw [hi, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)
theorem shlU (W : Words64) (j : Usize) (h : j.val < 64) : (1#usize <<< j : Result Usize) ⦃ r => r.val = 2 ^ j.val ⦄ := by
  have w : System.Platform.numBits = 64 := W
  have p : 2 ^ j.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) h
  step as ⟨i, hi⟩
  rw [hi, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by simp only [Usize.size, Usize.numBits, UScalarTy.numBits, w]; omega)

theorem double_spec (part : Array U32 256#usize) (len h : Usize) (hl : 2 * len.val ≤ 256) (hh : h.val < 32) :
    family.double part len h ⦃ r => ∀ a < len.val, (nats r.val)[a]! = (nats part.val)[a]! ∧
      (nats r.val)[len.val + a]! = (nats part.val)[a]! ||| 2 ^ h.val ⦄ := by
  unfold family.double family.double_loop
  refine index_loop _ (fun k (r : Array U32 256#usize) => ∀ a < len.val, (nats r.val)[a]! = (nats part.val)[a]! ∧
    (a < k → (nats r.val)[len.val + a]! = (nats part.val)[a]! ||| 2 ^ h.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro a it it' x lt e hx
    have lx : x.val.length = 256 := x.property
    simp only [family.double_loop.body, e, bind_tc_ok, lift]
    step as ⟨y, hy⟩
    step with shl32 h hh as ⟨z, hz⟩
    step as ⟨i, hi⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, fun b hb => ?_⟩
    have get : ∀ m, (nats w.val)[m]! = if m = i.val then (y ||| z).val else (nats x.val)[m]! := fun m => by
      rw [hw]
      by_cases c : m = i.val
      · simp [nats, c, show i.val < 256 by omega, lx]
      · simp [nats, c, List.getElem?_set_ne (Ne.symm c)]
    rw [get, get, if_neg (by omega)]
    refine ⟨(hx b hb).1, fun c => ?_⟩
    split
    · obtain rfl : b = a.val := by omega
      rw [UScalar.val_or, hz, ← (hx _ hb).1, hy]
      simp [nats, show a.val < 256 by omega, lx]
    · exact (hx b hb).2 (by omega)
  · intro it it' x e hx
    simp only [family.double_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun a ha => ⟨(hx a ha).1, (hx a ha).2 ha⟩⟩

/-- The entry a of row q holds the holders at the places 8 q + b for the bits b of a, among the first k places. -/
def Rows (l : List ℕ) (k : ℕ) (T : Array (Array U32 256#usize) 4#usize) : Prop := ∀ q < 4, ∀ a < 256, a < 2 ^ (k - 8 * q) → ∀ j,
  ((nats (T.val[q]!).val)[a]!.testBit j = true ↔ ∃ b, 8 * q + b < k ∧ a.testBit b = true ∧ l[8 * q + b]! = j)

theorem by_places_spec (W : Words64) (l : Slice Usize) (hl : l.val.length ≤ 32) (h : ∀ x ∈ l.val, x.val < 32) :
    family.by_places l ⦃ T => Rows (nats l.val) l.val.length T ⦄ := by
  unfold family.by_places family.by_places_loop
  refine index_loop _ (Rows (nats l.val)) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro q hq a ha lt j
    obtain rfl : a = 0 := by simpa using lt
    rw [getElem!_pos _ q (by simpa using hq)]
    simp only [Array.repeat_val, List.getElem_replicate, nats, List.map_replicate]
    rw [getElem!_pos _ 0 (by rw [List.length_replicate]; decide), List.getElem_replicate]
    simp
  · intro i it it' T lt e R
    have lt : i.val < l.val.length := by simpa using lt
    have lT : T.val.length = 4 := T.property
    simp only [family.by_places_loop.body, e, bind_tc_ok]
    step as ⟨q, hq⟩
    step as ⟨row, back, hrow, hback⟩
    step as ⟨r, hr⟩
    step with shlU W r (by omega) as ⟨len, hlen⟩
    step as ⟨x, hx⟩
    have p7 : 2 ^ r.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    step with double_spec row len x (by omega) (h x (hx ▸ List.getElem_mem _)) as ⟨y, hy⟩
    refine ⟨_, rfl, fun q' hq' a ha lt' j => ?_⟩
    have ex : (nats l.val)[i.val]! = x.val := by simp [nats, lt, hx]
    by_cases c : q' = q.val
    · have eT : ((back y).val[q']!) = y := by rw [hback, c]; simp [lT, show q.val < 4 by omega]
      have eR : T.val[q']! = row := by rw [hrow, c]; simp [lT, show q.val < 4 by omega]
      have k1 : i.val - 8 * q' = r.val := by omega
      rw [show i.val + 1 - 8 * q' = r.val + 1 by omega, pow_succ] at lt'
      rw [eT]
      by_cases d : a < 2 ^ r.val
      · rw [(hy a (by omega)).1, ← eR, R q' hq' a ha (k1 ▸ d)]
        refine exists_congr fun b => ⟨fun ⟨u, v, w⟩ => ⟨by omega, v, w⟩, fun ⟨u, v, w⟩ => ⟨?_, v, w⟩⟩
        by_contra g
        rw [Nat.testBit_lt_two_pow (d.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at v
        exact absurd v (by simp)
      · obtain ⟨a', rfl⟩ : ∃ a', a = 2 ^ r.val + a' := ⟨a - 2 ^ r.val, by omega⟩
        have d' : a' < 2 ^ r.val := by omega
        rw [← hlen, (hy a' (by omega)).2, Nat.testBit_or, Bool.or_eq_true, ← eR, R q' hq' a' (by omega) (k1 ▸ d'), hlen]
        have bits : ∀ b, (2 ^ r.val + a').testBit b = (decide (b = r.val) || a'.testBit b) := fun b => by
          rw [Nat.add_comm, ← Nat.or_two_pow_eq_add_of_lt d', Nat.testBit_or, Nat.testBit_two_pow, Bool.or_comm]
          simp [eq_comm]
        simp only [bits, Nat.testBit_two_pow, decide_eq_true_eq, Bool.or_eq_true]
        constructor
        · rintro (⟨b, u, v, w⟩ | w)
          exacts [⟨b, by omega, .inr v, w⟩, ⟨r.val, by omega, .inl rfl, by rw [show 8 * q' + r.val = i.val by omega, ex, w]⟩]
        · rintro ⟨b, u, rfl | v, w⟩
          · exact .inr (by rw [← w, show 8 * q' + r.val = i.val by omega, ex])
          · refine .inl ⟨b, ?_, v, w⟩
            by_contra g
            rw [Nat.testBit_lt_two_pow (d'.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at v
            exact absurd v (by simp)
    · have eT : ((back y).val[q']!) = T.val[q']! := by rw [hback]; simp [List.getElem?_set_ne (Ne.symm c)]
      have low : a < 2 ^ (i.val - 8 * q') := by
        by_cases g : q' < q.val
        · exact ha.trans_le (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 8 ≤ _ by omega))
        · rwa [show i.val + 1 - 8 * q' = i.val - 8 * q' by omega] at lt'
      rw [eT, R q' hq' a ha low]
      refine exists_congr fun b => ⟨fun ⟨u, v, w⟩ => ⟨by omega, v, w⟩, fun ⟨u, v, w⟩ => ⟨?_, v, w⟩⟩
      have : b < 8 := by
        by_contra g
        rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 8 ≤ b by omega)))] at v
        exact absurd v (by simp)
      omega
  · intro it it' T e R
    simp only [family.by_places_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using R⟩

/-- x holds the holders of l at the places that p picks. -/
def Placed (l : List ℕ) (p x : ℕ) : Prop := ∀ j, x.testBit j = true ↔ ∃ i < l.length, p.testBit i = true ∧ l[i]! = j
theorem Rows.placed {l T} (R : Rows l l.length T) {p : ℕ} (hp : p < 2 ^ l.length) (hl : l.length ≤ 32) :
    Placed l p ((nats (T.val[0]!).val)[p % 256]! ||| (nats (T.val[1]!).val)[p / 2 ^ 8 % 256]! ||| (nats (T.val[2]!).val)[p / 2 ^ 16 % 256]! |||
      (nats (T.val[3]!).val)[p / 2 ^ 24 % 256]!) := by
  have low : ∀ q, p / 2 ^ (8 * q) % 256 < 2 ^ (l.length - 8 * q) := fun q => by
    refine (Nat.mod_le ..).trans_lt (Nat.div_lt_of_lt_mul (hp.trans_le ?_))
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have row : ∀ q < 4, ∀ j, ((nats (T.val[q]!).val)[p / 2 ^ (8 * q) % 256]!.testBit j = true ↔
      ∃ i < l.length, i / 8 = q ∧ p.testBit i = true ∧ l[i]! = j) := fun q hq j => by
    rw [R q hq _ (Nat.mod_lt _ (by norm_num)) (low q)]
    have bit : ∀ b, (p / 2 ^ (8 * q) % 256).testBit b = (decide (b < 8) && p.testBit (8 * q + b)) := fun b => by
      rw [show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]
    simp only [bit, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨b, u, ⟨v, v'⟩, w⟩ => ⟨_, u, by omega, v', w⟩,
      fun ⟨i, u, v, v', w⟩ => ⟨i % 8, by omega, ⟨by omega, by rwa [show 8 * q + i % 8 = i by omega]⟩, by rwa [show 8 * q + i % 8 = i by omega]⟩⟩
  intro j
  have r0 := row 0 (by norm_num) j
  simp only [Nat.mul_zero, pow_zero, Nat.div_one] at r0
  simp only [Nat.testBit_or, Bool.or_eq_true, r0, row 1 (by norm_num) j, row 2 (by norm_num) j, row 3 (by norm_num) j]
  constructor
  · rintro (((⟨i, a, -, b⟩ | ⟨i, a, -, b⟩) | ⟨i, a, -, b⟩) | ⟨i, a, -, b⟩) <;> exact ⟨i, a, b⟩
  · rintro ⟨i, a, b⟩
    rcases (by omega : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3) with c | c | c | c
    exacts [.inl (.inl (.inl ⟨i, a, c, b⟩)), .inl (.inl (.inr ⟨i, a, c, b⟩)), .inl (.inr ⟨i, a, c, b⟩), .inr ⟨i, a, c, b⟩]

theorem Placed.members {l p x} (h : Placed l p x) (hl : l.length ≤ 32) (hp : p < 2 ^ l.length) (lt : ∀ j ∈ l, j < 32) :
    members x = (members p).image (l[·]!) := by
  ext j
  rw [mem_members, h, Finset.mem_image]
  constructor
  · rintro ⟨-, i, a, b, c⟩
    exact ⟨i, mem_members.2 ⟨by omega, b⟩, c⟩
  · rintro ⟨i, a, rfl⟩
    have b : i < l.length := Finset.mem_range.1 (members_subset hp a)
    exact ⟨lt _ (by simp [b]), i, b, (mem_members.1 a).2, rfl⟩
theorem mem_listed {V j : ℕ} : j ∈ (List.range 32).filter V.testBit ↔ j ∈ members V := by simp
/-- The picks of f places give the sets of f holders in V. -/
theorem picks_iff {V f x : ℕ} (hx : x < 2 ^ 32) : let l := (List.range 32).filter V.testBit
    (∃ p ∈ sets l.length f 0, Placed l p x) ↔ (members x).card = f ∧ members x ⊆ members V := by
  intro l
  have hl : l.length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  have nd : l.Nodup := List.nodup_range.filter _
  have lt : ∀ j ∈ l, j < 32 := fun j hj => List.mem_range.1 (List.mem_filter.1 hj).1
  have inj : ∀ a < l.length, ∀ b < l.length, l[a]! = l[b]! → a = b := fun a ha b hb e => by
    rw [getElem!_pos l a ha, getElem!_pos l b hb] at e
    exact (List.Nodup.getElem_inj_iff nd).1 e
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨p1, p2, -⟩ := mem_sets.1 hp
    have sub := fun a (ha : a ∈ members p) => Finset.mem_range.1 (members_subset p1 ha)
    rw [h.members hl p1 lt, Finset.card_image_of_injOn fun a ha b hb e => inj a (sub a ha) b (sub b hb) e]
    refine ⟨p2, fun j hj => ?_⟩
    obtain ⟨i, a, rfl⟩ := Finset.mem_image.1 hj
    exact mem_listed.1 (by rw [getElem!_pos l i (sub i a)]; exact List.getElem_mem _)
  · rintro ⟨c, sub⟩
    obtain ⟨p, hp, e⟩ := exists_members hl (s := (Finset.range l.length).filter fun i => l[i]! ∈ members x) (Finset.filter_subset ..)
    have P : Placed l p x := fun j => by
      constructor
      · intro hj
        have j32 : j < 32 := by
          by_contra g
          rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hj
          exact absurd hj (by simp)
        have m : j ∈ members x := mem_members.2 ⟨j32, hj⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_listed.2 (sub m) : j ∈ l)
        have : i ∈ members p := e ▸ Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, by rwa [getElem!_pos l i hi]⟩
        exact ⟨i, hi, (mem_members.1 this).2, getElem!_pos l i hi⟩
      · rintro ⟨i, a, b, rfl⟩
        have m : i ∈ members p := mem_members.2 ⟨by omega, b⟩
        rw [e] at m
        exact (mem_members.1 (Finset.mem_filter.1 m).2).2
    refine ⟨p, mem_sets.2 ⟨hp, ?_, by simp⟩, P⟩
    have sub' := fun a (ha : a ∈ members p) => Finset.mem_range.1 (members_subset hp ha)
    rw [← c, P.members hl hp lt, Finset.card_image_of_injOn fun a ha b hb e => inj a (sub' a ha) b (sub' b hb) e]

theorem new_spec (W : Words64) (n f : Usize) (hn : n.val ≤ 26) : family.Covered.new n f ⦃ c => c.f = f ∧ Tracks n.val c [] ⦄ := by
  have := usize_max W
  unfold family.Covered.new
  step with shlU W n (by omega) as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with alloc.vec.from_elem_spec as ⟨v, hv, lv⟩
  step as ⟨m, hm⟩
  step with alloc.vec.from_elem_spec as ⟨w, hw, lw⟩
  · obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := (alloc.vec.Vec.new U32).slice) nofun)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  refine ⟨⟨by simp only [hv, List.length_replicate]; omega, by simp, by simp [Lies], fun U hU => ?_⟩, by simp [hw, hm],
    fun s h => .inl (by simp [hw])⟩
  by_cases c : U / 64 < b.val <;> simp [hv, Lies, c]

theorem marked (bits : alloc.vec.Vec U64) (f : Usize) (picks count) (U : U32) (h : U.val / 64 < bits.val.length) :
    family.Covered.has ⟨f, bits, picks, count⟩ U ⦃ r => r = (bits.val[U.val / 64]!).val.testBit (U.val % 64) ⦄ := by
  unfold family.Covered.has
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have ei : i.val = U.val / 64 := by rw [hi, U32.cast_Usize_val_eq]
  step as ⟨x, hx⟩
  step as ⟨r, hr⟩
  step as ⟨y, hy⟩
  have : (y &&& 1#u64).val = (x.val.testBit r.val).toNat := by
    rw [Rust.Scalar.and_low (k := 1) rfl, hy, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ r.val) with e | e <;> simp [e]
  rw [getElem!_pos bits.val _ h, ← hr, show bits.val[U.val / 64] = x by simp [hx, ei]]
  cases c : x.val.testBit r.val <;> rw [c] at this
  · exact decide_eq_false fun e => by rw [e] at this; exact absurd this (by decide)
  · exact decide_eq_true (UScalar.eq_of_val_eq this)
theorem has_spec {n : ℕ} {c L} (T : Tracks n c L) (U : U32) (h : U.val < 2 ^ n) :
    family.Covered.has c U ⦃ r => (r = true ↔ Lies c.f.val L U.val) ⦄ := by
  refine spec_mono (marked c.bits c.f c.picks c.count U (by have := T.marks.1; omega)) fun r hr => ?_
  rw [hr, T.marks.2.2.2 _ h]
  simp [h]

theorem shrU (W : Words64) (x : Usize) (k : I32) (h : 0 ≤ k.val ∧ k.val < 64) : (x >>> k : Result Usize) ⦃ r => r.val = x.val / 2 ^ k.toNat ⦄ := by
  have w : System.Platform.numBits = 64 := W
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftRight_eq_div_pow]

theorem entry {r : Array U32 256#usize} {i a : ℕ} {h : i < r.val.length} {x : U32} (e : x = r.val[i]) (g : a = i) :
    (nats r.val)[a]! = x.val := by
  rw [g, getElem!_pos _ i (by simpa using h), e]
  exact List.getElem_map ..

theorem add_loop_spec (W : Words64) {n : ℕ} (hn : n ≤ 26) (f count : Usize) (bits picks) (list : alloc.vec.Vec Usize) (T) (P : alloc.vec.Vec U32)
    (e : Usize) (he : e.val = P.val.length) (hP : picks.val[list.val.length]? = some P) (hl : list.val.length ≤ 32)
    (lt : ∀ x ∈ nats list.val, x < n) (R : Rows (nats list.val) (nats list.val).length T) (small : ∀ p ∈ nats P.val, p < 2 ^ list.val.length)
    (S : Finset ℕ) (M : Marks n bits.val count.val S) : family.Covered.add_loop ⟨0#usize, e⟩ f bits picks count list T ⦃ b c =>
      ∃ S', Marks n b.val c.val S' ∧ ∀ x, x ∈ S' ↔ x ∈ S ∨ ∃ p ∈ nats P.val, Placed (nats list.val) p x ⦄ := by
  have := usize_max W
  have p26 : 2 ^ n ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨lP, eP⟩ := List.getElem?_eq_some_iff.1 hP
  unfold family.Covered.add_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U64 × Usize) => ∃ S', Marks n r.1.val r.2.val S' ∧
    ∀ x, x ∈ S' ↔ x ∈ S ∨ ∃ p ∈ (nats P.val).take k, Placed (nats list.val) p x) _ _ _ _ (by simp) ⟨S, M, by simp⟩ ?_ ?_
  · rintro i it it' ⟨b, c⟩ hi e' ⟨S', ⟨m1, m2, m3, m4⟩, hS⟩
    dsimp only at m1 m3 m4
    have lT : T.val.length = 4 := T.property
    simp only [family.Covered.add_loop.body, e', bind_tc_ok, lift]
    step as ⟨Q, hQ⟩
    obtain rfl : Q = P := by rw [hQ, ← eP]; simp
    step as ⟨p, hp⟩
    have pm : p.val ∈ nats Q.val := by rw [hp]; exact List.mem_map_of_mem (List.getElem_mem _)
    generalize hq : UScalar.cast .Usize p = q
    have eq : q.val = p.val := by rw [← hq, U32.cast_Usize_val_eq]
    have p32 : p.val < 2 ^ 32 := p.hBounds
    have low : ∀ x : Usize, (x &&& 255#usize).val = x.val % 256 := fun x => Rust.Scalar.and_low (k := 8) rfl
    step as ⟨r0, h0⟩
    have := low q
    step as ⟨x0, g0⟩
    step with shrU W q 8#i32 (by decide) as ⟨s1, k1⟩
    step as ⟨r1, h1⟩
    have := low s1
    step as ⟨x1, g1⟩
    step with shrU W q 16#i32 (by decide) as ⟨s2, k2⟩
    step as ⟨r2, h2⟩
    have := low s2
    step as ⟨x2, g2⟩
    step with shrU W q 24#i32 (by decide) as ⟨s3, k3⟩
    step as ⟨r3, h3⟩
    have k1 : s1.val = p.val / 2 ^ 8 := eq ▸ k1
    have k2 : s2.val = p.val / 2 ^ 16 := eq ▸ k2
    have k3 : s3.val = p.val / 2 ^ 24 := eq ▸ k3
    step as ⟨x3, g3⟩
    generalize hx : x0 ||| x1 ||| x2 ||| x3 = x
    have Px : Placed (nats list.val) p.val x.val := by
      have := R.placed (p := p.val) (by simpa using small _ pm) (by simpa using hl)
      rw [show T.val[0]! = r0 from h0 ▸ getElem!_pos T.val 0 (by omega), show T.val[1]! = r1 from h1 ▸ getElem!_pos T.val 1 (by omega),
        show T.val[2]! = r2 from h2 ▸ getElem!_pos T.val 2 (by omega), show T.val[3]! = r3 from h3 ▸ getElem!_pos T.val 3 (by omega),
        entry g0 (by omega), entry g1 (by omega), entry g2 (by omega), entry g3 (by omega)] at this
      rwa [← hx, UScalar.val_or, UScalar.val_or, UScalar.val_or]
    have xn : x.val < 2 ^ n := Nat.lt_pow_two_of_testBit _ fun j hj => by
      by_contra g
      obtain ⟨i, a, -, rfl⟩ := (Px j).1 (by simpa using g)
      have := lt _ (getElem!_pos (nats list.val) i a ▸ List.getElem_mem a)
      omega
    step with marked b f picks c x (by omega) as ⟨has, hh⟩
    have hh : has = true ↔ x.val ∈ S' := by rw [hh, m4 _ xn]
    have cS : S'.card ≤ 2 ^ n := by simpa using Finset.card_le_card m2
    have one : (UScalar.cast_fromBool .Usize (decide (¬ has = true))).val = if x.val ∈ S' then 0 else 1 := by
      cases has <;> simp at hh <;> simp [hh] <;> rfl
    have one' : (UScalar.cast_fromBool .Usize (decide (¬ has = true))).val ≤ 1 := by rw [one]; split <;> omega
    step as ⟨c', hc⟩
    step as ⟨r, hr⟩
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    have ew : w.val = x.val / 64 := by rw [hw, U32.cast_Usize_val_eq]
    step as ⟨old, back, ho, hb⟩
    have ez : z.val = 2 ^ (x.val % 64) := by
      have : 2 ^ (x.val % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      rw [hz, hr, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)
    refine ⟨_, rfl, insert x.val S', ⟨by simpa [hb] using m1, Finset.insert_subset (Finset.mem_range.2 xn) m2, ?_, fun U hU => ?_⟩, fun y => ?_⟩
    · dsimp only
      rw [hc, one, m3, Finset.card_insert_eq_ite]; split <;> rfl
    · dsimp only
      rw [Finset.mem_insert, ← m4 U hU, hb]
      by_cases g : U / 64 = w.val
      · have lw : w.val < b.val.length := by omega
        rw [g, show (b.set w (old ||| z)).val[w.val]! = old ||| z by simp [lw], UScalar.val_or, Nat.testBit_or, ez, Nat.testBit_two_pow,
          show b.val[w.val]! = old by simp [ho, lw], Bool.or_eq_true, decide_eq_true_eq, or_comm]
        exact or_congr_left (by omega)
      · rw [show (b.set w (old ||| z)).val[U / 64]! = b.val[U / 64]! by simp [List.getElem?_set_ne (Ne.symm g)]]
        exact ⟨.inr, fun c => c.resolve_left (by omega)⟩
    · have hi' : i.val < (nats Q.val).length := by simpa [he] using hi
      rw [Finset.mem_insert, hS, List.take_succ_eq_append_getElem hi', show (nats Q.val)[i.val] = p.val by simp [nats, hp]]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (rfl | a | ⟨p', a, b⟩)
        exacts [.inr ⟨_, .inr rfl, Px⟩, .inl a, .inr ⟨p', .inl a, b⟩]
      · rintro (a | ⟨p', a | rfl, b⟩)
        exacts [.inr (.inl a), .inr (.inr ⟨p', a, b⟩), .inl (Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 ((b j).trans (Px j).symm))]
  · rintro it it' ⟨b, c⟩ e' ⟨S', M', hS⟩
    simp only [family.Covered.add_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, S', M', by rwa [List.take_of_length_le (by simp [he])] at hS⟩

theorem add_spec (W : Words64) {n : ℕ} {c L} (T : Tracks n c L) (hn : n ≤ 26) (hf : 1 ≤ c.f.val ∧ c.f.val ≤ 31) (V : U32) (h : V.val < 2 ^ n) :
    family.Covered.add c V ⦃ c' => c'.f = c.f ∧ Tracks n c' (L ++ [V.val]) ⦄ := by
  unfold family.Covered.add
  step with members_spec V as ⟨list, hl⟩
  have lt : ∀ x ∈ nats list.val, x < n := fun x hx => Finset.mem_range.1 (members_subset h (mem_listed.1 (hl ▸ hx)))
  have ln : list.val.length ≤ n := by
    rw [← nats_length, hl, ← Naming.members_card]; simpa using Finset.card_le_card (members_subset h)
  obtain ⟨lp, hp⟩ := T.picks
  step as ⟨v, hv⟩
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  refine spec_bind (Pₘ := fun w : alloc.vec.Vec (alloc.vec.Vec U32) => (w.val.length = n + 1 ∧
    ∀ s (h : s < w.val.length), w.val[s].val = [] ∨ nats w.val[s].val = sets s c.f.val 0) ∧
    ∀ P ∈ w.val[list.val.length]?, nats P.val = sets list.val.length c.f.val 0) ?_ ?_
  · have own := hp list.val.length (by omega)
    have ev : c.picks.val[list.val.length]'(by omega) = v := by simp [hv]
    split
    · split
      · step with sets_spec W list.len c.f 0#u32 hf.1 hf.2 (by simp; omega) as ⟨u, hu⟩
        step as ⟨old, back, ho, hb⟩
        refine ⟨by simp [hb, lp], fun s hs => ?_, fun P hP => ?_⟩
        · simp only [hb, alloc.vec.Vec.set_val_eq, List.getElem_set]
          split
          · rename_i g; exact .inr (by rw [hu, ← g])
          · exact hp s _
        · obtain rfl : u = P := by simpa [hb, show list.val.length < c.picks.val.length by omega] using hP
          simpa using hu
      · refine (spec_ok _).2 ⟨⟨lp, hp⟩, fun P hP => ?_⟩
        obtain rfl : v = P := by rw [List.getElem?_eq_getElem (by omega), ev] at hP; simpa using hP
        have : v.val = [] := by simpa using ‹v.val.isEmpty = true›
        rw [this]
        refine (List.eq_nil_iff_forall_not_mem.2 fun U hU => ?_).symm
        obtain ⟨u1, u2, -⟩ := mem_sets.1 hU
        have := Finset.card_le_card (members_subset u1)
        rw [Finset.card_range] at this
        have c : ¬ list.val.length ≥ c.f.val := by simpa using ‹¬ list.len ≥ c.f›
        omega
    · refine (spec_ok _).2 ⟨⟨lp, hp⟩, fun P hP => ?_⟩
      obtain rfl : v = P := by rw [List.getElem?_eq_getElem (by omega), ev] at hP; simpa using hP
      rw [ev] at own
      exact own.resolve_left (by simpa using ‹¬ v.val.isEmpty = true›)
  rintro w ⟨⟨lw, hw⟩, own⟩
  step with by_places_spec W list.deref (by rw [deref_val]; omega) (fun x hx => by
    have := lt x.val (List.mem_map_of_mem (by simpa using hx)); omega) as ⟨table, R⟩
  step as ⟨P, hP⟩
  have eP : w.val[list.val.length]? = some P := by rw [List.getElem?_eq_getElem (by omega)]; simp [hP]
  have sP := own P eP
  step with add_loop_spec W hn c.f c.count c.bits w list table P P.len (by simp) eP (by omega) lt (by simpa using R)
    (fun p hp => (mem_sets.1 (sP ▸ hp)).1) _ T.marks as ⟨b, k, S, M, hS⟩
  refine ⟨?_, lw, hw⟩
  convert M using 1
  ext x
  have p26 : 2 ^ n ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hn
  have := M.2.1
  by_cases g : x < 2 ^ n
  · have pk := picks_iff (V := V.val) (f := c.f.val) (x := x) (by omega)
    dsimp only at pk
    rw [← hl, nats_length, ← sP] at pk
    rw [hS, pk]
    simp only [Finset.mem_filter, Finset.mem_range, g, true_and, Lies, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨a, U, b | rfl, d⟩
      exacts [.inl ⟨a, U, b, d⟩, .inr ⟨a, d⟩]
    · rintro (⟨a, U, b, d⟩ | ⟨a, d⟩)
      exacts [⟨a, U, .inl b, d⟩, ⟨a, _, .inr rfl, d⟩]
  · exact ⟨fun c => absurd (Finset.mem_range.1 (Finset.mem_filter.1 c).1) g, fun c => absurd (Finset.mem_range.1 (this c)) g⟩

/-- named sets the digest alone. -/
theorem named_spec (W : Words64) (F : family.Family) (h : F.n.val < 256 ∧ F.f.val < 256 ∧ F.size.val < 256)
    (hl : F.sets.val.length < 2 ^ 32 ∧ F.signed.val.length < 2 ^ 32) : family.Family.named F ⦃ r =>
      r = { F with digest := r.digest } ∧ bytes r.digest.val = digest "seed-engine/family" (SeedEngine.Kin.familyBytes F) ⦄ := by
  have := usize_max W
  have low (x : Usize) (h : x.val < 256) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
    rw [← le_one, UScalar.cast_val_eq, Nat.mod_eq_of_lt (show _ < 2 ^ UScalarTy.U8.numBits from h)]
  unfold family.Family.named family.Family.named_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by rw [this]; simp [alloc.slice.Slice.into_vec])) fun a ha => ?_
  have la : a.val.length = 7 := by simp [ha, alloc.slice.Slice.into_vec]
  refine spec_bind (extend_spec a _ (by rw [this, la]; simp)) fun b hb => ?_
  have lb : b.val.length = 11 := by simp [hb, la]
  step as ⟨m, hm⟩
  have hm : m.val = (nats F.sets.val ++ nats F.signed.val).length := by simpa using hm
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length = 11 + 4 * k ∧
    bytes r.val = bytes b.val ++ ((nats F.sets.val ++ nats F.signed.val).take k).flatMap (le 4))
    (fun r : alloc.vec.Vec U8 => bytes r.val = bytes b.val ++ (nats F.sets.val ++ nats F.signed.val).flatMap (le 4)) _ _ _ (by simp)
    (by simp [lb]) ?_ ?_) fun all hall => ?_
  · rintro i it it' x hi e ⟨l1, l2⟩
    have hi' := hm ▸ hi
    have hi2 : i.val < F.sets.val.length + F.signed.val.length := by simpa using hi'
    simp only [family.Family.named_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (Pₘ := fun s : U32 => s.val = (nats F.sets.val ++ nats F.signed.val)[i.val]) ?_ fun s hs => ?_
    · split
      · have : i.val < F.sets.val.length := by scalar_tac
        step as ⟨s, hs⟩
        rw [List.getElem_append_left (by simpa)]; simp [nats, hs]
      · have : F.sets.val.length ≤ i.val := by scalar_tac
        step as ⟨j, hj⟩
        step as ⟨s, hs⟩
        rw [List.getElem_append_right (by simpa)]; simp [nats, hs, hj]
    · refine spec_bind (extend_spec x _ (by rw [this, l1, to_slice_val, (core.num.U32.to_le_bytes s).property]; show _ + 4 ≤ _; omega))
        fun y hy => (spec_ok _).2 ?_
      refine ⟨_, rfl, by simp [hy, l1]; omega, ?_⟩
      rw [hy, bytes_append, l2, to_slice_val, u32_to_le, List.take_succ_eq_append_getElem hi', hs, List.flatMap_append,
        List.flatMap_singleton, List.append_assoc]
  · rintro it it' x e ⟨-, l2⟩
    simp only [family.Family.named_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le hm.ge] at l2⟩
  step with digest_spec "seed-engine/family" _ (by unfold Label; decide +kernel) as ⟨d, hd⟩
  have cast : (UScalar.cast .U32 F.sets.len).val = F.sets.val.length := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using hl.1)
  rw [hd, SeedEngine.Kin.familyBytes, ← low _ h.1, ← low _ h.2.1, ← low _ h.2.2, ← cast, ← u32_to_le, ← u32_to_le]
  simp [joined, Rust.parts, hall, hb, ha, alloc.slice.Slice.into_vec]

end Refine.SeedEngine.Proof.Kin
