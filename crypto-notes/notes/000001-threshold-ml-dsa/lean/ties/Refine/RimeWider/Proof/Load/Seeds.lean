import Refine.RimeWider.Proof.Group
/-! # Seeds by place, and the keys of sets and pairs -/
noncomputable section
namespace Refine.RimeWider.Load
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index slice_index slice_range vec_range vec_range_mut)
open Finset (Icc)

theorem map_get_range {T : Type} [Inhabited T] (l : List T) : (List.range l.length).map (l[·]!) = l :=
  List.ext_getElem (by simp) fun j h1 h2 => by simp [h2]
theorem held_nodup (φ : Fns) (ρ : Row) (i : ℕ) : (ρ.held φ i).Nodup := (holding_sorted _ _).imp ne_of_lt
/-- The places, among those that i holds, of the sets that contain G, for i in G. -/
theorem holding_held (l : List Parties) {i : ℕ} {G : Parties} (hi : i ∈ G) :
    (holding ((holding l {i}).map (l[·]!)) G).map ((holding l {i})[·]!) = holding l G := by
  generalize e : holding l {i} = held
  have k : holding (held.map (l[·]!)) G = (List.range held.length).filter ((fun m => decide (G ⊆ l[m]!)) ∘ (held[·]!)) := by
    rw [holding, List.length_map]
    refine List.filter_congr fun a ha => ?_
    have ha := List.mem_range.1 ha
    simp only [Function.comp, getElem!_pos (held.map (l[·]!)) a (by simpa using ha), List.getElem_map, getElem!_pos held a ha]
  rw [k, ← List.filter_map, map_get_range, ← e, holding, holding, List.filter_filter]
  refine List.filter_congr fun m _ => ?_
  by_cases c : G ⊆ l[m]!
  · simp only [c, decide_true, Bool.true_and, decide_eq_true_eq]
    exact Finset.singleton_subset_iff.2 (c hi)
  · simp only [c, decide_false, Bool.false_and]
/-- The seed at place m, among the seeds of the pieces that i holds. -/
def seedAt (φ : Fns) (ρ : Row) (i : ℕ) (seeds : Bytes) (m : ℕ) : Bytes := part seeds (32 * (ρ.held φ i).idxOf m) 32
theorem seedAt_get (φ : Fns) (ρ : Row) (i : ℕ) (seeds : Bytes) {a : ℕ} (h : a < (ρ.held φ i).length) :
    seedAt φ ρ i seeds (ρ.held φ i)[a]! = part seeds (32 * a) 32 := by
  rw [seedAt, getElem!_pos _ a h, (held_nodup φ ρ i).idxOf_getElem]
theorem common_eq (φ : Fns) (ρ : Row) {i : ℕ} {G : Parties} (hi : i ∈ G) (seeds : Bytes) :
    (holding ((ρ.held φ i).map ((ρ.holders φ)[·]!)) G).flatMap (fun a => part seeds (32 * a) 32) =
      (holding (ρ.holders φ) G).flatMap (seedAt φ ρ i seeds) := by
  rw [← holding_held (ρ.holders φ) hi, List.flatMap_map]
  refine List.flatMap_congr fun a ha => ?_
  have := (mem_holding.1 ha).1
  rw [List.length_map] at this
  exact (seedAt_get φ ρ i seeds this).symm
theorem nats_get {ty : UScalarTy} (l : List (UScalar ty)) {j : ℕ} (h : j < l.length) : (nats l)[j]! = (l[j]!).val := by
  rw [getElem!_pos (nats l) j (by simpa using h), getElem!_pos l j h]; simp [nats]
theorem take_succ_get {T : Type} [Inhabited T] (l : List T) {j : ℕ} (h : j < l.length) : l.take (j + 1) = l.take j ++ [l[j]!] := by
  rw [getElem!_pos l j h, List.take_succ_eq_append_getElem h]
theorem bytes_part (l : List U8) (a n : ℕ) : bytes (part l a n) = part (bytes l) a n := by
  rw [part, part, bytes_take, bytes_drop]

theorem seeds_of_spec (seeds : Slice U8) (places : Slice Usize) (hl : places.val.length ≤ 2 ^ 20)
    (h : ∀ m ∈ nats places.val, 32 * m + 32 ≤ seeds.val.length) : party.seeds_of seeds places
      ⦃ v => bytes v.val = (nats places.val).flatMap fun m => part (bytes seeds.val) (32 * m) 32 ⦄ := by
  have big := usize_big
  have hs := seeds.property
  unfold party.seeds_of
  step as ⟨n, en⟩
  simp only [Slice.len_val, Slice.length] at en
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun v ⟨ev, _⟩ => spec_bind (wiped_new_spec _ _) fun out eo => ?_
  unfold party.seeds_of_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length = n.val ∧
    bytes (o.val.take (32 * k)) = ((nats places.val).take k).flatMap fun m => part (bytes seeds.val) (32 * m) 32) _ _ _ _
    (by simp) ⟨by rw [eo, ev, List.length_replicate], by simp⟩ ?_ ?_
  · rintro m it it' o hm e ⟨l1, l2⟩
    have hm : m.val < places.val.length := by simpa using hm
    simp only [party.seeds_of_loop.body, e, bind_tc_ok]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (vec_range_mut o i i2 (by omega) (by omega)) ?_
    rintro ⟨s, back⟩ ⟨es, eb⟩
    refine spec_bind (slice_index places m hm) fun i3 e3 => ?_
    have b3 : 32 * i3.val + 32 ≤ seeds.val.length := h _ (by
      rw [e3, ← nats_get _ hm, getElem!_pos _ _ (by simpa using hm)]; exact List.getElem_mem _)
    step as ⟨i4, e4⟩
    refine spec_bind (slice_index places m hm) fun i5 e5 => ?_
    rw [← e3] at e5; subst e5
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    refine spec_bind (slice_range seeds i4 i7 (by omega) (by omega)) fun s1 es1 => ?_
    have n1 : s1.val.length = 32 := by rw [es1, List.length_take, List.length_drop]; omega
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s s1 (by
      simp only [Slice.length, n1, es, List.length_take, List.length_drop]; omega)) fun s2 e2' => ?_
    subst e2'
    have k := eb s2 (by omega)
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [k]; simp only [List.length_append, List.length_take, List.length_drop]; omega
    · rw [k, List.take_left' (by simp only [List.length_append, List.length_take]; omega), bytes_append,
        take_succ_get _ (by simpa using hm), List.flatMap_append, ← l2, e0, nats_get _ hm, ← e3, es1]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, part]
      rw [e4, show i7.val - 32 * i5.val = 32 by omega, bytes_take 32, bytes_drop]
  · rintro it it' o e ⟨l1, l2⟩
    simp only [party.seeds_of_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [Slice.len_val, Slice.length] at l2
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by simp)] at l2
    exact l2
theorem held_at_spec (holders : Slice U64) (mine : Slice Usize) {l : List Parties} (hh : IsSets holders.val l)
    (h : ∀ m ∈ nats mine.val, m < l.length) : party.held_at holders mine ⦃ v => IsSets v.val ((nats mine.val).map (l[·]!)) ⦄ := by
  have hm := mine.property
  have len : holders.val.length = l.length := by simpa using congrArg List.length hh
  unfold party.held_at party.held_at_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U64) => IsSets o.val (((nats mine.val).take k).map (l[·]!))) _ _ _ _
    (by simp) (by simp [IsSets, nats]) ?_ ?_
  · rintro m it it' o hm e l1
    have hm : m.val < mine.val.length := by simpa using hm
    have lo : o.val.length = m.val := by
      have := congrArg List.length l1
      simp only [nats_length, List.length_map, List.length_take] at this; omega
    simp only [party.held_at_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_index mine m hm) fun i ei => ?_
    have b : i.val < l.length := h _ (by
      rw [ei, ← nats_get _ hm, getElem!_pos _ _ (by simpa using hm)]; exact List.getElem_mem _)
    refine spec_bind (slice_index holders i (by omega)) fun s es => ?_
    step as ⟨o1, e1⟩
    refine ⟨_, rfl, ?_⟩
    rw [IsSets, e1, nats_append, l1, take_succ_get _ (by simpa using hm), List.map_append, List.map_append, nats_get _ hm, ← ei]
    congr 1
    have k := nats_get holders.val (j := i.val) (by omega)
    rw [hh, getElem!_pos (l.map bitset) _ (by simpa using b), List.getElem_map] at k
    simp only [nats, List.map_cons, List.map_nil, es, ← k, getElem!_pos l i.val b]
  · rintro it it' o e l1
    simp only [party.held_at_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at l1

variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {ρ : Row} (hF : Fills φ ρ) (hρ : ρ ∈ rows) {i : ℕ} (held : Slice U64)
  (hh : IsSets held.val ((ρ.held φ i).map ((ρ.holders φ)[·]!))) (seeds : Slice U8) (hl : seeds.val.length = 32 * (ρ.held φ i).length)
omit [rime_wider.Ext] in
theorem held_within (hF : Fills φ ρ) (hρ : ρ ∈ rows) (i : ℕ) : ∀ S ∈ (ρ.held φ i).map ((ρ.holders φ)[·]!), S ⊆ Icc 1 64 := by
  intro S hS
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hS
  have b := (mem_holding.1 hm).1
  rw [getElem!_pos _ m b]
  exact (holders_mem hF hρ (List.getElem_mem b)).2.trans (Finset.Icc_subset_Icc_right (tame hρ).sizes.2.2.1)
include hX hF hρ hh hl
theorem common_key_spec (set : U64) (hi : i ∈ setOf set.val) : party.common_key set held seeds
    ⦃ k => bytes k.val = keyOf φ ρ (seedAt φ ρ i (bytes seeds.val)) (setOf set.val) ⦄ := by
  have most := (held_length (φ := φ) hρ i).trans (tame hρ).counts.1
  unfold party.common_key
  refine spec_bind (holding_spec held set hh (held_within hF hρ i)) fun v ev => ?_
  have b : ∀ m ∈ nats v.val, m < (ρ.held φ i).length := fun m hm => by
    have := (mem_holding.1 (ev ▸ hm)).1; rwa [List.length_map] at this
  have lv : v.val.length ≤ (ρ.held φ i).length := by
    rw [← nats_length, ev, holding]
    exact (List.length_filter_le _ _).trans (by simp)
  refine spec_bind (seeds_of_spec seeds _ (by rw [deref_val]; omega)
    fun m hm => by rw [deref_val] at hm; have := b m hm; omega) fun w ew => ?_
  refine spec_mono (hX.groupKey set _) fun k ek => ?_
  rw [ek, keyOf, deref_val, ew, deref_val, ev, common_eq φ ρ hi, bitset_setOf (by have := set.hBounds; simpa using this)]
  rfl
theorem keys_of_spec (n p : U16) (hn : n.val = ρ.N) (hp : p.val = i) (hi : i ∈ ρ.parties) : party.keys_of n p held seeds ⦃ v =>
    v.val.map (bytes ·.val) = ρ.parties.map fun j =>
      if j = i then φ.H "own-key" [le 2 i, bytes seeds.val] 32 else keyOf φ ρ (seedAt φ ρ i (bytes seeds.val)) {i, j} ⦄ := by
  have big := usize_big
  have n64 := (tame hρ).sizes.2.2.1
  have ⟨i1, i2⟩ := mem_parties.1 hi
  generalize ef : (fun j => if j = i then φ.H "own-key" [le 2 i, bytes seeds.val] 32
    else keyOf φ ρ (seedAt φ ρ i (bytes seeds.val)) {i, j}) = f
  have one : ∀ j : U16, 1 ≤ j.val → j.val ≤ ρ.N → party.key_of p j held seeds ⦃ k => bytes k.val = f j.val ⦄ := by
    intro j j1 j2
    unfold party.key_of
    subst ef
    split_ifs with c
    · refine spec_mono (hX.ownKey p seeds) fun k ek => ?_
      rw [ek, c, hp]; exact (if_pos rfl).symm
    · refine spec_bind (one_spec p (by omega)) fun a ea => spec_bind (one_spec j (by omega)) fun b eb => ?_
      simp only [lift, bind_tc_ok]
      have e : setOf (a ||| b).val = {i, j.val} := by rw [setOf_or, ea, eb, hp]; rfl
      refine spec_mono (common_key_spec hX hF hρ held hh seeds hl _ (by rw [e]; simp)) fun k ek => ?_
      rw [ek, e]
      exact (if_neg fun d => c (by scalar_tac)).symm
  unfold party.keys_of
  step as ⟨top, et⟩
  unfold party.keys_of_loop
  refine span_loop steps16 _ (fun k (o : alloc.vec.Vec (Array U8 32#usize)) => o.val.map (bytes ·.val) = (List.range' 1 (k - 1)).map f)
    _ _ _ _ (by simp) ?_ ?_
  · rintro j it it' o j1 j2 e l1
    have j1 : 1 ≤ j.val := by simpa using j1
    have lo : o.val.length = j.val - 1 := by simpa using congrArg List.length l1
    simp only [party.keys_of_loop.body, e, bind_tc_ok]
    refine spec_bind (one j j1 (by omega)) fun k ek => ?_
    step as ⟨o1, e1⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [e1, List.map_append, l1, show j.val + 1 - 1 = (j.val - 1) + 1 by omega, List.range'_concat, List.map_append]
    simp only [List.map_cons, List.map_nil, ek]
    rw [show 1 + 1 * (j.val - 1) = j.val by omega]
  · rintro it it' o e l1
    simp only [party.keys_of_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [l1, Row.parties]
    congr 2
    have : (1#u16).val = 1 := rfl
    omega
end Refine.RimeWider.Load
