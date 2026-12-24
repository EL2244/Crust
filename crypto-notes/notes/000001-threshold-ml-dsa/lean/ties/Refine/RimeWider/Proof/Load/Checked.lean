import Refine.RimeWider.Proof.Group
import Refine.RimeWider.Proof.Share
import Refine.RimeWider.Proof.Test
/-! # The key check over lists of signer sets -/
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

/-- Filtering words by their sets is filtering the sets. -/
theorem sets_filter {v : List U64} {l : List Parties} (h : IsSets v l) (hl : ∀ S ∈ l, S ⊆ Icc 1 64) (i : ℕ) :
    IsSets (v.filter (i ∈ setOf ·.val)) (l.filter (i ∈ ·)) := by
  induction l generalizing v with
  | nil => cases v with
    | nil => rfl
    | cons _ _ => simp [IsSets, nats] at h
  | cons S l ih => cases v with
    | nil => simp [IsSets, nats] at h
    | cons s v =>
      have h' : s.val = bitset S ∧ IsSets v l := by simpa [IsSets, nats] using h
      have e : setOf s.val = S := by rw [h'.1, setOf_bitset (hl S (by simp))]
      have k := ih h'.2 fun T hT => hl T (by simp [hT])
      simp only [List.filter_cons, e]
      split_ifs
      · show nats (s :: _) = bitset S :: _
        rw [← h'.1]; exact congrArg _ k
      · exact k
/-- A word of the list names a set of the list, and each set has its word. -/
theorem sets_mem {v : List U64} {l : List Parties} (h : IsSets v l) (hl : ∀ S ∈ l, S ⊆ Icc 1 64) (P : Parties → Prop) :
    (∀ s ∈ v, P (setOf s.val)) ↔ ∀ S ∈ l, P S := by
  have e : v.map (fun s => setOf s.val) = l := by
    have k := congrArg (List.map setOf) h
    rw [nats, List.map_map, List.map_map] at k
    refine k.trans ?_
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun S hS => setOf_bitset (hl S hS)
  rw [← e, List.forall_mem_map]

variable [rime_wider.Ext] {φ : Fns} {x : party.Signer} {a : Signer} (h : IsKept φ x a)
include h
omit [rime_wider.Ext] h in
theorem sets_spec (h : IsKeyed φ x a) : party.Signer.sets x ⦃ v => IsSets v.val ((allSets a.g.ρ.N a.g.ρ.T).filter (a.i ∈ ·)) ⦄ := by
  have hr := h.group.row
  have ⟨_, _, n64, _⟩ := (tame hr.listed).sizes
  have few := quorums_few hr.listed
  unfold party.Signer.sets
  refine spec_bind (all_spec _ _ (by rw [hr.sizes.2.2.1]; exact n64) (by rw [hr.sizes.2.2.1, hr.sizes.2.1]; omega)) fun v hv => ?_
  refine spec_mono (with_spec _ _) fun w hw => ?_
  rw [hw, deref_val, h.party.1]
  rw [hr.sizes.2.2.1, hr.sizes.2.1] at hv
  exact sets_filter hv (fun S hS => (mem_allSets.1 hS).2.trans (Finset.Icc_subset_Icc_right n64)) _
theorem block_passes_spec (l : Slice U64) (hl : l.val.length ≤ 24) (hq : ∀ s ∈ l.val, a.g.ρ.Quorum (setOf s.val) ∧ a.i ∈ setOf s.val) :
    party.Signer.block_passes x l ⦃ b => b = true ↔ ∀ s ∈ l.val, KeyCheck a.g.ρ (a.rest φ (setOf s.val)) ⦄ := by
  have hi := h.party
  unfold party.Signer.block_passes
  refine spec_bind (shares_and_rests_spec h.group.fills h.group.row x.i (hi.1 ▸ hi.2) _ _ _ _
    (by simp only [deref_val]; rw [hi.1]; exact h.holds) l hl (by rw [hi.1]; exact hq)) fun v hv => ?_
  have len := hv.length_eq
  unfold party.Signer.block_passes_loop
  refine spec_mono (all_loop _ (fun j => KeyCheck a.g.ρ (a.rest φ (setOf (l.val[j]!).val))) _ _ _ (by simp) ?_ ?_) fun b hb => ?_
  · intro i it it' f _ hlt e
    have hlt : i.val < v.val.length := by simpa using hlt
    simp only [party.Signer.block_passes_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_index v i hlt) ?_
    rintro ⟨y, w⟩ ey
    have k := List.forall₂_iff_get.1 hv |>.2 i.val hlt (len ▸ hlt)
    simp only [List.get_eq_getElem] at k
    rw [getElem!_pos v.val _ hlt] at ey
    rw [← ey, hi.1] at k
    refine spec_bind (passes_spec h.group.row w k.2.1 k.2.2.2) fun b1 e1 => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, e1, getElem!_pos l.val _ (len ▸ hlt)]; rfl
  · intro it it' f e
    simp only [party.Signer.block_passes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [hb]
    simp only [true_and, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
    constructor
    · intro k s hs
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      have := k j (by simp) (by omega)
      rwa [getElem!_pos l.val _ hj] at this
    · intro k j _ hj
      rw [getElem!_pos l.val _ (by omega)]
      exact k _ (List.getElem_mem _)
theorem blocks_pass_spec (l : Slice U64) (hl : l.val.length < 2 ^ 31)
    (hq : ∀ s ∈ l.val, a.g.ρ.Quorum (setOf s.val) ∧ a.i ∈ setOf s.val) :
    party.Signer.blocks_pass x l ⦃ b => b = true ↔ ∀ s ∈ l.val, KeyCheck a.g.ρ (a.rest φ (setOf s.val)) ⦄ := by
  have big := usize_big
  unfold party.Signer.blocks_pass party.Signer.blocks_pass_loop
  refine loop.spec_decr_nat (fun s => l.val.length - s.2.val) (fun s => s.2.val ≤ l.val.length ∧
    (s.1 = true ↔ ∀ t ∈ l.val.take s.2.val, KeyCheck a.g.ρ (a.rest φ (setOf t.val)))) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨f, st⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold party.Signer.blocks_pass_loop.body
  dsimp only
  split_ifs with c
  · have c : st.val < l.val.length := by simpa using c
    have eb : party.BLOCK.val = 24 := by unfold party.BLOCK; rfl
    step as ⟨i2, e2⟩
    have em : core.cmp.Ord.min.trait_default core.cmp.OrdUsize l.len i2 ⦃ r => r.val = min l.len.val i2.val ⦄ := by step*
    refine spec_bind em fun en een => ?_
    simp only [Slice.len_val, Slice.length] at een
    refine spec_bind (slice_range l st en (by omega) (by omega)) fun s es => ?_
    have sub : ∀ t ∈ s.val, t ∈ l.val := fun t ht => List.mem_of_mem_drop (List.mem_of_mem_take (es ▸ ht))
    refine spec_bind (block_passes_spec h s (by rw [es, List.length_take]; omega) fun t ht => hq t (sub t ht)) fun b eb' => ?_
    refine (spec_ok _).2 ⟨show en.val ≤ _ by omega, ?_, show _ - en.val < _ by omega⟩
    dsimp only
    rw [Bool.and_eq_true, h2, eb', es, show en.val = st.val + (en.val - st.val) by omega, List.take_add,
      show st.val + (en.val - st.val) - st.val = en.val - st.val by omega, List.forall_mem_append]
  · have c : l.val.length ≤ st.val := by simpa using c
    refine (spec_ok _).2 ?_
    show f = true ↔ _
    rw [h2, List.take_of_length_le c]
theorem checked_in_spec (l : Slice U64) (hl : l.val.length < 2 ^ 31) : party.Signer.checked_in x l ⦃ b => b = true ↔
    ∀ s ∈ l.val, (a.g.ρ.Quorum (setOf s.val) ∧ a.i ∈ setOf s.val) ∧ KeyCheck a.g.ρ (a.rest φ (setOf s.val)) ⦄ := by
  have hr := h.group.row
  have ⟨_, _, n64, _⟩ := (tame hr.listed).sizes
  unfold party.Signer.checked_in
  refine spec_bind (quorums_spec _ _ l x.i (by rw [hr.sizes.2.2.1]; exact n64)) fun b eb => ?_
  rw [hr.sizes.2.2.1, hr.sizes.2.1, h.party.1] at eb
  have eq : b = true ↔ ∀ s ∈ l.val, a.g.ρ.Quorum (setOf s.val) ∧ a.i ∈ setOf s.val := by
    rw [eb]; simp only [Row.Quorum, and_assoc]
  split_ifs with c
  · rw [h.kept]
    refine spec_mono (blocks_pass_spec h l hl (eq.1 c)) fun r er => ?_
    rw [er]
    exact ⟨fun k s hs => ⟨eq.1 c s hs, k s hs⟩, fun k s hs => (k s hs).2⟩
  · refine (spec_ok _).2 ⟨fun k => (by cases k), fun k => absurd (eq.2 fun s hs => (k s hs).1) c⟩
theorem checked_spec : party.Signer.checked x ⦃ b => b = true ↔ a.Checked φ ⦄ := by
  have hr := h.group.row
  have ⟨_, _, n64, _⟩ := (tame hr.listed).sizes
  have few := quorums_few hr.listed
  unfold party.Signer.checked
  refine spec_bind (sets_spec h.toIsKeyed) fun v hv => ?_
  have len : v.val.length ≤ 1081575 := by
    have k := congrArg List.length hv
    rw [nats_length, List.length_map] at k
    rw [k]
    exact (List.length_filter_le _ _).trans (by rw [allSets_length]; exact few)
  refine spec_mono (checked_in_spec h _ (by rw [deref_val]; omega)) fun b eb => ?_
  rw [eb, deref_val, sets_mem hv (fun S hS => (mem_allSets.1 (List.mem_filter.1 hS).1).2.trans (Finset.Icc_subset_Icc_right n64))
    fun S => (a.g.ρ.Quorum S ∧ a.i ∈ S) ∧ KeyCheck a.g.ρ (a.rest φ S)]
  simp only [List.mem_filter, mem_allSets, decide_eq_true_eq, Signer.Checked, Row.Quorum]
  exact ⟨fun k S q i => (k S ⟨q, i⟩).2, fun k S ⟨q, i⟩ => ⟨⟨q, i⟩, k S q i⟩⟩
end Refine.RimeWider.Load
