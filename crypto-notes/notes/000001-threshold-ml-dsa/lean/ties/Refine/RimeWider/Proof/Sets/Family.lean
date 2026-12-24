import Refine.RimeWider.Proof.Rows
import Refine.RimeWider.Proof.Sets.Calls
import Refine.RimeWider.Proof.Sets.All
/-! # Holder sets and groups -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Finset (Icc)
open Sets

theorem Sets.map_holding (l : List Parties) (G : Parties) : (holding l G).map (l[·]!) = l.filter (G ⊆ ·) := by
  have e : (List.range l.length).map (l[·]!) = l :=
    List.ext_getElem (by simp) fun i _ h => by simp [h]
  conv_rhs => rw [← e, List.filter_map]
  rfl
theorem Sets.holding_le (l : List Parties) (G : Parties) : (holding l G).length ≤ l.length :=
  (List.length_filter_le _ _).trans (by simp)
theorem Sets.holding_all (N k i : ℕ) : (holding (allSets N k) {i}).length ≤ (N - 1).choose (k - 1) := by
  rw [← List.length_map (f := ((allSets N k)[·]!)), map_holding, ← List.toFinset_card_of_nodup ((allSets_nodup N k).filter _)]
  by_cases hi : i ∈ Icc 1 N
  · have c : ((Icc 1 N).erase i).card = N - 1 := by rw [Finset.card_erase_of_mem hi]; simp
    rw [← c, ← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (·.erase i) (fun S hS => ?_) fun S hS T hT e => ?_
    · simp only [List.toFinset_filter, Finset.coe_filter, List.mem_toFinset, mem_allSets, Finset.singleton_subset_iff,
        decide_eq_true_eq, Set.mem_ofPred_eq] at hS
      exact Finset.mem_coe.2 (Finset.mem_powersetCard.2
        ⟨Finset.erase_subset_erase _ hS.1.2, by rw [Finset.card_erase_of_mem hS.2, hS.1.1]⟩)
    · simp only [List.toFinset_filter, Finset.coe_filter, List.mem_toFinset, mem_allSets, Finset.singleton_subset_iff,
        decide_eq_true_eq, Set.mem_ofPred_eq] at hS hT
      rw [← Finset.insert_erase hS.2, ← Finset.insert_erase hT.2]
      exact congrArg _ e
  · rw [List.filter_eq_nil_iff.2 fun S hS => by
      simpa using fun c => hi ((mem_allSets.1 hS).2 c)]
    simp
theorem Sets.drawSets_length (x : AllLive.Tie.Stream) (N g m : ℕ) : (drawSets x N g m).length = m := by simp [drawSets]
theorem Sets.drawSets_sub {x : AllLive.Tie.Stream} {N g m : ℕ} (hN : 0 < N) {S : Parties} (h : S ∈ drawSets x N g m) : S ⊆ Icc 1 N := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
  intro i hi
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hi
  have := Nat.mod_lt (x p).val hN
  exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
/-- The numbers of sets at the rows. -/
theorem Sets.counted {ρ : Row} (h : ρ ∈ rows) : ρ.N.choose ρ.g ≤ 2042975 ∧ ρ.N.choose ρ.T ≤ 1081575 ∧
    match ρ.estimates with | .family (c + 1) => c + 1 ≤ 29516 | _ => ρ.N.choose ρ.s ≤ 29516 := by
  obtain ⟨ρ, h9, z₀, rfl⟩ := rows_cases h
  simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at h9
  rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases z₀ <;>
    simp only [ramp, grouped, Row.g, Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel

section
variable {φ : Fns} {ρ : Row} (hF : Fills φ ρ) (hρ : ρ ∈ rows)
include hρ
theorem holders_length : (ρ.holders φ).length ≤ 2042975 := by
  have := (tame hρ).counts
  unfold Row.holders
  split_ifs
  · rw [allSets_length]; exact (counted hρ).1
  · rw [drawSets_length]; omega
theorem groups_length : (ρ.groups φ).length ≤ 29516 := by
  have := (counted hρ).2.2
  unfold Row.groups
  split <;> rename_i e
  · rw [drawSets_length]; simpa only [e] using this
  · rw [allSets_length]
    revert this
    split
    · exact absurd ‹_› (e _)
    · exact id
theorem quorums_few : ρ.N.choose ρ.T ≤ 1081575 := (counted hρ).2.1
omit hρ in
theorem Sets.held_most (i : ℕ) : (ρ.held φ i).length ≤ ρ.most := by
  unfold Row.held Row.holders Row.most
  split_ifs
  · exact holding_all _ _ _
  · exact (holding_le _ _).trans (drawSets_length ..).le
omit hρ in
theorem Sets.own_many (i : ℕ) : (ρ.own φ i).length ≤ ρ.many := by
  unfold Row.own Row.groups Row.many
  rcases ρ.estimates with _ | _ | c
  · exact holding_all _ _ _
  · exact holding_all _ _ _
  · exact (holding_le _ _).trans (drawSets_length ..).le
theorem held_length (i : ℕ) : (ρ.held φ i).length ≤ ρ.most := by have := hρ; exact held_most i
theorem own_length (i : ℕ) : (ρ.own φ i).length ≤ ρ.many := by have := hρ; exact own_many i
/-- With all holder sets, each party holds a piece. -/
theorem held_pos (h : ρ.family = 0) {i : ℕ} (hi : i ∈ ρ.parties) : 0 < (ρ.held φ i).length := by
  have := (tame hρ).sizes
  have hi := mem_parties.1 hi
  obtain ⟨U, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq (s := {i}) (t := Icc 1 ρ.N) (n := ρ.g) (by simpa using hi)
    (by simp [Row.g]) (by simp only [Nat.card_Icc, Row.g]; omega)
  rw [Row.held, ← List.length_map (f := ((ρ.holders φ)[·]!)), map_holding, Row.holders, if_pos h]
  exact List.length_pos_of_mem (List.mem_filter.2 ⟨mem_allSets.2 ⟨h3, h2⟩, by simpa using h1⟩)
theorem Sets.holders_sub {U : Parties} (h : U ∈ ρ.holders φ) : U ⊆ Icc 1 ρ.N := by
  have := (tame hρ).sizes
  unfold Row.holders at h
  split_ifs at h
  exacts [(mem_allSets.1 h).2, drawSets_sub (by omega) h]
theorem Sets.groups_sub {G : Parties} (h : G ∈ ρ.groups φ) : G ⊆ Icc 1 ρ.N := by
  have := (tame hρ).sizes
  unfold Row.groups at h
  split at h
  exacts [drawSets_sub (by omega) h, (mem_allSets.1 h).2]
include hF
theorem holders_mem {U : Parties} (h : U ∈ ρ.holders φ) : U.card = ρ.g ∧ U ⊆ Icc 1 ρ.N := ⟨hF.1 U h, holders_sub hρ h⟩
theorem groups_mem {G : Parties} (h : G ∈ ρ.groups φ) : G.card = ρ.s ∧ G ⊆ Icc 1 ρ.N := ⟨hF.2 G h, groups_sub hρ h⟩
/-- A holder set meets a signer set in 1 to min(g, T) parties. -/
theorem meets {U S : Parties} (h : U ∈ ρ.holders φ) (hS : ρ.Quorum S) : 1 ≤ (U ∩ S).card ∧ (U ∩ S).card ≤ min ρ.g ρ.T := by
  have := (tame hρ).sizes
  obtain ⟨c, s⟩ := holders_mem hF hρ h
  have a := Finset.card_union_add_card_inter U S
  have b := Finset.card_le_card (Finset.union_subset s hS.2)
  have d := Finset.card_le_card (Finset.inter_subset_left (s₁ := U) (s₂ := S))
  have e := Finset.card_le_card (Finset.inter_subset_right (s₁ := U) (s₂ := S))
  have f := hS.1
  rw [Nat.card_Icc] at b
  unfold Row.g at *
  omega
end

theorem Sets.family_text : bytes [114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8, 114#u8, 47#u8, 102#u8, 97#u8,
    109#u8, 105#u8, 108#u8, 121#u8] = Rime.ascii "rime-wider/family" := by decide +kernel
theorem Sets.groups_text : bytes [114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8, 114#u8, 47#u8, 103#u8, 114#u8,
    111#u8, 117#u8, 112#u8, 115#u8] = Rime.ascii "rime-wider/groups" := by decide +kernel
theorem Sets.low_byte (t : U16) (h : t.val < 256) : [byte (UScalar.cast .U8 t)] = le 1 t.val := by
  rw [← le_one, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simpa using h)]
theorem Sets.four_bytes (m : Usize) (h : m.val < 2 ^ 32) : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 m)).val = le 4 m.val := by
  rw [u32_to_le, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simpa using h)]
section
variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ) {x : params.Row} {ρ : Row} (hF : Fills φ ρ) (h : IsRow x ρ)
include hX hF h
theorem holders_spec : family.holders x ⦃ v => IsSets v.val (ρ.holders φ) ⦄ := by
  have big := usize_big
  have t := tame h.listed
  have z := t.sizes; have c := t.counts; have k := (counted h.listed).1
  obtain ⟨-, eT, eN, -, eF, -⟩ := h.sizes
  have fill := hF.1
  unfold family.holders
  unfold Row.holders at fill ⊢
  split_ifs with c1 c2 c2
  · refine spec_bind (g_spec h) fun g hg => ?_
    rw [← eN, ← hg]
    exact all_spec _ _ (by omega) (by rw [eN, hg]; omega)
  · exact absurd (by rw [← eF, c1]; rfl) c2
  · exact absurd (by rw [UScalar.eq_equiv, eF, c2]; rfl) c1
  · rw [if_neg c2] at fill
    unfold family.random
    simp only [lift, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    have e : bytes (alloc.vec.Vec.deref d).val = Rime.ascii "rime-wider/family" ++ le 1 ρ.T ++ le 1 ρ.N ++ le 4 ρ.family := by
      rw [deref_val, hd, hb, ha, bytes_append, bytes_append, ← eT, ← eN, ← eF, ← low_byte x.t (by omega), ← low_byte x.n (by omega),
        ← four_bytes x.family (by omega), ← family_text]
      simp only [to_slice_val, Array.make, Array.from_val, bytes_cons, bytes_nil, List.cons_append, List.nil_append]
    have eg : j.val = ρ.g := by rw [hj, hi, eT, eN]; rfl
    have := hX.sets (alloc.vec.Vec.deref d) x.n j x.family (by omega) (by omega) (by omega)
    rw [e, eN, eg, eF] at this
    exact this fill
theorem Sets.sized_spec {y : params.Size} {count : ℕ} (e2 : ρ.estimates = .family count) (hs : y.size.val = ρ.s)
    (hc : y.count.val = count) : family.sized x y ⦃ v => IsSets v.val (ρ.groups φ) ⦄ := by
  have big := usize_big
  have z := (tame h.listed).sizes; have k := (counted h.listed).2.2
  obtain ⟨-, eT, eN, -, -, -⟩ := h.sizes
  have fill := hF.2
  unfold family.sized
  unfold Row.groups at fill ⊢
  rw [e2] at k fill ⊢
  rcases count with _ | count
  · rw [if_pos (by rw [UScalar.eq_equiv, hc]; rfl)]
    dsimp only at k ⊢
    rw [← eN, ← hs]
    exact all_spec _ _ (by omega) (by rw [eN, hs]; omega)
  · rw [if_neg (by rw [UScalar.eq_equiv, hc]; simp)]
    dsimp only at k fill ⊢
    have : ρ.s ≤ 64 := by have := z.2.2.2.2.1; unfold Row.g at this; omega
    simp only [lift, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    have e : bytes (alloc.vec.Vec.deref d).val =
        Rime.ascii "rime-wider/groups" ++ le 1 ρ.T ++ le 1 ρ.N ++ le 1 ρ.s ++ le 4 (count + 1) := by
      rw [deref_val, hd, hb, ha, bytes_append, bytes_append, ← eT, ← eN, ← hs, ← hc, ← low_byte x.t (by omega),
        ← low_byte x.n (by omega), ← low_byte y.size (by omega), ← four_bytes y.count (by omega), ← groups_text]
      simp only [to_slice_val, Array.make, Array.from_val, bytes_cons, bytes_nil, List.cons_append, List.nil_append]
    have := hX.sets (alloc.vec.Vec.deref d) x.n y.size y.count (by omega) (by omega) (by omega)
    rw [e, eN, hs, hc] at this
    exact this fill
theorem groups_spec : family.groups x ⦃ v => IsSets v.val (ρ.groups φ) ⦄ := by
  have big := usize_big
  have z := (tame h.listed).sizes; have k := (counted h.listed).2.2
  have eN := h.sizes.2.2.1
  have len := groups_length (φ := φ) h.listed
  have es := h.estimates
  unfold family.groups
  rcases e1 : x.estimates with ⟨s, β⟩ | ⟨l, fixed⟩ <;> rcases e2 : ρ.estimates with _ | count <;> simp only [e1, e2] at es ⊢
  · rw [Row.groups, e2]
    rw [e2] at k
    dsimp only at k ⊢
    rw [← eN, ← es.1]
    exact all_spec _ _ (by omega) (by rw [eN, es.1]; omega)
  · obtain ⟨-, y, hl, hs, hc, -⟩ := es
    unfold family.all_sizes family.all_sizes_loop
    have ll : (Slice.len (alloc.vec.Vec.deref l)).val = 1 := by rw [Slice.len_val, Slice.length, deref_val, hl]; rfl
    refine index_loop _ (fun k (r : alloc.vec.Vec U64) => IsSets r.val (if k = 0 then [] else ρ.groups φ)) _ _ _ _
      (by simp) (by simp [IsSets, nats]) ?_ ?_
    · intro a it it' r ha e hr
      have a0 : a.val = 0 := by omega
      rw [if_pos a0] at hr
      have r0 : r.val = [] := by simpa [IsSets, nats] using hr
      unfold family.all_sizes_loop.body
      simp only [e, bind_tc_ok]
      refine spec_bind (Slice.index_usize_spec _ a (by rw [Slice.length, deref_val, hl, a0]; simp)) fun u hu => ?_
      obtain rfl : u = y := by simp [hu, a0, hl]
      refine spec_bind (sized_spec hX hF h e2 hs hc) fun v hv => ?_
      have lv := isSets_length hv
      refine spec_bind (extend_spec' core.clone.CloneU64 (fun _ => rfl) r (alloc.vec.Vec.deref v) ?_) fun w hw => ?_
      · rw [deref_val, r0, lv]; simp only [List.length_nil]; omega
      · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [if_neg (by omega), hw, r0, deref_val]
        exact hv
    · intro it it' r e hr
      unfold family.all_sizes_loop.body
      simp only [e, bind_tc_ok]
      rw [ll, if_neg (by omega)] at hr
      exact (spec_ok _).2 ⟨_, rfl, hr⟩
end
end Refine.RimeWider
