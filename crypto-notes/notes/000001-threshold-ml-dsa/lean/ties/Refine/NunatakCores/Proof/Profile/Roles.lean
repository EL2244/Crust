import Refine.NunatakCores.Proof.Profile.Rows
import Refine.SeedEngine.Proof.Plan.Calls
/-! # Roles -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
open Refine.SeedEngine.Batch (listed)
open Refine.SeedEngine.Batch.Proof (members_spec)
variable {p : Profile}

theorem not_bit (x : U32) {j : ℕ} (h : j < 32) : (~~~x).val.testBit j = !x.val.testBit j := by
  show (~~~x.bv).toNat.testBit j = !x.bv.toNat.testBit j
  rw [BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_not]; simp [h]
theorem members_diff (P S : U32) : members (P &&& ~~~S).val = members P.val \ members S.val := by
  ext j
  simp only [mem_members, Finset.mem_sdiff, UScalar.val_and, Nat.testBit_and, Bool.and_eq_true]
  by_cases h : j < 32 <;> simp [h, not_bit]
theorem listed_diff (P S : U32) : listed (P &&& ~~~S).val = (listed P.val).filter (!S.val.testBit ·) := by
  rw [listed, listed, List.filter_filter]
  refine List.filter_congr fun j hj => ?_
  rw [UScalar.val_and, Nat.testBit_and, not_bit _ (List.mem_range.1 hj), Bool.and_comm]
theorem mem_listed {U j : ℕ} : j ∈ listed U ↔ j ∈ members U := by simp [listed]
theorem listed_length (U : ℕ) : (listed U).length = (members U).card := (Naming.members_card U).symm
theorem members_zero : members 0 = ∅ := by ext; simp
theorem members_eq_empty (x : U32) : x.val = 0 ↔ members x.val = ∅ :=
  ⟨fun h => h ▸ members_zero, fun h => members_inj x.hBounds (by norm_num) (h.trans members_zero.symm)⟩
theorem shift_zero (x n : ℕ) : x >>> n = 0 ↔ x < 2 ^ n := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]; simp
theorem members_or (a b : U32) : members (a ||| b).val = members a.val ∪ members b.val := by
  ext j
  simp only [Finset.mem_union, mem_members, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]
  tauto
theorem members_one {x : U32} {j : ℕ} (h : x.val = 1 <<< j % U32.size) (hj : j < 32) : members x.val = {j} := by
  rw [h, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt, members_two_pow hj]
  rw [show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]]
  exact Nat.pow_lt_pow_right (by norm_num) hj
theorem helpers_length (S P : U32) : ((listed P.val).filter (!S.val.testBit ·)).length = (members P.val \ members S.val).card := by
  rw [← listed_diff, listed_length, members_diff]
theorem order_length (S P : U32) : (order S.val P.val).length = (members P.val \ members S.val).card + (members S.val).card := by
  rw [order, List.length_append, helpers_length, listed_length]
theorem _root_.Refine.NunatakCores.IsRoles.length {x : Roles} (hx : IsRoles p x) : x.order.val.length = preparing p := by
  rw [← nats_length, hx.2, order_length, Finset.card_sdiff_add_card_eq_card hx.1.2.2.1, hx.1.2.1]
theorem _root_.Refine.NunatakCores.IsRoles.lt {x : Roles} (hx : IsRoles p x) : ∀ j ∈ x.order.val, j.val < p.n.val := fun j hj => by
  have : j.val ∈ order x.signers.val x.preparers.val := hx.2 ▸ List.mem_map_of_mem hj
  have : j.val ∈ members x.preparers.val := by
    rcases List.mem_append.1 this with h | h
    exacts [mem_listed.1 (List.mem_of_mem_filter h), hx.1.2.2.1 (mem_listed.1 h)]
  simpa using members_subset hx.1.2.2.2 this

@[step] theorem roles_spec (S P : U32) (h : Row p) : Roles.new p S P ⦃ r => match r with
    | some x => IsRoles p x ∧ x.signers = S ∧ x.preparers = P
    | none => ¬ Admitted p S.val P.val ⦄ := by
  have := h.n_le
  have := @usize_big
  unfold Roles.new
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e1 : i1.val = (members S.val).card := by rw [h1, ← hi]; simp
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ (members S.val).card = T p ∧ (members P.val).card = preparing p) ?_ fun b hb => ?_
  · split
    · step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      have e4 : i4.val = (members P.val).card := by rw [h4, ← h3]; simp
      have : (members S.val).card = T p := by rw [← e1, T, ← h2]; scalar_tac
      simp only [decide_eq_true_eq, this, true_and, ← e4, ← h5]
      exact UScalar.eq_equiv _ _
    · have : ¬ (members S.val).card = T p := by rw [← e1, T, ← h2]; scalar_tac
      simp [this]
  split
  · obtain ⟨b1, b2⟩ := hb.1 ‹_›
    simp only [lift, bind_tc_ok]
    have e : (S &&& ~~~P).val = 0 ↔ members S.val ⊆ members P.val := by rw [members_eq_empty, members_diff, Finset.sdiff_eq_empty_iff_subset]
    split
    · have : ¬ (S &&& ~~~P).val = 0 := by scalar_tac
      exact spec_ok _ |>.2 fun a => this (e.2 a.2.2.1)
    have b3 := e.1 (by simpa using ‹¬ (S &&& ~~~P != 0#u32) = true›)
    step as ⟨i5, h5⟩
    split
    · have : ¬ i5.val = 0 := by scalar_tac
      exact spec_ok _ |>.2 fun a => this (h5 ▸ (shift_zero _ _).2 a.2.2.2)
    have b4 : P.val < 2 ^ p.n.val := (shift_zero _ _).1 (by rw [← h5]; scalar_tac)
    step as ⟨o, ho⟩
    step as ⟨v, hv⟩
    have lo : o.val.length ≤ 32 := by rw [← nats_length, ho, listed_length]; exact Naming.members_le _
    have lv : v.val.length ≤ 32 := by rw [← nats_length, hv, listed_length]; exact Naming.members_le _
    refine spec_bind (extend_spec' _ (fun _ => rfl) o _ (by simp; omega)) fun r hr => ?_
    exact spec_ok _ |>.2 ⟨⟨⟨b1, b2, b3, b4⟩, by simp only [hr, nats_append, deref_val, ho, hv, listed_diff, order]⟩, rfl, rfl⟩
  · exact spec_ok _ |>.2 fun a => ‹¬ _› (hb.2 ⟨a.1, a.2.1⟩)
@[step] theorem admits_spec (S A : U32) (h : Row p) : Profile.admits p S A ⦃ r => (r = true ↔ Approve p S.val A.val) ⦄ := by
  have := h.n_le
  unfold Profile.admits Approve
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  have e1 : i1.val = (members A.val).card := by rw [h1, ← hi]; simp
  have e : (A &&& S).val = 0 ↔ Disjoint (members A.val) (members S.val) := by rw [UScalar.val_and]; exact and_eq_zero_iff A.hBounds
  split
  · have b1 : (members A.val).card = p.approvers.val := by rw [← e1]; scalar_tac
    simp only [lift, bind_tc_ok]
    split
    · have b2 := e.1 (by scalar_tac)
      step as ⟨i3, h3⟩
      simp only [decide_eq_true_eq, b1, b2, true_and, ← shift_zero, ← h3]
      exact UScalar.eq_equiv _ _
    · have : ¬ (A &&& S).val = 0 := by scalar_tac
      simp [mt e.2 this]
  · have : ¬ (members A.val).card = p.approvers.val := by rw [← e1]; scalar_tac
    simp [this]
set_option linter.unusedVariables false in
@[step] theorem narrow_spec (x : Roles) (i : Usize) (h : Row p) (hx : IsRoles p x) :
    Roles.narrow x i ⦃ r => members r.val = narrow x.signers.val x.preparers.val i.val ⦄ := by
  have c : (members x.signers.val).card = p.f.val + 1 := hx.1.1
  unfold Roles.narrow narrow
  step as ⟨v, hv⟩
  have lv : v.val.length = (members x.signers.val).card := by rw [← nats_length, hv, listed_length]
  simp only [lift, bind_tc_ok]
  step as ⟨k, hk⟩
  have ek : k.val = i.val % (members x.signers.val).card := by rw [hk, ← lv]; simp
  have : k.val < v.val.length := by rw [ek, lv]; exact Nat.mod_lt _ (by omega)
  step as ⟨j, hj⟩
  have ej : j.val = (listed x.signers.val)[k.val]! := by rw [← hv, hj, getElem!_pos _ _ (by simpa)]; simp [nats]
  have m : j.val ∈ nats v.val := List.mem_map_of_mem (hj ▸ List.getElem_mem _)
  have : j.val < 32 := (mem_members.1 (mem_listed.1 (hv ▸ m))).1
  step as ⟨o, ho⟩
  rw [members_or, members_diff, members_one ho this, ← ek, ← ej, Finset.union_comm, Finset.insert_eq]
theorem panel_spec' (W : Words64) (x : Roles) (size i : Usize) (h0 : 0 < (members x.signers.val).card)
    (lo : (members x.signers.val).card ≤ x.order.val.length) (l32 : x.order.val.length < 2 ^ 32) (h32 : ∀ j ∈ x.order.val, j.val < 32)
    (hs : size.val < 2 ^ 32) (hi : i.val < 2 ^ 32) :
    Roles.panel x size i ⦃ r => members r.val = panelIn (nats x.order.val) (members x.signers.val).card size.val i.val ⦄ := by
  have M := Copy.usize_max W
  unfold Roles.panel Roles.panel_loop panelIn
  step as ⟨i1, h1⟩
  step as ⟨t, ht⟩
  have et : t.val = (members x.signers.val).card := by rw [ht, ← h1]; simp
  step as ⟨n, hn⟩
  have en : n.val = (nats x.order.val).length - t.val := by rw [hn, vec_len_val, nats_length]
  rw [nats_length] at en
  rw [nats_length, ← et, ← en]
  refine index_loop _ (fun k (o : U32) => members o.val =
    (Finset.range k).image fun k => (nats x.order.val)[if k < n.val then k else n.val + (k - n.val + i.val) % t.val]!) _ _ _ _ (by simp)
    (by simp [members_zero]) ?_ ?_
  · intro k it it' o hk e ho
    simp only [Roles.panel_loop.body, e, bind_tc_ok]
    have lt : (k.val - n.val + i.val) % t.val < t.val := Nat.mod_lt _ (by omega)
    refine spec_bind (Pₘ := fun y : Usize => y.val = if k.val < n.val then k.val else n.val + (k.val - n.val + i.val) % t.val) ?_ fun y hy => ?_
    · split
      · rw [if_pos (by scalar_tac)]; simp
      · have : ¬ k.val < n.val := by scalar_tac
        rw [if_neg this]
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        step as ⟨d, hd⟩
        rw [hb, ha] at hd
        step as ⟨f, hf⟩
        omega
    have : y.val < x.order.val.length := by rw [hy]; split <;> omega
    step as ⟨j, hj⟩
    have : j.val < 32 := h32 j (hj ▸ List.getElem_mem _)
    step as ⟨z, hz⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    have ej : j.val = (nats x.order.val)[y.val]! := by rw [hj, getElem!_pos _ _ (by simpa)]; simp [nats]
    rw [show o' = o ||| z by scalar_tac, members_or, ho, members_one hz this, Finset.range_add_one, Finset.image_insert, ← hy, ← ej,
      Finset.union_comm, Finset.insert_eq]
  · intro it it' o e ho
    simp only [Roles.panel_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, ho⟩
@[step] theorem panel_spec (W : Words64) (x : Roles) (size i : Usize) (h : Row p) (hx : IsRoles p x) (hs : size.val < 2 ^ 32) (hi : i.val < 2 ^ 32) :
    Roles.panel x size i ⦃ r => members r.val = panel x.signers.val x.preparers.val size.val i.val ⦄ := by
  have := h.n_le
  have c : (members x.signers.val).card = p.f.val + 1 := hx.1.1
  have lo : x.order.val.length = (members x.preparers.val \ members x.signers.val).card + (members x.signers.val).card := by
    rw [← nats_length, hx.2, order_length]
  have l32 := hx.length.trans_le h.preparing_le.2
  refine spec_mono (panel_spec' W x size i (by omega) (by omega) (by omega) (fun j hj => (hx.lt j hj).trans (by omega)) hs hi) fun r hr => ?_
  rw [hr, panelIn, panel, nats_length, lo, Nat.add_sub_cancel, hx.2]

end Refine.NunatakCores.Proof
