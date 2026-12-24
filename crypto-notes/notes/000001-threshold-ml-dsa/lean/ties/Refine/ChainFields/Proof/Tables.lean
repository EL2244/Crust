import Refine.ChainFields.Proof.Sides
import Refine.Seed.Proof.Bridge.Code
import Refine.Seed.Proof.Parse
/-! # The table of a session answers -/
noncomputable section
namespace Refine.ChainFields
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_fields Spec Classical
open Common (Bytes)

open Refine.Seed Refine.Seed.Bridge
set_option linter.unusedSectionVars false
attribute [-simp] List.ofFn_succ Fin.ofNat_eq_cast

theorem u16_val (j : U16) : u16 j.val = j := UScalar.eq_of_val_eq (Nat.mod_eq_of_lt j.hBounds)
theorem val_u16 {j : ℕ} (h : j ≤ 128) : (u16 j).val = j := Nat.mod_eq_of_lt (by show j < 2 ^ 16; omega)
theorem vecOf_val {b : Bytes} (h : b.length ≤ Usize.max) : (vecOf b).val = Rust.unbytes b := by simp [vecOf, h]
theorem vecOf_bytes (v : alloc.vec.Vec U8) : vecOf (Rust.bytes v.val) = v :=
  alloc.vec.Vec.ext _ _ (by rw [vecOf_val (by simp), Rust.unbytes_bytes])
theorem ofFn_key (a : Array U8 32#usize) : List.ofFn (key a) = Rust.bytes a.val := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < a.val.length := by simpa using h2
  simp [key, Rust.bytes, List.getElem?_eq_getElem this]

variable {st : varve.setup.Setup}
/-- The row that a view reads. -/
abbrev rowAt (st : varve.setup.Setup) (view : ℕ) : Session.Rows st := .ofNat _ ((rowOfView st.plan view).getD 1 - 1)
theorem rowAt_val (hs : SetupOk st) {view u : ℕ} (h : rowOfView st.plan view = some u) :
    (rowAt st view).val + 1 = u ∧ u ≤ rowsOf st.plan := by
  obtain ⟨h1, h2, -⟩ := (Refine.Seed.Proof.layout st.plan hs.2.2.2.2).1 view u h
  simp only [rowAt, Fin.val_ofNat, h, Option.getD_some]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem pad_length (v : Session.Rows st) (y : (Session.model st).Pad v) :
    21 ≤ (padList y).length ∧ (padList y).length ≤ 226 := by
  have : (padList y).length = 21 + (padLen st.plan (v.val + 1) - 21) := by
    unfold padList; rw [List.length_append, List.length_ofFn, List.length_ofFn]; rfl
  rw [this]; unfold padLen; split <;> omega

theorem passes_shaped {st : varve.setup.Setup} (hs : SetupOk st) (O) (t : Made st) (hd view j keys)
    (h : (answers O t hd).check view j keys) : Shaped st.n.val keys := by
  have hf : st.f.val = faults st.n.val := by have := hs.2.2.1; unfold faults; omega
  simp only [answers, Session.shows, Option.isSome_iff_exists, Option.bind_eq_some_iff] at h
  obtain ⟨_, J, hJ, -⟩ := h
  unfold decodeField at hJ
  split at hJ
  · split at hJ
    · rename_i l; exact .inl (by simpa using l)
    · cases hJ
  · split at hJ
    · dsimp only at hJ
      split at hJ
      · rename_i l
        have l1 : keys.length = long (faults st.n.val) := by rw [long, ← hf]; simpa using l.1
        exact .inr ⟨l1, l1.ge, l.2.1, hf ▸ l.2.2.1⟩
      · cases hJ
    · cases hJ

section
variable [Ext] {O : Calls} {p : votes.Prepared} {t : Made p.setup.val}

theorem place_spec (hs : SetupOk p.setup.val) (hx : Session.TableIs O.H t p.table) (view : U64) :
    votes.Prepared.row p view ⦃ o => o.map (·.val + 1) = rowOfView p.setup.val.plan view.val ⦄ := by
  have len : p.table.rows.val.length = rowsOf p.setup.val.plan := by
    have := congrArg List.length hx.2.2.1
    have h1 := hs.2.2.2.2.1
    simp only [List.length_map, Session.rows, List.length_finRange] at this
    unfold rowsOf at this ⊢; omega
  simp only [votes.Prepared.row, deref_arc, bind_tc_ok]
  refine spec_mono (Refine.Seed.Proof.row_places p.table _ view hs.2.2.2.2) fun o ho => ?_
  cases e : rowOfView p.setup.val.plan view.val with
  | none => simpa [e] using ho
  | some u =>
    obtain ⟨h1, h2⟩ := rowAt_val hs e
    rw [e, Option.bind_some, if_pos (by simpa [len] using h2)] at ho
    obtain ⟨r, rfl, hr⟩ := Option.map_eq_some_iff.1 ho
    simp; omega

theorem index_row {i : Usize} {rw} (h : p.table.rows.val[i.val]? = some rw) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice varve.table.Row) p.table.rows i = ok rw := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec p.table.rows i hi)
  simpa using e

theorem answered (hO : CallsAre O) (hs : SetupOk p.setup.val) (ht : Formed t) (hx : Session.TableIs O.H t p.table) :
    Answers p (answers O t p.table.head) := by
  have big := Rust.usize_big
  refine ⟨rfl, hs.2.1, rfl, by have := hs.2.1; have := hs.2.2.1; show p.setup.val.f.val ≤ 128; omega, rfl, fun view => ?_⟩
  refine spec_mono (place_spec hs hx view) fun o ho => ⟨by simp [answers, ← ho], ?_⟩
  rintro row rfl
  have e : rowOfView p.setup.val.plan view.val = some (row.val + 1) := ho.symm
  have v : (rowAt p.setup.val view.val).val = row.val := by have := (rowAt_val hs e).1; omega
  obtain ⟨rw, h1, -, h2, h3⟩ := Bridge.Proof.reads O _ t p.table hO hs ht hx (rowAt p.setup.val view.val)
  rw [v] at h1 h2 h3
  refine ⟨fun j keys => ?_, fun voters fields => ?_⟩
  · simp only [votes.Prepared.check, gave_eq, index_row h1, deref_arc, bind_tc_ok]
    refine spec_bind (h2 view j keys) fun r ⟨_, hr⟩ => ?_
    rw [if_pos e] at hr
    simp only [answers, u16_val, Rust.unbytes_bytes, spec_ok]
    rw [← hr]; simp
  · simp only [votes.Prepared.open, index_row h1, deref_arc, bind_tc_ok]
    refine spec_bind (h3 view voters fields) fun r ⟨red, hr⟩ => ?_
    rw [if_pos e] at hr
    have a : (Rust.nats voters.val).map u16 = voters.val := by simp [Rust.nats, Function.comp_def, u16_val]
    have b : (Rust.owned fields.val).map vecOf = fields.val := by simp [Rust.owned, Function.comp_def, vecOf_bytes]
    simp only [answers, a, b]
    cases hy : openedBy O t p.table.head (rowAt p.setup.val view.val) voters.val fields.val with
    | none =>
      rw [hy] at hr
      obtain rfl : r = none := Option.map_eq_none_iff.1 hr
      exact Rust.try_none rfl ((spec_ok _).2 rfl)
    | some y =>
      rw [hy] at hr
      obtain ⟨⟨seed, value⟩, rfl, hv⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨k1, k2⟩ := Prod.mk.inj hv
      refine Rust.try_some ?_
      have is : Session.Proof.Is value.val (padList y) := Session.Proof.is_iff.2 ⟨red _ rfl, k2⟩
      have pl := pad_length _ y
      have lv := is.len
      have hW : varve.setup.WIDTH.val = 21 := by unfold varve.setup.WIDTH; rfl
      simp only [uncurry_apply_pair]
      step as ⟨s, hs⟩
      refine spec_bind (Session.Proof.packed_is s (l := (padList y).drop 21) (by rw [hs, hW]; exact is.drop 21)
        (by unfold packedLen; simp; omega)) fun w hw => ?_
      step as ⟨c, hc⟩
      show some (Rust.bytes seed.val, Rust.bytes c.val) = some (List.ofFn (O.seed t.run.1 view.val
        (Session.packF (List.ofFn (n := 21) y.1))), (Session.packF ((padList y).drop 21)).map (Fin.ofNat 256))
      rw [← k1, ofFn_key, ← hw, of_nats, hc]

theorem sound (hs : SetupOk p.setup.val) (ha : Accepted p.setup.val p.table) : (answers O t p.table.head).Sound := by
  have big := Rust.usize_big
  have shape := passes_shaped hs O t p.table.head
  obtain ⟨-, hn, hf, hT, -⟩ := hs
  refine ⟨⟨hn, hf⟩, ?_, fun view voters fields hv hb => ⟨?_, ?_⟩, shape⟩
  · obtain ⟨⟨d1, d2, -, -, -, d3, -⟩, -⟩ := ha
    show ((List.range' 1 p.setup.val.n.val).filter (· ∉ Rust.nats p.table.head.dealers.val)).length ≤ p.setup.val.f.val
    have nd : (Rust.nats p.table.head.dealers.val).Nodup :=
      List.Pairwise.imp ne_of_lt (List.pairwise_map.2 d1)
    have sub : (Rust.nats p.table.head.dealers.val).Subperm
        ((List.range' 1 p.setup.val.n.val).filter (· ∈ Rust.nats p.table.head.dealers.val)) :=
      List.subperm_of_subset nd fun j hj => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj
        have := d2 x hx
        simp [List.mem_range'_1, hj]; omega
    have l1 := sub.length_le
    have l2 := List.length_eq_length_filter_add (l := List.range' 1 p.setup.val.n.val)
      fun j => decide (j ∈ Rust.nats p.table.head.dealers.val)
    have d3 : p.setup.val.t.val ≤ p.table.head.dealers.val.length := d3
    simp only [List.length_range', Rust.nats_length, ← decide_not] at l1 l2
    omega
  · have q : quorum (answers O t p.table.head).n = p.setup.val.t.val := by
      show p.setup.val.n.val - (p.setup.val.n.val - 1) / 3 = _; omega
    have small : ∀ j ∈ voters, (u16 j).val = j := fun j hj => val_u16 ((hv j hj).2.trans hn)
    have pw : (voters.map u16).Pairwise (·.val < ·.val) ↔ voters.Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact List.Pairwise.iff_of_mem fun ha hb => by rw [small _ ha, small _ hb]
    rw [q]
    simp only [answers, Option.isSome_map, openedBy, List.length_map, pw]
    split
    · rename_i c
      refine ⟨fun _ => ⟨c.1, c.2.1, c.2.2.1, fun x hx => ?_⟩, fun _ => rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have h1 : k < voters.length := by simp at hk; omega
      have h2 : k < fields.length := by simp at hk; omega
      have := c.2.2.2 k h1
      rw [getElem!_pos _ k (by simpa using h1), getElem!_pos _ k (by simpa using h2), List.getElem_map, List.getElem_map,
        vecOf_val (by have := hb _ (List.getElem_mem h2); omega)] at this
      simpa using this
    · rename_i c
      refine ⟨fun z => (Bool.false_ne_true z).elim, fun z => absurd ⟨z.1, z.2.1, z.2.2.1, fun k h1 => ?_⟩ c⟩
      have h2 : k < fields.length := by omega
      rw [getElem!_pos _ k (by simpa using h1), getElem!_pos _ k (by simpa using h2), List.getElem_map, List.getElem_map,
        vecOf_val (by have := hb _ (List.getElem_mem h2); omega)]
      exact z.2.2.2 (voters[k], fields[k]) (List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩)
  · intro v h
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 h
    have := pad_length _ y
    simp only [List.length_ofFn, List.length_map, Session.Proof.packF_length, List.length_drop, packedLen]
    exact ⟨trivial, by omega⟩

theorem field_short (hs : SetupOk st) {t : Made st} {v j ks l} (h : fieldOf O t v j ks = some l) : l.length < 2 ^ 32 := by
  have := hs.2.1
  have := hs.2.2.1
  unfold fieldOf at h
  split_ifs at h
  · obtain rfl := Option.some.inj h; simp [Session.keyBytes]
  · dsimp only at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    simp [setBytes, Session.keyBytes, List.length_flatMap, Function.comp_def]
    omega

end

theorem tables : Tables := by
  intro w X O p t hO hs ht hx ha
  refine ⟨answered hO hs ht hx, sound hs ha, ?_, ?_, fun id j c epoch members hh hj hc => ?_⟩
  · obtain ⟨o, e, ho⟩ := spec_imp_exists (place_spec hs hx 1#u64)
    rw [show (1#u64 : U64).val = 1 from rfl, (Refine.Seed.Proof.layout _ hs.2.2.2.2).2.1 1 le_rfl hs.2.2.2.2.1] at ho
    obtain ⟨r, rfl, hr⟩ := Option.map_eq_some_iff.1 ho
    rw [e, UScalar.eq_of_val_eq (show r.val = (0#usize : Usize).val by simpa using hr)]
  · obtain ⟨d, ed, -⟩ := Refine.Seed.Proof.Parse.head_id_of hO.1.2.1 hs ha.1
    have cl : varve.table.Head.Insts.CoreCloneClone.clone p.table.head = ok p.table.head := by
      have c16 : ∀ v : alloc.vec.Vec U16, alloc.vec.CloneVec.clone core.clone.CloneU16 v = ok v := fun v => by
        obtain ⟨s, e, hs⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU16.clone) (s := v.slice) fun _ _ => rfl)
        simp only [alloc.vec.CloneVec.clone, e, ← hs, bind_tc_ok]
      simp [varve.table.Head.Insts.CoreCloneClone.clone, c16, Rust.array_clone]
    simp only [votes.Reads.table, deref_arc, bind_tc_ok, cl, Refine.Seed.Proof.hashed.1 _ _ ed,
      alloc.sync.Arc.new, spec_ok]
    exact ⟨_, rfl, rfl, ed⟩
  refine spec_mono (Bridge.Proof.votes O _ t p.table hO hs ht hx id j c (by omega) hc) ?_
  rintro r ⟨vt, hvt, h⟩
  refine ⟨vt, hvt, ?_⟩
  rintro q h' hq view row e
  obtain rfl : (⟨p⟩ : alloc.sync.Arc votes.Prepared) = q := by simpa using (by simpa using hq : _ ∧ _).1
  obtain ⟨o, e', ho⟩ := spec_imp_exists (place_spec hs hx view)
  obtain rfl : o = some row := by simpa [e] using e'.symm
  have e : rowOfView p.setup.val.plan view.val = some (row.val + 1) := ho.symm
  have v : (rowAt p.setup.val view.val).val = row.val := by have := (rowAt_val hs e).1; omega
  obtain ⟨rw, h1, -⟩ := Bridge.Proof.reads O _ t p.table hO hs ht hx (rowAt p.setup.val view.val)
  have g := h _ rw h1 view
  rw [v] at h1 g
  simp only [votes.Prepared.field, index_row h1, deref_arc, bind_tc_ok]
  refine spec_mono g fun o ho => ?_
  rw [if_pos e] at ho
  refine ⟨?_, fun k hk => ?_⟩
  · rw [← ho]; cases o <;> simp [octets, Session.octets, of_nats]
  · subst hk
    simpa [Session.octets] using field_short hs ho.symm

end Refine.ChainFields
