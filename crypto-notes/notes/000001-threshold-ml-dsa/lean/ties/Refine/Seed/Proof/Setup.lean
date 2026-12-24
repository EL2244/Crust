import Refine.Seed.Statement.Setup
import Refine.Seed.Proof.Listed
import Refine.Seed.Proof.Session
import Refine.Seed.Proof.Parse

/-! # The setup, a party's identity, and the bytes of a table -/

namespace Refine.Seed.Setup.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow varve Rust Refine.Seed Refine.Seed.Setup
open Refine.Seed.Session (Wide wide octets)

theorem four_eq (x : Usize) : nats (core.num.U32.to_le_bytes (UScalar.cast .U32 x)).val = four x.val := by
  have h := congrArg (List.map Fin.val) (u32_to_le (UScalar.cast .U32 x))
  have e : (UScalar.cast .U32 x).val = x.val % 2 ^ 32 := by simp
  rw [bytes, List.map_map, e] at h
  refine (show nats _ = _ from h).trans ?_
  simp only [le, four, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    Fin.val_ofNat, List.cons.injEq, and_true]
  omega

theorem described_spec (pl : setup.Plan) (ls : Slice setup.Listing) (hn : ls.length ≤ 128)
    (hl : ∀ l ∈ ls.val, l.verifying.val.length = 1952 ∧ l.encapsulation.val.length = 1568) :
    setup.described pl ls ⦃ v => nats v.val = described pl (ls.val.map listed) ⦄ := by
  have big := usize_big
  have l4 : ∀ a : Std.Array U8 4#usize, a.val.length = 4 := fun a => by simp
  unfold setup.described
  simp only [lift, bind_tc_ok]
  step as ⟨o0, h0⟩
  refine spec_bind (extend_spec _ _ (by rw [h0]; simp only [to_slice_val, l4]; omega)) fun o1 h1 => ?_
  refine spec_bind (extend_spec _ _ (by rw [h1, h0]; simp only [to_slice_val, l4, List.length_append]; omega))
    fun o2 h2 => ?_
  refine spec_bind (extend_spec _ _ (by rw [h2, h1, h0]; simp only [to_slice_val, l4, List.length_append]; omega))
    fun o3 h3 => ?_
  refine spec_bind (extend_spec _ _ (by rw [h3, h2, h1, h0]; simp only [to_slice_val, l4, List.length_append]; omega))
    fun o4 h4 => ?_
  have e4 : nats o4.val = [pl.views.val, pl.spare.val, pl.first.val, pl.every.val, pl.count.val].flatMap four := by
    rw [h4, h3, h2, h1, h0]
    simp only [to_slice_val, nats_append, four_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  have n4 : o4.val.length = 20 := by rw [← nats_length, e4]; rfl
  step as ⟨o5, h5⟩
  have e5 : nats o5.val = [pl.views.val, pl.spare.val, pl.first.val, pl.every.val, pl.count.val].flatMap four ++
      [if pl.timely then 1 else 0] := by
    rw [h5, nats_append, e4]
    cases pl.timely <;> rfl
  have n5 : o5.val.length = 21 := by rw [h5, List.length_append, n4]; rfl
  unfold setup.described_loop
  refine index_loop _ (fun k (out : alloc.vec.Vec U8) => out.val.length = 21 + 3520 * k ∧
    nats out.val = nats o5.val ++ ((ls.val.map listed).take k).flatMap fun l => l.1 ++ l.2) _ _ _ _ (by simp)
    ⟨by simpa using n5, by simp⟩ ?_ ?_
  · rintro i it it' out hi e ⟨a, b⟩
    have hi' : i.val < ls.val.length := by simpa using hi
    unfold setup.described_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨l, hl'⟩
    obtain ⟨v1, v2⟩ := hl l (hl' ▸ List.getElem_mem hi')
    refine spec_bind (extend_spec _ _ (by rw [deref_val]; scalar_tac)) fun p hp => ?_
    step as ⟨l', hl''⟩
    obtain rfl : l' = l := hl''.trans hl'.symm
    refine spec_bind (extend_spec _ _ (by rw [hp, deref_val, List.length_append, deref_val]; scalar_tac)) fun q hq => ?_
    simp only [spec_ok]
    refine ⟨_, rfl, by rw [hq, hp]; simp only [List.length_append, deref_val]; omega, ?_⟩
    rw [hq, hp, List.take_succ_eq_append_getElem (by simpa using hi'), List.flatMap_append, nats_append, nats_append, b,
      List.getElem_map, ← hl']
    simp [listed, octets]
  · rintro it it' out e ⟨-, b⟩
    unfold setup.described_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rw [b, e5, List.take_of_length_le (by simp), described]⟩

variable [varve.Ext] {H : Calls}

theorem encapsulation_spec (hH : CallsAre H) (ls : Slice setup.Listing) (hn : ls.length ≤ 128) :
    setup.encapsulation_keys ls ⦃ r => (r.isSome ↔ ∀ l ∈ ls.val, H.kemValid (octets l.encapsulation)) ∧
      ∀ v ∈ r, v.val = ls.val.map (·.encapsulation) ⦄ := by
  have big := usize_big
  unfold setup.encapsulation_keys setup.encapsulation_keys_loop
  refine span_loop stepsSize _ (fun k (out : alloc.vec.Vec (alloc.vec.Vec U8)) =>
    (∀ l ∈ ls.val.take k, H.kemValid (octets l.encapsulation)) ∧ out.val = (ls.val.take k).map (·.encapsulation))
    _ _ _ _ ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' out - hi e ⟨a, b⟩
    have hi' : i.val < ls.val.length := by simpa using hi
    unfold setup.encapsulation_keys_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨l, hl⟩
    apply spec_bind (Session.Proof.CallsAre.kemValid_is hH.1 _)
    intro y hy
    rw [deref_val] at hy
    split
    · step as ⟨l', hl'⟩
      obtain rfl : l' = l := hl'.trans hl.symm
      simp only [vec_clone, bind_tc_ok]
      step as ⟨o, ho⟩
      · rw [b]; simp only [List.length_map, List.length_take]; scalar_tac
      refine .inl ⟨_, rfl, ?_, ?_⟩
      · rw [List.take_succ_eq_append_getElem hi', List.forall_mem_append, List.forall_mem_singleton, ← hl]
        exact ⟨a, hy ▸ ‹_›⟩
      · rw [ho, b, List.take_succ_eq_append_getElem hi', List.map_append, ← hl]; rfl
    · simp only [spec_ok]
      refine .inr ⟨_, rfl, ⟨by simp, fun h => ?_⟩, by simp⟩
      exact absurd (hy ▸ h l (hl ▸ List.getElem_mem hi')) ‹_›
  · rintro it it' out e ⟨a, b⟩
    unfold setup.encapsulation_keys_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at a b
    exact ⟨_, rfl, ⟨fun _ => a, fun _ => rfl⟩, fun v hv => by cases hv; exact b⟩

omit [varve.Ext] in
theorem add_spec (keys : setup.Keyring) (j : U16) (k : mldsa.verify.PublicKey) (h1 : keys.parties.val.length < Usize.max)
    (h2 : keys.keys.val.length < Usize.max) : setup.Keyring.add keys j k ⦃ r =>
      r.parties.val = keys.parties.val ++ [j] ∧ r.keys.val = keys.keys.val ++ [k] ⦄ := by
  unfold setup.Keyring.add
  step*

theorem signature_spec (hH : CallsAre H) (ls : Slice setup.Listing) (hn : ls.length ≤ 128) :
    setup.signature_keys ls ⦃ r => (r.isSome ↔ ∀ l ∈ ls.val, (H.lastingKey (octets l.verifying)).isSome) ∧
      ∀ v ∈ r, nats v.parties.val = List.range' 1 ls.val.length ∧
        v.keys.val.map some = ls.val.map fun l => H.lastingKey (octets l.verifying) ⦄ := by
  have big := usize_big
  unfold setup.signature_keys setup.signature_keys_loop
  apply spec_bind Log.Proof.new_spec
  rintro k0 ⟨p0, q0⟩
  refine span_loop stepsSize _ (fun k (out : setup.Keyring) => nats out.parties.val = List.range' 1 k ∧
    out.keys.val.map some = (ls.val.take k).map fun l => H.lastingKey (octets l.verifying)) _ _ _ _
    ⟨by simp [p0, nats], by simp [q0]⟩ ?_ ?_
  · rintro i it it' out - hi e ⟨a, b⟩
    have hi' : i.val < ls.val.length := by simpa using hi
    have c : (UScalar.cast .U16 i).val = i.val := by simp; scalar_tac
    have la : out.parties.val.length = i.val := by simpa using congrArg List.length a
    have lb : out.keys.val.length = i.val := by
      have := congrArg List.length b
      simp only [List.length_map, List.length_take] at this; omega
    unfold setup.signature_keys_loop.body
    simp only [e, lift, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨l, hl⟩
    apply spec_bind (hH.2.2.2.2.2 _)
    rintro o rfl
    rw [deref_val]
    rcases ho : H.lastingKey (nats l.verifying.val) with _ | y
    · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
      refine .inr ⟨_, rfl, ⟨by simp, fun h => ?_⟩, by simp⟩
      have := h l (hl ▸ List.getElem_mem hi')
      rw [octets, ho] at this; cases this
    · simp only [branch_some, bind_tc_ok]
      apply spec_bind (add_spec out j y (by scalar_tac) (by scalar_tac))
      rintro r ⟨r1, r2⟩
      simp only [spec_ok]
      refine .inl ⟨_, rfl, ?_, ?_⟩
      · rw [r1, nats_append, a, List.range'_concat]; simp [nats, hj, c]; omega
      · rw [r2, List.map_append, b, List.take_succ_eq_append_getElem hi', List.map_append, ← hl]
        simp [octets, ho]
  · rintro it it' out e ⟨a, b⟩
    unfold setup.signature_keys_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at b
    refine ⟨_, rfl, ⟨fun _ l hl => ?_, fun _ => rfl⟩, fun v hv => by cases hv; exact ⟨by simpa using a, b⟩⟩
    obtain ⟨k, -, hk⟩ := List.mem_map.1 (b ▸ List.mem_map_of_mem (f := fun l : setup.Listing => H.lastingKey (octets l.verifying)) hl)
    rw [← hk]; rfl

theorem setups : Setups := by
  intro H caller pl ls hH hL
  have m : setup.MAX_PARTIES.val = 128 := by unfold setup.MAX_PARTIES; rfl
  have no : ∀ {c : Prop}, ¬ c → ((none : Option setup.Setup).isSome ↔ c) ∧
      ∀ st ∈ (none : Option setup.Setup), Made H (key caller) pl (ls.val.map listed) st := fun h =>
    ⟨⟨by simp, fun a => absurd a h⟩, by simp⟩
  unfold setup.Setup.new
  dsimp only
  split
  · exact (spec_ok _).2 (no fun h => by have := h.1; rw [List.length_map] at this; scalar_tac)
  split
  · exact (spec_ok _).2 (no fun h => by have := h.2.1; rw [List.length_map] at this; scalar_tac)
  have n4 : 4 ≤ ls.val.length := by scalar_tac
  have n128 : ls.val.length ≤ 128 := by scalar_tac
  apply spec_bind (Refine.Seed.Proof.plans.2.1 pl)
  intro b hb
  split
  swap
  · exact (spec_ok _).2 (no fun h => ‹¬ _› (hb.2 h.2.2.1))
  apply spec_bind (encapsulation_spec hH ls n128)
  rintro (_ | enc) ⟨e1, e2⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact no fun h => by simpa using e1.2 fun l hl => (h.2.2.2 _ (List.mem_map_of_mem hl)).1
  simp only [branch_some, bind_tc_ok]
  apply spec_bind (signature_spec hH ls n128)
  rintro (_ | ring) ⟨s1, s2⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact no fun h => by simpa using s1.2 fun l hl => (h.2.2.2 _ (List.mem_map_of_mem hl)).2
  simp only [branch_some, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨f, hf⟩
  apply spec_bind (described_spec pl ls n128 fun l hl => ?_)
  · intro v hv
    apply spec_bind (hH.2.1 _ _)
    intro a ha
    step as ⟨t, ht⟩
    refine ⟨⟨fun _ => ⟨by simpa, by simpa, hb.1 ‹_›, fun l hl => ?_⟩, fun _ => rfl⟩, fun st hst => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
      exact ⟨e1.1 rfl x hx, s1.1 rfl x hx⟩
    · cases hst
      refine ⟨by rw [ha, deref_val, hv], by simp, ?_, ?_, rfl, by simpa using (s2 _ rfl).1, ?_, ?_⟩
      · rw [List.length_map]; scalar_tac
      · rw [List.length_map]; scalar_tac
      · rw [(s2 _ rfl).2, List.map_map]; rfl
      · rw [e2 _ rfl, List.map_map, List.map_map]; rfl
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (s1.1 rfl l hl)
    exact ⟨by simpa [octets] using (hL.2.2.1 _ k hk).1, by simpa [octets] using hL.2.1 _ (e1.1 rfl l hl)⟩

omit [varve.Ext] in
theorem prefix_iff (c : List U8) (h : 6 ≤ c.length) :
    c.take 6 = [118#u8, 97#u8, 114#u8, 118#u8, 101#u8, 45#u8] ↔ reserved <+: nats c := by
  rw [List.prefix_iff_eq_take, show reserved.length = 6 from rfl, nats, ← List.map_take]
  refine ⟨fun e => by rw [e]; rfl, fun e => Refine.Seed.Proof.nats_injective ?_⟩
  exact e.symm.trans rfl

theorem identities : Identities := by
  intro H hH
  have kem : ∀ id, setup.Identity.kem_seed id ⦃ z => wide z.val = H.kemSeed (wide id.secret) ⦄ := fun id => by
    unfold setup.Identity.kem_seed
    apply spec_bind (hH.2.2.2.1 _)
    intro a ha
    step as ⟨z, hz⟩
    rw [hz, ha]
  refine ⟨fun seed secret => ?_, fun id => ⟨kem id, by unfold setup.Identity.signing_key; simp⟩, fun id c m rnd hk => ?_,
    by decide⟩
  · unfold setup.Identity.new
    apply spec_bind (hH.2.2.2.2.1 seed)
    rintro (_ | ⟨k, v⟩) ho
    · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
      exact ⟨by rw [← ho]; rfl, by simp⟩
    simp only [branch_some, bind_tc_ok]
    apply spec_bind (hH.2.2.1 secret)
    intro a ha
    apply spec_bind (kem _)
    intro z hz
    step as ⟨w, hw⟩
    apply spec_bind (Session.Proof.CallsAre.kemKey_is hH.1 w)
    intro e he
    simp only [spec_ok]
    refine ⟨by rw [← ho]; exact Iff.rfl, fun x hx y hy => ?_⟩
    cases hx
    rw [← ho] at hy
    cases hy
    exact ⟨rfl, rfl, ha, by rw [listed, octets, octets, he, hw, hz]⟩
  · have sign := hH.1.1.2.2.1 id.signing c m rnd hk
    unfold setup.Identity.sign
    dsimp only
    split
    · have h6 : 6 ≤ c.val.length := by scalar_tac
      step as ⟨s, hs⟩
      simp only [lift, bind_tc_ok]
      apply spec_bind (Log.Proof.same_spec _ _)
      intro b hb
      have e : b = true ↔ reserved <+: nats c.val := by
        rw [hb, ← prefix_iff _ h6, hs]; simp
      split
      · rw [if_pos (e.1 ‹_›)]; simp
      · rw [if_neg (mt e.2 ‹_›)]; exact sign
    · rw [if_neg fun h => by have := h.length_le; rw [nats_length] at this; change 6 ≤ _ at this; scalar_tac]
      exact sign

omit [varve.Ext] in
theorem four_inj {x y : ℕ} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (h : four x = four y) : x = y := by
  simp only [four, List.cons.injEq, and_true] at h
  omega

omit [varve.Ext] in
theorem pairs_inj {a b : ℕ} (h0 : 0 < a + b) : ∀ ls ls' : List (List ℕ × List ℕ), (∀ l ∈ ls, l.1.length = a ∧ l.2.length = b) →
    (∀ l ∈ ls', l.1.length = a ∧ l.2.length = b) → (ls.flatMap fun l => l.1 ++ l.2) = (ls'.flatMap fun l => l.1 ++ l.2) →
    ls = ls'
  | [], [], _, _, _ => rfl
  | [], y :: _, _, h, e => by
    have := congrArg List.length e
    have := h y (by simp)
    simp only [List.flatMap_nil, List.length_nil, List.flatMap_cons, List.length_append] at *; omega
  | x :: _, [], h, _, e => by
    have := congrArg List.length e
    have := h x (by simp)
    simp only [List.flatMap_nil, List.length_nil, List.flatMap_cons, List.length_append] at *; omega
  | x :: ls, y :: ls', h, h', e => by
    obtain ⟨x1, x2⟩ := h x (by simp)
    obtain ⟨y1, y2⟩ := h' y (by simp)
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at e
    obtain ⟨e1, e⟩ := List.append_inj e (x1.trans y1.symm)
    obtain ⟨e2, e⟩ := List.append_inj e (x2.trans y2.symm)
    rw [Prod.ext e1 e2, pairs_inj h0 ls ls' (fun l hl => h l (List.mem_cons_of_mem _ hl))
      (fun l hl => h' l (List.mem_cons_of_mem _ hl)) e]

omit [varve.Ext] in
theorem binds : Binds := by
  intro H pl pl' ls ls' hL ⟨_, _, p, a⟩ ⟨_, _, p', a'⟩ e
  have len : ∀ l : List ℕ × List ℕ, H.kemValid l.2 ∧ (H.lastingKey l.1).isSome → l.1.length = 1952 ∧ l.2.length = 1568 :=
    fun l h => by
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h.2
      exact ⟨(hL.2.2.1 _ k hk).1, hL.2.1 _ h.1⟩
  simp only [described, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at e
  obtain ⟨e1, e⟩ := List.append_inj e rfl
  obtain ⟨e2, e⟩ := List.append_inj e rfl
  obtain ⟨e3, e⟩ := List.append_inj e rfl
  obtain ⟨e4, e⟩ := List.append_inj e rfl
  obtain ⟨e5, e⟩ := List.append_inj e rfl
  obtain ⟨e6, e⟩ := List.append_inj e rfl
  refine ⟨?_, pairs_inj (by omega) _ _ (fun l h => len l (a l h)) (fun l h => len l (a' l h)) e⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, -⟩ := p
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, -⟩ := p'
  obtain ⟨_, _, _, _, _, t⟩ := pl
  obtain ⟨_, _, _, _, _, t'⟩ := pl'
  simp only [setup.Plan.mk.injEq] at *
  refine ⟨UScalar.eq_of_val_eq (four_inj (by omega) (by omega) e1), UScalar.eq_of_val_eq (four_inj (by omega) (by omega) e2),
    UScalar.eq_of_val_eq (four_inj (by omega) (by omega) e3), UScalar.eq_of_val_eq (four_inj (by omega) (by omega) e4),
    UScalar.eq_of_val_eq (four_inj (by omega) (by omega) e5), ?_⟩
  cases t <;> cases t' <;> simp_all

omit [varve.Ext] in
theorem to_bytes_spec (D : Digests) (st : setup.Setup) (t : table.Table) (hs : SetupOk st) (ht : TableOk D st t)
    (hl : (tableBytes t).length ≤ Usize.max) : table.Table.to_bytes t ⦃ b => octets b = tableBytes t ⦄ := by
  obtain ⟨⟨-, h2, -, -, h5, -, -, h8, h9⟩, -, -, -, -, hr, -⟩ := ht
  have hn := hs.2.1
  unfold table.Table.to_bytes table.Table.to_bytes_loop
  apply spec_bind (Refine.Seed.Proof.heads.1 t.head (fun j hj => by have := h2 j hj; omega)
    (fun j hj => by have := h5 j hj; omega) (fun x hx => by have := h9 x hx; omega) (by rw [h8]; omega))
  intro o ho
  rw [tableBytes, ← ho] at hl ⊢
  simp only [List.length_append, nats_length, octets] at hl
  refine spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun o1 h1 => ?_
  refine index_loop _ (fun k (out : alloc.vec.Vec U8) => nats out.val = nats o.val ++ octets t.capsules ++
    (t.rows.val.take k).flatMap fun rw => pack12 (nats rw.values.val)) _ _ _ _ (by simp) (by simp [h1, octets]) ?_ ?_
  · rintro i it it' out hi e b
    have hi' : i.val < t.rows.val.length := by simpa using hi
    have next : (t.rows.val.take (i.val + 1)).flatMap (fun rw => pack12 (nats rw.values.val)) =
        (t.rows.val.take i.val).flatMap (fun rw => pack12 (nats rw.values.val)) ++ pack12 (nats t.rows.val[i.val].values.val) := by
      rw [List.take_succ_eq_append_getElem hi', List.flatMap_append]; simp
    have le : ((t.rows.val.take (i.val + 1)).flatMap fun rw => pack12 (nats rw.values.val)).length ≤
        (t.rows.val.flatMap fun rw => pack12 (nats rw.values.val)).length := by
      conv_rhs => rw [← List.take_append_drop (i.val + 1) t.rows.val, List.flatMap_append, List.length_append]
      omega
    unfold table.Table.to_bytes_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨r, hr'⟩
    have lb := congrArg List.length b
    rw [next, ← hr'] at le
    simp only [List.length_append, nats_length, octets, Refine.Seed.Proof.pack12_length] at le lb
    apply spec_bind (Refine.Seed.Proof.packing.2.2.1 _ out (fun x hx => by
      have := (hr r (hr' ▸ List.getElem_mem hi')).2.2.1 x (by simpa using hx); omega)
      (by simp only [Slice.length, alloc.vec.Vec.length, deref_val]; omega))
    intro p hp
    simp only [spec_ok]
    exact ⟨_, rfl, by rw [hp, b, next, ← hr', deref_val, List.append_assoc _ (List.flatMap _ _)]⟩
  · rintro it it' out e b
    unfold table.Table.to_bytes_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rw [octets, b, List.take_of_length_le (by simp)]⟩

omit [varve.Ext] in
theorem reads_back (D : Digests) (st : setup.Setup) (t : table.Table) (hs : SetupOk st) (ht : TableOk D st t) (b : List U8)
    (hb : nats b = tableBytes t) :
    tableOf D st (rootOf D t) b =
      some (headView t.head, octets t.capsules, t.rows.val.map fun rw => nats rw.values.val) := by
  obtain ⟨hh, hsid, hc, hd, hu, hr, -⟩ := ht
  have lh : (headBytes t.head).length = 545 := by
    have := hh.2.2.2.2.2.2.2.1
    simp only [headBytes, List.length_append, nats_length, Refine.Seed.Proof.Trees.setBytes_length,
      Refine.Seed.Proof.pack12_length, show t.head.coin.val.length = 246 from this]
    simp [packedLen]
  have lc : (octets t.capsules).length = 1568 * t.head.missing.val.length * t.head.helpers.val.length := by
    rw [octets, nats_length]; exact hc
  have lb := congrArg List.length hb
  rw [nats_length, tableBytes, List.length_append, List.length_append, lh] at lb
  have e0 : nats (b.take 545) = headBytes t.head := by
    rw [nats, List.map_take, ← nats, hb, tableBytes, List.append_assoc, List.take_left' lh]
  have h0 := Refine.Seed.Proof.Parse.head_round_trip st t.head _ hs hh hsid e0
  obtain ⟨-, d1, d2⟩ := Refine.Seed.Proof.Parse.headOf_digs st _ _ h0
  have d1' : dig t.head.run = fun i => byte ((b.drop 48).getD i.val 0#u8) :=
    Refine.Seed.Proof.Parse.dig_of_take _ _ (by rw [← d1, List.drop_take, List.take_take]; rfl) (by rw [List.length_drop]; omega)
  have d2' : dig t.head.capsules = fun i => byte ((b.drop 497).getD i.val 0#u8) :=
    Refine.Seed.Proof.Parse.dig_of_take _ _ (by rw [← d2, List.drop_take, List.take_take]; rfl) (by rw [List.length_drop]; omega)
  have e1 : nats ((b.drop 545).take (octets t.capsules).length) = octets t.capsules := by
    rw [nats, List.map_take, List.map_drop, ← nats, hb, tableBytes, List.append_assoc, List.drop_left' lh, List.take_left]
  have rows := (Refine.Seed.Proof.rows_mean.1 (fun u => 21 * t.head.dealers.val.length + padLen st.plan u *
      (t.head.dealers.val.length - st.t.val) + (padLen st.plan u + 21) * t.head.missing.val.length * t.head.helpers.val.length)
    (nats b) (rowsOf st.plan) 1 (545 + (octets t.capsules).length) (t.rows.val.map fun rw => (rw.u.val, nats rw.values.val))
    b.length (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.hBounds) (by rw [nats_length]; omega)).2
    ⟨by rw [List.map_map]; exact hu, fun r hr' => by
      obtain ⟨rw, hw, rfl⟩ := List.mem_map.1 hr'
      obtain ⟨-, -, a, c⟩ := hr rw hw
      exact ⟨by rw [nats_length]; exact c, fun v hv => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv; exact a y hy⟩,
     by omega, by rw [nats_length], by
      rw [List.take_of_length_le (by rw [List.length_drop, nats_length]), hb, tableBytes,
        List.drop_left' (by rw [List.length_append, lh]), List.flatMap_map]⟩
  unfold tableOf rootOf
  rw [h0, Option.bind_some]
  simp only [headView, nats_length, ← lc, Nat.add_sub_cancel_left, e1, e0, ← d1', ← d2', hd, rows, Option.bind_some,
    List.map_map]
  rw [if_pos ⟨by omega, trivial⟩, if_pos ⟨trivial, rfl⟩]
  rfl

theorem root_spec (D : Digests) (st : setup.Setup) (t : table.Table) (hD : DigestsAre D) (hs : SetupOk st) (ht : TableOk D st t) :
    table.Table.root t ⦃ d => dig d = rootOf D t ⦄ := by
  obtain ⟨⟨-, h2, -, -, h5, -, -, h8, h9⟩, -, -, -, -, -, e⟩ := ht
  have hn := hs.2.1
  obtain ⟨v, e1, e2⟩ := spec_imp_exists (Refine.Seed.Proof.heads.1 t.head (fun j hj => by have := h2 j hj; omega)
    (fun j hj => by have := h5 j hj; omega) (fun x hx => by have := h9 x hx; omega) (by rw [h8]; omega))
  have lt := congrArg List.length e
  have : 1 ≤ widthOf (t.rows.val.map (leafOf D (dig t.head.run))).length := Nat.one_le_two_pow
  rw [List.length_map, nodesOf, List.length_map, List.length_range] at lt
  exact spec_mono ((Refine.Seed.Proof.tables D hD).2.1 t v (by rw [alloc.vec.Vec.length]; omega) e1) fun d hd => by
    rw [hd, e, e2, rootOf]

section Run
open Refine.Seed.Session Refine.Seed.Session.Proof Classical Finset
open _root_.Seed.Session (dom missing)
attribute [local irreducible] rising

omit [varve.Ext] in
theorem capsules_length {H st π m t} (h : Reached H st π m) (e : m.table = some t) :
    (capsuleBytes t).length = 1568 * #(others t) * #t.listed := by
  have i := Reached.inv h
  obtain ⟨g, y, rfl⟩ := i.made t e
  rw [capsuleBytes, flatMap_const _ _ (1568 * #(dom (p := model st) () m.files)), rising_length]
  · show _ = 1568 * _ * #(dom (p := model st) () m.files); ring
  intro j hj
  rw [flatMap_const _ _ 1568, rising_length]
  · rfl
  intro k hk
  obtain ⟨-, hk⟩ := mem_dom.1 (mem_rising.1 hk)
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨-, d, l⟩ := i.filed k f hf
  have : j ∈ dom (p := model st) () f := by
    rw [d]; have := mem_rising.1 hj; simpa only [others, missing, mem_sdiff, env, _root_.Seed.Session.tableOf] using this
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (mem_dom.1 this).2
  show (((m.files k).bind (· j)).map (·.1) |>.getD []).length = 1568
  rw [hf, Option.bind_some, hc]
  exact l j c hc

theorem table_of_run : TableOfRun := by
  intro H st π m t x hH hs hr ht hx
  obtain ⟨hh, hrow⟩ := table_reads H st π m t x hH hs hr ht hx
  have hm := TableRead.made hr t ht
  have hn := TableRead.names_of hx
  have hp := hs.2.2.2.2
  have a := hx.1
  simp only [Session.headOf, Prod.mk.injEq] at a
  have len : x.rows.val.length = rowsOf st.plan := by simpa [rows_length hp] using congrArg List.length hx.2.2.1
  have leaves' : x.rows.val.map (leafOf H.toDigests (dig x.head.run)) = leaves H t := by
    have := congrArg (List.map fun z : ℕ × List ℕ => H.leaf t.run.1 (z.1 % 2 ^ 32) (pack12 z.2)) hx.2.2.1
    rw [List.map_map, List.map_map] at this
    rw [hn.run]
    refine this.trans (List.map_congr_left fun v _ => ?_)
    have := row_lt hp v
    have := rows_le hp
    show H.leaf _ ((v.val + 1) % 2 ^ 32) _ = _
    rw [Nat.mod_eq_of_lt (by omega)]; rfl
  have ok : TableOk H.toDigests st x := by
    refine ⟨hh, dig_inj a.1, ?_, by rw [hx.2.1.1]; exact a.2.2.2.2.2.2.symm, ?_, fun rw hw => ?_, leaves' ▸ hx.2.2.2⟩
    · have := congrArg List.length hx.2.1.1
      rw [octets, nats_length, capsules_length hr ht, ← TableRead.count_of hn.missing, ← TableRead.count_of hn.helpers] at this
      exact this
    · have := congrArg (List.map Prod.fst) hx.2.2.1
      rw [List.map_map, List.map_map, rows_eq hp, List.map_map] at this
      refine this.trans ?_
      rw [List.range'_eq_map_range]
      exact List.map_congr_left fun k hk => by
        show (rowAt st k).val + 1 = 1 + k
        rw [rowAt_val hp (List.mem_range.1 hk), Nat.add_comm]
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨r, e, h, -⟩ := hrow (rowAt st k)
      rw [rowAt_val hp (len ▸ hk), List.getElem?_eq_getElem hk] at e
      exact Option.some.inj e ▸ h
  obtain ⟨d, e, h1⟩ := spec_imp_exists (root_spec _ st x (CallsAre.digests_is hH) hs ok)
  have h2 := root_is hH hs #(_root_.Seed.Session.dealers (env H st π) m) hx hm.dealers hm.listed
  rw [e] at h2
  exact ⟨ok, h1.symm.trans ((spec_ok d).1 h2)⟩
end Run

omit [varve.Ext] in
theorem in_range : InRange := by
  rintro H caller pl ls st hL ⟨n4, n128, hp, -⟩ ⟨-, hn, hf, ht, rfl, k1, k2, -⟩
  have l1 : st.keys.parties.val.length = ls.length := by simpa using congrArg List.length k1
  have l2 : st.keys.keys.val.length = ls.length := by simpa using congrArg List.length k2
  refine ⟨⟨by omega, by omega, by omega, by omega, hp⟩, l1.trans l2.symm, fun k hk => ?_⟩
  obtain ⟨l, -, e⟩ := List.mem_map.1 (k2 ▸ List.mem_map_of_mem (f := some) hk)
  exact (hL.2.2.1 _ k e).2

omit [varve.Ext] in
theorem readies : Readies := by
  intro H caller pl ls st s secret y x me seed big hL ha hm hy o m1 m2
  obtain ⟨a, b⟩ := in_range H caller pl ls st hL ha hm
  obtain ⟨-, hn, -, -, -, -, -, he⟩ := hm
  have l3 : st.encapsulation.val.length = ls.length := by simpa using congrArg List.length he
  refine ⟨big, a, b, l3.trans hn.symm, fun k hk => ?_, m1, hn ▸ m2, rfl, o.1 ▸ hL.2.2.2 s y hy⟩
  obtain ⟨l, hl, e⟩ := List.mem_map.1 (he ▸ List.mem_map_of_mem (f := octets) hk)
  exact e ▸ (ha.2.2.2 l hl).1

theorem places : Places := fun H hH => by
  refine ⟨fun st id j fresh hk => ?_, fun r st id b hk => ?_, fun caller pl ls st secret y x j ⟨_, _, _, _, _, k1, k2, k3⟩ o j1 hj ⟨k, hk, e⟩ => ?_⟩
  · have l := Refine.Seed.Proof.lists_spec st hk.1 id j (ek := H.kemKey (H.kemSeed (wide id.secret))) (hH.2.2.2.1 id.secret) fun s e => e ▸ Session.Proof.CallsAre.kemKey_is hH.1 s
    refine ⟨l, ?_⟩
    obtain ⟨b, e, hb⟩ := spec_imp_exists l
    rw [session.Member.at, e, bind_tc_ok, map_eq_pure_bind]
    classical exact if_congr hb rfl rfl
  · obtain ⟨a, e, ha⟩ := spec_imp_exists (Refine.Seed.Proof.lists_spec st hk.1 id r.me (ek := H.kemKey (H.kemSeed (wide id.secret)))
      (hH.2.2.2.1 id.secret) fun s e => e ▸ Session.Proof.CallsAre.kemKey_is hH.1 s)
    rw [session.Member.round, wire.wipe_stack, bind_tc_ok, e, bind_tc_ok]
    classical
    refine if_congr ha ?_ rfl
    rcases r.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp
  · have lt := (List.getElem?_eq_some_iff.1 hj).1
    have a := congrArg (·[j - 1]?) k2
    have b := congrArg (·[j - 1]?) k3
    simp only [List.getElem?_map, hj, Option.map_some, o.2.2.2, show H.lastingKey y.2 = some k from hk, Option.map_eq_some_iff,
      Option.some.injEq, exists_eq_right] at a b
    obtain ⟨v, hv, ev⟩ := b
    refine ⟨j1, ⟨k, ?_, o.1 ▸ e⟩, v, hv, o.2.1 ▸ ev⟩
    rw [k1, List.idxOf?_eq_some_iff.2 ⟨(by simpa using lt : j - 1 < _), by simp; omega, fun i hi => by simp; omega⟩]
    exact a

open Refine.Seed.Session.Proof (wraps)
omit [varve.Ext] in
theorem says_spec (y : Slice U8) (n : Usize) (v : U8) (hn : n.val ≤ 128) (hy : 4 + Log.lengthAt (nats y.val) 0 ≤ y.length) :
    count.says y n v ⦃ c => c.val = said (nats y.val) n.val v.val ⦄ := by
  have hmax : y.val.length ≤ Usize.max := y.property
  have hD : wire.DIGEST.val = 48 := by unfold wire.DIGEST; rfl
  have hS : count.STATEMENT.val = 6 := by unfold count.STATEMENT; rfl
  have big := usize_big
  unfold count.says count.says_loop
  step as ⟨l, hl⟩
  step as ⟨e, he⟩
  refine range_loop _ n.val (fun k (c : Usize) => c.val = said (nats y.val) k v.val) _ _ _ rfl (by simp) (by simp [said]) ?_ ?_
  · rintro k it it' c hk ek i
    unfold count.says_loop.body
    simp only [ek, bind_tc_ok]
    step as ⟨i0, h0⟩
    step as ⟨i1, h1⟩
    step as ⟨a, ha⟩
    have ea : a.val = 6 + 49 * k.val := by rw [ha, h1, h0, hD, hS]
    have ee : e.val = 4 + Log.lengthAt (nats y.val) 0 := by rw [he, hl]
    have le : c.val ≤ k.val := i ▸ List.countP_le_length.trans (by simp)
    have nx : said (nats y.val) (k.val + 1) v.val = said (nats y.val) k.val v.val +
        if 6 + 49 * k.val < 4 + Log.lengthAt (nats y.val) 0 ∧ (nats y.val).getD (6 + 49 * k.val) 0 = v.val then 1 else 0 := by
      simp only [said, List.range_succ, List.countP_append, List.countP_singleton, decide_eq_true_eq]
    by_cases lt : a < e
    · rw [if_pos lt]
      have lt' : a.val < e.val := lt
      step as ⟨x, hx⟩
      have gx : (nats y.val).getD (6 + 49 * k.val) 0 = x.val := by
        rw [← ea, hx, nats, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by scalar_tac)]; rfl
      by_cases q : x = v
      · rw [if_pos q]
        step as ⟨c', hc⟩
        exact ⟨_, rfl, by rw [nx, if_pos ⟨by omega, q ▸ gx⟩, hc, i]⟩
      · rw [if_neg q]
        exact ⟨_, rfl, by rw [nx, if_neg fun z => q (UScalar.eq_of_val_eq (gx.symm.trans z.2)), i]; rfl⟩
    · rw [if_neg lt]
      exact ⟨_, rfl, by rw [nx, if_neg fun z => lt (show a.val < e.val by omega), i]; rfl⟩
  · rintro it c ek i
    unfold count.says_loop.body
    simp only [ek, bind_tc_ok]
    exact ⟨_, rfl, i⟩
omit [varve.Ext] in
theorem bind_ok {α β : Type} {m : Result α} {k : α → Result β} {d} (h : (m >>= k) = .ok d) : ∃ a, m = .ok a ∧ k a = .ok d := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | _ => simp at h
theorem again_ok {r : session.Member} {st : setup.Setup} {b y u} (h : session.Member.check_again r st b y = .ok (.Ok u)) :
    count.says y st.n 2#u8 = .ok 0#usize ∨ ∃ g, count.says y st.n 1#u8 = .ok g ∧ st.t.val ≤ g.val := by
  have bad : ∀ {e : Abort}, (.ok (.Err e) : Result (core.result.Result Unit Abort)) ≠ .ok (.Ok u) :=
    fun h => nomatch Result.ok_injective h
  unfold session.Member.check_again count.COMPLAINT count.GOOD at h
  obtain ⟨c, e, h⟩ := bind_ok h
  by_cases z : c = 0#usize
  · exact .inl (z ▸ e)
  rw [if_neg z] at h
  cases f : r.frame with
  | none => simp only [f, wraps, bind_tc_ok] at h; exact absurd h bad
  | some fr =>
    simp only [f, wraps, bind_tc_ok] at h
    obtain ⟨_ | _, -, h⟩ := bind_ok h
    · exact absurd h bad
    obtain ⟨_ | _, -, h⟩ := bind_ok h
    · exact absurd h bad
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_ | _, -, h⟩ := bind_ok h
    · exact absurd h bad
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_ | _, -, h⟩ := bind_ok h
    swap
    · simp only [wraps, bind_tc_ok] at h; exact absurd h bad
    simp only [wraps, bind_tc_ok] at h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_ | _, -, h⟩ := bind_ok h
    · exact absurd h bad
    obtain ⟨g, eg, h⟩ := bind_ok h
    by_cases t : g < st.t
    · rw [if_pos t] at h; exact absurd h bad
    · exact .inr ⟨g, eg, not_lt.1 t⟩
theorem guards : Guards := ⟨says_spec, fun r st id b => by
  classical
  obtain ⟨z, ez, hz⟩ := spec_imp_exists Session.Proof.spent_is
  have key : ∀ o r', session.Member.guarded r st id b = .ok (o, r') → (session.Member.step r st id b = .ok (o, r') ∧
      ∀ y, o = .Ok y → ∃ u, session.Member.check_again r' st b y.deref = .ok (.Ok u)) ∨ ∃ y r₀ e,
      session.Member.step r st id b = .ok (.Ok y, r₀) ∧ o = .Err e ∧ r'.last = some .Show ∧ r'.signer = none ∧
      r'.dealt = none ∧ r'.held.val = [] ∧ r'.shares.val = [] ∧ Session.sourceOf r'.seed = 0 ∧
      Session.sourceOf r'.bound = 0 ∧ r'.carry = if e = .TooFew then r₀.carry else none := fun o r' h => by
    unfold session.Member.guarded at h
    obtain ⟨⟨o₀, r₀⟩, e, h⟩ := bind_ok h
    cases o₀ with
    | Err a =>
      simp only [uncurry_apply_pair, wraps, bind_tc_ok] at h
      cases Result.ok_injective h
      exact .inl ⟨e, nofun⟩
    | Ok y =>
      simp only [uncurry_apply_pair, wraps, bind_tc_ok] at h
      obtain ⟨v, c, h⟩ := bind_ok h
      cases v with
      | Ok u => cases Result.ok_injective h; exact .inl ⟨e, fun _ a => ⟨u, by cases a; simpa only [wraps] using c⟩⟩
      | Err a =>
        obtain ⟨_, -, h⟩ := bind_ok h
        obtain ⟨r₁, e₁, h⟩ := bind_ok h
        unfold session.Member.erase at e₁
        simp only [uncurry_apply_pair, wraps, bind_tc_ok] at e₁
        obtain ⟨_, -, e₁⟩ := bind_ok e₁
        cases Result.ok_injective e₁
        simp only [ez, bind_tc_ok] at h
        cases a <;> cases Result.ok_injective h <;>
          exact .inr ⟨y, r₀, _, e, rfl, rfl, rfl, rfl, rfl, rfl, hz, hz, by simp⟩
  refine ⟨fun o r' h => (key o r' h).imp_left (·.1), fun y r' e c => ?_, fun y r' h => ?_⟩
  · simp only [wraps] at c
    unfold session.Member.guarded session.Member.check_again count.COMPLAINT
    simp only [e, wraps, bind_tc_ok, uncurry_apply_pair, c, if_true]
  · obtain ⟨-, c⟩ | ⟨_, _, _, -, c, -⟩ := key _ _ h
    · obtain ⟨u, c⟩ := c y rfl
      exact again_ok c
    · cases c⟩

omit [varve.Ext] in
theorem claim : Claim := ⟨fun {_} => ⟨setups, identities,
  fun D st t hD hs ht => ⟨to_bytes_spec D st t hs ht, root_spec D st t hD hs ht, reads_back D st t hs ht⟩, table_of_run, places, guards⟩,
  in_range, binds, readies⟩

end Refine.Seed.Setup.Proof
