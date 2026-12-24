import Refine.ChainBoard.Proof.Sizes
import Refine.ChainBoard.Proof.EntriesBytes
import Refine.ChainBoard.Proof.ServiceJournal
import Refine.ChainBoard.Proof.ServiceBound
import Refine.Seed.Proof.Setup

/-! # The plain functions of the service -/

namespace Refine.ChainBoard.Proof
open Spec Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow chain_prepared Rust Refine.Seed
open Refine.Seed.Session (wide octets)

namespace Service

theorem key_val : chain_core.KEY.val = 1952 := by unfold chain_core.KEY; rfl

theorem opens_spec (p : chain_epochs.rules.Params) (h : U64) (h2 : p.quiet.val + 2 ≤ p.length.val)
    (h3 : p.length.val ≤ 2 ^ 63) (h5 : h.val + 1 < 2 ^ 64) : service.opens p h ⦃ b => b = true ↔
      0 < p.max_items.val ∧ 0 < p.quiet.val ∧ h.val % p.length.val + p.quiet.val + 1 = p.length.val ⦄ := by
  have room : ∀ x : U64, chain_epochs.rules.Params.room p x ⦃ r =>
      r.val = 0 ↔ p.length.val ≤ x.val % p.length.val + p.quiet.val ∨ p.max_items.val = 0 ⦄ := fun x => by
    have := Nat.mod_lt x.val (show 0 < p.length.val by omega)
    unfold chain_epochs.rules.Params.room
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    split <;> simp only [spec_ok] <;> scalar_tac
  have lt := Nat.mod_lt h.val (show 0 < p.length.val by omega)
  unfold service.opens
  apply spec_bind (room h)
  intro i hi
  split
  · step as ⟨j, hj⟩
    apply spec_bind (room j)
    intro k hk
    have c : h.val % p.length.val + p.quiet.val < p.length.val := by scalar_tac
    have lt' := Nat.mod_lt j.val (show 0 < p.length.val by omega)
    have e : h.val % p.length.val + 1 < p.length.val → j.val % p.length.val = h.val % p.length.val + 1 := fun c => by
      rw [hj, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p.length.val by omega), Nat.mod_eq_of_lt c]
    simp only [spec_ok, decide_eq_true_iff, UScalar.eq_equiv]
    scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    scalar_tac

theorem max_record_spec (hw : Wide) (n room : Usize) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 2 ^ 32) (h3 : room.val < 2 ^ 63) :
    service.max_record n room ⦃ x =>
      x.val = 1024 + max room.val (16 + 48 + 593 + Consensus.Receipts.quorum n.val * 3310) ⦄ := by
  unfold service.max_record
  apply spec_bind (max_entry_spec hw n h1 h2)
  intro i hi
  step as ⟨j, hj⟩
  have : Consensus.Receipts.quorum n.val ≤ n.val := Nat.sub_le _ _
  have ej : j.val = max room.val i.val := by rw [hj]; simp
  have c : (1024#usize : Usize).val = 1024 := by simp
  exact spec_mono (uadd hw (by rw [ej, hi, c]; omega)) fun x hx => by rw [hx, ej, hi, c]

theorem largest_spec (hw : Wide) (pl) (n : Usize) (hp : PlanOk pl) (h1 : 1 ≤ n.val) (h2 : n.val ≤ 128) :
    service.largest pl n ⦃ x => x.val = largest pl n.val ⦄ := by
  obtain ⟨-, cc, -, -, cw, -⟩ := consts
  obtain ⟨s1, -, s2, -⟩ := plan_sizes hp
  have hw' : Usize.max = 2 ^ 64 - 1 := hw
  unfold service.largest chain_core.committee.faults largest
  step as ⟨m, hm⟩
  step as ⟨f, hf⟩
  have ef : f.val = (n.val - 1) / 3 := by rw [hf, hm]
  have f42 : f.val ≤ 42 := by omega
  rw [← ef]
  have b1 : 21 * n.val * rowsOf pl ≤ 21 * 128 * 2 ^ 21 := by gcongr
  have b2 : pairsLen pl * f.val ≤ 2 ^ 27 * 42 := by gcongr
  have b3 : pairsLen pl * f.val * (2 * f.val + 1) ≤ 2 ^ 27 * 42 * (2 * 42 + 1) := by gcongr
  have b4 : f.val * (2 * f.val + 1) ≤ 42 * (2 * 42 + 1) := by gcongr
  refine spec_bind (umul hw (by rw [cw]; omega)) fun i hi => ?_
  refine spec_bind (Proof.Trees.rows_spec pl hp) fun i1 hi1 => ?_
  refine spec_bind (umul hw (by rw [hi, hi1, cw]; omega)) fun i2 hi2 => ?_
  refine spec_bind (Proof.Trees.pairs_len_spec pl hp) fun i3 hi3 => ?_
  refine spec_bind (umul hw (by rw [hi3]; omega)) fun i4 hi4 => ?_
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  refine spec_bind (umul hw (by rw [hi4, hi3, hi6, hi5]; omega)) fun i7 hi7 => ?_
  rw [hi, hi1, cw] at hi2
  rw [hi4, hi3, hi6, hi5] at hi7
  refine spec_bind (uadd hw (by omega)) fun e he => ?_
  refine spec_bind (packed hw (by omega)) fun i8 hi8 => ?_
  refine spec_bind (Proof.Trees.rows_spec pl hp) fun i9 hi9 => ?_
  refine spec_bind (uadd hw (by omega)) fun i10 hi10 => ?_
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  refine spec_bind (umul hw (by rw [hi12, hi11]; omega)) fun i13 hi13 => ?_
  rw [hi12, hi11] at hi13
  step as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩
  refine spec_bind (umul hw (by rw [cc]; omega)) fun i16 hi16 => ?_
  rw [cc] at hi16
  exact spec_mono (uadd hw (by omega)) fun x hx => by rw [hx, hi10, hi8.1, he, hi2, hi7, hi9, hi16, hi15, hi13, hi14]

theorem split_spec (ls : Slice (Slice U8)) : service.split ls ⦃ r =>
    (r.isSome ↔ ∀ l ∈ ls.val, 1952 ≤ l.length) ∧ ∀ v ∈ r, v.val.map Setup.listed =
      ls.val.map fun l => ((nats l.val).take 1952, (nats l.val).drop 1952) ⦄ := by
  have hk := key_val
  unfold service.split
  dsimp only
  refine spec_bind (?_ : _ ⦃ (x : alloc.vec.Vec varve.setup.Listing × Bool) =>
    (x.2 = true ↔ ∀ l ∈ ls.val, 1952 ≤ l.length) ∧ (x.2 = true → x.1.val.map Setup.listed =
      ls.val.map fun l => ((nats l.val).take 1952, (nats l.val).drop 1952)) ⦄) ?_
  · unfold service.split_loop
    refine index_loop _ (fun k (x : alloc.vec.Vec varve.setup.Listing × Bool) => x.1.val.length ≤ k ∧
      (x.2 = true ↔ ∀ l ∈ ls.val.take k, 1952 ≤ l.length) ∧ (x.2 = true → x.1.val.map Setup.listed =
        (ls.val.take k).map fun l => ((nats l.val).take 1952, (nats l.val).drop 1952))) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨out, whole⟩ hi e ⟨h1, h2, h3⟩
      have hi' : i.val < ls.val.length := by simpa using hi
      dsimp only at h1 h2 h3 ⊢
      unfold service.split_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨b, hb⟩
      simp only [bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref, bind_tc_ok,
        List.take_succ_eq_append_getElem hi', ← hb, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq,
        ← h2]
      rcases whole with _ | _
      · simp only [Bool.false_eq_true, if_false, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, by dsimp only; omega, by simp, by simp⟩
      simp only [if_true, bind_tc_ok]
      split
      · rename_i c
        have c : 1952 ≤ b.length := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        step as ⟨v, hv⟩
        step as ⟨v1, hv1⟩
        step as ⟨o, ho⟩
        refine ⟨(o, true), rfl, by simp only [ho, List.length_append, List.length_singleton]; omega, by simpa using c,
          fun _ => ?_⟩
        simp [ho, h3 rfl, Setup.listed, octets, hv, hv1, hx, hy, hk, nats, List.map_take, List.map_drop, List.slice]
      · rename_i c
        have c : ¬ 1952 ≤ b.length := by scalar_tac
        simp only [spec_ok]
        exact ⟨_, rfl, by dsimp only; omega, by simpa using c, by simp⟩
    · rintro it it' ⟨out, whole⟩ e ⟨-, h⟩
      dsimp only at h ⊢
      unfold service.split_loop.body
      simp only [e, bind_tc_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
  · rintro ⟨out, whole⟩ ⟨h1, h2⟩
    simp only [uncurry_apply_pair]
    rcases whole with _ | _
    · simpa using h1
    · simp only [if_true, spec_ok, Option.isSome_some]
      exact ⟨by simpa using h1, by rintro _ ⟨⟩; exact h2 rfl⟩

variable [chain_prepared.Ext] {H : Setup.Calls} {O : Own}

theorem identity_spec (hw : Wide) (hH : Setup.CallsAre H) (hL : Setup.Laws H) (hO : OwnAre O) (seed) (y)
    (hy : y ∈ H.lastingPair (O.signing (key seed))) (hl : y.2.length = 1952) : service.identity seed ⦃ x =>
      x.1.signing = y.1 ∧ wide x.1.secret = O.secret (key seed) ∧
      key x.1.own = H.own (O.secret (key seed)) ∧ nats x.2.val = y.2 ++ H.kemKey (H.kemSeed (O.secret (key seed))) ⦄ := by
  unfold Wide at hw
  unfold service.identity
  refine spec_bind (hO.2.2.1 seed) fun a ha => ?_
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (hO.2.2.2 seed) fun b hb => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind ((Setup.Proof.identities H hH).1 a b) ?_
  rintro o ⟨h1, h2⟩
  rw [ha] at h1 h2
  obtain ⟨⟨id, l⟩, rfl⟩ := Option.isSome_iff_exists.1 (h1.2 (by rw [hy]; rfl))
  obtain ⟨e1, e2, e3, e4⟩ := h2 _ rfl y hy
  obtain ⟨e4, e5⟩ := Prod.mk.inj e4
  simp only [core.option.Option.expect, ofOption, bind_tc_ok, uncurry_apply_pair]
  have l1 : l.verifying.val.length = 1952 := by rw [← hl, ← e4, octets, nats_length]
  have l2 : l.encapsulation.val.length = 1568 := by
    rw [← (hL.1.1 (H.kemSeed (wide b))).1, ← e5, octets, nats_length]
  refine spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun v hv => ?_
  simp only [bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from, bind_tc_ok, spec_ok]
  refine ⟨e1, by rw [← hb, ← e2], by rw [← hb, ← e3], ?_⟩
  rw [← hb, ← e4, ← e5, show v.slice.val = v.val from rfl, hv, nats_append, deref_val]; rfl

theorem listing_spec (hH : Setup.CallsAre H) (b : Slice U8) :
    service.listing_valid b ⦃ y => y = true ↔ b.length = 3520 ∧ H.kemValid ((nats b.val).drop 1952) ∧
      (H.lastingKey ((nats b.val).take 1952)).isSome ⦄ := by
  have hk := key_val
  have hc := consts.2.1
  unfold service.listing_valid service.LISTING
  dsimp only
  step as ⟨i, hi⟩
  split
  · step as ⟨s, hs⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hH.1
    refine spec_bind (h s) fun y hy => ?_
    rw [hs, hk, show nats (b.val.drop 1952) = (nats b.val).drop 1952 from List.map_drop] at hy
    split
    · step as ⟨t, ht⟩
      refine spec_bind (hH.2.2.2.2.2 t) fun o ho => (spec_ok _).2 ?_
      rw [ht, hk, show nats (List.slice 0 1952 b.val) = (nats b.val).take 1952 from List.map_take] at ho
      rw [← hy, ← ho]
      exact ⟨fun c => ⟨by scalar_tac, ‹_›, c⟩, fun c => c.2.2⟩
    · exact (spec_ok _).2 (iff_of_false nofun fun c => ‹¬_› (hy ▸ c.2.1))
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    scalar_tac

omit [chain_prepared.Ext] in
theorem key_of (a : Array U8 32#usize) (l : List ℕ) (h : ∀ i < 32, (nats a.val).getD i 0 = l.getD i 0) :
    key a = fun i => .ofNat 256 (l.getD i.val 0) := by
  funext i
  have hi : i.val < a.val.length := by simp
  rw [← h i i.isLt, Log.Proof.nats_getD _ _ hi]
  have : a.val[i.val].val < 256 := by scalar_tac
  exact Fin.ext (by simp [key, Nat.mod_eq_of_lt this])

theorem setup_spec (hH : Setup.CallsAre H) (hL : Setup.Laws H) (pl) (domain : Array U8 48#usize) (epoch : U64)
    (ls : Slice (Slice U8)) :
    let keys := ls.val.map fun l => ((nats l.val).take 1952, (nats l.val).drop 1952)
    let caller : Refine.Seed.Key := fun i => .ofNat 256 (((nats domain.val).take 16 ++ be 8 epoch.val).getD i.val 0)
    service.setup pl domain epoch ls ⦃ r =>
      (r.isSome ↔ (∀ l ∈ ls.val, 1952 ≤ l.length) ∧ Setup.Admitted H pl keys) ∧
      ∀ st ∈ r, Setup.Made H caller pl keys st ∧ SetUp st ⦄ := by
  intro keys caller
  have e8 : nats (core.num.U64.to_be_bytes epoch).val = be 8 epoch.val := by
    simpa [core.num.U64.to_be_bytes] using be_nats 8 epoch.bv
  unfold service.setup
  dsimp only
  step as ⟨s, back, hs1, hs2, hs3⟩
  step as ⟨s1, h1⟩
  step as ⟨s2, h2⟩
  step as ⟨s3, back1, h3, h4, h5⟩
  simp only [lift, bind_tc_ok]
  step as ⟨s5, h6⟩
  have ek : key (back1 s5) = caller := by
    have l16 : (domain.val.take 16).length = 16 := by simp
    have l8 : (core.num.U64.to_be_bytes epoch).val.length = 8 := by simp
    have e0 : (back s2).val = domain.val.take 16 ++ List.replicate 16 0#u8 := by
      rw [hs3, h2, h1, List.setSlice!]; simp [List.slice]
    have e1 : (back1 s5).val = domain.val.take 16 ++ (core.num.U64.to_be_bytes epoch).val ++ List.replicate 8 0#u8 := by
      rw [h5, h6, e0, to_slice_val, List.setSlice!]
      generalize domain.val.take 16 = x at l16 ⊢
      generalize (core.num.U64.to_be_bytes epoch).val = y at l8 ⊢
      simp [l16, l8, List.drop_append]
    refine key_of _ _ fun i hi => ?_
    rw [e1, nats_append, nats_append, e8, show nats (domain.val.take 16) = (nats domain.val).take 16 from List.map_take]
    generalize (nats domain.val).take 16 ++ be 8 epoch.val = x
    rcases Nat.lt_or_ge i x.length with c | c
    · exact List.getD_append _ _ _ _ c
    · rw [List.getD_append_right _ _ _ _ c, List.getD_eq_default _ _ c, nats, List.map_replicate,
        List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
  refine spec_bind (split_spec ls) ?_
  rintro o ⟨o1, o2⟩
  rcases o with _ | v
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact ⟨⟨nofun, fun c => o1.2 c.1⟩, nofun⟩
  simp only [branch_some, bind_tc_ok]
  refine spec_mono (Setup.Proof.setups H _ pl _ hH hL) ?_
  rintro r ⟨r1, r2⟩
  rw [deref_val, o2 v rfl] at r1 r2
  rw [ek] at r2
  exact ⟨r1.trans ⟨fun c => ⟨o1.1 rfl, c⟩, fun c => c.2⟩, fun st hst =>
    ⟨r2 st hst, Setup.Proof.in_range H _ pl _ st hL (r1.1 (by rw [hst]; rfl)) (r2 st hst)⟩⟩

end Service
open Service

theorem service_claim [chain_prepared.Ext] : Service := fun hw =>
  ⟨fun _ _ hH hL hO => ⟨identity_spec hw hH hL hO, listing_spec hH, setup_spec hH hL⟩, opens_spec, max_record_spec hw,
    largest_spec hw, size_le⟩

end Refine.ChainBoard.Proof
