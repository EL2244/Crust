import Refine.PingoHelped.Witness.KeysText
import Refine.PingoHelped.Witness.World
import Refine.PingoHelped.Proof.Store
/-! # Key generation can start, a store can load, and it can serve -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo Refine.Pingo.Witness.Keys
open List (ofFn range replicate)
open pingo (Keys)

theorem vec_of (hw : Words64) (b : Bytes) (h : b.length < 2 ^ 60) : ∃ s : alloc.vec.Vec U8, bytes s.val = b :=
  ⟨.from (b.map fun x => ⟨BitVec.ofFin x⟩) (by have := hw.max; simp; omega), by
    rw [alloc.vec.Vec.from_val]; simp [bytes, List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)⟩
theorem vecs_of (hw : Words64) (m : List Bytes) (hl : m.length < 2 ^ 31) (h : ∀ b ∈ m, b.length < 2 ^ 60) :
    ∃ s : Slice (alloc.vec.Vec U8), owned s.val = m := by
  have : ∃ l, owned l = m := by
    induction m with
    | nil => exact ⟨[], rfl⟩
    | cons b m ih =>
      obtain ⟨v, e⟩ := vec_of hw b (h b (by simp))
      obtain ⟨l, f⟩ := ih (by simp at hl; omega) fun c hc => h c (by simp [hc])
      exact ⟨v :: l, by rw [← e, ← f]; rfl⟩
  obtain ⟨l, e⟩ := this
  have := congrArg List.length e
  exact ⟨.from l (by have := hw.max; simp [owned] at *; omega), by simpa using e⟩
theorem gives {α β} {R : α → β → Prop} {p : Result (core.result.Result α Abort)} {v} (h : Runs p (some (.ok v)) (Res R)) :
    ∃ a, p = ok (.Ok a) ∧ R a v := by
  obtain ⟨_ | _, e, h⟩ := spec_imp_exists h
  exacts [⟨_, e, h⟩, h.elim]
theorem at_end {β} {p : P β} {v} (h : Refine.Pingo.Witness.Eats p [] v) : (p []).run = some (.ok (v, [])) := h []

/-- The laws on the two schemes can be met, and then each call that reads a description gives a value on some bytes, for each valid plan. -/
theorem keys (hw : Words64) : ∃ (_ : Keys) (C : Crypto), Obeys C ∧ ∀ x : Plan, x.Valid →
    ∃ (desc m cert stored : Slice U8) (p : rows.Plan) (y : Record) (k : Keyed), IsPlan p x ∧ k.x = x ∧ k.i = 0 ∧
      (∃ r r', pingo.wire.Reader.new desc = ok r ∧ rows.Plan.read r = ok (.Ok p, r')) ∧
      (∃ l v, keygen.describe p l = ok (.Ok v) ∧ v.val = desc.val) ∧
      (∃ served, ∀ seed fresh, ∃ z, keygen.KeyGen.start seed served 0#usize desc fresh = ok (.Ok z)) ∧
      (∃ kid g, keygen.verify desc kid m cert = ok (.Ok g) ∧ IsRecord g x y) ∧ (∃ z, keygen.named desc stored = ok (.Ok z)) ∧
      (∃ kid s, keygen.load desc (kid, 0#usize) stored cert = ok (.Ok s) ∧ IsStore s y k) ∧
      ∃ r l z r', keygen.Relay.new desc = ok (.Ok r) ∧ keygen.Relay.impl.round r l = ok (.Ok z, r') := by
  refine ⟨Refine.Pingo.Witness.Keys.calls, crypto, obeys, fun x hv => ?_⟩
  let _ := Refine.Pingo.Witness.Keys.calls
  have sm := hv.small
  have n := sm.row
  obtain ⟨d, hd⟩ := slice_of (descOf x) (desc_length hv)
  obtain ⟨m, hm⟩ := slice_of (recordText (recordOn x)) (by have := Kg.record_le x; rw [record_length]; omega)
  obtain ⟨c, hc⟩ := slice_of (certOn x) (by rw [certOn, List.length_replicate]; omega)
  obtain ⟨s, hs⟩ := slice_of (storedOn x) (stored_length hv)
  obtain ⟨r, er, -, hr⟩ := spec_imp_exists (reader_new_spec d)
  have rd := readsPlan hw r _ hr
  rw [hd, descOf, planned_eats hv] at rd
  obtain ⟨⟨_, r'⟩, ep, -, p, rfl, hp, -⟩ := spec_imp_exists rd
  obtain ⟨kid, -, hk⟩ := spec_imp_exists (Refine.Pingo.Kg.kid_spec m)
  have a1 := (Kg.loads crypto obeys hw d m c).1 kid
  have a2 := (Kg.loads crypto obeys hw d s c).2 kid 0#usize
  obtain ⟨served, sv⟩ := Refine.Pingo.Witness.Keys.digest_of (Refine.Pingo.didOf (descOf x)) (Refine.Pingo.Rl.hashed_length ..)
  have a3 := (Kg.heads hw).2 d s
  obtain ⟨y3, e3⟩ := heads_ok hv
  rw [hk, hd, hm, hc, Refine.Pingo.underKid, Refine.Pingo.run_bind, Refine.Pingo.run_need, if_pos rfl, Option.bind_eq_bind, Option.bind_some] at a1
  dsimp only at a1
  rw [at_end (verifies hv)] at a1
  rw [hk, hd, hm, hc, hs, show (0#usize).val = 0 from rfl, show hashed "pingo/key-id" (recordText (recordOn x)) 64 = (partyOn x).kid from rfl, loads_ok hv] at a2
  rw [hd, hs, e3] at a3
  have a1 := gives a1
  have a2 := gives a2
  refine ⟨d, m, c, s, p, recordOn x, _, hp, ?_, ?_, ⟨r, r', er, ep⟩, ?_, ⟨served, fun seed fresh => ?_⟩, ⟨kid, a1.imp fun _ h => ⟨h.1, h.2.1⟩⟩, (gives a3).imp fun _ h => h.1, ⟨kid, a2⟩, ?_⟩
  · rfl
  · rfl
  · obtain ⟨l, hl⟩ := vecs_of hw ((range x.row.N).map keysOf) (by simp; omega) fun b hb => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb; rw [keysOf, List.length_replicate]; norm_num
    have ll : l.val.length = x.row.N := by simpa [owned] using congrArg List.length hl
    have := (Kg.heads hw).1 p x l hp hv
    rw [if_pos ⟨ll, fun v m => by
      obtain ⟨j, -, e⟩ := List.mem_map.1 (hl ▸ List.mem_map_of_mem (f := fun s => bytes s.val) m : bytes v.val ∈ (range x.row.N).map keysOf)
      rw [alloc.vec.Vec.length, ← bytes_length, ← e, keysOf, List.length_replicate]⟩, hl] at this
    obtain ⟨v | _, e, h⟩ := spec_imp_exists this
    · exact ⟨l, v, e, bytes_inj.1 ((show bytes v.val = _ from h).trans (by rw [hd, descOf, allKeys, List.flatMap_def]))⟩
    · exact h.elim
  · obtain ⟨y, hy, -⟩ := begins hv (bytes seed.val) (bytes fresh.val)
    have b := Kg.start_runs obeys hw seed served 0#usize d fresh
    rw [hd, sv, show (0#usize).val = 0 from rfl, at_end hy] at b
    exact (gives b).imp fun _ h => h.1
  · obtain ⟨St, h1, h2⟩ := Kg.relays crypto obeys hw
    have b := h1 d
    rw [hd, at_end (set_up hv)] at b
    obtain ⟨R, eR, hR⟩ := gives b
    obtain ⟨ms, y, ey, lm, hb⟩ := forwards x
    obtain ⟨l, hl⟩ := vecs_of hw ms (by omega) fun b h => by
      have := sm.seeded.2.1
      have : x.row.N * (1600 + 32 * x.seeded.length) ≤ 25 * (1600 + 32 * 2 ^ 25) := Nat.mul_le_mul (by omega) (by omega)
      have := hb b h; omega
    have := h2 R x 0 l hR
    rw [hl, ey] at this
    obtain ⟨⟨_ | _, R'⟩, e, h, -⟩ := spec_imp_exists this
    exacts [⟨R, l, _, R', eR, e⟩, h.elim]

/-- For helpers online and an admitted signer set with party 0, the premises of Stores hold together on a store that load gives. There new,
places and the coordinator's new give values, and so does approve if the key is open. -/
theorem serves (hw : Words64) (x : Plan) (σ α : List ℕ) (ho : x.Online) (ha : x.Admits σ α) (h0 : 0 ∈ σ) :
    ∃ (s : key.Store) (y : Record) (k : Keyed) (set active : Slice Usize) (Γ : Family), IsStore s y k ∧ k.x = x ∧
      (nats set.val = σ ∧ nats active.val = α ∧ k.i = 0) ∧ (∃ (_ : Keys) (desc stored cert : Slice U8) (filed : Digest × Usize), keygen.load desc filed stored cert = ok (.Ok s)) ∧
      Counts Γ.places ∧ k.x.row = Γ.row ∧ k.x.line ∈ online ∧ k.x.Admits (nats set.val) (nats active.val) ∧ k.i ∈ nats set.val ∧
      (let p := s.group.val.plan; ∃ q, rows.Plan.new p.row p.approvers p.lists.deref = ok (.Ok q)) ∧
      (∃ v, key.Group.places s.group.val set active = ok (.Ok v)) ∧
      (∃ z, coordinator.Coordinator.new s.group set active ⟨1#usize, 1#usize⟩ = ok (.Ok z)) ∧
      (x.IsOpen → ∃ m a v, key.Store.approve s m a = ok (.Ok v)) := by
  have hv : x.Valid := .inl ho
  have n := hv.small.row
  obtain ⟨X, C, -, h⟩ := keys hw
  obtain ⟨d, -, c, st, -, y, k, -, rfl, ei, -, -, -, -, -, ⟨kid, s, es, hs⟩, -⟩ := h x hv
  have small (l : List ℕ) (hl : l ⊆ σ) (hp : l.Pairwise (· < ·)) : nats (listed l).deref.val = l := by
    have lt : ∀ p ∈ l, p < 25 := fun p m => (ha.2.2.2.1 p (hl m)).trans_le n.2.2.1
    have := (List.Nodup.subperm (hp.imp ne_of_lt) (l₂ := range 25) fun p m => List.mem_range.2 (lt p m)).length_le
    rw [deref_val]; exact listed_nats (by simp at this; omega) fun p m => (lt p m).trans (by norm_num)
  have e1 := small σ (List.Subset.refl _) ha.2.1
  have e2 := small α ha.2.2.2.2.2.1 ha.2.2.2.2.1
  let Γ := familyOn k.x.row (counting k.x.row.T (by norm_num [prime]; omega))
  have hc : Counts Γ.places := fun _ => rfl
  have g := hs.group.1
  refine ⟨s, y, k, (listed σ).deref, (listed α).deref, Γ, hs, rfl, ⟨e1, e2, ei⟩, ⟨X, d, st, c, _, es⟩, hc, rfl, ho.1, by rwa [e1, e2], by rwa [e1, ei], ?_, ?_, ?_, fun op => ?_⟩
  · obtain ⟨_, e, rfl⟩ := spec_imp_exists (builds hw s.group.val.plan.row s.group.val.plan.approvers 0#usize 0#u8 s.group.val.plan.lists).1
    obtain ⟨p1, p2, -, p4, -⟩ := g.plan.1
    obtain ⟨o1, o2, o3, o4, o5, o6, -⟩ := ho
    rw [if_pos ⟨{ k.x with closed := false }, ⟨p1, p2, rfl, p4, o3.symm, o2.symm⟩, o1, o2, o3, o4, o5, o6, nofun⟩] at e
    exact ⟨_, e⟩
  · have := placing hw s.group.val k.x (listed σ).deref (listed α).deref g.plan.1 hv
    rw [e1, e2, if_pos ha] at this
    obtain ⟨_ | _, e, h⟩ := spec_imp_exists this
    exacts [⟨_, e⟩, h.elim]
  · have := opens hw Γ s.group k.x y (listed σ).deref (listed α).deref ⟨1#usize, 1#usize⟩ hc g fun _ => rfl
    dsimp only at this
    rw [e1, e2] at this
    obtain ⟨_, e, h⟩ := spec_imp_exists this
    rw [if_pos ⟨ho, ha, by simp, by simp, by simp, by simp⟩] at h
    obtain ⟨_, _, _, rfl, -⟩ := h
    exact ⟨_, e⟩
  · obtain ⟨m, hm⟩ := slice_of (le 8 2) (by rw [le_length]; norm_num)
    have := approves hw s y k m ⟨s.group.val.did, s.group.val.kid, s.party, .new _, .new _⟩ hs
    have two : 2 &&& k.x.all = 2 := by
      rw [Plan.all, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt ((show 2 < 2 ^ 5 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have num : number (le 8 2) = 2 := by decide +kernel
    unfold Keyed.approve at this
    rw [if_pos g.did, hm, run_bind, run_need, if_pos ⟨hs.group.2.2.2.symm, hs.party.1, op, ho.2.1⟩] at this
    simp only [Option.bind_eq_bind, Option.bind_some, run_bind, run_take, le_length, le_refl, if_true, List.take_of_length_le (le_length 8 2).le,
      List.drop_of_length_le (le_length 8 2).le, run_done, run_need, num, run_orElse, muOf] at this
    rw [if_pos ⟨by norm_num, two, by rw [ei]; decide⟩, if_pos (by simp)] at this
    exact ⟨m, _, (gives this).imp fun _ h => h.1⟩

end Refine.PingoHelped.Witness
