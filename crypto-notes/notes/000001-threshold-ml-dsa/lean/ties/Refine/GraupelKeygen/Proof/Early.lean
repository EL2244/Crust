import Refine.GraupelKeygen.Proof.EarlyKeys
import Refine.MoulinUnaided.Proof.KeygenEarly
/-! # src/early.rs and src/lib.rs -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}

variable {E ε ω : Type} {I : moulin_mpc.engine.Engine E} {En : Engine ε ω} {σ : Seat} {pl : placement.Placement} {B : Box I pl.layout En σ} {run : Run ω}
/-- What a party takes into round 23, on the committee C. -/
def CheckedIs (C : Committee) (c : early.Checked) (x : Checked) : Prop := ChannelIs c.channel x.ch ∧ x.ch.party ∧ x.ch.parties = first C.N ∧
  x.ch.task = none ∧ CoinsIs c.coins x.coins ∧ Keeps (x.ch.place = 0) c.rows x.rows ∧ Option.Rel MasksAre c.masks x.masks ∧
  (x.masks.isSome ↔ x.ch.place < C.T)

/-! ## The committee and its task -/
omit X in theorem place_of_spec (keys : Slice (alloc.vec.Vec U8)) (key : Slice U8) :
    place_of keys key ⦃ i => i.val = (owned keys.val).idxOf (bytes key.val) ⦄ := by
  have len : (owned keys.val).length = keys.val.length := by simp [owned]
  unfold place_of place_of_loop
  refine loop.spec_decr_nat (fun i : Usize => keys.val.length - i.val) (fun i => i.val ≤ keys.val.length ∧
    ∀ k (h : k < keys.val.length), k < i.val → bytes keys.val[k].val ≠ bytes key.val) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro i ⟨hi, before⟩
  have at' (j) (hj : j ≤ keys.val.length) (no : ∀ k (h : k < keys.val.length), k < j → bytes keys.val[k].val ≠ bytes key.val)
      (yes : ∀ h : j < keys.val.length, bytes keys.val[j].val = bytes key.val) : j = (owned keys.val).idxOf (bytes key.val) := by
    have le := List.idxOf_le_length (a := bytes key.val) (l := owned keys.val)
    rcases lt_trichotomy ((owned keys.val).idxOf (bytes key.val)) j with c | c | c
    · have := List.getElem_idxOf (x := bytes key.val) (xs := owned keys.val) (by omega)
      exact absurd ((List.getElem_map ..).symm.trans this) (no _ (c.trans_le hj) c)
    · exact c.symm
    · have := List.not_of_lt_findIdx (p := (· == bytes key.val)) (xs := owned keys.val) c
      exact absurd (yes (by omega)) (by simpa [owned] using this)
  unfold place_of_loop.body
  dsimp only
  split
  · have lt : i.val < keys.val.length := by scalar_tac
    step as ⟨v, hv⟩
    have whole : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () = ok v.slice := by
      simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index]
    have ne : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) v.slice key ⦃ b =>
        b = true ↔ v.val ≠ key.val ⦄ := by
      unfold core.cmp.PartialEq.ne.trait_default
      simp only [core.cmp.PartialEq.ne.default, slice_eq, bind_tc_ok]
      exact (spec_ok _).2 (by simp; rfl)
    simp only [whole, bind_tc_ok]
    refine spec_bind ne fun b hb => ?_
    split
    · step as ⟨j, hj⟩
      refine ⟨by omega, fun k h c => ?_, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (hj ▸ c) with c | rfl
      exacts [before k h c, fun e => hb.1 ‹_› (hv ▸ bytes_inj.1 e)]
    · exact (spec_ok _).2 (at' _ hi before fun _ => by rw [← hv, not_not.1 (mt hb.2 ‹_›)])
  · exact (spec_ok _).2 (at' _ hi before fun h => absurd h (by scalar_tac))
theorem valid_spec (h : Kems U) (com C) (hc : ComIs com C) : valid com ⦃ b => b ↔ C.Valid U ⦄ := by
  have e : owned com.keys.val = C.keys := hc.2.2
  have lk : com.keys.val.length = C.keys.length := by rw [← e]; simp [owned]
  have most : graupel.MAX_PARTIES.val = 128 := by unfold graupel.MAX_PARTIES; rfl
  have t := hc.1
  unfold valid valid_loop
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun b : Bool => b ↔ 2 ≤ C.T ∧ C.T ≤ C.N ∧ C.N ≤ 128) ?_ fun b hb => ?_
  · unfold Committee.N
    split
    · split <;> exact (spec_ok _).2 (by scalar_tac)
    · exact (spec_ok _).2 (by scalar_tac)
  let P (k : ℕ) : Prop := ∀ j (h : j < C.keys.length), j < k → U.valid C.keys[j] ∧ C.keys.idxOf C.keys[j] = j
  refine index_loop _ (fun k (x : Bool) => x ↔ b ∧ P k) _ _ _ _ (by simp) (by simp [P]) ?_ ?_
  · intro k it it' x hk en hx
    have hk : k.val < C.keys.length := by simpa [lk] using hk
    have next : P (k.val + 1) ↔ P k.val ∧ U.valid C.keys[k.val] ∧ C.keys.idxOf C.keys[k.val] = k.val :=
      ⟨fun p => ⟨fun j h c => p j h (by omega), p _ hk (by omega)⟩, fun p j h c => (Nat.lt_succ_iff_lt_or_eq.1 c).elim (p.1 j h) fun c => c ▸ p.2⟩
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec com.keys k (by simp; omega))
    have ek : bytes (alloc.vec.Vec.deref v).val = C.keys[k.val] := by simp [← e, owned, hv]
    simp only [valid_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ev]
    split
    · refine spec_bind (h.valid _) fun c hc' => ?_
      rw [ek] at hc'
      split
      · refine spec_bind (place_of_spec _ _) fun i hi => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [ek, deref_val, e] at hi
        rw [next, ← hi, decide_eq_true_eq, UScalar.eq_equiv]
        have := hx.1 ‹_›; have := hc'.1 ‹_›; tauto
      · exact (spec_ok _).2 ⟨_, rfl, by rw [next]; have := mt hc'.2 ‹_›; tauto⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [next]; have := mt hx.2 ‹_›; tauto⟩
  · intro it it' x en hx
    simp only [valid_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, hx.trans ?_⟩
    have all : P (alloc.vec.Vec.len com.keys).val ↔ C.keys.Nodup ∧ ∀ k ∈ C.keys, U.valid k := by
      refine ⟨fun p => ⟨List.nodup_iff_injective_getElem.2 fun a c e => Fin.ext ?_, fun k hk => ?_⟩, fun p j h _ =>
        ⟨p.2 _ (List.getElem_mem _), p.1.idxOf_getElem j h⟩⟩
      · rw [← (p a a.2 (by simp [lk])).2, ← (p c c.2 (by simp [lk])).2]; exact congrArg (C.keys.idxOf ·) e
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk; exact (p j hj (by simpa [lk] using hj)).1
    rw [hb, all, Committee.Valid]; tauto
theorem task_of_spec (h : Lawful U) (com C) (hc : ComIs com C) (hv : C.Valid U) : early.task_of com ⦃ t => partsOf t = C.task U ∧
    t.kind = .KeyGen ∧ nats t.signers.val = List.range' 1 C.N ⦄ := by
  have lk : com.keys.val.length = C.N := by rw [Committee.N, ← show owned com.keys.val = C.keys from hc.2.2]; simp [owned]
  have few := hv.2.2.1
  unfold early.task_of
  refine spec_bind (numbers_spec _) fun v hv' => spec_bind (hash_spec h.2.2.1 h.2.1 hc hv) fun d hd => (spec_ok _).2 ?_
  have e : nats v.val = List.range' 1 C.N := by rw [hv']; congr 1; simp [lk]; omega
  have lv : v.val.length = C.N := by simpa [nats] using congrArg List.length e
  have nm : bytes early.DESIGN.val = Wire.ascii "graupel1" := by unfold early.DESIGN; decide
  exact ⟨by simp [partsOf, Committee.task, nm, hd, e, lv], rfl, e⟩
section
variable (w : Wide) {t : moulin_mpc.task.Task} {C : Committee} (ht : partsOf t = C.task U ∧ t.kind = .KeyGen ∧ nats t.signers.val = List.range' 1 C.N)
  (few : C.N ≤ 128)
include ht
omit X in
theorem task_signers : t.signers.val.length = C.N := by simpa [nats] using congrArg List.length ht.2.2
include w few
theorem write_task : moulin_mpc.task.Task.write t ⦃ y => bytes y.val = encode (C.task U) ⦄ := by
  unfold Wide at w
  have len := task_signers ht
  have all : (partsOf t).length = 6 ∧ ∀ p ∈ partsOf t, p.length ≤ 1000 := by
    refine ⟨by rw [ht.1]; rfl, fun p hp => ?_⟩
    have six : (partsOf t).length = 6 := by rw [ht.1]; rfl
    have none : t.resharing = none := by cases e : t.resharing <;> simp [partsOf, e] at six ⊢
    have n : ((t.name.map (bytes ·.val)).getD []).length ≤ 64 := by cases t.name <;> simp
    simp only [partsOf, none, Option.map_none, Option.getD_none, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (simp [wide_length, nats, -List.length_flatMap] <;> omega)
  unfold moulin_mpc.task.Task.write
  refine spec_bind (parts_spec (by omega)) fun v hv => ?_
  rw [← deref_val] at hv
  refine spec_bind (encode_owned_spec _ (hv ▸ fun p hp => by have := all.2 p hp; omega) ?_) fun u hu => ?_
  · have := List.sum_le_card_nsmul ((partsOf t).map (·.length + 10)) 1010 (by simpa using fun p hp => by have := all.2 p hp; omega)
    rw [hv]; simp only [List.length_map, smul_eq_mul] at this; omega
  simp only [secret_deref, bind_tc_ok]
  exact spec_mono (to_vec_spec _) fun r hr => by rw [hr, deref_val, hu, hv, ht.1]
theorem is_task (y : Slice U8) : moulin_mpc.task.Task.is t y ⦃ r => r = if encode (C.task U) = bytes y.val then .Ok () else .Err .Task ⦄ := by
  unfold moulin_mpc.task.Task.is
  refine spec_bind (write_task w ht few) fun v hv => spec_bind (same_spec _ _) fun b hb => ?_
  rw [deref_val, ← bytes_inj, hv] at hb
  rw [Wire.check_eq]
  exact (spec_ok _).2 (if_congr hb rfl rfl)
omit w X
theorem party_channel {j : Usize} (hj : j.val < C.N) {k : alloc.vec.Vec U8} (hk : k.val = List.replicate (32 * C.N) 0#u8) :
    moulin_mpc.channel.Channel.party t 0#usize j k none ⦃ n => ChannelIs n (C.channel U j.val true) ⦄ := by
  unfold moulin_mpc.channel.Channel.party moulin_mpc.parties.Parties.of
  simp only [Rust.vec_clone, bind_tc_ok]
  refine (spec_ok _).2 ⟨by simp [partiesOf, Committee.channel, first, ht.2.1, ht.2.2], ⟨by simpa [Committee.channel, first] using few, by simp [Committee.channel, first],
    fun _ => rfl⟩, rfl, by simp [Committee.channel, bytes]; rfl, by simp [Committee.channel, bytes]; rfl, rfl, rfl, congrArg some ht.1,
    fun _ e => Option.some.inj e ▸ rfl, rfl, fun _ => by simp [ht.2.1], fun _ => ?_⟩
  have e : (first C.N).places .all = List.range C.N := by simp [first, Parties.places]
  simp only [Committee.channel, e, List.mem_range, List.length_range]
  refine ⟨hj, by simp [hk], fun i hi => ?_⟩
  have := ((others_first C.N j.val hj).2.2 i hi).1
  rw [hk, bytes, List.map_replicate, List.drop_replicate, List.take_replicate, min_eq_left (by omega)]; rfl
theorem desk_channel : moulin_mpc.channel.Channel.coordinator t 0#usize none ⦃ n => ChannelIs n (C.channel U 0 false) ⦄ := by
  unfold moulin_mpc.channel.Channel.coordinator moulin_mpc.channel.Channel.party moulin_mpc.parties.Parties.of
  simp only [Rust.vec_clone, bind_tc_ok, secret_new]
  exact (spec_ok _).2 ⟨by simp [partiesOf, Committee.channel, first, ht.2.1, ht.2.2], ⟨by simpa [Committee.channel, first] using few,
    by simp [Committee.channel, first], fun _ => rfl⟩, rfl, by simp [Committee.channel, bytes]; rfl, by simp [Committee.channel, bytes]; rfl, rfl, rfl,
    congrArg some ht.1, fun _ e => Option.some.inj e ▸ rfl, rfl, fun _ => by simp [ht.2.1], fun c => by cases c⟩
end
omit X in
theorem seated_at {C : Committee} (hv : C.Valid U) {i} (hi : i < C.N) (p : Bool) : Seated (C.channel U i p) ⟨List.range' 1 C.N, i, none⟩ :=
  ⟨rfl, by simpa using hi, List.isChain_iff_pairwise.2 List.pairwise_lt_range', fun j hj => by
    have := List.mem_range'_1.1 hj; have := hv.2.2.1; omega⟩
omit X in
theorem committee_clone (c : graupel_reshare.Committee) : graupel_reshare.Committee.Insts.CoreCloneClone.clone c = ok c := by
  unfold graupel_reshare.Committee.Insts.CoreCloneClone.clone
  simp only [Std.lift, bind_tc_ok, Wire.vec_clone (core.clone.CloneallocvecVec core.clone.CloneU8) c.keys fun x => Rust.vec_clone x]

/-! ## The session -/
theorem early_new_spec (hU : Lawful U) (hp : layout.placement = ok pl) (hr : Runs pl B run) {c ch} (hc : ChannelIs c ch) (com C) (hcom : ComIs com C)
    (hv : C.Valid U) (coins Cn) (hn : CoinsIs coins Cn) (kem) (hs : Seated ch σ) (hN : ch.parties = first C.N) (crs : ch.crs = none)
    (st : ch.party → Cn.st ≠ none) : early.Early.new I c com coins kem ⦃ s => s.channel = c ∧
      EarlyIs U pl B C s ch ⟨C, bytes kem.val, Cn, .start, .nonces⟩ (nonces .signers) ⦄ := by
  have lk : com.keys.val.length = C.N := by rw [Committee.N, ← show owned com.keys.val = C.keys from hcom.2.2]; simp [owned]
  have few := hv.2.2.1; have big := usize_big
  unfold early.Early.new
  simp only [hp, committee_clone, placement.Placement.impl.layout, bind_tc_ok]
  refine spec_bind (prep_new hU.1 B (ch := ch) hr.1) fun p hp' => ?_
  simp only [Std.lift, bind_tc_ok, Refine.GraupelReshare.held_eq]
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun n _ => ?_
  simp only [secret_new, bind_tc_ok]
  exact (spec_ok _).2 ⟨rfl, hs, hN, crs, rfl, hcom, hv, rfl, hp'.1.1, hn, rfl, rfl, hp'.1, rfl, hp'.2, rfl, with_capacity_val n, fun p => ⟨st p, rfl⟩, rfl⟩
theorem served_spec (w : Wide) {C s ch st fs} (h : EarlyIs U pl B C s ch st fs) (hc : ChannelIs s.channel ch) (c) :
    early.Early.served_by I s c ⦃ b => b ↔ Stocks c pl.layout none σ.signers ⦄ := by
  unfold early.Early.served_by moulin_mpc.prep.Prep.impl.layout
  simp only [bind_tc_ok, h.2.2.2.2.2.2.2.1]
  exact holds_spec' w c none _ _ ⟨0, 0, [], σ.signers, [], []⟩ (by simp [← h.1.old.2.2.1, ← hc.parties, partiesOf])

variable {C : Committee} {s : early.Early E} {ch : Chan} {st : Early ε ω} {L : moulin_mpc.channel.Landed} {l : Landed} {fs : List Field}
  {r : moulin_mpc.crs.Crs}
/-- What holds in each phase. -/
structure Holds' (U : Outside) (σ : Seat) (pl : placement.Placement) (C : Committee) (s : early.Early E) (ch : Chan) (st : Early ε ω) : Prop where
  (seated : Seated ch σ) (parties : ch.parties = first C.N) (crs : ch.crs = none) (com : st.com = C) (comIs : ComIs s.committee C)
  (valid : C.Valid U) (placement : s.placement = pl) (layout : s.prep.layout = pl.layout) (coins : CoinsIs s.coins st.coins)
  (chan : ChannelIs s.channel ch) (task : ch.task = none)
omit X in
theorem Holds'.size (a : Holds' U σ pl C s ch st) : σ.signers.length = C.N ∧ (alloc.vec.Vec.len s.committee.keys).val = C.N := by
  refine ⟨by rw [← a.seated.old.2.2.1, a.parties]; simp [first], ?_⟩
  rw [Committee.N, ← show owned s.committee.keys.val = C.keys from a.comIs.2.2]; simp [owned]
omit X in
theorem fields_one (n) : engineFields En n 1 = commitments 3 .signers .signers :: En.fields .upload n ++ [plain .handed [.bytes 1568] .signers .signers] := rfl
omit X in
theorem fields_two (n) : engineFields En n 2 = tossing' 1 .signers .signers :: En.fields .jointKey n := rfl
theorem plain_fields' (B : Box I pl.layout En σ) (e) : ∀ f ∈ En.fields e σ.signers.length, f.route ≠ .handed := fun f hf => by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
  have := ((B.shape e).2 i f hi).2.2
  split_ifs at this
  · rw [this.1]; nofun
  · rcases this with h | h <;> rw [h] <;> nofun
/-- A call that gives the next round. -/
def Gone (U : Outside) (B : Box I pl.layout En σ) (C : Committee) (ch : Chan) (x : core.result.Result moulin_mpc.channel.Round Abort × early.Early E)
    (z : Except Abort (Next × Chan × Early ε ω)) : Prop := Ends (fun Rd z => ∃ y, z.1 = .round y ∧ ChannelIs x.2.channel z.2.1 ∧
      z.2.1.party = ch.party ∧ RoundIs Rd z.2.1 y ∧ EarlyIs U pl B C x.2 z.2.1 z.2.2 y.fields) x.1 z
variable (hU : Lawful U) (hr : Runs pl B run) (ready : ch.party → B.Ready r) (a : Holds' U σ pl C s ch st)
include hU a
theorem open_spec (B : Box I pl.layout En σ) {s' : early.Early E} (hs : s'.prep.layout = pl.layout ∧ s'.committee = s.committee) {ch' : Chan}
    (same : ch'.parties = ch.parties) {u v : alloc.vec.Vec _} {lu lv A A' T} {e} (eu : u.val = lu) (ev : v.val = lv) (hu : FieldsAre lu ch.parties A)
    (hv : FieldsAre lv ch.parties A') (eq : A ++ En.fields (stepOf e) C.N ++ A' = T) {d : alloc.vec.Vec _} {x} (hd : owned d.val = x)
    (few : x.length ≤ T.length) (hx : ch'.party → List.Forall₂ (Wire.Sized ch') T (withFirst T x).data) (two : A.length ≤ 2 ∧ A'.length ≤ 2 := by simp) :
    early.Early.engine_round I s' u e v d ⦃ R => RoundIs R ch' (withFirst T x) ⦄ := by
  unfold early.Early.engine_round moulin_mpc.prep.Prep.impl.layout
  simp only [bind_tc_ok, hs.1, hs.2]
  refine spec_bind (around_spec hU.1 a.chan.fine B (m := alloc.vec.Vec.len s.committee.keys) ⟨a.size.2.trans a.size.1.symm,
    by rw [a.seated.old.2.2.1, a.size.1, a.size.2]⟩ eu ev hu hv (a.size.2 ▸ eq) two) fun f hf => first_round hU.1 (same ▸ hf) hd few hx
include hr
section
include ready
theorem upload_gone (hp : PrepIs B ch 0 s.prep st.prep) (new : st.prep.listed = none) (hb : Began pl.layout s.prep.program none)
    (none' : s.masks = none) (fresh : s.capsules.val = [] ∧ alloc.vec.Vec.val s.secrets = [])
    (hs : ch.party → st.coins.st ≠ none ∧ bytes s.kem_seed.val.val = st.kem) (ph : st.phase = .nonces) :
    early.Early.upload I s r ⦃ x => Gone U B C ch x (st.step calls U En run True ch l) ⦄ := by
  have old := a.seated.old; have big := usize_big; have w := hU.1
  unfold early.Early.upload Early.step
  simp only [ph, check, if_true, ok_bind, a.chan.party, a.com, capsule_val, Std.lift, bind_tc_ok]
  split
  · rename_i p
    refine spec_bind (derive_spec a.coins (hs p).1 _) fun c ⟨Cn, e, hC, _⟩ => ?_
    rw [a.chan.sid] at e
    refine spec_bind (encapsulate_spec (s := { s with coins := c }) (st := st) hU.2.1 hC a.chan p a.crs a.parties a.comIs a.valid.2.2.1 a.com fresh) ?_
    rintro ⟨o, _⟩ ⟨ca, se, rfl, ho⟩
    simp only [e, ok_bind]
    rcases ho.split with ⟨z, e0, e1⟩ | ⟨_, mine, e0, e1, hy, lm⟩ <;> obtain rfl : o = _ := e0 <;>
      simp only [e1, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
    · exact (spec_ok _).2 rfl
    refine spec_bind (prep_upload w B a.chan a.seated hC (ready p) p hr.1 (by rw [hr.2.1]; decide) hp new) fun ⟨o, p'⟩ ho => ?_
    simp only [hr.2.1] at ho
    rcases ho.split with ⟨z, e, e2⟩ | ⟨d, ⟨p'', d'⟩, e, e2, h⟩ <;> obtain rfl : o = _ := e <;>
      simp only [e2, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair, Rust.vec_clone]
    · exact (spec_ok _).2 rfl
    have ld := h.2.2.2.length; have few := (B.shape .upload).1
    refine spec_bind (alloc.vec.Vec.push_spec d ca (by
      rw [← List.length_map (f := fun x : alloc.vec.Vec U8 => bytes x.val), show d.val.map _ = d' from h.1, ld]; simp; omega)) fun d2 hd2 => ?_
    refine bytes_one (ps := ch.parties) .Handed nofun nofun (by simp) fun g hg => spec_bind (commitments_one (ps := ch.parties) _ (by simp)) fun f hf => ?_
    refine spec_bind (open_spec hU a B (by exact ⟨h.2.1.1, rfl⟩) rfl (listed_val _ _) (listed_val _ _) hf hg (T := engineFields En C.N 1) rfl
      (x := d' ++ [mine.flatMap (·.1)]) (by rw [hd2, ← show owned d.val = d' from h.1, ← hy.1]; simp [owned])
      (by simp [engineFields, ld, a.size.1]) fun _ => ?_) fun Rd hR =>
      (spec_ok _).2 ⟨_, rfl, a.chan, rfl, hR, a.seated, a.parties, a.crs, rfl, a.comIs, a.valid, a.placement, h.2.1.1, hC, a.task, rfl, none',
        h.2.1, h.2.2.1, fun _ => ⟨hy.1, hy.2.1, lm, hy.2.2, (hs p).2⟩, rfl⟩
    rw [fields_one, ← a.size.1]
    refine sized_append (fs := commitments 3 .signers .signers :: En.fields .upload _) (sized_of old.1 h.2.2.2
      (plain_cons nofun (plain_fields' B _))) ld (.cons (sized_handed fun _ => ?_) .nil)
    have me : ch.place < C.N := by have := old.2.1; rwa [old.2.2.1, a.size.1] at this
    rw [a.parties, (others_first _ _ me).2.1, (others_first _ _ me).1, ← lm, flatMap_length' _ 1568 _ fun x hx => (hy.2.2 x hx).1]
    simp [len, Form.len, Form.bytes]
  · rename_i p
    obtain ⟨h1, h2, h3, h4, h5, -, h6, -⟩ := hp
    refine bytes_one (ps := ch.parties) .Handed nofun nofun (by simp) fun g hg => spec_bind (commitments_one (ps := ch.parties) _ (by simp)) fun f hf => ?_
    exact spec_bind (open_spec hU a B (by exact ⟨a.layout, rfl⟩) rfl (listed_val _ _) (listed_val _ _) hf hg (T := engineFields En C.N 1) rfl
      (x := []) rfl (by simp) fun h => absurd h p) fun Rd hR => (spec_ok _).2 ⟨_, rfl, a.chan, rfl, hR, a.seated, a.parties, a.crs, rfl, a.comIs,
        a.valid, a.placement, a.layout, a.coins, a.task, rfl, none', ⟨h1, h2, h3, h4, h5, by omega, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩,
        by rwa [begun, if_neg p], fun h => absurd h p, rfl⟩
omit ready in
theorem key_gone {mine} (hp : PrepIs B ch 1 s.prep st.prep) (hb : Began pl.layout s.prep.program (begun ch st.prep)) (none' : s.masks = none)
    (hs : ch.party → Sealed s.capsules.val (alloc.vec.Vec.val s.secrets) mine ∧ mine.length = C.N - 1 ∧ bytes s.kem_seed.val.val = st.kem)
    (ph : st.phase = .upload mine) (hl : Heard ch (engineFields En C.N 1) L l) :
    early.Early.key I s L ⦃ x => Gone U B C ch x (st.step calls U En run True ch l) ⦄ := by
  have old := a.seated.old; have big := usize_big; have w := hU.1
  unfold early.Early.key Early.step
  simp only [ph, check, if_true, ok_bind, a.chan.party, a.com, Std.lift, bind_tc_ok]
  obtain ⟨h1, h2, h3, h4, h5, -, h6, h7⟩ := hp
  refine spec_bind (tosses_keep w h2 hl (i := 0#usize) (by rw [hr.2.1]; rfl) fun _ => .inl old.1) fun t ht => ?_
  have hp' : PrepIs B ch 1 { s.prep with tosses := t } { st.prep with listed := some (l, 0) } := ⟨h1, ht, h3, h4, h5, by omega, h6, h7⟩
  have ours : Ours { st.prep with listed := some (l, 0) } := by rintro _ ⟨⟩ f hf; rw [hl.2.2] at hf; cases hf; rfl
  split
  swap
  · rename_i p
    refine spec_bind (toss_one (ps := ch.parties) _ (by simp)) fun f hf => ?_
    exact spec_bind (open_spec hU a B (by exact ⟨h1, rfl⟩) rfl (listed_val _ _) (lv := []) rfl hf .nil (T := engineFields En C.N 2) (List.append_nil _)
      (x := []) rfl (by simp) fun h => absurd h p) fun Rd hR => (spec_ok _).2 ⟨_, rfl, a.chan, rfl, hR, a.seated, a.parties, a.crs, rfl, a.comIs,
        a.valid, a.placement, h1, a.coins, a.task, rfl, none', ⟨h1, ht, h3, h4, h5, fun _ => nofun, fun _ => h6 (.inr p), by rw [if_neg p]; trivial⟩,
        ours, hb, rfl⟩
  rename_i p
  have me : ch.place < C.N := by have := old.2.1; rwa [old.2.2.1, a.size.1] at this
  refine last_private w hl p (e := [.bytes 1568]) (src := .signers) (dst := .signers) rfl (by simpa [Parties.places] using old.2.1) fun got hgot lg => ?_
  have last : l.tail 1 = l.own.getLastD [] := by
    have c := hl.1.counts.2
    have pos : 0 < l.fields.length := by rw [hl.2.2]; simp [engineFields]
    rw [Landed.tail, ← c, List.drop_length_sub_one (List.ne_nil_of_length_pos (by omega)), List.getLastD_eq_getLast?,
      List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega))]; simp
  refine spec_bind (set_keys_spec (s := { s with prep := { s.prep with tosses := t } }) (st := st) hU (hs p).1 (hs p).2.1 a.chan p a.crs a.parties a.comIs
    a.valid a.com (hs p).2.2 got (by rw [lg, a.parties, (others_first _ _ me).2.1, (others_first _ _ me).1, (hs p).2.1]; simp [len, Form.len, Form.bytes]))
    fun ⟨o, s'⟩ ho => ?_
  rw [hgot, last] at ho
  rcases ho.split with ⟨z, e, e1⟩ | ⟨_, _, e, e1, c, ks, se, key, es, rfl, hc⟩ <;> obtain rfl : o = _ := e <;>
    simp only [e1, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  obtain rfl : s' = _ := es
  refine spec_bind (prep_key w B hc a.seated a.coins (show Heard _ (engineFields En σ.signers.length 1) L l from a.size.1 ▸ hl) (i := 1#usize) (p := { s.prep with tosses := t }) p hp' nofun
    (by rw [hr.2.1]; decide) (List.prefix_append _ _)) fun ⟨o, p'⟩ ho => ?_
  rw [show (1#usize).val = 1 from rfl] at ho
  rcases ho.split with ⟨z, e, e4⟩ | ⟨d, ⟨p'', d'⟩, e, e4, g⟩ <;> obtain rfl : o = _ := e <;>
    simp only [e4, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 rfl
  dsimp only at g
  have ld := g.2.2.2.2.2.length
  refine spec_bind (toss_one (ps := ch.parties) _ (by simp)) fun f hf => ?_
  refine spec_bind (open_spec hU a B (by exact ⟨g.2.1.1, rfl⟩) (ch' := { ch with key := key }) rfl (listed_val _ _) (lv := []) rfl hf .nil
    (T := engineFields En C.N 2) (List.append_nil _) (x := d') g.1 (by simp [engineFields, ld, a.size.1]) fun _ => ?_) fun Rd hR =>
    (spec_ok _).2 ⟨_, rfl, hc, rfl, hR, a.seated, a.parties, a.crs, rfl, a.comIs, a.valid, a.placement, g.2.1.1, a.coins, a.task, rfl, none',
      g.2.1, ?_, ?_, rfl⟩
  · rw [fields_two, ← a.size.1]; exact sized_of old.1 g.2.2.2.2.2 (plain_cons nofun (plain_fields' B _))
  · show ∀ x ∈ p''.listed, _; rw [g.2.2.2.2.1]; exact ours
  · simpa only [g.2.2.1, begun, g.2.2.2.1] using hb
theorem multiply_gone (hp : PrepIs B ch 2 s.prep st.prep) (ours : Ours st.prep) (hb : Began pl.layout s.prep.program (begun ch st.prep))
    (none' : s.masks = none) (ph : st.phase = .key) (hl : Heard ch (engineFields En C.N 2) L l) :
    early.Early.multiply I s r L ⦃ x => Gone U B C ch x (st.step calls U En run True ch l) ⦄ := by
  have old := a.seated.old; have w := hU.1
  unfold early.Early.multiply Early.step
  simp only [ph, check, if_true, ok_bind, a.chan.party, a.com]
  split
  · rename_i p
    refine spec_bind (prep_multiply w B a.chan a.seated a.coins (show Heard ch (engineFields En σ.signers.length 2) L l from a.size.1 ▸ hl) (ready p) p hp (by rw [hr.2.1]; decide) ours rfl
      ⟨trivial, nofun, rfl⟩ List.prefix_rfl) fun ⟨o, p'⟩ ho => ?_
    rcases ho.split with ⟨z, e, e1⟩ | ⟨d, ⟨p'', d'⟩, e, e1, g⟩ <;> obtain rfl : o = _ := e <;>
      simp only [e1, asks, bind_tc_ok, ok_bind, err_bind, Std.uncurry_apply_pair]
    · exact (spec_ok _).2 rfl
    dsimp only at g
    have ld := g.2.2.2.2.2.2.length
    refine spec_bind (open_spec hU a B (by exact ⟨g.2.1.1, rfl⟩) rfl (lu := []) (lv := []) rfl rfl .nil .nil (T := engineFields En C.N 3) (List.append_nil _)
      (x := d') g.1 (by simp [engineFields, ld, a.size.1]) fun _ => ?_) fun Rd hR => (spec_ok _).2 ⟨_, rfl, a.chan, rfl, hR, a.seated, a.parties,
        a.crs, rfl, a.comIs, a.valid, a.placement, g.2.1.1, a.coins, a.task, rfl, none', g.2.1, ?_, ?_, rfl⟩
    · show List.Forall₂ _ (En.fields .multiply C.N) (withFirst (En.fields .multiply C.N) _).data
      rw [← a.size.1]; exact sized_of old.1 g.2.2.2.2.2.2 (plain_fields' B _)
    · unfold Ours; rwa [g.2.2.2.2.1]
    · simpa only [g.2.2.1, begun, g.2.2.2.1] using hb
  · rename_i p
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hp
    exact spec_bind (open_spec hU a B (by exact ⟨h1, rfl⟩) rfl (lu := []) (lv := []) rfl rfl .nil .nil (T := engineFields En C.N 3) (List.append_nil _)
      (x := []) rfl (by simp) fun h => absurd h p) fun Rd hR => (spec_ok _).2 ⟨_, rfl, a.chan, rfl, hR, a.seated, a.parties, a.crs, rfl, a.comIs,
        a.valid, a.placement, h1, a.coins, a.task, rfl, none', ⟨h1, h2, h3, h4, h5, fun _ => h6 le_rfl, fun _ => h7 (.inr p), by rw [if_neg p]; trivial⟩,
        ours, hb, rfl⟩
theorem final_gone {x m v} {i : Usize} (hy : ch.party → ∃ y ∈ s.rows, Keeps (roleOf ch).2 y x) (hm : Option.Rel MasksAre s.masks m)
    (hu : m.isSome ↔ ch.party ∧ ch.place < C.T) (hl : Heard ch fs L l) (ours : Ours st.prep)
    (h : i.val = 0 ∧ PrepIs B ch 4 s.prep st.prep ∧ B.Weighed s.prep.program v ∨ ∃ j, i.val = j + 1 ∧ j < 4 ∧ FinalIs B ch j v s.prep st.prep fs) :
    early.Early.final_check I s i r L ⦃ y => Gone U B C ch y (st.final calls En ch l i.val x m v) ⦄ := by
  unfold early.Early.final_check Early.final
  refine spec_bind (prep_final hU.1 B a.chan a.seated a.coins hl ready (by rw [hr.2.1]) ours h) fun ⟨o, p, c⟩ ho => (spec_ok _).2 ?_
  rcases ho.split with ⟨z, e, e'⟩ | ⟨Rd, ⟨p', c', R'⟩, e, e', ho⟩ <;> obtain rfl : o = _ := e <;> rw [e']
  · rfl
  · exact ⟨_, rfl, a.chan, rfl, ho.1, a.seated, a.parties, a.crs, a.com, a.comIs, a.valid, a.placement, ho.2.2.1.2.1.1, ho.2.1, a.task,
      ⟨i, rfl, rfl⟩, ho.2.2.1, hy, hm, hu⟩
theorem run_gone {t T} (ht : s.program = some t) (none' : s.masks = none) (hl : Heard ch fs L l) (ours : Ours st.prep)
    (hp : PrepIs B ch 4 s.prep st.prep) (h : Walks program.Secrets.stage (fun s p x => B.Weighed p x.2 ∧
      (ch.party → program.Secrets.keep s p ⦃ y => Keeps (roleOf ch).2 y x.1 ⦄)) T t s.prep.program) :
    early.Early.run_program I s r L ⦃ y => Gone U B C ch y (st.proceed calls En ch l T) ⦄ := by
  unfold early.Early.run_program
  simp only [ht, asks, bind_tc_ok, Std.uncurry_apply_pair]
  rcases T with (e | ⟨x, v⟩) | ⟨x, next⟩ <;> refine spec_bind h fun ⟨o, t', p⟩ ho => ?_
  · obtain rfl : o = _ := ho
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · obtain ⟨e, h1, h2⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_false, Early.proceed, ok_bind, a.chan.party, Std.lift, a.com]
    have T := a.comIs.1; have pl' := a.chan.place
    split
    · rename_i q
      refine spec_bind (h2 q) fun y hy => ?_
      split
      · have up : ch.party ∧ ch.place < C.T := ⟨q, by scalar_tac⟩
        rw [if_pos up]
        refine spec_bind (digit_counts_spec hU.2.2.2.2) fun d hd => spec_bind (masks_spec _ _ _ (coins_lines a.coins) _ (by simpa using hd)) fun o ho => ?_
        cases e : st.coins.key .early <;> rw [e] at ho <;> rcases ho.split with ⟨z, rfl, e1⟩ | ⟨m, f, rfl, e1, hm⟩ <;> cases e1 <;>
          simp only [asks, bind_tc_ok]
        · exact (spec_ok _).2 rfl
        · exact final_gone hU hr ready (s := { s with prep := { s.prep with program := p }, program := none, rows := some y, masks := some m })
            { a with } (fun _ => ⟨y, rfl, hy⟩) (.some hm) ⟨fun _ => up, fun _ => rfl⟩ hl ours (.inl ⟨rfl, hp, h1⟩)
      · have up : ¬ (ch.party ∧ ch.place < C.T) := fun c => by have := c.2; scalar_tac
        rw [if_neg up]
        exact final_gone hU hr ready (s := { s with prep := { s.prep with program := p }, program := none, rows := some y })
          { a with } (fun _ => ⟨y, rfl, hy⟩) (none' ▸ .none) ⟨nofun, fun c => absurd c up⟩ hl ours (.inl ⟨rfl, hp, h1⟩)
    · rename_i q
      rw [if_neg fun c => q c.1]
      exact final_gone hU hr ready (s := { s with prep := { s.prep with program := p }, program := none })
        { a with } (fun c => absurd c q) (none' ▸ .none) ⟨nofun, fun c => absurd c.1 q⟩ hl ours (.inl ⟨rfl, hp, h1⟩)
  · obtain ⟨e, h1, h2, h3⟩ := ho
    obtain rfl : o = _ := e
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true]
    exact spec_bind (prep_opening hU.1 a.chan a.seated (p := { s.prep with program := p }) h2 h1).2 fun R hR => (spec_ok _).2
      ⟨_, rfl, a.chan, rfl, hR, a.seated, a.parties, a.crs, a.com, a.comIs, a.valid, a.placement, a.layout, a.coins, a.task, rfl, none',
        hp, ours, _, rfl, h1, t', rfl, h3⟩
end
omit hU a hr
theorem EarlyIs.absorb (h : EarlyIs U pl B C s ch st fs) (sid d) : EarlyIs U pl B C s { ch with sid := sid, dg := d, task := none } st fs := by
  obtain ⟨com, kem, c, p, ph⟩ := st
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  cases ph <;> first | exact ⟨rfl, h.2⟩ | exact h
/-- What a step leaves. -/
def Post (U : Outside) (B : Box I pl.layout En σ) (C : Committee) (run : Run ω) (role : Bool) (ch : Chan) (z : Except Abort (Next × Chan × Early ε ω))
    (x : core.result.Result moulin_mpc.session.Next Abort × early.Early E) : Prop := match z with
  | .error a => x.1 = .Err a
  | .ok (n, ch', st') => ∃ N, x.1 = .Ok N ∧ ChannelIs x.2.channel ch' ∧ ch'.party = ch.party ∧
    Left (fun s ch st fs => EarlyIs U pl B C s ch st fs ∧ ch.party = role) (early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple I)
      (session calls U En run True) (CheckedIs C) (fun _ _ => True) x.2 ch' st' N n
theorem arm {role : Bool} (hrole : ch.party = role) {f : Result (core.result.Result moulin_mpc.channel.Round Abort × early.Early E)} {z}
    (h : f ⦃ x => Gone U B C ch x z ⦄) {k : _ → Result _}
    (yes : ∀ R s, k (.Ok R, s) = ok (.Ok (.Round R), s) := by intros; simp only [asks, bind_tc_ok, Std.uncurry_apply_pair])
    (no : ∀ e s, k (.Err e, s) = ok (.Err e, s) := by intros; simp only [asks, bind_tc_ok, Std.uncurry_apply_pair]) :
    (f >>= k) ⦃ x => Post U B C run role ch z x ⦄ := by
  refine spec_bind h fun ⟨o, s⟩ ho => ?_
  rcases Ends.split ho with ⟨y, e, rfl⟩ | ⟨R, ⟨n, ch', st'⟩, e, rfl, y, e', k1, k2, k3, k4⟩ <;> obtain rfl : o = _ := e
  · rw [no]; exact (spec_ok _).2 rfl
  · obtain rfl : n = _ := e'
    rw [yes]; exact (spec_ok _).2 ⟨_, rfl, k1, k2, k3, k4, k2.trans hrole⟩
/-- At a party a reference string that passes the test must be ready. -/
theorem early_meets (hU : Lawful U) (hr : Runs pl B run) (C : Committee) (c) (role : Bool) (ready : role → Stocks c pl.layout none σ.signers → B.Ready c) :
    Meets (·.channel) (fun s c => { s with channel := c }) (fun s ch st fs => EarlyIs U pl B C s ch st fs ∧ ch.party = role)
      (early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple I) calls (session calls U En run (Stocks c pl.layout none σ.signers)) c
      (CheckedIs C) (fun _ _ => True) where
  lens _ := rfl
  get _ _ := rfl
  back _ := rfl
  keep s ch st fs c h := by
    obtain ⟨com, kem, c, p, ph⟩ := st
    cases ph <;> exact ⟨h, h⟩
  first s ch st fs h t := by
    obtain ⟨com, kem, c, p, ph⟩ := st
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, h⟩, -⟩ := h
    cases ph <;> first | exact (t h.1).elim | (rw [h.2.2.2.2.2.2.2.2]; nofun)
  hand s ch st g x h hc hp hx _ := by
    obtain ⟨com, kem, c, p, ph⟩ := st
    obtain ⟨⟨h1, h2, -, -, h5, -, -, h8, -, h⟩, -⟩ := h
    have old := h1.old
    have n : σ.signers.length = C.N := by rw [← old.2.2.1, h2]; simp [first]
    have e : (alloc.vec.Vec.len s.committee.keys).val = ch.parties.signers.length := by
      rw [old.2.2.1, n, Committee.N, ← show owned s.committee.keys.val = C.keys from h5.2.2]; simp [owned]
    have := prep_hand_out hU.1 B (g := g) (m := alloc.vec.Vec.len s.committee.keys) h8 (by rw [e, old.2.2.1]) (by omega) (e ▸ hc.fine.1) hx
      (by rw [e, hp]) fun f hf a b ef => ?_
    · rw [e] at this; exact this
    rw [e, old.2.2.1]
    have no (e) (he : e ≠ .multiply) : f ∉ En.fields e σ.signers.length := fun hf => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
      have := ((B.shape e).2 i f hi).2.2
      rw [if_neg (by simp [he]), ef] at this; simp at this
    have one {fs : List Field} (e : g.fields = fs) : f ∈ fs := e ▸ hf
    cases ph
    · have := one h.2.2.2.2.2.2.2.2; simp [nonces, plain] at this; subst this; cases ef
    · have := one h.2.2.2.2.2.2
      rw [fields_one, ← n] at this
      rcases List.mem_append.1 this with c | c
      · rcases List.mem_cons.1 c with rfl | c
        exacts [(nomatch ef), absurd c (no _ nofun)]
      · cases List.mem_singleton.1 c; cases ef
    · have := one h.2.2.2.2.2.2
      rw [fields_two, ← n] at this
      rcases List.mem_cons.1 this with rfl | c
      exacts [(nomatch ef), absurd c (no _ nofun)]
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (show f ∈ En.fields .multiply σ.signers.length from n ▸ one h.2.2.2.2.2.2)
      have := ((B.shape _).2 i f hi).2.2
      rcases Nat.eq_zero_or_pos i with rfl | c
      · exact hi
      · rw [if_neg (by omega), ef] at this; simp at this
    · obtain ⟨_, e, -⟩ := h.2.2.2.2.2
      cases List.mem_singleton.1 (one e); cases ef
    · have := one h.2.2.1.2.2.2.2.2
      unfold Prep.checkFields at this
      split at this <;> first | exact absurd this (no _ nofun) | (cases List.mem_singleton.1 this; cases ef)
    · exact h.2.elim
  step s ch st L l h hc hL hF := by
    have w := hU.1
    obtain ⟨sid, d, e, -⟩ := absorb_eq calls ch l
    obtain ⟨h, hrole⟩ := h
    replace h := h.absorb sid d
    have hl : Heard (ch.absorb calls l) l.fields L l := ⟨hL, e ▸ hF, rfl⟩
    have hp : (ch.absorb calls l).party = ch.party := by rw [e]
    have ht : (ch.absorb calls l).task = none := by rw [e]
    rw [← e] at h; rw [← hp] at hrole ⊢
    generalize ch.absorb calls l = ch at *
    rw [show (session calls U En run (Stocks c pl.layout none σ.signers)).step ch st l =
      st.step calls U En run (Stocks c pl.layout none σ.signers) ch l from rfl]
    show early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.step I s c L ⦃ _ ⦄
    unfold early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.step
    refine spec_bind (served_spec w h hc c) fun b hb => ?_
    by_cases stocked : Stocks c pl.layout none σ.signers
    swap
    · obtain rfl : b = false := by simpa [stocked] using hb
      simp only [Wire.check_eq, asks, bind_tc_ok, if_false, Early.step, check, if_neg stocked, err_bind]
      exact (spec_ok _).2 rfl
    obtain rfl : b = true := hb.2 stocked
    have rd : ch.party → B.Ready c := fun p => ready (hrole ▸ p) stocked
    rw [eq_true stocked]
    simp only [Wire.check_eq, asks, bind_tc_ok, if_true]
    refine spec_mono (P₀ := Post U B C run role ch (st.step calls U En run True ch l)) ?_ fun x hx => by
      generalize st.step calls U En run True ch l = z at hx ⊢
      rcases z with _ | ⟨_, _, _⟩ <;> exact hx
    obtain ⟨com, kem, cn, p, ph⟩ := st
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h⟩ := h
    have a : Holds' U σ pl C s ch ⟨com, kem, cn, p, ph⟩ := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hc, ht⟩
    cases ph
    · obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, -⟩ := h
      rw [k1]; dsimp only; exact arm hrole (upload_gone hU hr rd a k3 k4 k5 k2 ⟨k6, k7⟩ k8 rfl)
    · obtain ⟨-, k1, k2, k3, k4, k5, k6⟩ := h
      rw [k1]; dsimp only; exact arm hrole (key_gone hU hr a k3 k4 k2 (fun p => ⟨⟨(k5 p).1, (k5 p).2.1, (k5 p).2.2.2.1⟩, (k5 p).2.2.1, (k5 p).2.2.2.2⟩) rfl (k6 ▸ hl))
    · obtain ⟨-, k1, k2, k3, k4, k5, k6⟩ := h
      rw [k1]; dsimp only; exact arm hrole (multiply_gone hU hr rd a k3 k4 k5 k2 rfl (k6 ▸ hl))
    · obtain ⟨-, k1, k2, k3, k4, k5, k6⟩ := h
      rw [k1]
      simp only [Early.step, check, if_true, ok_bind]
      refine spec_bind (prep_products w B hc h1 (i := 0#usize) k3 (show Heard ch (engineFields En σ.signers.length 3) L l from a.size.1 ▸ k6 ▸ hl)
        List.prefix_rfl (Q := fun s' p => let mine := if ch.party then some (s'.fresh, s'.products, decide (ch.place = 0)) else none
          program.Secrets.new p pl ⦃ r => match r.1 with
            | .Err a => run mine (l.values P 0) = .done (.error a)
            | .Ok s => Walks program.Secrets.stage (fun s p x => B.Weighed p x.2 ∧ (mine.isSome → program.Secrets.keep s p ⦃ y =>
                Keeps (Wire.role mine).2 y x.1 ⦄)) (run mine (l.values P 0)) s r.2 ⦄)
        fun s' y z e h => hr.2.2 _ _ y z _ (started_eq e ▸ k5) h) fun ⟨o, q⟩ ho => ?_
      rw [show (0#usize).val = 0 from rfl] at ho
      rcases ho.split with ⟨z, e, e'⟩ | ⟨_, s', e, e', ho⟩ <;> obtain rfl : o = _ := e <;>
        simp only [e', asks, bind_tc_ok, Std.uncurry_apply_pair, ok_bind, err_bind, h7]
      · exact (spec_ok _).2 rfl
      refine spec_bind ho.2.1 fun ⟨o', q'⟩ h => ?_
      rcases o' with t | b <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair] <;> dsimp only at h
      · have some' : (if ch.party then some (s'.fresh, s'.products, decide (ch.place = 0)) else none).isSome = ch.party := by cases ch.party <;> rfl
        rw [role_eq, some'] at h
        exact arm hrole (run_gone hU hr rd (s := { s with phase := .Products, placement := pl, prep := { q with program := q' }, program := some t })
          (st := ⟨com, kem, cn, { s' with products := [] }, .products⟩) { a with placement := rfl, layout := ho.1.1 } rfl k2 hl
          (by unfold Ours at k4 ⊢; rwa [← ho.2.2.2] at k4) ho.1 h)
      · rw [h]; exact (spec_ok _).2 rfl
    · obtain ⟨-, k1, k2, k3, k4, m, k6, k7, t, k8, k9⟩ := h
      rw [k1]
      simp only [Early.step, check, if_true, ok_bind]
      refine spec_bind (values_of w (k6 ▸ hl) (i := 0#usize) rfl (fun _ => .inl h1.old.1) k7) fun v ⟨hv, hn⟩ => ?_
      exact spec_bind (k9 _ _ (by simpa using hv) hn) fun p' hp' => arm hrole (run_gone hU hr rd
        (s := { s with phase := .Program, prep := { s.prep with program := p' } }) { a with } k8 k2 hl k4 k3 hp')
    · obtain ⟨-, ⟨i, k1, rfl⟩, k2, k3, k4, k5⟩ := h
      have five : moulin_mpc.prep.CHECK_ROUNDS.val = 5 := by unfold moulin_mpc.prep.CHECK_ROUNDS; rfl
      have := k2.1; have := usize_big
      rw [k1]
      simp only [Early.step, check, if_true, ok_bind]
      obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
      have hj : j.val = i.val + 1 := by simpa using hj
      simp only [ej, bind_tc_ok]
      split
      · rw [if_pos (by scalar_tac)]
        refine (spec_ok _).2 ⟨_, rfl, hc, rfl, ?_⟩
        simp only [Left, session, early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.party_result,
          early.Early.Insts.Moulin_mpcSessionSessionCrsCheckedTuple.coordinator_result]
        split_ifs with q
        · obtain ⟨y, ey, hy⟩ := k3 q
          simp only [hc.party.trans q, Wire.check_eq, asks, bind_tc_ok, if_true, show s.rows = some y from ey, Std.uncurry_apply_pair]
          refine spec_bind coins_none fun _ _ => spec_bind (kept_spec hc) fun c' hc' => (spec_ok _).2 ⟨hc', q, h2, rfl, h9, ?_, k4, k5.trans ⟨(·.2), fun c => ⟨q, c⟩⟩⟩
          simpa [roleOf, q] using hy
        · exact (spec_ok _).2 trivial
      · rw [if_neg (by scalar_tac), ← hj]
        exact arm hrole (final_gone hU hr rd (s := { s with phase := .FinalCheck i }) { a with } k3 k4 k5 hl k2.2.2.1 (.inr ⟨_, hj, by scalar_tac, k2⟩))
    · exact h.2.elim
end Refine.GraupelKeygen
