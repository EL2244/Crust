import Refine.Seed.Witness.Handed
import Refine.Seed.Witness.Sealed
import Refine.Seed.Witness.Votes

/-! # An honest session goes on to its keys

After the honest run of the session, all parties make a member of the first batch from their tables and carries, go
through its ten rounds and finish with one list of keys under one root. A sender reads each key from its path and seals
under it. The value that the votes on its view open unlocks the key, and the opened key unseals what was sealed. -/

noncomputable section
namespace Refine.Seed.Witness.Keyed

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Batch Refine.Seed.Batch.Proof Classical Finset
open _root_.Seed.Phase (Low Member Step Slot colAt view context)
open _root_.Refine.Seed.Session (rising parties present following packF unpackF words octets numbers)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came round new finish tells reads_back
  one_plan plan_fits one_to_one stops claim
open Goes (stepAt)
attribute [local irreducible] rising

/-- Each key that a member holds belongs to a view on which the votes open a value, and this value unlocks the key. -/
def Unsealed [varve_keys.Ext] (st : setup.Setup) (id : ℕ → setup.Identity) (tb : ℕ → table.Table)
    (ks : ℕ → varve_keys.key.Keys) : Prop :=
  ∀ j, Of st j → ∀ x, some x ∈ (ks j.val).keys.val → ∃ (view : U64) (P : F → List F), view.val = x.view.val ∧
    Opens st id tb view P ∧ ∀ y : Slice U16, nats y.val = residues (P 0) → Unlocks st x y
/-- The session runs to certified tables, and its first batch runs from them to one certified list with keys at the
ranks R, which senders read from their paths and which unseal. Each delivery holds the replies of the last round alone. -/
def Keyed [varve_keys.Ext] (st : setup.Setup) (id : ℕ → setup.Identity) (fresh : ℕ → Array U8 32#usize) (R : List ℕ) :
    Prop :=
  ∃ r bs tb cs r' bs' ks, Witness.Ran st id fresh 8 r bs ∧ Witness.Done st r bs ∧ Hands st r bs tb cs ∧
    Ran st id tb cs 10 r' bs' ∧ Done st tb r' bs' ks ∧ Listed st tb R ks ∧ Unsealed st id tb ks

variable {st : setup.Setup} {id : ℕ → setup.Identity} {fresh : ℕ → Array U8 32#usize}

/-- The tails of rank u are those of the value of the row of its view. -/
theorem tail_at {H : Session.Calls} (hs : SetupOk st) {u : ℕ} (hu : u < keys st) {v : Session.Rows st} (hv : v.val + 1 = viewOf st u) :
    let z := padList (Honest.value (Session.plan H st st.n.val) (es H st id fresh) v 0)
    z.length = 226 ∧ ∀ g < 205, (z.drop 21).getD g 0 = ((given H st id fresh).tails 0).getD (205 * u + g) 0 := by
  have hp := hs.2.2.2.2
  have rk : rankOf st.plan (v.val + 1) = some u := ((Refine.Seed.Proof.layout _ hp).2.2.1 _ u).2 ⟨hu, hv⟩
  have l : (List.ofFn (tailAt H st id fresh 0 v)).length = 205 := by
    rw [List.length_ofFn]
    show padLen st.plan (v.val + 1) - 21 = _
    rw [padLen, rk]; rfl
  have e : (padList (Honest.value (Session.plan H st st.n.val) (es H st id fresh) v 0)).drop 21 =
      List.ofFn (tailAt H st id fresh 0 v) := List.drop_left' List.length_ofFn
  refine ⟨(List.length_append.trans (congrArg₂ _ List.length_ofFn l) :), fun g hg => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : _root_.Seed.Session.Pairs (Session.model st), ∀ v, (Y v).1.2 = tailAt H st id fresh 0 v :=
    ⟨_, fun _ => rfl⟩
  have chunk : ∀ w : Session.Rows st, ∃ R, (padsList Y).drop (padAt st.plan (w.val + 1) + 21) =
      List.ofFn (Y w).1.2 ++ R := fun w => by
    obtain ⟨Q, q⟩ := pads_drop hp Y w []
    rw [List.append_nil] at q
    refine ⟨Q, ?_⟩
    rw [← List.drop_drop, q]
    unfold padList
    rw [List.append_assoc, List.drop_left' (l₁ := List.ofFn (n := 21) (Y w).1.1) List.length_ofFn]
  obtain ⟨R, hR⟩ := flatMap_drop (fun k => ((padsList Y).drop
    (padAt st.plan (st.plan.first.val + k * st.plan.every.val) + 21)).take 205) _root_.id (205 * ·) (keys st) rfl (fun k hk => by
      obtain ⟨a, b⟩ := (Refine.Seed.Proof.layout _ hp).2.2.2.1 _ k (((Refine.Seed.Proof.layout _ hp).2.2.1 _ k).2 ⟨hk, rfl⟩)
      obtain ⟨R, hR⟩ := chunk ⟨st.plan.first.val + k * st.plan.every.val - 1, by unfold rowsOf; omega⟩
      have rk := ((Refine.Seed.Proof.layout _ hp).2.2.1 _ k).2 ⟨hk, rfl⟩
      simp only [Nat.sub_add_cancel a] at hR
      rw [_root_.id, hR, List.length_take, List.length_append, List.length_ofFn]
      show _ = _ + min 205 (padLen st.plan (_ - 1 + 1) - 21 + _)
      rw [Nat.sub_add_cancel a, padLen, rk, if_pos (by rfl)]; omega) hu []
  obtain ⟨R', hR'⟩ := chunk v
  rw [e, show (given H st id fresh).tails 0 = _ from (List.flatMap_congr fun v _ => by rw [← hY]).trans (tails_eq hp Y),
    ← getD_drop]
  rw [List.map_id, List.append_nil, _root_.id, show st.plan.first.val + u * st.plan.every.val = v.val + 1 from hv.symm, hR', hY,
    List.take_left' l] at hR
  rw [hR, List.getD_append _ _ _ _ (by omega)]

/-- With words of 64 bits, all n parties of a founded session with keyed views run it to certified tables, run the first
batch to certified keys, and unseal under each key once its view opens, if no call fails by chance and each key of the
batch is filled. -/
theorem honest_batch [varve_keys.Ext] {H : Setup.Calls} {B : Calls} (hH : Setup.CallsAre H) (hL : Setup.Laws H)
    (hC : Correct H) (hB : B.S = H.toSession) (hc : CallsAre B) {K} (hK : KemsAre K) {L} (hl : LocksAre L)
    (hS : ∀ r view b, Ends (hash.seed r view b)) (tk : Takes) {caller pl ls seed secret}
    (hF : Founded caller pl ls st seed secret id) (hr : Ready B st) (hk : keys st ≠ 0)
    (luck : Witness.Lucky H.toSession st id fresh) (luck' : Lucky B st id (given H.toSession st id fresh))
    (fl : Full B st (given H.toSession st id fresh)) :
    Keyed st id fresh (ranks (goes B st (given H.toSession st id fresh)).y) := by
  obtain ⟨hs, sn, vk, h⟩ := smooth hH hL hC hr.1 hF luck
  rw [← hB] at h luck' fl ⊢
  obtain ⟨r, bs, a, g⟩ := Witness.stages hs h hc.1
  obtain ⟨tb, cs, sg, hd, h'⟩ := handed_on hs hc hr hk (hB ▸ hC.2) h g luck'
  obtain ⟨m, t, r', bs', a', g'⟩ := stages h' hc
  obtain ⟨ks, dn, ka'⟩ := g'.done h' hc
  refine ⟨r, bs, tb, cs, r', bs', ks, a, g.done hs h hc.1, hd, a', dn,
    listed hc hl tk fl hs g'.has ka' fun j hj => (h'.table j hj).2.2, fun j hj x hx => ?_⟩
  obtain ⟨p, e⟩ := of_pt hs hj
  obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 hx
  have are := ka' _ p
  rw [e] at are
  have lt : u < keys st := by
    have := congrArg List.length are.2.2.1
    rw [List.length_map, List.length_map, List.length_range] at this
    exact this ▸ (List.getElem?_eq_some_iff.1 hu).1
  obtain ⟨-, l2, l3, l4, -⟩ := Refine.Seed.Proof.layout _ hs.2.2.2.2
  obtain ⟨v1, v2⟩ := l4 _ u ((l3 (viewOf st u) u).2 ⟨lt, rfl⟩)
  have := hs.2.2.2.2.2.1
  let view : U64 := ⟨BitVec.ofNat 64 (viewOf st u)⟩
  have ev : view.val = viewOf st u := by
    show (BitVec.ofNat 64 _).toNat = _; rw [BitVec.toNat_ofNat]; omega
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (Refine.Seed.Proof.Trees.row_spec st.plan view hs.2.2.2.2)
  rw [ev, l2 _ v1 v2] at ho
  obtain ⟨w, rfl, ew⟩ := Option.map_eq_some_iff.1 ho
  have one : (1 : F) ∈ party st := (mem_committee hs.2.1).2 (by have := hs.1; rw [ZMod.val_one]; omega)
  obtain ⟨v, hv, op⟩ := opens (sd := fun a u b => read (hash.seed (da a) (num _ u) (sl b)) key 0) (x := tb)
    ⟨hc.1, hK, fun a u b => by simp only [da_eq, num_eq, sl_eq]; exact reads (hS ..) _ _⟩ hs
    (Bridge.Proof.formed_of (g.reached 1 one) rfl) (fun i hi => by
      obtain ⟨d, z, r'', -, e2, e3, -⟩ := hd i hi
      obtain ⟨p, e⟩ := of_pt hs hi
      exact e3 ▸ g.table h hc.1 p (e.symm ▸ e2)) eo
  obtain ⟨t1, t2⟩ := tail_at (H := B.S) (id := id) (fresh := fresh) hs lt (hv.trans ew)
  have un := fun (y : Slice U16) (hy : Is y.val _) => unlocks hc hl tk fl hs (g'.has _ p) are hu y (hy.len.trans t1) hy.red
    fun g hg => by rw [fvs, List.map_drop, show List.map fv y.val = _ from hy.eq]; exact t2 g hg
  refine ⟨view, _, ?_, op, fun y hy => (un y hy).2⟩
  obtain ⟨_, _, _, -, ⟨voters, fields, q⟩, z⟩ := op
  obtain ⟨y, -, hy⟩ := (z j hj).2.2 voters fields q
  exact ev.trans (un y.slice hy).1.symm

/-- The same on the code as it runs, if ML-KEM returns and takes each filled key that unpacks, the streams hold values and
the empty part stands apart. -/
theorem running_batch (kem : varve_keys.Ext) (hk : @KemReturns kem.toExt) (tk : @Takes kem) (hs : Streams) (ha : Apart)
    (big : 2 ^ 63 ≤ Usize.max) {caller pl ls seed secret} (hF : @Founded (running kem).toExt caller pl ls st seed secret id)
    (keyed : keys st ≠ 0) (luck : Witness.Lucky (@calls (running kem)).toSession st id fresh) {B : Calls}
    (hB : B.S = (@calls (running kem)).toSession) (hc : @CallsAre (running kem) B)
    (luck' : Lucky B st id (given (@calls (running kem)).toSession st id fresh))
    (fl : Full B st (given (@calls (running kem)).toSession st id fresh)) :
    @Keyed (running kem) st id fresh (ranks (goes B st (given (@calls (running kem)).toSession st id fresh)).y) := by
  have hk' := @KemReturns.mk (running kem).toExt hk.1 hk.2 hk.3 hk.4 hk.5
  letI := running kem
  have hh := hashes_run kem hs
  have hg := signs_run kem
  obtain ⟨K, hK⟩ := kems hh hk'
  obtain ⟨L, hL⟩ := locks hh hk'
  obtain ⟨ok, _, _, h⟩ := smooth (calls_are hh hk' hg) (laws hk' hg) (correct hg) big hF luck
  have one : (1 : F) ∈ party st := (mem_committee ok.2.1).2 (by have := ok.1; rw [ZMod.val_one]; omega)
  exact honest_batch (calls_are hh hk' hg) (laws hk' hg) (correct hg) hB hc hK hL hh.seed tk hF
    (batch_ready hh hk' hg (apart_run kem ha) hB st big ok (h.ready 1 one).2.2.1 keyed) keyed luck luck' fl

/-! ## Stand-ins -/

/-- If party 1 draws ones and the others zeros, each shared value is 1. -/
theorem all_one {B : Calls} {G : Given} (hs : SetupOk st)
    (h : ∀ s (j : F) c n, j.val ≤ 128 → n ≤ 2 ^ 32 → B.S.drawValues s j.val c 4 0 n = List.replicate n (if j = 1 then 1 else 0)) :
    ∀ v, (goes B st G).values 0 v = 1 := by
  have h1 : keys st ≤ 2 ^ 14 := hs.2.2.2.2.2.2.2.1
  have mem : ((goes B st G).run).2 = (goes B st G).A := by
    ext j
    show j ∈ Finset.filter _ _ ↔ _
    rw [mem_filter, ← A_eq (H := B) (G := G)]
    exact ⟨And.left, fun c => ⟨c, by show ((goes B st G).on _ j).isSome; rw [Goes.on_pos _ c]; rfl⟩⟩
  intro v
  obtain ⟨p1, p2, -⟩ := place_spec (st := st) false (goes B st G).A (show v.val < keys st * (if false then 8224 else 8268) from v.isLt)
  have le := len_le (st := st) false #(goes B st G).A
  have each : ∀ i ∈ (goes B st G).A, (goes B st G).H.values (goes B st G).run i ((goes B st G).seed i)
      ((goes B st G).q.place (goes B st G).A v).1 = if i = 1 then 1 else 0 := fun i hi => by
    show (pointOf st (len st false #((goes B st G).run).2) (B.S.drawValues _ i.val _ 4 0 (len st false #((goes B st G).run).2))).1
      (placeOf st false (goes B st G).A v.val).1 = _
    rw [mem, h _ _ _ _ (((mem_A hs).1 hi).2.trans hs.2.1) (by omega), pointOf]
    dsimp only
    rw [if_pos (p1.trans_lt p2), List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact p1.trans_lt p2),
      List.getElem_replicate]
  have one : (1 : F) ∈ (goes B st G).A := (mem_A hs).2 (by have := hs.1; rw [ZMod.val_one]; omega)
  rw [Goes.values_zero, sum_eq_single_of_mem 1 one fun i hi c => by rw [each i hi, if_neg c, mul_zero], each 1 one,
    if_pos rfl, one_pow, one_mul]

/-- If each shared value is 1, a view gets a key. -/
theorem some_key {B : Calls} {G : Given} (hs : SetupOk st) (hk : keys st ≠ 0) (val : ∀ v, (goes B st G).values 0 v = 1) :
    ranks (goes B st G).y ≠ [] := by
  have sq : ∀ i < 8224, ((squaresList (goes B st G).y).drop (8224 * 0)).getD i 0 = 1 := fun i hi => by
    have lt := chunk_lt (Nat.pos_of_ne_zero hk) hi
    rw [getD_drop, squares_at hs lt, Params.getD_of (Params.ofFn_at' _ ⟨_, lt.trans_le (Nat.mul_le_mul_left _ (by norm_num))⟩),
      val, one_pow]
  have root : HasRoot 1 := ⟨1, le_rfl, by norm_num, by simp⟩
  refine List.ne_nil_of_mem (a := 0) (List.mem_filter.2 ⟨List.mem_range.2 (Nat.pos_of_ne_zero hk), ?_⟩)
  unfold secretWith
  dsimp only
  rw [if_pos ⟨fun i hi => .inr (by rw [sq i hi]; exact root), by
    rw [List.filter_eq_self.2 fun i hi => by rw [sq i (List.mem_range.1 hi)]; exact decide_eq_true ⟨one_ne_zero, root⟩,
      List.length_range]; norm_num⟩]
  rfl

/-- If the call gives zeros, the matrix of each seed of 32 bytes is zero. -/
theorem zero_matrix [varve_keys.Ext] {B : Calls} (hc : CallsAre B)
    (h : ∀ x i j, varve_keys.hash.matrix_entry x i j = ok (zeros _ 256#usize)) {ρ : List ℕ} (l : ρ.length = 32)
    (lt : ∀ a ∈ ρ, a < 256) (i j : Fin 4) : block (B.matrix ρ i.val j.val) 0 = 0 := funext fun c => by
  have eρ : nats (sl ρ).val = ρ := Function.invFun_eq (f := octs) ⟨.from (ρ.map fun a => ⟨BitVec.ofNat 8 a⟩) (by
    rw [List.length_map, l]; scalar_tac), by
    rw [octs, Slice.from_val, nats, List.map_map]
    exact (List.map_congr_left fun a ha => (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (lt a ha))).trans (List.map_id ρ)⟩
  have ek : ∀ k : Fin 4, (num .Usize k.val).val = k.val := fun k =>
    Function.invFun_eq ⟨UScalar.ofNatCore k.val (by have := Usize.max_succ_eq_pow; have := usize_big; simp; omega), by simp⟩
  have z := (post (hc.2.2.2.2.2.2.2 (sl ρ) (num _ i.val) (num _ j.val)) (h ..)).2
  rw [eρ, ek, ek, zeros_val] at z
  show (B.matrix ρ i.val j.val).getD _ 0 = 0
  rw [List.getD_eq_getElem?_getD]
  rcases e : (B.matrix ρ i.val j.val)[256 * 0 + c.val]? with _ | a
  · rfl
  · have m : a.val ∈ residues _ := List.mem_map_of_mem (List.mem_of_getElem? e)
    rw [← z, nats, List.map_replicate] at m
    exact (ZMod.val_eq_zero a).1 (List.eq_of_mem_replicate m)

/-- For each size of committee and each plan in range with a keyed view, under stand-ins that meet Premises, the premises
of honest_batch hold together, Decaps gives the key that Encaps gave, and the run goes on to keys that unseal. -/
theorem stand_in_batch (big : 2 ^ 63 ≤ Usize.max) (n : ℕ) (n4 : 4 ≤ n) (n128 : n ≤ 128) (pl : setup.Plan) (hp : PlanOk pl)
    (keyed : pl.count.val ≠ 0) : ∃ X : varve_keys.Ext, @Premises X ∧ @Takes X ∧
      (∀ e coins dk, ∃ c κ, @ext.encapsulate X.toExt e coins = ok (some (c, κ)) ∧
        @ext.decapsulate X.toExt dk c.slice = ok (some κ)) ∧ ∃ H, @Setup.CallsAre X.toExt H ∧ Setup.Laws H ∧
      Correct H ∧ ∃ B, B.S = H.toSession ∧ @CallsAre X B ∧ ∃ caller ls st seed secret id fresh, st.n.val = n ∧
        @Founded X.toExt caller pl ls st seed secret id ∧ Ready B st ∧ Witness.Lucky H.toSession st id fresh ∧
        Lucky B st id (given H.toSession st id fresh) ∧ Full B st (given H.toSession st id fresh) ∧
        @Keyed X st id fresh (ranks (goes B st (given H.toSession st id fresh)).y) := by
  obtain ⟨sk, vk, -, hh, hk, hg, ha, caller, ls, st, seed, secret, id, fresh, hn, hF, luck⟩ := stand_in n n4 n128 pl hp
  letI X := standIn sk vk
  have hH := calls_are hh hk hg
  have hL := laws hk hg
  obtain ⟨B, hB, hc⟩ := batches hh hH.1
  obtain ⟨K, hK⟩ := kems hh hk
  obtain ⟨L, hl⟩ := locks hh hk
  obtain ⟨hs, _, _, h⟩ := smooth hH hL (correct hg) big hF luck
  have one : (1 : F) ∈ party st := (mem_committee hs.2.1).2 (by have := hs.1; rw [ZMod.val_one]; omega)
  have ep : st.plan = pl := ((post (Setup.Proof.setups calls caller pl ls hH hL) hF.1).2 st rfl).2.2.2.2.1
  have hk' : keys st ≠ 0 := by rwa [keys, ep]
  have hr := batch_ready hh hk hg ha hB st big hs (h.ready 1 one).2.2.1 hk'
  have val : ∀ v, (goes B st (given calls.toSession st id fresh)).values 0 v = 1 := all_one hs fun s j c m hj hm => by
    have em : (num .Usize m).val = m :=
      Function.invFun_eq ⟨UScalar.ofNatCore m (by have := Usize.max_succ_eq_pow; simp; omega), by simp⟩
    have ej : (num .U8 j.val).val = j.val := Function.invFun_eq ⟨UScalar.ofNatCore j.val (by simp; omega), by simp⟩
    simp only [hB, calls, read_ok (show hash.draw_values _ _ _ _ _ _ = ok _ from rfl), marked]
    by_cases c : j = 1
    · rw [if_pos (UScalar.eq_of_val_eq (by rw [ej, c]; rfl)), if_pos c, ones_val, fvs, List.map_replicate, em]; rfl
    · rw [if_neg fun e => c (ZMod.val_injective 3329 (by rw [← ej, e]; rfl)), if_neg c, zeros_val, fvs, List.map_replicate, em]; rfl
  have fl : Full B st (given calls.toSession st id fresh) := full hs val fun u =>
    zero_matrix hc (fun _ _ _ => rfl) List.length_ofFn (List.forall_mem_ofFn_iff.2 fun _ => Nat.mod_lt _ (by norm_num))
  have luck' : Lucky B st id (given calls.toSession st id fresh) := by
    refine ⟨fun i _ j _ _ => ?_, some_key hs hk' val, fun j hj a e k _ => ?_⟩
    · show B.S.decaps _ _ = (B.S.encaps _ _).2
      simp only [hB, calls, read_ok (show ext.decapsulate _ _ = ok _ from rfl), read_ok (show ext.encapsulate _ _ = ok _ from rfl)]
      rfl
    · have sign : ∀ k, Log.SigningOk k → ∀ c m r, (calls.sign k c m r).isSome := fun k h c m r => by
        simp only [calls, h, if_true, read_ok (show ext.sign k _ _ _ = ok _ from rfl)]; rfl
      rw [replyAt, reply, Log.written, Option.isSome_map, hB]
      refine sign _ ?_ _ _ _
      split_ifs
      · exact (h.ready j hj).2.2.2.2.2.2.2.2
      · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 e
        exact hL.1.2.2.2.2.1 _ b (hB ▸ hb)
  have tk : Takes := fun k l _ _ => congrArg ok (decide_eq_true l)
  exact ⟨X, premises hh hk hg ha, tk, fun _ _ _ => ⟨_, _, rfl, rfl⟩, calls, hH, hL, correct hg, B, hB, hc, caller, ls, st, seed, secret, id, fresh, hn, hF, hr,
    luck, luck', fl, honest_batch hH hL (correct hg) hB hc hK hl hh.seed tk hF hr hk' luck luck' fl⟩

end Refine.Seed.Witness.Keyed
