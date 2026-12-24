import Refine.Graupel.Proof.Response
import Refine.Graupel.Proof.Abandon
/-! # The last round of signing -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result ControlFlow
variable (C : Setting) (s : State C.E) (r : ℕ)

namespace Respond
theorem packs_inj : ∀ {u v : List ℕ}, u.length = v.length → (∀ x ∈ u, x < P4) → (∀ x ∈ v, x < P4) →
    (u.flatMap fun x => pack P4 [x]) = (v.flatMap fun x => pack P4 [x]) → u = v
  | [], [], _, _, _, _ => rfl
  | x :: u, y :: v, h, hu, hv, e => by
    rw [List.flatMap_cons, List.flatMap_cons] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp only [pack_length, List.length_singleton])
    have := pack_inj (u := [x]) (v := [y]) rfl (by simpa using hu x (by simp)) (by simpa using hv y (by simp)) e1
    rw [List.singleton_inj.1 this, packs_inj (by simpa using h) (fun z hz => hu z (by simp [hz])) (fun z hz => hv z (by simp [hz])) e2]

/-- The live attempts at their places. -/
theorem live_at {l : List party.Live} {live : ByAttempt (Kept C.E × Pick)}
    (h : List.Forall₂ (fun y (v : Attempt × Kept C.E × Pick) => C.HoldsLive y v.1 v.2) l (entries fun a => (live a).map (a, ·))) :
    l.length = #(support live) ∧ ∀ n (hn : n < l.length), ∃ a ∈ support live, place (support live) a = n ∧
      ∃ k ∈ live a, C.HoldsLive l[n] a k := by
  have on : On (· ∈ support live) fun a => (live a).map (a, ·) := fun a => by simp [support]
  have e := h.length_eq.trans (entries_length on)
  refine ⟨e, fun n hn => ?_⟩
  obtain ⟨a, ha, rfl⟩ := exists_place (S := support live) (k := n) (e ▸ hn)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (mem_filter.1 ha).2
  have e1 := entries_place on ha
  have h1 := List.Forall₂.get h hn (h.length_eq ▸ hn)
  rw [List.getElem?_eq_getElem (h.length_eq ▸ hn), hk, Option.map_some, Option.some_inj] at e1
  refine ⟨a, ha, rfl, k, hk, ?_⟩
  simpa only [List.get_eq_getElem, e1] using h1

theorem numbers_spec (l : Slice party.Live) (I : Finset Attempt) (hl : l.val.length = #I)
    (h : ∀ n (hn : n < l.val.length), ∃ a ∈ I, place I a = n ∧ l.val[n].number.val = a.val) :
    party.numbers l ⦃ y => bytes y.val = attemptBytes I ⦄ := by
  have := usize_big
  have hc : #I ≤ 56 := by simpa using I.card_le_univ
  unfold party.numbers party.numbers_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => bytes y.val = (attemptBytes I).take k) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro k it it' y hk en h1
    have hk' : k.val < l.val.length := by scalar_tac
    obtain ⟨a, ha, e1, e2⟩ := h k hk'
    have len : y.val.length ≤ 56 := by
      rw [← bytes_length, h1]; exact (List.length_take_le' ..).trans (by rw [attemptBytes_length]; exact hc)
    unfold party.numbers_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨i, hi⟩
    step as ⟨y', hy'⟩
    refine ⟨_, rfl, ?_⟩
    have e3 := attemptBytes_place ha
    have lt : k.val < (attemptBytes I).length := by rw [attemptBytes_length]; omega
    rw [e1, getElem!_pos (attemptBytes I) k.val lt] at e3
    rw [hy', bytes_append, h1, List.take_add_one, List.getElem?_eq_getElem lt]
    refine congrArg (_ ++ [·]) (Fin.ext ?_)
    have := a.2
    rw [e3, byte_val, hi, UScalar.cast_val_eq, hx, e2]
    exact Nat.mod_eq_of_lt (by simp; omega)
  · rintro it it' y en h1
    unfold party.numbers_loop.body
    simp only [en, bind_tc_ok]
    step*
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by rw [attemptBytes_length]; scalar_tac)] at h1⟩

/-- What the party sends for each attempt. -/
def sent (t : Task) (rid view : Digest) (live : ByAttempt (Kept C.E × Pick)) (v : ByAttempt (Fin P4)) :
    ByAttempt (LockShare × ResponseShare) := fun a => (live a).bind fun k => (v a).map fun v' =>
  (fun π => if π.val < lockPlaces #t.signers then lockOf C t rid view a k v' π else 0, zOf C t rid view a k v')

theorem step_values (hs : s.secrets = C.p) {t rid view live view' bodies kept} (v : ByAttempt (Fin P4))
    (h : s.run r = .told t rid view live) (hb : s.batch rid = some (.ready t view' bodies kept))
    (hv : On (fun a => (live a).isSome) v) : C.step s r (.values v) =
      (.responseShares (sent C t rid (C.F.hash (.values view v)) live v), s.put r .idle) := by
  have alive : s.Alive rid := ⟨_, _, _, _, hb⟩
  simp only [Setting.step, _root_.Graupel.step, h, alive, hv, not_true, if_false, value_bind, value_map, value_hash,
    value_forEach, hs]
  congr 2
  funext a
  unfold sent
  cases live a <;> cases v a <;> simp [value_shareResponse]

theorem message_spec (st : party.StatisticShared C.Eng C.Blk C.Att) (returned : alloc.vec.Vec U64) (view : Str 64#usize)
    {t : Task} {string : Seed} {live : ByAttempt (Kept C.E × Pick)} {v : ByAttempt (Fin P4)}
    (hs : C.HoldsSigner st.batch.signer t string) (hv : On (· ∈ support live) v)
    (hr : nats returned.val = (entries v).map (·.val)) (hl : st.live.val.length = #(support live))
    (h : ∀ n (hn : n < st.live.val.length), ∃ a ∈ support live, place (support live) a = n ∧
      ∃ k ∈ live a, C.HoldsLive st.live.val[n] a k) (ho : ∀ a, ∀ k ∈ live a, C.HoldsOwn st.batch.own.val string a k.1) :
    @party.StatisticShared.respond_loop0 C.X _ _ _ C.I ⟨0#usize, st.live.len⟩ st.batch.signer st.batch.offsets st.batch.id
      st.batch.view st.batch.«public» st.batch.own st.batch.used st.live C.table returned view (alloc.vec.Vec.new U8) ⦃ m =>
      reply #t.signers (.responseShares (sent C t (dig st.batch.id) (dig view) live v)) = some (bytes m.val) ⦄ := by
  set y := sent C t (dig st.batch.id) (dig view) live v with hy
  have on : On (· ∈ support live) y := fun a => by
    have := hv a
    simp only [support, mem_filter, mem_univ, true_and] at this ⊢
    rw [hy, sent]
    cases h1 : live a <;> cases h2 : v a <;> simp_all
  have hc : #(support live) ≤ 56 := by simpa using (support live).card_le_univ
  have hL := lockPlaces_le t.signers
  have rl : returned.val.length = #(support live) := by
    rw [← Rust.nats_length, hr, List.length_map, entries_length hv]
  unfold party.StatisticShared.respond_loop0
  refine index_loop _ (fun n (m : alloc.vec.Vec U8) => m.val.length ≤ 30000 * n ∧ bytes m.val = ((entries y).take n).flatMap
    fun v => pack (2 ^ 11) ((vals v.1).take (lockPlaces #t.signers)) ++ pack (2 ^ 8 * q) (vals v.2)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro n it it' m hn en ⟨h1, h2⟩
    have hn' : n.val < st.live.val.length := by scalar_tac
    obtain ⟨a, ha, e1, k, hk, hlive⟩ := h n hn'
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 ((hv a).2 ha)
    have own := ho a k hk
    have str : k.1.string = string := by obtain ⟨_, _, _, _, _, e⟩ := own; exact e
    have e2 : (returned.val[n.val]'(by omega)).val = v'.val := by
      have := congrArg (·[n.val]?) hr
      simp only [nats, List.getElem?_map, ← e1, entries_place hv ha, hv'] at this
      rw [List.getElem?_eq_getElem (by omega)] at this
      simpa [e1] using this
    unfold party.StatisticShared.respond_loop0.body lock.UNLOCK_KEY
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Std.lift]
    step as ⟨x, hx⟩
    rw [← hx] at hlive
    step as ⟨i0, hi0⟩
    step with lock_products_spec (b := st.batch) i0 v' own hlive (hi0 ▸ e2) as ⟨y', hy'⟩
    step with lock_hash_spec C x.source y' _ _ hy' as ⟨source, src⟩
    rw [hlive.2.2.2.2.2] at src
    step with coins_spec C st.batch.signer (Array.make 6#usize [117#u8, 110#u8, 108#u8, 111#u8, 99#u8, 107#u8]).to_slice
      x.number view (some source) 32#usize t string .unlock (lockContext C (dig view) a k v') hs (by decide)
      ⟨rfl, hlive.1, src⟩ (by rw [coinBytes_length]; rfl) as ⟨key, hkey⟩
    have hk' : Are key.val.deref.val (unlock C (dig view) a k v') := by
      rw [Are, vec_deref_val, hkey, unlock, str]
      exact List.take_of_length_le (by rw [coinBytes_length])
    step as ⟨i, hi⟩
    step with lock_share_spec (b := st.batch) view key.val.deref m i v' y' source hs str hlive (hi ▸ e2) hy' src hk'
      (by simp only [alloc.vec.Vec.length]; omega) as ⟨m1, hm1⟩
    have l1 : m1.val.length ≤ m.val.length + 22528 := by
      rw [← bytes_length, hm1, List.length_append, bytes_length, pack_length, List.length_take, vals_length, min_eq_left hL,
        show Nat.size (2 ^ 11 - 1) = 11 by decide]
      omega
    step with z_share_spec (b := st.batch) view key.val.deref m1 hs own hlive hk'
      (by simp only [alloc.vec.Vec.length]; omega) as ⟨m2, hm2⟩
    have l2 : m2.val.length = m1.val.length + 4960 := by
      rw [← bytes_length, hm2, List.length_append, bytes_length, pack_length, vals_length,
        show Nat.size (2 ^ 8 * q - 1) = 31 by decide +kernel]
    refine ⟨_, rfl, by omega, ?_⟩
    have e3 := entries_place on ha
    rw [e1, hy, sent, hk, hv', Option.bind_some, Option.map_some, ← hy] at e3
    rw [hm2, hm1, h2, List.take_add_one (l := entries y), e3, Option.toList_some, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc, vals_congr (v := lockOf C t (dig st.batch.id) (dig view) a k v') fun π hπ => if_pos hπ]
  · rintro it it' m en ⟨-, h2⟩
    unfold party.StatisticShared.respond_loop0.body
    simp only [en, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h2, List.take_of_length_le (by rw [entries_length on]; scalar_tac)]
    rfl

theorem wipe_all_spec (st : party.StatisticShared C.Eng C.Blk C.Att) {string : Seed} {t : Task} {view : Digest}
    {bodies : Bodies} {kept : ByAttempt (Kept C.E)} (hB : C.HoldsBatch st.batch string t view bodies kept)
    (hk : ∀ y ∈ st.live.val, ∃ a : Attempt, y.number.val = a.val ∧ t.Has a ∧ kept a = none)
    (hc : C.Cleared st.batch.own.val t kept fun a => ∃ y ∈ st.live.val.drop 0, y.number.val = a.val) :
    party.StatisticShared.respond_loop1 C.I ⟨0#usize, st.live.len⟩ st.batch st.live ⦃ b =>
      b.id = st.batch.id ∧ C.HoldsBatch b string t view bodies kept ∧ C.Cleared b.own.val t kept fun _ => False ⦄ := by
  unfold party.StatisticShared.respond_loop1
  refine index_loop _ (fun k b => b.id = st.batch.id ∧ C.HoldsBatch b string t view bodies kept ∧
    C.Cleared b.own.val t kept fun a => ∃ y ∈ st.live.val.drop k, y.number.val = a.val) _ _ _ _ (by simp) ⟨rfl, hB, hc⟩ ?_ ?_
  · rintro k it it' b hlt hn ⟨e, hb, hcl⟩
    simp only [party.StatisticShared.respond_loop1.body, hn, bind_tc_ok]
    step as ⟨y, hy⟩
    obtain ⟨a, h1, h2, h3⟩ := hk y (hy ▸ List.getElem_mem _)
    step with wipe_holds C b y.number a hb h1 h2 h3 as ⟨b', h4, h5, _, h6, o, h7, h8, h9⟩
    exact ⟨_, rfl, h5.trans e, h4, hcl.wipe h6 ⟨o, h7, h8, h9⟩ fun a' h => listed_or (by scalar_tac) (hy ▸ h1) h⟩
  · rintro it it' b hn ⟨e, hb, hcl⟩
    simp only [party.StatisticShared.respond_loop1.body, hn, bind_tc_ok]
    exact ⟨_, rfl, e, hb, hcl.mono fun a h => by simp at h⟩
end Respond

open Respond in
theorem responds (hs : s.secrets = C.p) : C.Responds s r := by
  intro st x t rid view live h hT
  rw [h] at hT
  rcases hb : s.batch rid with _ | _ | ⟨t', view', bodies, kept⟩ | _ <;> rw [hb] at hT <;> try exact hT.elim
  obtain ⟨rfl, string, hB, hid, hview, hl, htk, hcl⟩ := hT
  obtain ⟨len, at'⟩ := live_at C hl
  have hc : #(support live) ≤ 56 := by simpa using (support live).card_le_univ
  have sup : ∀ {v : ByAttempt (Fin P4)}, On (fun a => (live a).isSome) v ↔ On (· ∈ support live) v := by
    intro v; simp [On, support]
  have tb : C.table.hash = st.batch.signer.table := hB.1.2.2.2.2.2.2.1.symm
  constructor
  · intro v hv hx
    have hv' := sup.1 hv
    rw [step_values C s r hs v h hb hv]
    unfold party.StatisticShared.respond hash.view_values
    step as ⟨o, ho⟩
    simp only [ho, tb, if_true, Coord.branch_ok, bind_tc_ok]
    step with read_values_spec x st.live.len (by scalar_tac) as ⟨o1, ho1⟩
    have lt : ∀ y ∈ (entries v).map (·.val), y < P4 := fun y hy => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact z.2
    have el : ((entries v).map (·.val)).length = st.live.len.val := by
      rw [List.length_map, entries_length hv']; scalar_tac
    have ex : bytes x.val = ((entries v).map (·.val)).flatMap fun y => pack P4 [y] := by
      rw [hx, valuesBytes, List.flatMap_map]
    rcases o1 with returned | e
    · obtain ⟨r1, r2, r3⟩ := ho1
      have hr : nats returned.val = (entries v).map (·.val) := packs_inj (by rw [Rust.nats_length, el]; exact r1)
        (fun y hy => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact r2 z hz) lt (r3.symm.trans ex)
      simp only [Coord.branch_ok, bind_tc_ok]
      step with numbers_spec st.live.deref (support live) (by rw [vec_deref_val, len]) (fun n hn => by
        simp only [vec_deref_val] at hn ⊢
        obtain ⟨a, ha, e1, k, -, hk⟩ := at' n hn
        exact ⟨a, ha, e1, hk.1⟩) as ⟨nums, hnums⟩
      step with C.hashes.view_values st.view nums.deref x v (by rw [vec_deref_val, hnums, support_of_on hv']) hx as ⟨w, hw⟩
      step with message_spec C st returned w hB.1 hv' hr len at' (fun a k hk => (htk a k hk).2.2) as ⟨m, hm⟩
      step with wipe_all_spec C st hB (fun y hy => by
        obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hy
        obtain ⟨a, -, -, k, hk, hl⟩ := at' n hn
        exact ⟨a, hl.1, (htk a k hk).1, (htk a k hk).2.1⟩) (hcl.mono (live_listed C hl)) as ⟨b, hb1, hb2, hb5⟩
      step with rest_spec C b hb2 hb5 as ⟨b', hb3, hb4⟩
      refine ⟨b', m, rfl, by rw [← hm, hid, hw, hview], (hb3.trans hb1) ▸ hid, ?_⟩
      show C.Ready b' (s.batch rid)
      rw [hb]
      exact hb4
    · exact (ho1.2 _ el lt ex).elim
  · intro hx
    unfold party.StatisticShared.respond
    step as ⟨o, ho⟩
    simp only [ho, tb, if_true, Coord.branch_ok, bind_tc_ok]
    step with read_values_spec x st.live.len (by scalar_tac) as ⟨o1, ho1⟩
    rcases o1 with returned | e
    · obtain ⟨r1, r2, r3⟩ := ho1
      obtain ⟨v, hv, ev⟩ := exists_entries (support live) (returned.val.map fun y => (.ofNat _ y.val : Fin P4))
        (by rw [List.length_map]; scalar_tac)
      refine (hx v (sup.2 hv) ?_).elim
      rw [r3, valuesBytes, ev, nats, List.flatMap_map, List.flatMap_map]
      exact List.flatMap_congr fun y hy => by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (r2 y hy)]
    · simp [ho1.1]
end Refine.Graupel
