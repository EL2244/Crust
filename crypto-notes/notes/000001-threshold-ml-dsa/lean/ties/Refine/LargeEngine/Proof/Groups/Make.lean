import Refine.LargeEngine.Proof.Groups.Carried
/-! # The second message -/
noncomputable section
namespace Refine.LargeEngine.Proof.Threes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Calls Pairs Setup
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem byte_xor (a b : U8) : byte (a ^^^ b) = .ofNat 256 (b.val ^^^ a.val) := by
  apply Fin.ext
  have := (a ^^^ b).hBounds
  simp only [byte_val, Fin.val_ofNat, UScalar.val_xor, Nat.xor_comm b.val] at this ⊢
  exact (Nat.mod_eq_of_lt this).symm
theorem bytes_at (l : List U8) {i : ℕ} (h : i < l.length) : (bytes l)[i]! = byte l[i] := by
  rw [getElem!_pos _ i (by simpa using h)]; simp [bytes]
theorem key_size (v : alloc.vec.Vec (Array U8 32#usize)) {i : ℕ} (h : i < v.val.length) : (keyList v)[i]! = bytes v.val[i].val := by
  rw [getElem!_pos _ i (by simpa [keyList] using h)]; simp [keyList]

variable [W : Fact Words64]
theorem derive_spec {n : ℕ} (me : Usize) (sid : Array U8 64#usize) (pairs v : alloc.vec.Vec (Array U8 32#usize)) {all} {pair : ℕ → Bytes}
    (ha : Lists all n me.val) (hj : me.val < n) (hn : n ≤ 256) (hp : keyList pairs = (List.range n).map pair)
    (hv : keyList v = (List.range all.val.length).map fun _ => zeros 32) :
    groups.Setup.make_loop0 ⟨0#usize, all.len⟩ me sid pairs v all ⦃ r => keyList r = (groupsOf n me.val).map fun G =>
      if role G 2 = me.val then zeros 32 else
        short (pair (role G 0 + role G 1 - me.val)) "large-engine/group-key" (bytes sid.val ++ G.flatMap (le 1)) ⦄ := by
  have := umax; have la := ha.count; have := keys_count hp
  rw [map_range, ← la]
  generalize hf : (fun i : ℕ => if role (groupsOf n me.val)[i]! 2 = me.val then zeros 32 else short (pair (role (groupsOf n me.val)[i]! 0 +
    role (groupsOf n me.val)[i]! 1 - me.val)) "large-engine/group-key" (bytes sid.val ++ (groupsOf n me.val)[i]!.flatMap (le 1))) = f
  unfold groups.Setup.make_loop0
  refine index_loop _ (fun k x => keyList x = (List.range all.val.length).map fun i => if i < k then f i else zeros 32) _ _ _ _ (by simp)
    (by simpa using hv) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < all.val.length := by simpa using hi
    have lx := keys_count hx
    have ro := roles_at (la ▸ hi) hj
    have fi := congrFun hf i.val
    simp only [groups.Setup.make_loop0.body, e, bind_tc_ok, lift]
    step as ⟨g, hg⟩
    subst hg
    step with roles_step ha i hi as ⟨r, r0, r1, r2⟩
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    rw [← ea] at r0; rw [← eb] at r1; rw [← ec] at r2
    dsimp only at ro fi
    rw [← r0, ← r1, ← r2] at ro fi
    split <;> rename_i d
    · have d : c.val ≠ me.val := by scalar_tac
      step as ⟨s, hs⟩
      step with Usize.sub_spec (x := s) (y := me) (by omega) as ⟨l, hl⟩
      have l1 : l.val < pairs.val.length := by omega
      step as ⟨k, hk⟩
      step as ⟨g, hg⟩
      step with short_spec k _ _ label_key as ⟨y, hy⟩
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, ?_⟩
      rw [hb, keyList_set hx]
      refine List.map_congr_left fun u _ => ?_
      rw [Function.update_apply]
      split <;> rename_i c'
      · rw [c', if_pos (by omega), ← fi, if_neg d, hy, hk, key_at hp, hl, hs, ← ha.at hi, ← group_bytes, hg]
        simp [joined, parts, Array.make]
      · exact if_congr (by omega) rfl rfl
    · have d : c.val = me.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, hx.trans (List.map_congr_left fun u _ => ?_)⟩
      by_cases c' : u = i.val
      · rw [c', if_neg (by omega), if_pos (by omega), ← fi, if_pos d]
      · exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [groups.Setup.make_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.trans (List.map_congr_left fun u hu => if_pos (by simpa using hu))⟩
theorem hide_spec (v : alloc.vec.Vec (Array U8 32#usize)) (dest : alloc.vec.Vec (alloc.vec.Vec Usize)) (out : alloc.vec.Vec U8)
    (pad : zeroize.Zeroizing (Array U8 32#usize)) (l e : Usize) (st : mldsa.keccak.Stream) {T : Tape} {C : List ℕ} (hl : l.val < dest.val.length)
    (hC : nats dest.val[l.val].val = C) (hv : ∀ c ∈ C, c < v.val.length) (he : e.val = 32 * C.length) (ho : out.val.length + e.val < 2 ^ 40)
    (hs : Gives st T 0) : groups.Setup.make_loop1_loop0 ⟨0#usize, e⟩ v dest out pad l st ⦃ r _ =>
      bytes r.val = bytes out.val ++ padded T (C.flatMap fun i => (keyList v)[i]!) ⦄ := by
  have := umax
  have each (c : ℕ) (hc : c ∈ C) : ((keyList v)[c]!).length = 32 := by rw [key_size v (hv c hc)]; simp
  have lK := flat_length each
  have at' := fun i => flat_at (fun i => (keyList v)[i]!) C i each
  generalize (C.flatMap fun i => (keyList v)[i]!) = K at lK at' ⊢
  have lC : dest.val[l.val].val.length = C.length := by rw [← hC, nats_length]
  unfold groups.Setup.make_loop1_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × zeroize.Zeroizing (Array U8 32#usize) × mldsa.keccak.Stream) =>
    x.1.val.length = out.val.length + k ∧ bytes x.1.val = bytes out.val ++ (padded T K).take k ∧ Gives x.2.2 T (32 * ((k + 31) / 32)) ∧
    (k % 32 ≠ 0 → bytes x.2.1.val.val = read T (32 * (k / 32)) 32)) _ _ _ _ (by simp) ⟨rfl, by simp, hs, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, p, s⟩ hi e' ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [groups.Setup.make_loop1_loop0.body, e', bind_tc_ok, lift, uncurry_apply_pair,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, full_index_mut]
    step as ⟨m, hm⟩
    have fresh : (if m = 0#usize then (do
        let (s2, s1) ← mldsa.keccak.Stream.squeeze s p.val.to_slice
        ok ((⟨p.val.from_slice s1⟩ : zeroize.Zeroizing _), s2)) else ok (p, s) : Result _) ⦃ p' s' =>
        Gives s' T (32 * ((i.val + 1 + 31) / 32)) ∧ bytes p'.val.val = read T (32 * (i.val / 32)) 32 ⦄ := by
      split <;> rename_i c
      · have c : i.val % 32 = 0 := by scalar_tac
        step with squeeze_array s p.val h3 as ⟨s', y, y1, y2⟩
        rw [show 32 * ((i.val + 31) / 32) = 32 * (i.val / 32) by omega] at y1 y2
        exact ⟨by rwa [show 32 * ((i.val + 1 + 31) / 32) = 32 * (i.val / 32) + 32 by omega], y1⟩
      · have c : i.val % 32 ≠ 0 := by scalar_tac
        exact (spec_ok _).2 ⟨by rwa [show (i.val + 1 + 31) / 32 = (i.val + 31) / 32 by omega], h4 c⟩
    step with fresh as ⟨p', s', g1, g2⟩
    step as ⟨w, hw⟩
    subst hw
    step as ⟨q, hq⟩
    have q1 : q.val < dest.val[l.val].val.length := by omega
    step as ⟨c, hc⟩
    have ec : c.val = C[i.val / 32]! := by rw [← hC, ← hq, getElem!_pos _ q.val (by simpa using q1), hc]; simp [nats]
    have c1 : c.val < v.val.length := by rw [ec, getElem!_pos C _ (by omega)]; exact hv _ (List.getElem_mem _)
    step as ⟨a, ha⟩
    step as ⟨m1, hm1⟩
    step as ⟨u, hu⟩
    step as ⟨b, hb⟩
    step as ⟨m2, hm2⟩
    step as ⟨z, hz⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy]; omega, ?_, g1, fun c => by rwa [show (i.val + 1) / 32 = i.val / 32 by omega]⟩
    have e1 : (K[i.val]'(by omega)).val = u.val := by
      rw [← getElem!_pos K, at' _ (by omega), ← ec, key_size v c1, ← ha, ← hm1, bytes_at _ (by simp; omega), hu, byte_val]
    have e2 : (T i.val).val = z.val := by
      have := bytes_at b.val (i := m2.val) (by simp; omega)
      rw [hb, g2, getElem!_pos _ _ (by simp [Mldsa.read]; omega)] at this
      simp only [Mldsa.read, List.getElem_ofFn, hm2, Nat.div_add_mod] at this
      rw [this, hz, byte_val]; simp only [hb, hm2]
    rw [hy, bytes_append, h2, List.take_succ_eq_append_getElem (by rw [padded_length]; omega), padded_at T K (by omega), e1, e2, ← byte_xor,
      List.append_assoc]
    rfl
  · rintro it it' ⟨x, p, s⟩ e' ⟨-, h2, -⟩
    simp only [groups.Setup.make_loop1_loop0.body, e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by rw [padded_length]; omega)] at h2⟩
theorem send_spec (s : groups.Setup) (dest : alloc.vec.Vec (alloc.vec.Vec Usize)) (out : alloc.vec.Vec U8) (pad) {pair : ℕ → Bytes}
    (hj : s.keys.me.val < s.keys.terms.n.val) (hn : s.keys.terms.n.val ≤ 256) (hp : keyList s.keys.pairs = (List.range s.keys.terms.n.val).map pair)
    (hg : s.keys.groups.val.length = (groupsOf s.keys.terms.n.val s.keys.me.val).length) (ho : out.val = [])
    (ht : rows dest = (List.range s.keys.terms.n.val).map (carry s.keys.terms.n.val s.keys.me.val true)) :
    groups.Setup.make_loop1 ⟨0#usize, s.keys.terms.n⟩ s.keys.terms.n s.keys.terms.f s.keys.terms.slots s.keys.terms.base s.keys.terms.numbers
      s.keys.me s.keys.«name» s.keys.holders s.keys.pairs s.keys.groups s.round s.salt s.held s.without dest out pad ⦃ r =>
      bytes r.val = (others s.keys.terms.n.val s.keys.me.val).flatMap fun v => padded (prf (pair (s.keys.me.val + v - s.keys.me.val))
        "large-engine/group-send" (bytes s.keys.«name».val ++ two s.keys.me.val v))
        ((carriedBy s.keys.terms.n.val s.keys.me.val s.keys.me.val v).flatMap fun i => (keyList s.keys.groups)[i]!) ⦄ := by
  have := umax; have lt := rows_count ht
  unfold groups.Setup.make_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × zeroize.Zeroizing (Array U8 32#usize)) => x.1.val.length ≤ 2 ^ 20 * k ∧
    bytes x.1.val = (others k s.keys.me.val).flatMap fun v => padded (prf (pair (s.keys.me.val + v - s.keys.me.val))
      "large-engine/group-send" (bytes s.keys.«name».val ++ two s.keys.me.val v))
      ((carriedBy s.keys.terms.n.val s.keys.me.val s.keys.me.val v).flatMap fun i => (keyList s.keys.groups)[i]!)) _ _ _ _ (by simp)
    (by simp [ho]) ?_ ?_
  · rintro v it it' ⟨x, p⟩ hv e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [groups.Setup.make_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step with pads_spec s s.keys.me v hp (by omega) (by omega) (by omega) as ⟨st, hs⟩
    step as ⟨w, hw⟩
    have ew : nats dest.val[v.val].val = carriedBy s.keys.terms.n.val s.keys.me.val s.keys.me.val v.val := rows_at ht (by omega)
    have lw : w.val.length = (carriedBy s.keys.terms.n.val s.keys.me.val s.keys.me.val v.val).length := by rw [hw, ← ew, nats_length]
    have := carried_small hj hn s.keys.me.val v.val
    step as ⟨c, hc⟩
    have hc : c.val = 32 * w.val.length := by simpa using hc
    step with hide_spec s.keys.groups dest x p v c st (by omega) ew (fun c hc => hg ▸ (mem_carried.1 hc).1) (by omega) (by omega) hs as ⟨y, p', hy⟩
    have ly := congrArg List.length hy
    rw [List.length_append, padded_length, flat_length (n := 32) fun c hc => by rw [key_size _ (hg ▸ (mem_carried.1 hc).1)]; simp] at ly
    refine ⟨_, rfl, by simp only [bytes_length] at ly; dsimp only; omega, ?_⟩
    rw [hy, h2, others_flat]
    split <;> rename_i c'
    · rw [c', carried_self hj]; rfl
    · rfl
  · rintro it it' ⟨x, p⟩ e ⟨-, h2⟩
    simp only [groups.Setup.make_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩
theorem make_spec (s : groups.Setup) (x : Grouping) (b : Slice U8) (H : IsGrouping s x) (r1 : x.round = 1) :
    groups.Setup.make s b ⦃ r s' => s'.round = s.round ∧ Gave (fun s y => IsGrouping { s with round := 2#usize } { y with round := 2 } ∧ y.round = 1)
      r s' (x.make (bytes b.val)) ⦄ := by
  have := umax
  obtain ⟨⟨K, -⟩, -, h1, h2, h3⟩ := H
  obtain ⟨en, em, c1, c2, c3, c4⟩ := K.count
  have small := groups_small c1 (by omega)
  unfold groups.Setup.make Grouping.make
  dsimp only
  step as ⟨i, hi⟩
  split <;> rename_i c
  · rw [if_pos (by rw [bytes_length]; scalar_tac)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  have c : b.val.length = 64 * x.n := by scalar_tac
  rw [if_neg (by simpa using c)]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨u, hu, _⟩
  have eu : bytes u.val = ((bytes b.val).drop (64 * x.me)).take 64 := by rw [hu, bytes_slice, hi4, hi3, hi2, em, Nat.add_sub_cancel_left]
  rw [slice_ne, bind_tc_ok, ← eu, ← h1]
  split <;> rename_i d
  · rw [if_pos (by simpa using d)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  rw [if_neg (by simpa using d)]
  simp only [lift, bind_tc_ok]
  step with digest_spec _ _ label_name as ⟨sid, hsid⟩
  have hsid : bytes sid.val = digest "large-engine/group-name" (x.sid ++ bytes b.val) := by
    simpa [joined, parts, Array.make, K.names.2.2.1] using hsid
  step as ⟨all, ha, _⟩
  have ha : Lists all s.keys.terms.n.val s.keys.me.val := ha
  have la := ha.count
  step with carried_spec s.keys.terms.n s.keys.me true (by omega) (by omega) (by omega) as ⟨dest, ht⟩
  step with zero_arrays as ⟨v, hv, _⟩
  have hp : keyList s.keys.pairs = (List.range s.keys.terms.n.val).map x.pair := by rw [K.keys.1, K.names.1]
  step with derive_spec s.keys.me sid s.keys.pairs v ha (by omega) (by omega) hp (by
    rw [keyList, hv, List.map_replicate, zero_bytes]; simp) as ⟨g, hg⟩
  have lg : g.val.length = (groupsOf s.keys.terms.n.val s.keys.me.val).length := by simpa [keyList] using congrArg List.length hg
  rw [en, em] at la
  step as ⟨i8, hi8⟩
  step as ⟨pad, _⟩
  step with send_spec { s with keys := { s.keys with «name» := sid, groups := g } } dest (.with_capacity _ i8) pad (by dsimp only; omega)
    (by dsimp only; omega) hp lg rfl ht as ⟨out, ho⟩
  rw [hg, hsid, en, em] at ho
  rw [hsid, en, em] at hg
  have F : Fit { s.keys with «name» := sid, groups := g } := ⟨K.fit.1.terms, K.fit.1.me, K.fit.1.pairs, .inr lg, K.fit.1.tail⟩
  exact ⟨_, rfl, ⟨⟨⟨⟨⟨F, K.fit.2⟩, ⟨K.names.1, K.names.2.1, hsid, K.names.2.2.2⟩, K.keys.1, hg⟩,
    fun _ => by simp [Grouping.all, Ring3.n]⟩, rfl, rfl, h2, fun _ => h3 (by omega)⟩, r1⟩, ho⟩

end Refine.LargeEngine.Proof.Threes
