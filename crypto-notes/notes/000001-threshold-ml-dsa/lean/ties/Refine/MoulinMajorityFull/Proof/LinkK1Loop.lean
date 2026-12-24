import Refine.MoulinMajorityFull.Proof.GreetKeys
import Refine.MoulinMajorityFull.Proof.LinkK1Keys
open _root_.Rust MoulinMajority
open moulin_majority_full.key.kem_exchange
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open scoped Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem pair_keys_turn_gen (hG : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (hnp : NewPoints t) (x : link.Link)
    (hc : QuorumIs x.quorum.val t) (hp : x.place.val < (allParties t).length) (hh : x.line.host.isSome)
    (context : Std.Array U8 64#usize)
    (sent secrets got : Slice U8) (keys0 : alloc.vec.Vec U8)
    (hsent : 1568 * (madePlaces t x.place.val).length ≤ sent.val.length)
    (hsec : 32 * (madePlaces t x.place.val).length ≤ secrets.val.length)
    (hgot : 1568 * (madePlaces t x.place.val).length ≤ got.val.length)
    (hkeys : keys0.val.length = 64 * (allParties t).length)
    (i : Usize) (it it' : Turns.Span) (s : link.Link × secret.Secret (alloc.vec.Vec U8) × Usize)
    (hi : i.val < (allParties t).length) (e : Turns.nextOf it = ok (some i, it'))
    (I : KeysAtG t x (bytes context.val) (bytes sent.val) (bytes secrets.val) (bytes got.val) (bytes keys0.val) i.val s) :
    pair_keys_loop.body context sent secrets got it s.1 s.2.1 s.2.2 ⦃ r =>
      ∃ s', r = cont (it', s') ∧
        KeysAtG t x (bytes context.val) (bytes sent.val) (bytes secrets.val) (bytes got.val) (bytes keys0.val) (i.val + 1) s' ⦄ := by
  obtain ⟨lk, ks, kk⟩ := s
  obtain ⟨I1, I2, I3, I4, I5⟩ := I
  dsimp only at I1 I2 I3 I4 I5
  subst I1
  set D := decsFold x.line (ctsOf (bytes got.val) (madeBelow t x.place.val i.val).length) with hD
  unfold pair_keys_loop.body
  simp only [Turns.nextOf] at e
  simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
  have same : ∀ (hm : (decide (i.val ≠ x.place.val) && madeAt t x.place.val i.val) = false),
      KeysAtG t x (bytes context.val) (bytes sent.val) (bytes secrets.val) (bytes got.val) (bytes keys0.val) (i.val + 1)
        ({ x with line := D.2 }, ks, kk) := fun hm => by
    have m : madeBelow t x.place.val (i.val + 1) = madeBelow t x.place.val i.val := by
      rw [madeBelow_succ, hm]; simp
    unfold KeysAtG
    dsimp only
    rw [m]
    exact ⟨rfl, I2, I3, I4, I5⟩
  by_cases hip : i = x.place
  · subst hip
    have hpp : (x.place != x.place) = false := by simp
    simp only [hpp, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨_, rfl, same (by simp)⟩
  have hne : (i != x.place) = true := by simpa using hip
  have hne' : i.val ≠ x.place.val := fun h' => hip (UScalar.eq_of_val_eq h')
  simp only [hne, if_true, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (quorum_made_spec hc x.place i) fun b hb => ?_
  have hb' : b = madeAt t x.place.val i.val := by
    rw [hb]; clear hb; revert hc; cases t <;> intro hc <;> rfl
  subst hb'
  by_cases hm : madeAt t x.place.val i.val = false
  · simp only [hm, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨_, rfl, same (by simp [hm])⟩
  have hm' : madeAt t x.place.val i.val = true := by simpa using hm
  simp only [hm', if_true, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Std.lift,
    bind_tc_ok, Std.uncurry_apply_pair]
  have hmm : (decide (i.val ≠ x.place.val) && madeAt t x.place.val i.val) = true := by simp [hne', hm']
  obtain ⟨rest, hsplit⟩ := madeBelow_split t x.place.val i.val (allParties t).length hi hmm
  have hsplit' : madePlaces t x.place.val = madeBelow t x.place.val i.val ++ i.val :: rest := hsplit
  have hlen' := congrArg List.length hsplit'
  simp only [List.length_append, List.length_cons] at hlen'
  have hk3 : ks.val.length = 64 * (allParties t).length := by
    have := I3; simp only [bytes, List.length_map] at this; rw [this, hkeys]
  have hhD : ({ x with line := D.2 } : link.Link).line.host.isSome := decsFold_host _ _ hh
  refine spec_bind (pair_key_at_gen hG ht hnp { x with line := D.2 } hc hp hhD context sent secrets got i kk hi
    (by rw [I2]; nlinarith) (by rw [I2]; nlinarith) (by rw [I2]; nlinarith)
    ks.slice (by show 64 * (i.val + 1) ≤ ks.val.length; rw [hk3]; nlinarith)) fun r hr => ?_
  obtain ⟨link2, s4⟩ := r
  obtain ⟨hl2, hlen2, hblk⟩ := hr
  dsimp only at hl2 hlen2 hblk
  step as ⟨k1, hk1⟩
  refine ⟨_, rfl, ?_⟩
  have hmb : madeBelow t x.place.val (i.val + 1) = madeBelow t x.place.val i.val ++ [i.val] := by
    rw [madeBelow_succ, hmm, if_pos rfl]
  have hDl : D.1.length = (madeBelow t x.place.val i.val).length :=
    (decsFold_length _ _).trans (by simp [ctsOf])
  have hD' : decsFold x.line (ctsOf (bytes got.val) (madeBelow t x.place.val (i.val + 1)).length) =
      (D.1 ++ [(decStep D.2 (cut 1568 kk.val (bytes got.val))).1], (decStep D.2 (cut 1568 kk.val (bytes got.val))).2) := by
    have e1 := decsFold_append (X := X) x.line (ctsOf (bytes got.val) (madeBelow t x.place.val i.val).length)
      (cut 1568 (madeBelow t x.place.val i.val).length (bytes got.val))
    rw [hmb, List.length_append, List.length_singleton, ctsOf_succ, I2]
    exact e1
  unfold KeysAtG
  dsimp only
  rw [hD', hmb]
  simp only [Code.vec_mk_val]
  refine ⟨?_, ?_, ?_, fun k' hk' => ?_, fun q hq => ?_⟩
  · rw [hl2]
  · rw [hk1, I2]; simp
  · rw [← I3]; simp only [bytes, List.length_map]; rw [hlen2]; rfl
  · rw [hblk]
    simp only [List.length_append, List.length_singleton] at hk'
    by_cases hlt : k' < (madeBelow t x.place.val i.val).length
    · rw [List.getElem_append_left hlt]
      rw [if_neg (Nat.ne_of_lt (madeBelow_lt t _ _ _ (List.getElem_mem hlt)))]
      rw [List.getD_append _ _ _ _ (by rw [hDl]; exact hlt)]
      exact I4 k' hlt
    · have e : k' = (madeBelow t x.place.val i.val).length := by omega
      subst e
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero, if_true]
      rw [List.getD_append_right _ _ _ _ (by rw [hDl]), hDl, Nat.sub_self, I2]
      rfl
  · rw [hblk]
    simp only [List.mem_append, List.mem_singleton, not_or] at hq
    rw [if_neg hq.2]
    exact I5 q hq.1

theorem pair_keys_gen_spec (hG : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (hnp : NewPoints t) (x : link.Link)
    (hc : QuorumIs x.quorum.val t) (hs : Small t) (hp : x.place.val < (allParties t).length) (hh : x.line.host.isSome)
    (context : Std.Array U8 64#usize)
    (sent secrets got : Slice U8) (keys : alloc.vec.Vec U8)
    (hsent : 1568 * (madePlaces t x.place.val).length ≤ sent.val.length)
    (hsec : 32 * (madePlaces t x.place.val).length ≤ secrets.val.length)
    (hgot : 1568 * (madePlaces t x.place.val).length ≤ got.val.length)
    (hkeys : keys.val.length = 64 * (allParties t).length) :
    pair_keys x context (sent, secrets, got) keys ⦃ r =>
      r.2 = { x with line := (decsFold x.line (ctsOf (bytes got.val) (madePlaces t x.place.val).length)).2 } ∧
      (bytes r.1.val.val).length = (bytes keys.val).length ∧
      (∀ kk (hk : kk < (madePlaces t x.place.val).length), blockAt 64 (madePlaces t x.place.val)[kk] (bytes r.1.val.val) =
        pairBytes t x.place.val (madePlaces t x.place.val)[kk] (bytes context.val) (cut 1568 kk (bytes sent.val))
          (cut 1568 kk (bytes got.val)) (cut 32 kk (bytes secrets.val))
          ((decsFold x.line (ctsOf (bytes got.val) (madePlaces t x.place.val).length)).1.getD kk 0)) ∧
      ∀ q, q ∉ madePlaces t x.place.val → blockAt 64 q (bytes r.1.val.val) = blockAt 64 q (bytes keys.val) ⦄ := by
  unfold pair_keys
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (quorum_places_spec hc hs .All) fun all ha => ?_
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨s0, e0⟩ := all
  have hend : e0.val = (allParties t).length := by rw [a1]; simp [placesOf, allParties]
  have hst : s0.val = 0 := by rw [a0]; simp [placesOf]
  have hmp : madeBelow t x.place.val (allParties t).length = madePlaces t x.place.val := rfl
  unfold pair_keys_loop
  refine spec_bind (Turns.span_loop _ (fun i s => KeysAtG t x (bytes context.val) (bytes sent.val) (bytes secrets.val) (bytes got.val)
    (bytes keys.val) i s) (fun y => ∃ s', y = (s'.1, s'.2.1) ∧
      KeysAtG t x (bytes context.val) (bytes sent.val) (bytes secrets.val) (bytes got.val) (bytes keys.val) (allParties t).length s')
    s0 e0 (x, keys, 0#usize) (by omega) ?_ ?_ ?_) fun y hy => ?_
  · rw [hst]
    unfold KeysAtG
    dsimp only
    rw [show madeBelow t x.place.val 0 = [] from rfl]
    exact ⟨rfl, rfl, rfl, fun kk hk => absurd hk (Nat.not_lt_zero _), fun q _ => rfl⟩
  · rintro i it it' ⟨lk, ks, kk⟩ hi e I
    exact pair_keys_turn_gen hG ht hnp x hc hp hh context sent secrets got keys hsent hsec hgot hkeys i it it' (lk, ks, kk)
      (by omega) e I
  · rintro it it' ⟨lk, ks, kk⟩ e I
    unfold pair_keys_loop.body
    simp only [Turns.nextOf] at e
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hend] at I
    exact (spec_ok _).2 ⟨_, rfl, (lk, ks, kk), rfl, I⟩
  · obtain ⟨⟨lk, ks, kk⟩, rfl, I⟩ := hy
    unfold KeysAtG at I
    dsimp only at I
    rw [hmp] at I
    obtain ⟨I1, -, I3, I4, I5⟩ := I
    simp only [Std.uncurry_apply_pair, alloc.sync.Arc.new, bind_tc_ok]
    exact (spec_ok _).2 ⟨I1, I3, I4, I5⟩
end Refine.MoulinMajorityFull
