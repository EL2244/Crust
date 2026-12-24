import Refine.MoulinMajorityFull.Proof.LinkKeysOwn
open MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem replaying_loop_spec {t : MoulinMajority.Task G} (ht : t.Ok) {p : ℕ} (hp : p < (allParties t).length)
    (shown : Slice U8) (hsm : shown.val.length % 64 = 0)
    (partners : alloc.vec.Vec Usize) (hpp : nats partners.val = partnersOf t p)
    (hNm : 64 * (allParties t).length ≤ Usize.max)
    (keys : secret.Secret (alloc.vec.Vec U8)) (k : Usize) (hk0 : k.val ≤ (partnersOf t p).length)
    (hlen : keys.val.length = 64 * (allParties t).length)
    (hdone : ∀ k', k' < k.val → ∀ (hkp : k' < (partnersOf t p).length), 64 * k' < shown.val.length →
      blockAt 64 (partnersOf t p)[k'] (bytes keys.val) = blockAt 64 k' (bytes shown.val)) :
    link.Link.replaying_loop shown keys partners k ⦃ r => r.val.length = 64 * (allParties t).length ∧
      ∀ k' (hkp : k' < (partnersOf t p).length), 64 * k' < shown.val.length →
        blockAt 64 (partnersOf t p)[k'] (bytes r.val) = blockAt 64 k' (bytes shown.val) ⦄ := by
  have hrk : link.RUN_KEY.val = 64 := by simp [link.RUN_KEY]
  have hplen : partners.val.length = (partnersOf t p).length := by
    have := congrArg List.length hpp; simp only [nats, List.length_map] at this; exact this
  have hPN := partnersOf_length_le t p
  have shm : shown.val.length ≤ Usize.max := shown.property
  unfold link.Link.replaying_loop
  refine loop.spec_decr_nat (fun y => (partnersOf t p).length - y.2.val)
    (fun y => y.2.val ≤ (partnersOf t p).length ∧ y.1.val.length = 64 * (allParties t).length ∧
      ∀ k', k' < y.2.val → ∀ (hkp : k' < (partnersOf t p).length), 64 * k' < shown.val.length →
        blockAt 64 (partnersOf t p)[k'] (bytes y.1.val) = blockAt 64 k' (bytes shown.val))
    _ _ _ ?_ ⟨hk0, hlen, hdone⟩
  rintro ⟨pl, kk⟩ ⟨a1, a2, a3⟩
  unfold link.Link.replaying_loop.body
  dsimp only at *
  split
  · rename_i lt
    have lt' : kk.val < (partnersOf t p).length := by scalar_tac
    obtain ⟨hoN, hoP, hoS⟩ := keys_partnersOf_at ht hp lt'
    step as ⟨i1, hi1⟩
    split
    · rename_i lt2
      have lt2' : 64 * kk.val < shown.val.length := by simp only [Slice.len] at lt2; scalar_tac
      have full : 64 * kk.val + 64 ≤ shown.val.length := by omega
      simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
      step as ⟨other, ho1⟩
      have hov : other.val = (partnersOf t p)[kk.val] := by
        have := congrArg (·[kk.val]?) hpp
        simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (by omega : kk.val < partners.val.length),
          List.getElem?_eq_getElem lt', Option.map_some, Option.some.injEq] at this
        rw [ho1]; exact this
      have hkl : 64 * other.val + 64 ≤ pl.val.length := by rw [a2, hov]; omega
      step*
      all_goals try (simp only [hrk]; scalar_tac)
      all_goals try (simp only [Slice.length] at *; rw [s2_post1, hrk]; simp [s3_post]; omega)
      have hl4 : s3.val.length = 64 := by
        rw [s3_post]; simp only [List.length_take, List.length_drop]; omega
      have hs1l : s1.val.length = pl.val.length - 64 * other.val := by rw [s1_post, List.length_drop, i4_post, hrk]
      have ein : s1.val.setSlice! 0 s3.val = s3.val ++ s1.val.drop 64 := by
        rw [keys_setSlice_eq s1.val s3.val 0 (by rw [hl4, hs1l]; omega)]
        simp [hl4]
      have wl : (s3.val ++ s1.val.drop 64).length = pl.val.length - i4.val := by
        rw [List.length_append, List.length_drop, hl4, hs1l, i4_post, hrk]; omega
      have hi4' : i4.val = 64 * other.val := by rw [i4_post, hrk]
      have hw5 : i4.val + (s3.val ++ s1.val.drop 64).length ≤ pl.val.length := by rw [wl]; omega
      have hd5 : pl.val.length ≤ i4.val + (s3.val ++ s1.val.drop 64).length := by rw [wl]; omega
      have ev : (index_mut_back (index_mut_back1 s4)).val =
          pl.val.take (64 * other.val) ++ (s3.val ++ (pl.val.drop (64 * other.val)).drop 64) := by
        rw [s1_post2, s2_post2, s4_post, ein, keys_setSlice_eq pl.val (s3.val ++ s1.val.drop 64) i4.val hw5,
          List.drop_eq_nil_of_le hd5, List.append_nil, s1_post, hi4']
      refine ⟨by omega, by rw [ev]; simp only [List.length_append, List.length_take, List.length_drop, hl4]; omega, ?_, by omega⟩
      intro k' _hk' hkp h64
      rw [ev, keys_blockAt_set _ _ _ _ hl4 hkl]
      split_ifs with e
      · have kk' : k' = kk.val := by
          have := e.trans hov
          exact (List.Nodup.getElem_inj_iff (keys_partnersOf_nodup _ _)).1 this
        subst kk'
        rw [s3_post]
        simp [blockAt, bytes, List.map_take, List.map_drop]
      · have kk' : k' < kk.val := by
          rcases Nat.lt_or_ge k' kk.val with c | c
          · exact c
          · exfalso; exact e (by rw [hov]; congr 1; omega)
        exact a3 k' kk' hkp h64
    · rename_i ge2
      have ge2' : shown.val.length ≤ 64 * kk.val := by simp only [Slice.len] at ge2; scalar_tac
      simp only [spec_ok]
      exact ⟨a2, fun k' hkp h64 => a3 k' (by omega) hkp h64⟩
  · rename_i ge
    have e : kk.val = (partnersOf t p).length := by scalar_tac
    simp only [spec_ok]
    exact ⟨a2, fun k' hkp h64 => a3 k' (by omega) hkp h64⟩

omit X in
theorem replaying_main {t : MoulinMajority.Task G} (f : LinkFits t) (l : link.line.Line) (c : alloc.sync.Arc quorum.Quorum)
    (hc : QuorumIs c.val t) (p : Usize) (hp : p.val < (allParties t).length) (shown : Slice U8) (dl : Option (alloc.sync.Arc packed.deal.PackedDeals))
    (hsm : shown.val.length % 64 = 0) :
    link.Link.replaying l c p shown dl ⦃ x' => x'.line = l ∧ x'.quorum = c ∧ x'.place = p ∧ x'.keys.val.val = [] ∧
      x'.mode = link.REPLAYS ∧ x'.round.val = 1 ∧ x'.seeds.val = [] ∧ x'.passed.val = 0 ∧
      x'.rid.val = List.replicate 64 0#u8 ∧ x'.digest.val = List.replicate 64 0#u8 ∧ x'.deals = dl ∧
      (bytes x'.run_keys.val).length = 64 * (allParties t).length ∧
      ∀ k (hk : k < (partnersOf t p.val).length), 64 * k < shown.val.length →
        blockAt 64 (partnersOf t p.val)[k] (bytes x'.run_keys.val) = blockAt 64 k (bytes shown.val) ⦄ := by
  have hN := allParties_length_le f.ok f.task
  have hbig := Code.usize_big
  have hrk : link.RUN_KEY.val = 64 := by simp [link.RUN_KEY]
  have hAl : (allParties t).length = t.partyList.length + t.receiverList.length := by simp [allParties]
  unfold link.Link.replaying
  have ha : alloc.sync.Arc.Insts.CoreDefaultDefault.default (secret.Secret.Insts.CoreDefaultDefault
      (alloc.vec.Vec.Insts.CoreDefaultDefault U8) (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe U8.Insts.ZeroizeDefaultIsZeroes)) =
      ok ⟨alloc.vec.Vec.new U8⟩ := by
    simp [alloc.sync.Arc.Insts.CoreDefaultDefault.default, secret_default_vec]
  simp only [ha, new_eq, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with quorum_len_spec hc f.small as ⟨n, hnl⟩
  step as ⟨i1, hi1⟩
  step as ⟨v, hv⟩
  try simp only [secret.Secret.new, bind_tc_ok]
  step with quorum_partners_spec hc f.small p as ⟨ps, hps⟩
  step with replaying_loop_spec f.task hp shown hsm ps hps (by omega) v 0#usize (by simp)
    (by simp [hv, hi1, hrk, hnl, hAl]) (by simp) as ⟨r, h1, h2⟩
  have hl : List.length (bytes r.val) = 64 * (allParties t).length := by simp [bytes, h1]
  repeat' apply And.intro
  all_goals first | exact h2 | exact hl | rfl
end Refine.MoulinMajorityFull
