import Refine.MoulinMajorityFull.Proof.ReshareOpen
import Refine.MoulinMajorityFull.Proof.ReshareSentPads
import Refine.MoulinMajorityFull.Proof.ReshareSentVals
open Common _root_.Rust MoulinMajority
open moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Check (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}

omit X in
theorem old_weight {t : MoulinMajority.Task G} (ht : t.Ok) {p : ℕ} {i : Party G} (hp : partyOfPlace t p = some i) (hi : i ∈ t.parties) :
    weightOf Moulin.P t .Old p = (weightIn t.parties i).1 ∧ weightOf q t .Old p = (weightIn t.parties i).2 := by
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 (show (allParties t)[p]? = _ from hp)
  have w {m} [Fact m.Prime] := weightOf_game (m := m) ht .Old (p := p) hl
  simp only [e, sideParties, Task.partyList, mem_sort, hi, if_true, sort_toFinset] at w
  rw [w, w, weightIn, if_pos hi, MoulinMajority.weight, Prod.fst_prod, Prod.snd_prod]
  exact ⟨Finset.prod_congr (by convert rfl) fun c _ => by simp, Finset.prod_congr (by convert rfl) fun c _ => by simp⟩

omit X in
theorem valAt_tab {F : Type} {m : ℕ} {good : F → Prop} {val : F → ZMod m} {l : List F} {n : ℕ} {f : ℕ → ZMod m}
    (h : Check.Tab (fun x v => good x ∧ val x = v) l n f) {k : ℕ} (hk : k < n) : valAt val l k = f k := by
  rw [valAt_getElem _ _ (h.1 ▸ hk)]; exact (h.2 k _).2

theorem reshare_sent (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hb : ¬ H.bare) (hn : H.l.n ≠ 0)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (hk : H.l.task = .reshare S key ρ) (hi : H.l.party ∈ H.l.task.parties)
    (hr : LateReady H x.place.val (2960, 1312)) (w share : Vals) {p a : Slice field.Fp} {u b : Slice field.Fq}
    (hp : Check.Tab IsP p.val (2944 + 16) fun k => (reshareHeld H.l.task H.l.party (reshareKeep H.l.task H.l.party H.own w share) k).1)
    (hu : Check.Tab IsQ u.val (1280 + 32) fun k => (reshareHeld H.l.task H.l.party (reshareKeep H.l.task H.l.party H.own w share) k).2)
    (ha : Check.Tab IsP a.val 2960 fun k => (resharePart H.l.task H.l.party H.own k).1)
    (hb' : Check.Tab IsQ b.val 1312 fun k => (resharePart H.l.task H.l.party H.own k).2) :
    ∃ g1 g2 e, resharing.given field.Fp.Insts.Moulin_majority_fullFieldScalar x p a = .ok g1 ∧
      resharing.given field.Fq.Insts.Moulin_majority_fullFieldScalar x u b = .ok g2 ∧ moved.entry x g1 g2 = .ok e ∧
      bytes (show alloc.vec.Vec U8 from e).val = MoulinMajority.pack [(false, 2960), (true, 1312)]
           ((sumSent H.l.task H.l.party).body (reshareKeep H.l.task H.l.party H.own w share)).sum := by
  obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 (show (allParties H.l.task)[x.place.val]? = _ from hx.place)
  obtain ⟨g1, e1, l1, k1, v1⟩ := spec_imp_exists (reshare_given_spec fpLaws ok hnp hs x hx.group hl p a
    (Check.tab_map hp).1 (Check.tab_map ha).1)
  obtain ⟨g2, e2, l2, k2, v2⟩ := spec_imp_exists (reshare_given_spec fqLaws ok hnp hs x hx.group hl u b
    (Check.tab_map hu).1 (Check.tab_map hb').1)
  rw [hp.1, ha.1, show min (2944 + 16) 2960 = 2960 from rfl] at l1 v1
  rw [hu.1, hb'.1, show min (1280 + 32) 1312 = 1312 from rfl] at l2 v2
  have pp := late_padsBy_p ok hx hb hn ht hnp hs hi (n := (2960, 1312)) (by norm_num) hr
  have pq := late_padsBy_q ok hx hb hn ht hnp hs hi (n := (2960, 1312)) (by norm_num) hr
  obtain ⟨e, e3, he⟩ := spec_imp_exists (entry_spec x g1 g2 _ _ (by rw [l1]; exact pp) (by rw [l2]; exact pq) k1 k2
    (by rw [l1]; norm_num) (by rw [l2]; norm_num))
  refine ⟨g1, g2, e, e1, e2, e3, ?_⟩
  obtain ⟨w1, w2⟩ := old_weight ht hx.place hi
  obtain ⟨-, -, -, epad⟩ := reshareKeep_old hk hi H.own w share
  rw [he, Check.pack_pq, Bits.pack_one, Bits.pack_one, show width false = 44 from rfl, show width true = 23 from rfl,
    padVals, padVals, l1, l2]
  simp only [Bits.wordsOf, Bool.false_eq_true, if_false, if_true, sumSent, if_pos hi, epad]
  refine congrArg₂ (· ++ ·) (congrArg _ (List.map_congr_left fun k hk => congrArg ZMod.val ?_))
    (congrArg _ (List.map_congr_left fun k hk => congrArg ZMod.val ?_))
  · have hk' := List.mem_range.1 hk
    have := v1 k hk'
    rw [w1, valAt_tab (val := fpLaws.val) hp hk', valAt_tab (val := fpLaws.val) ha hk', valAt] at this
    rw [this]
    simp only [cut, if_pos hk', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.fst_sub, Prod.fst_mul]
    ring
  · have hk' := List.mem_range.1 hk
    have := v2 k hk'
    rw [w2, valAt_tab (val := fqLaws.val) hu hk', valAt_tab (val := fqLaws.val) hb' hk', valAt] at this
    rw [this]
    simp only [cut, if_pos hk', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_add, Prod.snd_sub, Prod.snd_mul]
    ring

omit X in
theorem reshare_coins {t : MoulinMajority.Task G} {i : Party G} (hk : t = .reshare S key ρ) (hi : i ∈ t.parties) (o : PartyState G) (w share : Vals)
    {plain : alloc.vec.Vec field.Fp} {plainQ : alloc.vec.Vec field.Fq}
    (hp : Check.Tab IsP plain.val 32 fun k => (t.plan.points t i o false k).1)
    (hq : Check.Tab IsQ plainQ.val 64 fun k => (t.plan.points t i o false k).2) :
    ∃ s1 v1 s2 v2 c, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp) plain
        { «end» := 16#usize } = .ok s1 ∧
      wire.write_values field.Fp.Insts.Moulin_majority_fullFieldScalar s1 = .ok v1 ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fq) plainQ
        { «end» := 32#usize } = .ok s2 ∧
      wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar s2 = .ok v2 ∧
      secret.SecretVec.extend_from_slice U8.Insts.ZeroizeDefaultIsZeroes v1 (alloc.vec.Vec.deref v2) = .ok c ∧
      bytes (show alloc.vec.Vec U8 from c).val =
           MoulinMajority.pack [(false, 16), (true, 32)] (((coinSent t i).body (reshareKeep t i o w share)).entry i) := by
  have d4 : (16#usize).val = 16 := by simp
  have d8 : (32#usize).val = 32 := by simp
  have lp := hp.1
  have lq := hq.1
  obtain ⟨s1, e1, h1⟩ := spec_imp_exists (show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fp) plain
      { «end» := 16#usize } ⦃ s => s.val = plain.val.take 16 ⦄ by
    step as ⟨s, hs, hs'⟩
    simp [hs, d4, List.slice])
  obtain ⟨s2, e2, h2⟩ := spec_imp_exists (show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fq) plainQ
      { «end» := 32#usize } ⦃ s => s.val = plainQ.val.take 32 ⦄ by
    step as ⟨s, hs, hs'⟩
    simp [hs, d8, List.slice])
  obtain ⟨v1, e3, h3⟩ := spec_imp_exists (Check.write_p (s := s1) (h1 ▸ hp.take (by norm_num : 16 ≤ 32)) (by norm_num))
  obtain ⟨v2, e4, h4⟩ := spec_imp_exists (Check.write_q (s := s2) (h2 ▸ hq.take (by norm_num : 32 ≤ 64)) (by norm_num))
  have ed : (alloc.vec.Vec.deref v2).val = v2.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨c, e5, h5⟩ := spec_imp_exists (reshare_secret_extend U8.Insts.ZeroizeDefaultIsZeroes (fun _ => rfl) v1
    (alloc.vec.Vec.deref v2) (by
      rw [ed, Check.length_of_pack h3, Check.length_of_pack h4]; simp [Form.size, width]; scalar_tac))
  refine ⟨s1, v1, s2, v2, c, e1, e3, e2, e4, e5, ?_⟩
  obtain ⟨-, -, er, -⟩ := reshareKeep_old hk hi o w share
  rw [h5, bytes_append, ed, h3, h4, Check.pack_p, Check.pack_q, ← Check.pack_pq]
  simp only [coinSent, if_pos hi, er]
  exact (Byte.pack_cut [(false, 16), (true, 32)] _).symm
end Refine.MoulinMajorityFull
