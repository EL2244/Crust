import Refine.MoulinMajorityFull.Proof.LinkFormGives
import Refine.MoulinMajorityFull.Proof.LinkKeys
import Refine.MoulinMajorityFull.Proof.LinkRoute
open Common _root_.Rust MoulinMajority
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable {G : Setup}

theorem Here.tag_gives (X : Tables) (H : Here G) (o : Party G) (w : String) (i j : Party G) (x : Bytes) :
    Yields X (H.tag o w i j x) ((X.prfOf (H.keys o) "echo" (H.l.tagged w i j x)).read 0 32) :=
  gives_map X (gives_fn X _) _

variable [X : MoulinMajority.Rust.Ext]

omit X in
theorem range_parties {t : MoulinMajority.Task G} (ht : t.Ok) {a b : ℕ} (hab : a ≤ b) (hb' : b ≤ (allParties t).length) {p : ℕ}
    (hp : p < (allParties t).length) (d : Party G) :
    (LinkMath.othersUpTo a (b - a) p).map (fun q => placeParty t q d) = (((allParties t).drop a).take (b - a)).erase (allParties t)[p] := by
  have hL := allParties_nodup ht
  have hb : ∀ q ∈ List.range' a (b - a), q < (allParties t).length := by
    intro q hq; rw [List.mem_range'_1] at hq; omega
  have hnd : (List.range' a (b - a)).Nodup := List.nodup_range'
  have e0 : LinkMath.othersUpTo a (b - a) p = (List.range' a (b - a)).erase p := by
    rw [LinkMath.othersUpTo, hnd.erase_eq_filter]
    exact List.filter_congr fun x _ => by by_cases h : x = p <;> simp [h]
  apply List.map_injective_iff.2 (Option.some_injective _)
  rw [List.map_map, List.map_erase (Option.some_injective _), ← range_map_getElem _ hab hb']
  refine Eq.trans ?_ ((map_getElem_erase hL hb hp).trans (by congr 1; exact congrArg _ (congrArg _ (Subsingleton.elim _ _))))
  rw [← e0]
  refine List.map_congr_left fun q hq => ?_
  rw [LinkMath.mem_othersUpTo] at hq
  have : q < (allParties t).length := by omega
  simp [placeParty_eq _ this, List.getElem?_eq_getElem this]
omit X in
theorem testers_parties {t : MoulinMajority.Task G} (ht : t.Ok) (s : quorum.Side) {p : ℕ} (hp : p < (allParties t).length) (d : Party G) :
    (LinkMath.othersUpTo (placesOf t s).1 ((placesOf t s).2 - (placesOf t s).1) p).map (fun q => placeParty t q d) =
      (sideParties t s).erase (allParties t)[p] :=
  (range_parties ht (placesOf_le t s) (placesOf_le_length t s) hp d).trans (by rw [← placesOf_parties]; rfl)
omit X in
theorem takers_parties {t : MoulinMajority.Task G} (ht : t.Ok) (s : quorum.Side) {p : ℕ} (hp : p < (allParties t).length) (d : Party G) :
    (LinkMath.othersUpTo (targetOf t s).1 ((targetOf t s).2 - (targetOf t s).1) p).map (fun q => placeParty t q d) =
      (targetParties t s).erase (allParties t)[p] :=
  (range_parties ht (targetOf_le t s).1 (targetOf_le t s).2 hp d).trans (by rw [targetOf_parties])

open Refine.MoulinMajorityFull.Code (secret_extend_spec) in
theorem tags_loop1_spec (self : link.Link) (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum) (me : Usize)
    (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8))) (a2 a3 : Array U8 64#usize) (i : Usize)
    (s s1 : secret.Secret (alloc.vec.Vec U8)) (i1 i2 : U64) (o) (c : wire.Field) (nm : wire.Name) (entry : Slice U8)
    (testers : alloc.vec.Vec Usize) (tags : secret.Secret (alloc.vec.Vec U8)) (T : Usize → Bytes)
    (hT : ∀ j ∈ testers.val, link.Link.tag (⟨l, a, me, a1, a2, a3, i, s, s1, i1, i2, o⟩ : link.Link) nm (alloc.vec.Vec.deref c.named) self.place j entry
      ⦃ r => bytes r.val = T j ⦄)
    (hbound : (show alloc.vec.Vec U8 from tags).val.length + 32 * testers.val.length ≤ Usize.max) :
    link.Link.tags_out_loop1 self l a me a1 a2 a3 i s s1 i1 i2 o c nm entry testers tags 0#usize ⦃ r =>
      bytes (show alloc.vec.Vec U8 from r).val = bytes (show alloc.vec.Vec U8 from tags).val ++ (testers.val.map T).flatten ⦄ := by
  unfold link.Link.tags_out_loop1
  refine loop.spec_decr_nat (fun x => testers.val.length - x.2.val)
    (fun x => x.2.val ≤ testers.val.length ∧ (show alloc.vec.Vec U8 from x.1).val.length =
      (show alloc.vec.Vec U8 from tags).val.length + 32 * x.2.val ∧
      bytes (show alloc.vec.Vec U8 from x.1).val = bytes (show alloc.vec.Vec U8 from tags).val ++ ((testers.val.take x.2.val).map T).flatten)
    _ _ _ ?_ ⟨by simp, by simp, by simp⟩
  rintro ⟨tg, k⟩ ⟨a1', a2', a3'⟩
  unfold link.Link.tags_out_loop1.body
  dsimp only at *
  by_cases hk : k.val < testers.val.length
  · rw [if_pos (by scalar_tac)]
    step as ⟨j, hj⟩
    refine spec_bind (hT j (by rw [hj]; simp)) fun a4 ha4 => ?_
    simp only [Std.lift, Array.to_slice, bind_tc_ok]
    refine spec_bind (secret_extend_spec tg _ (by simp; omega)) fun tg' htg => ?_
    have htl : (show alloc.vec.Vec U8 from tg').val.length = (show alloc.vec.Vec U8 from tg).val.length + 32 := by
      rw [htg]; simp
    dsimp only at htl a2' ⊢
    step*
    refine ⟨by omega, by omega, ?_, by omega⟩
    rw [htg, k1_post, List.take_succ_eq_append_getElem hk]
    simp only [bytes] at a3' ha4 ⊢
    simp only [List.map_append, a3', List.flatten_append, List.append_assoc, ← hj]
    simpa using ha4
  · rw [if_neg (by scalar_tac)]
    simp only [spec_ok]
    rw [a3', List.take_of_length_le (by omega)]

open Refine.MoulinMajorityFull.Code (secret_extend_spec) in
theorem tags_loop0_spec (self : link.Link) (l : link.line.Line) (a : alloc.sync.Arc quorum.Quorum) (me : Usize)
    (a1 : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8))) (a2 a3 : Array U8 64#usize) (i : Usize)
    (s s1 : secret.Secret (alloc.vec.Vec U8)) (i1 i2 : U64) (o) (c : wire.Field) (nm : wire.Name) (testers : alloc.vec.Vec Usize)
    (rows : secret.Secret (alloc.vec.Vec U8)) (each : Usize) (tags : secret.Secret (alloc.vec.Vec U8)) (T : Usize → Bytes)
    (hrows : ∀ j ∈ testers.val, each.val * j.val + each.val ≤ (show alloc.vec.Vec U8 from rows).val.length)
    (hT : ∀ j ∈ testers.val, ∀ xs : Slice U8, xs.val = ((show alloc.vec.Vec U8 from rows).val.drop (each.val * j.val)).take each.val →
      link.Link.tag (⟨l, a, me, a1, a2, a3, i, s, s1, i1, i2, o⟩ : link.Link) nm (alloc.vec.Vec.deref c.named) self.place j xs ⦃ r => bytes r.val = T j ⦄)
    (hbound : (show alloc.vec.Vec U8 from tags).val.length + 32 * testers.val.length ≤ Usize.max) :
    link.Link.tags_out_loop0 self l a me a1 a2 a3 i s s1 i1 i2 o c nm testers tags 0#usize rows each ⦃ r =>
      bytes (show alloc.vec.Vec U8 from r).val = bytes (show alloc.vec.Vec U8 from tags).val ++ (testers.val.map T).flatten ⦄ := by
  unfold link.Link.tags_out_loop0
  refine loop.spec_decr_nat (fun x => testers.val.length - x.2.val)
    (fun x => x.2.val ≤ testers.val.length ∧ (show alloc.vec.Vec U8 from x.1).val.length =
      (show alloc.vec.Vec U8 from tags).val.length + 32 * x.2.val ∧
      bytes (show alloc.vec.Vec U8 from x.1).val = bytes (show alloc.vec.Vec U8 from tags).val ++ ((testers.val.take x.2.val).map T).flatten)
    _ _ _ ?_ ⟨by simp, by simp, by simp⟩
  rintro ⟨tg, k⟩ ⟨a1', a2', a3'⟩
  unfold link.Link.tags_out_loop0.body
  dsimp only at *
  by_cases hk : k.val < testers.val.length
  · rw [if_pos (by scalar_tac)]
    step as ⟨j, hj⟩
    have hjm : j ∈ testers.val := by rw [hj]; simp
    have hr := hrows j hjm
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step as ⟨i4, hi4⟩
    step as ⟨s2, hs2, _⟩
    refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _ (by simp [hs2, hi4]; omega)) fun s3 ⟨hs3, _⟩ => ?_
    refine spec_bind (hT j hjm s3 (by rw [hs3, hs2, hi4]; simp [List.slice])) fun a4 ha4 => ?_
    simp only [Std.lift, Array.to_slice, bind_tc_ok]
    refine spec_bind (secret_extend_spec tg _ (by simp; omega)) fun tg' htg => ?_
    have htl : (show alloc.vec.Vec U8 from tg').val.length = (show alloc.vec.Vec U8 from tg).val.length + 32 := by
      rw [htg]; simp
    dsimp only at htl a2' ⊢
    step*
    refine ⟨by omega, by omega, ?_, by omega⟩
    rw [htg, k1_post, List.take_succ_eq_append_getElem hk]
    simp only [bytes] at a3' ha4 ⊢
    simp only [List.map_append, a3', List.flatten_append, List.append_assoc, ← hj]
    simpa using ha4
  · rw [if_neg (by scalar_tac)]
    simp only [spec_ok]
    rw [a3', List.take_of_length_le (by omega)]

theorem Link.tags_out_spec (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (hb : H.bare = false)
    {c : wire.Field} {f : MoulinMajority.Field G} {kept : Bool} (hf : FieldIs H.l.task H.l.n kept c f) (hsend : H.l.party ∈ f.senders H.l.task)
    {w : wire.Name} (hw : tagNameOf (routeOf c) = some w) (e : alloc.vec.Vec U8) (y : Party G → Bytes)
    (h32 : 32 * (allParties H.l.task).length ≤ Usize.max) (hy : (routeOf c matches .Echo _) → ∀ j, y j = bytes e.val)
    (hrow : (routeOf c matches .Spread _) → SpreadRows c x.quorum.val e H.l.task y)
    (hn : f.targets H.l.task H.l.party ≠ [] → H.l.n ≠ 0) (hkeys : ∀ j ∈ f.targets H.l.task H.l.party, (H.keys j).length = 64)
    (hm : bytes c.named.val = H.l.picks) (hml : H.l.picks.length ≤ 8192) :
    x.tags_out c w (alloc.vec.Vec.deref e) ⦃ r => Yields X.toTables
      (List.flatten <$> (f.targets H.l.task H.l.party).mapM fun j => H.tag j (nameOf w) H.l.party j (y j)) (bytes r.val) ⦄ := by
  obtain ⟨hp, hps⟩ := place_of hx
  have hc := hx.group
  have fits : LinkFits H.l.task := ⟨ok, ht, hnp, hs⟩
  have hbb : ¬ H.bare := by simp [hb]
  have hro : routeOf c = .Echo w ∨ routeOf c = .Spread w := by
    cases h : routeOf c <;> simp_all [tagNameOf]
  have hto : f.targets H.l.task H.l.party = (targetParties H.l.task c.to).erase H.l.party := by
    rcases hro with e | e
    · obtain ⟨_, _, _, _, _, rfl⟩ := hf.of_echo e
      rw [hf.2.2.2.2.2.2.1]; rfl
    · obtain ⟨_, _, rfl⟩ := hf.of_spread e
      rw [targetParties_zero hf.2.2.2.2.2.2.2.2, hf.2.2.2.2.2.2.1]; rfl
  have hm' : bytes (alloc.vec.Vec.deref c.named).val = H.l.picks := by simpa [alloc.vec.Vec.deref] using hm
  unfold link.Link.tags_out link.Link.testers
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, LawfulMonad.bind_assoc]
  refine spec_bind (Loops.takers_spec' hc hs c) fun rg hrg => ?_
  rw [Loops.takersOf_other (by rcases hro with e | e <;> rw [e] <;> nofun)] at hrg
  refine spec_bind (link.others_spec rg x.place (by rw [hrg.1, hrg.2]; exact (targetOf_le _ _).1)) fun testers htest => ?_
  rw [hrg.1, hrg.2] at htest
  have hseats : testers.val.map (fun j => placeParty H.l.task j.val H.l.party) = f.targets H.l.task H.l.party := by
    have e := takers_parties ht c.to hp H.l.party
    rw [hps] at e
    rw [hto, ← e, ← htest, List.map_map]; rfl
  have htl : testers.val.length ≤ (allParties H.l.task).length := by
    have := congrArg List.length hseats
    rw [List.length_map] at this
    rw [this, hto]
    have := targetOf_le H.l.task c.to
    exact List.length_erase_le.trans (by rw [targetParties_length]; omega)
  have hmem : ∀ j ∈ testers.val, j.val < (allParties H.l.task).length ∧ j.val ≠ x.place.val ∧
      placeParty H.l.task j.val H.l.party ∈ f.targets H.l.task H.l.party := by
    intro j hj
    have hj' : j.val ∈ LinkMath.othersUpTo (targetOf H.l.task c.to).1 ((targetOf H.l.task c.to).2 - (targetOf H.l.task c.to).1) x.place.val :=
      htest ▸ List.mem_map_of_mem hj
    rw [LinkMath.mem_othersUpTo] at hj'
    have := targetOf_le H.l.task c.to
    refine ⟨by omega, hj'.2.2, ?_⟩
    rw [← hseats]; exact List.mem_map_of_mem hj
  have hb32 : wire.TAG.val * testers.len.val ≤ Usize.max := by
    simp only [wire.TAG, alloc.vec.Vec.len_val]; scalar_tac
  step as ⟨i1, hi1⟩
  refine spec_bind (by simp [secret.Secret.new] : secret.Secret.new (moulin_majority_full.alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe U8.Insts.ZeroizeDefaultIsZeroes)
    (alloc.vec.Vec.with_capacity U8 i1) ⦃ r => r = alloc.vec.Vec.with_capacity U8 i1 ⦄) fun tags htags => ?_
  subst htags
  refine spec_bind (field_route_spec c) fun r hr => ?_
  subst hr
  have hg := gives_map X.toTables (gives_mapM X.toTables (f.targets H.l.task H.l.party) fun j _ =>
    Here.tag_gives X.toTables H j (nameOf w) H.l.party j (y j)) List.flatten
  rcases hro with hro | hro
  ·
    have hye := hy (by rw [hro])
    simp only [hro, link.is_spread, bind_tc_ok, Bool.false_eq_true, if_false]
    refine spec_mono (tags_loop1_spec x x.line x.quorum x.place x.keys x.rid x.digest x.round x.run_keys x.seeds x.mode x.passed
      x.deals c w (alloc.vec.Vec.deref e) testers (alloc.vec.Vec.with_capacity U8 i1)
      (fun j => (X.prfOf (H.keys (placeParty H.l.task j.val H.l.party)) "echo"
        (H.l.tagged (nameOf w) H.l.party (placeParty H.l.task j.val H.l.party) (bytes e.val))).read 0 32) (fun j hj => ?_) ?_) fun r hr => ?_
    · obtain ⟨hj1, hj2, hj3⟩ := hmem j hj
      refine spec_mono (link.Link.tag_spec fits hx hbb (hn (List.ne_nil_of_mem hj3)) w _ hm' hml x.place j (alloc.vec.Vec.deref e) hp hj1
        (Ne.symm hj2) (by simpa using hkeys _ hj3)) fun a4 ha4 => ?_
      simpa [placeParty_eq _ hp, hps, alloc.vec.Vec.deref] using ha4
    · simp [alloc.vec.Vec.with_capacity]
      omega
    · have hv : (f.targets H.l.task H.l.party).map (fun j => (X.prfOf (H.keys j) "echo"
            (H.l.tagged (nameOf w) H.l.party j (y j))).read 0 32) =
          testers.val.map (fun j => (X.prfOf (H.keys (placeParty H.l.task j.val H.l.party)) "echo"
            (H.l.tagged (nameOf w) H.l.party (placeParty H.l.task j.val H.l.party) (bytes e.val))).read 0 32) := by
        rw [← hseats, List.map_map]; simp [Function.comp_def, hye]
      have hr' : bytes (show alloc.vec.Vec U8 from r).val = (testers.val.map (fun j => (X.prfOf (H.keys (placeParty H.l.task j.val H.l.party)) "echo"
            (H.l.tagged (nameOf w) H.l.party (placeParty H.l.task j.val H.l.party) (bytes e.val))).read 0 32)).flatten := by
        rw [hr]; simp [alloc.vec.Vec.with_capacity, bytes]
      rw [hr', ← hv]
      exact hg
  ·
    obtain ⟨v, e', rows, hv, he', hrs, hrl, hblk⟩ := hrow (by rw [hro])
    simp only [hro, link.is_spread, if_true, bind_tc_ok, hrs, hv, he']
    obtain ⟨w', x', rfl⟩ := hf.of_spread hro
    have hold : ∀ j ∈ testers.val, j.val < H.l.task.partyList.length ∧ placeParty H.l.task j.val H.l.party ∈ H.l.task.partyList := by
      intro j hj
      obtain ⟨hj1, -, hj3⟩ := hmem j hj
      have hin : placeParty H.l.task j.val H.l.party ∈ H.l.task.partyList := List.mem_of_mem_erase hj3
      refine ⟨?_, hin⟩
      by_contra hge
      rw [placeParty_eq _ hj1] at hin
      have e1 : (allParties H.l.task)[j.val] = H.l.task.receiverList[j.val - H.l.task.partyList.length]'(by simp [allParties] at hj1; omega) := by
        simp only [allParties]; rw [List.getElem_append_right (by omega)]
      rw [e1] at hin
      exact olds_news_disjoint ht hin (List.getElem_mem _)
    have hnd := allParties_nodup ht
    let T : Usize → Bytes := fun j => (X.prfOf (H.keys (placeParty H.l.task j.val H.l.party)) "echo"
      (H.l.tagged (nameOf w) H.l.party (placeParty H.l.task j.val H.l.party) (y (placeParty H.l.task j.val H.l.party)))).read 0 32
    refine spec_mono (tags_loop0_spec x x.line x.quorum x.place x.keys x.rid x.digest x.round x.run_keys x.seeds x.mode x.passed
      x.deals c w testers rows e' (alloc.vec.Vec.with_capacity U8 i1) T (fun j hj => ?_) (fun j hj xs hxs => ?_) ?_) fun r hr => ?_
    · have := (hold j hj).1
      have hl' : (show alloc.vec.Vec U8 from rows).val.length = e'.val * H.l.task.partyList.length := by simpa [bytes] using hrl
      rw [hl']
      calc e'.val * j.val + e'.val = e'.val * (j.val + 1) := by ring
        _ ≤ e'.val * H.l.task.partyList.length := Nat.mul_le_mul_left _ this
    · obtain ⟨hj1, hj2, hj3⟩ := hmem j hj
      refine spec_mono (link.Link.tag_spec fits hx hbb (hn (List.ne_nil_of_mem hj3)) w _ hm' hml x.place j xs hp hj1
        (Ne.symm hj2) (by simpa using hkeys _ hj3)) fun a4 ha4 => ?_
      have hidx : placeOfParty H.l.task (placeParty H.l.task j.val H.l.party) = j.val := by
        rw [placeParty_eq _ hj1, placeOfParty]; exact List.Nodup.idxOf_getElem hnd _ _
      have hy' := hblk _ (hold j hj).2
      rw [hidx] at hy'
      have hx : bytes xs.val = y (placeParty H.l.task j.val H.l.party) := by
        rw [← hy', hxs]; simp [blockAt, bytes, List.map_take, List.map_drop]
      simpa [T, placeParty_eq _ hp, hps, hx] using ha4
    · simp [alloc.vec.Vec.with_capacity]
      omega
    · have hv' : (Field.targets H.l.task H.l.party (Field.batched w' x')).map (fun j => (X.prfOf (H.keys j) "echo"
            (H.l.tagged (nameOf w) H.l.party j (y j))).read 0 32) = testers.val.map T := by
        rw [← hseats, List.map_map]; rfl
      have hr' : bytes (show alloc.vec.Vec U8 from r).val = (testers.val.map T).flatten := by
        rw [hr]; simp [alloc.vec.Vec.with_capacity, bytes]
      rw [hr', ← hv']
      exact hg
end Refine.MoulinMajorityFull
