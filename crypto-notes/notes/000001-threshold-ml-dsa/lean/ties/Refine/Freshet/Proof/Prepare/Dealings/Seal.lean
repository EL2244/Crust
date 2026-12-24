import Refine.Freshet.Proof.Prepare.Dealings.Serve
import Refine.Freshet.Proof.Prepare.Dealings.Take
/-! # Round 3, second half: seal -/
noncomputable section
namespace Refine.Freshet.Prepare.Dealings
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open ControlFlow
open Refine.Nilas (label branch_ok branch_err residual_eq)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves A32 A64 vidx sidx srange sto sfrom vrange vmut' vget vempty vpush
  get_last vfill zmut zref znew aext dext bytes_zeros' less times yes no party_loop upto_succ one_yes one_no mem_upto upto_get
  upto_ext owned_get small_cast8 bytes_cut bytes_get nats_get set_get! take_succ! idx_get not_mem_take get_mem byte_one)
open Refine.RangeKeys.Spec (Vals cut zeros pack packedLen subVals)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem count_to_spec (n : Usize) (h : n.val ≤ 128) : party.count_to n ⦃ r => nats r.val = List.range' 1 n.val ⦄ := by
  have big := usize_big
  unfold party.count_to party.count_to_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => nats v.val = List.range' 1 k) _ 0#usize n _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have lv : v.val.length = i.val := by simpa using congrArg List.length hv
    have hc := RangeKeys.small_cast32 i (by omega)
    unfold party.count_to_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    apply spec_bind (vpush v a (by omega))
    rintro v1 ⟨b1, -⟩
    exact (spec_ok _).2 ⟨_, rfl, by rw [b1, nats_append, hv, upto_succ, ← hc, ← ha]; rfl⟩
  · intro it it' v e hv
    unfold party.count_to_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem rowsAt_all (rows : List Vals) : rowsAt rows (List.range' 1 rows.length) = rows := (upto_ext rfl fun _ _ _ => rfl).symm

theorem seal_loop1_spec (lives : alloc.vec.Vec U8) (P : alloc.vec.Vec Usize) (v : alloc.vec.Vec A64) {n : ℕ} (hn : n ≤ 128)
    (hl : lives.val.length = 64 * n) (hP : nats P.val ⊆ List.range' 1 n) (hv : v.val = .replicate n (Array.repeat 64#usize 0#u8)) :
    party.Drawn.seal_loop1 ⟨0#usize, P.len⟩ lives P v ⦃ r => arrays r.val =
      (List.range' 1 n).map fun l => if l ∈ nats P.val then cut (bytes lives.val) (64 * (l - 1)) 64 else zeros 64 ⦄ := by
  have big := usize_big
  unfold party.Drawn.seal_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec A64) => arrays r.val = (List.range' 1 n).map fun l =>
    if l ∈ (nats P.val).take k then cut (bytes lives.val) (64 * (l - 1)) 64 else zeros 64) _ 0#usize P.len _ (by simp) ?_ ?_ ?_
  · simp [hv, arrays, bytes, zeros]
  · intro j it it' r hj e hr
    have hj' : j.val < P.val.length := by simpa using hj
    have jQ : j.val < (nats P.val).length := by simpa using hj
    have lr : r.val.length = n := by simpa using congrArg List.length hr
    obtain ⟨m1, m2⟩ := mem_upto.1 (hP (get_mem jQ))
    have em := nats_get P.val j.val
    generalize hm : (nats P.val)[j.val]! = m at m1 m2 em
    obtain ⟨p, ep, hp⟩ := less P.val[j.val]! (k := m - 1) (by omega)
    obtain ⟨a, ea, ha⟩ := times 64#usize 64 p (by omega)
    unfold party.Drawn.seal_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget P (i := j) rfl hj', ep, ea, vput r hp (by omega)]
    apply spec_bind (RangeKeys.digest_from_spec _ a (by rw [deref_val]; omega))
    intro d hd
    refine (spec_ok _).2 ⟨_, rfl, upto_ext (by simp [lr]) fun l l1 l2 => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, arrays, List.map_set, ← arrays, set_get! _ _ _ (by simp; omega), take_succ! _ jQ, hm, hr,
      upto_get _ l1 l2, hd, deref_val, ha, hp]
    by_cases c : l = m
    · simp [c]
    · simp [c, show l - 1 ≠ m - 1 by omega]
  · intro it it' r e hr
    unfold party.Drawn.seal_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hr⟩

theorem deal_label : bytes deal.DEAL.to_slice.val = label "freshet/deal" := by
  rw [to_slice_val]; unfold deal.DEAL; decide
theorem vclone32 (v : alloc.vec.Vec U32) : (core.clone.CloneallocvecVec core.clone.CloneU32).clone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
/-- A list of n copies, as a value. -/
theorem filled {T : Type} (inst : core.clone.Clone T) (x : T) (n : Usize) (h : inst.clone x = ok x) :
    ∃ v, alloc.vec.from_elem inst x n = ok v ∧ v.val = List.replicate n.val x := spec_imp_exists (vfill inst x n h)
theorem sign_deal [X : Ext] (hX : Runs X O) (k : nilas.certificate.Identity) (hk : k.set = .MlDsa87) (d : A64) (rnd : A32) :
    nilas.certificate.Identity.sign k deal.DEAL.to_slice d.to_slice rnd ⦃ r =>
      let s := O.sign 87 (bytes k.secret.val) (Nilas.formatted (label "freshet/deal") (bytes d.val)) (Rust.fixed 32 rnd.val)
      match r with
      | .Ok σ => s = some (bytes σ.val) ∧ σ.val.length ≤ 4627
      | .Err _ => s = none ⦄ := by
  refine spec_mono (Refine.Nilas.identity_sign_spec hX.range.nilas k _ _ rnd (by rw [deal_label]; decide)) fun r hr => ?_
  rw [if_pos (by rw [RangeKeys.alen]; decide), deal_label, to_slice_val, hk,
    show Refine.Nilas.setNo .MlDsa87 = 87 from rfl] at hr
  dsimp only
  generalize h : O.sign 87 _ _ _ = o at hr ⊢
  rcases o with _ | σ <;> rcases r with v | k
  · exact absurd hr id
  · rfl
  · have := hX.range.made _ _ _ _ σ h
    exact ⟨by rw [show bytes v.val = σ from hr], by rwa [← show bytes v.val = σ from hr, bytes_length] at this⟩
  · exact absurd hr id

/-- What a dealer holds after its own dealing. -/
theorem held_own {s : Session} {k : ℕ} (hk : k < g.s.n) {a b : Vals} {c d e : Bytes} {out : List Bytes} {rows : List Vals}
    (ha : a.length = s.shape.low g) (hb : b.length = s.shape.high g) (hc : c.length = 64 * s.shape.keyLots)
    (ho : out.length = g.s.n) (hr : Sized rows (g.s.f + 1) (36 * s.shape.views)) :
    Held.Ok g ⟨(List.replicate g.s.n []).set k a, (List.replicate g.s.n []).set k b, (List.replicate g.s.n []).set k c,
      (List.replicate g.s.n (zeros 64)).set k d, ⟨s.me, out, .replicate g.s.n (zeros 98), .replicate g.s.n false⟩,
      (List.replicate g.s.n (zeros 98)).set k e, rows⟩ s := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, ⟨rfl, ho, by simp, by simp⟩, hr, fun i => ?_⟩
  dsimp only
  rw [set_get! _ _ _ (by simpa), set_get! _ _ _ (by simpa), set_get! _ _ _ (by simpa)]
  split
  · exact fun _ => ⟨ha, hb, hc⟩
  · refine fun c => (c ?_).elim
    by_cases h : i < g.s.n
    · simp [h]
    · rw [getElem!_neg _ _ (by simpa using h)]; rfl

theorem seal_spec [X : Ext] (U : On X O grp g) (x : party.Drawn) (hx : Own g x.joined.session.group (DrawnGood g x)) :
    party.Drawn.«seal» x grp ⦃ r =>
      Gives id (fun y => (dealtOf y.1, dealOf y.2)) (fun y => DealtGood g y.1) r ((drawnOf x).«seal» O g) ⦄ := by
  have hs := U.group.setting.ok
  have s2 := hs.2
  have hn := U.group.setting.n
  have big := usize_big
  generalize hS : Drawn.«seal» O g _ = S
  unfold Drawn.«seal» at hS
  dsimp +instances only at hS
  unfold party.Drawn.«seal»
  apply spec_bind (session_on U.group U.fit x.joined.session)
  rintro (u | e) hr
  swap
  · simp only [branch_err, bind_tc_ok, residual_eq]
    refine (spec_ok _).2 ?_
    rw [← hS, show Session.on g (drawnOf x).joined.session = _ from hr]; rfl
  rw [show Session.on g (drawnOf x).joined.session = _ from hr.1] at hS
  have good := hx hr.2
  obtain ⟨⟨⟨⟨hm, hf⟩, j1, j2, j3, j4⟩, hP, ⟨-, -, k3, -⟩, hrnd, hd⟩, red⟩ := id good
  simp only [drawnOf, joinedOf, sessionOf, keysOf, bytes_length, RangeKeys.arrays_length] at hm hf j1 j2 hP k3 hrnd hd
  obtain ⟨m1, m2⟩ := mem_parties.1 hm
  obtain ⟨-, y0, -, -, -, -, -, y1, -⟩ := hf.sizes hs
  obtain ⟨z0, -⟩ := Group.sizes hs
  have z1 := hs.sizes.2.1
  have z2 : packedLen g.scores ≤ 4000 := by unfold packedLen; omega
  have cm := small_cast8 x.joined.session.me (by omega)
  have ld : x.dealing.digests.val.length = 64 * (shapeOf x.joined.session.shape).keyLots := by
    rw [← bytes_length]; exact hd.2.2.1
  obtain ⟨j, ej, hj⟩ := less x.joined.session.me (k := x.joined.session.me.val - 1) (by omega)
  have hk : x.joined.session.me.val - 1 < grp.setting.n.val := by omega
  obtain ⟨v1, e1, h1⟩ := filled (core.clone.CloneArray 98#usize core.clone.CloneU8) (Array.repeat 98#usize 0#u8) grp.setting.n
    (array_clone _)
  obtain ⟨v2, e2, h2⟩ := filled core.clone.CloneBool false grp.setting.n rfl
  obtain ⟨v3, e3, h3⟩ := filled _ (alloc.vec.Vec.new U32) grp.setting.n (vclone32 _)
  obtain ⟨v4, e4, h4⟩ := filled _ (alloc.vec.Vec.new U8) grp.setting.n (vclone8 _)
  obtain ⟨v5, e5, h5⟩ := filled (core.clone.CloneArray 64#usize core.clone.CloneU8) (Array.repeat 64#usize 0#u8) grp.setting.n
    (array_clone _)
  obtain ⟨v6, e6, h6⟩ := filled core.clone.CloneU8 party.MISSING grp.setting.n rfl
  simp only [branch_ok, bind_tc_ok, lift, znew, zref, zmut, uncurry_apply_pair, ct.open_slice, ej, e1, e2, e3, e4, e5, e6,
    vput v1 hj (by simpa [h1] using hk), vput v3 hj (by simpa [h3] using hk), vput v4 hj (by simpa [h4] using hk),
    vput v5 hj (by simpa [h5] using hk), vput v6 hj (by simpa [h6] using hk)]
  apply spec_bind (label_digests_spec U.runs U.wide _)
  intro a1 ha1
  apply spec_bind (to_vec_spec _)
  intro f0 hf0
  rw [to_slice_val] at hf0
  have l0 : f0.val.length = 64 := by rw [hf0]; exact a1.property
  apply spec_bind (label_back_spec U.runs U.wide _)
  intro a2 ha2
  apply spec_bind (aext 64 f0 a2 (by omega))
  rintro f1 ⟨b1, l1⟩
  rw [hf0, ha1, ha2, deref_val, deref_val] at b1
  apply spec_bind (RangeKeys.uadd _ _ (show _ + 1 ≤ _ by omega))
  rintro e (he : _ = _ + 1)
  apply spec_bind (seal_loop0_spec U x good e (by omega) _ rfl f1 (by omega))
  rintro ⟨_, out, f2, roots, ps⟩ ⟨rfl, o1, b2, l2, o2, lr, o3⟩
  simp only [uncurry_apply_pair, vget x.keys.secrets.val hj (by omega), bind_tc_ok]
  apply spec_bind (dext f2 roots (by omega))
  rintro f3 ⟨b3, l3⟩
  apply spec_bind (close_spec U.at hf x.dealing _ _ f3 hd red (by unfold Short; omega))
  rintro f4 ⟨b4, l4⟩
  replace b4 : bytes f4.val = (drawnOf x).header O g := by rw [b4, b3, b2, b1, o2, cm]; rfl
  apply spec_bind (label_header_spec U.runs U.wide _ _ _ (by unfold Short; rw [deref_val]; omega))
  intro dg hdg
  rw [deref_val, b4, cm] at hdg
  rw [show headerDig O (drawnOf x).joined.session.sid (drawnOf x).joined.session.me _ = _ from hdg.symm] at hS
  apply spec_bind (one_time_spec U.runs _ (by rw [deref_val]; exact j2))
  rw [deref_val]
  rintro (k | e) hr
  swap
  · simp only [branch_err, bind_tc_ok, residual_eq]
    refine (spec_ok _).2 ?_
    rw [← hS, show oneTime O (drawnOf x).joined.once = _ from hr]; rfl
  obtain ⟨hr, set, lk⟩ := hr
  rw [show oneTime O (drawnOf x).joined.once = _ from hr] at hS
  dsimp +instances only [Bind.bind, Except.bind] at hS
  simp only [branch_ok, bind_tc_ok]
  apply spec_bind seal_len
  intro sl hsl
  apply spec_bind (RangeKeys.uadd sl _ (by rw [vec_len_val]; omega))
  intro room hroom
  rw [alloc.vec.Vec.reserve, if_pos (by rw [hroom, vec_len_val]; omega), bind_tc_ok]
  apply spec_bind (Refine.Nilas.public_key_spec k)
  intro pk hpk
  have lpk : pk.val.length = 2592 := by rw [← bytes_length, hpk, bytes_length, lk]
  apply spec_bind (RangeKeys.vext f4 pk (by omega))
  rintro f5 ⟨b5, l5⟩
  apply spec_bind (RangeKeys.salt_from_spec _ 0#usize (by rw [deref_val]; exact hrnd.ge))
  intro rnd hr'
  have er : Rust.fixed 32 rnd.val = fix 32 (drawnOf x).rnd := by
    rw [Rust.fixed, hr', deref_val]; exact congrArg _ (List.take_of_length_le (by simp [hrnd]))
  apply spec_bind (sign_deal U.runs k set dg rnd)
  rw [er]
  rintro (σ | e) hσ
  swap
  · rw [show O.sign _ _ _ _ = none from hσ] at hS
    exact (spec_ok _).2 hS.symm
  obtain ⟨hσ, lσ⟩ := hσ
  rw [hσ] at hS
  dsimp only at hS ⊢
  apply spec_bind (dext f5 σ (by omega))
  rintro f6 ⟨b6, l6⟩
  apply spec_bind (dext f6 _ (by omega))
  rintro f7 ⟨b7, -⟩
  rw [b6, b5, b4, hpk] at b7
  clear l0 l1 l2 l3 l4 l5 l6 lr lσ lpk lk
  apply spec_bind (low_base_spec U.group _ hm)
  rintro base ⟨q1, -, q2, q3⟩
  apply spec_bind (locks_at_spec U.wide U.group hf)
  intro at' hat
  apply spec_bind (count_to_spec _ (by rw [vec_len_val]; omega))
  intro S' hS'
  rw [vec_len_val, q3] at hS'
  have lS : S'.val.length = g.s.f + 1 := by simpa using congrArg List.length hS'
  apply spec_bind view_len
  intro w hw
  have ev : (shapeOf x.joined.session.shape).views = x.joined.session.shape.views.val := rfl
  apply spec_bind (RangeKeys.umul _ _ (by rw [hw]; omega))
  intro len hlen
  rw [hw, ← ev] at hlen
  have low : Sized (rowsOf x.dealing.low.val.val) (g.s.f + 1) ((shapeOf x.joined.session.shape).low g) := hd.1
  apply spec_bind (coefficients_spec _ _ _ at' len (by rw [deref_val]; exact red.1) (by rw [deref_val]; exact q1)
    (by rw [deref_val, deref_val]; omega) (by rw [deref_val]; omega) (by rw [deref_val]; omega) ?_)
  swap
  · rw [deref_val, deref_val, hS']
    intro i hi
    obtain ⟨i1, i2⟩ := mem_upto.1 hi
    refine ⟨i1, by have := low.1; rw [rowsOf, List.length_map] at this; omega, ?_⟩
    rw [low.2 _ (get_mem (by rw [low.1]; omega)), hat, hlen, Shape.low]; omega
  rintro rows ⟨c1, c2, c3⟩
  rw [deref_val, lS, hlen] at c2
  rw [deref_val, deref_val, deref_val, hS', ← low.1, rowsAt_all, q2, hat, hlen] at c3
  apply spec_bind (points_spec U.group x.dealing _ _ hd red hm hm)
  rintro p ⟨p1, p2, p3, p4, p5, p6⟩
  apply spec_bind (label_sieve_spec U.runs U.wide _ _ _ _)
  intro sv hsv
  rw [cm, ← arrays_at _ (by omega)] at hsv
  apply spec_bind (seal_loop1_spec x.joined.lives x.present v5 s2 j1 hP (hn ▸ h5))
  intro lives hl
  have eh : heldOf ⟨⟨v3.set j p.low⟩, ⟨v3.set j p.high⟩, v4.set j x.dealing.digests, v5.set j dg,
      ⟨x.joined.session.me, out, v1, v2⟩, ⟨v1.set j sv⟩, rows⟩ = ⟨(List.replicate g.s.n []).set j.val (fq p.low.val),
      (List.replicate g.s.n []).set j.val (fq p.high.val), (List.replicate g.s.n []).set j.val (bytes x.dealing.digests.val),
      (List.replicate g.s.n (zeros 64)).set j.val (bytes dg.val),
      ⟨x.joined.session.me.val, arrays out.val, .replicate g.s.n (zeros 98), .replicate g.s.n false⟩,
      (List.replicate g.s.n (zeros 98)).set j.val (bytes sv.val), rowsOf rows.val.val⟩ := by
    simp only [heldOf, linksOf, alloc.vec.Vec.set_val_eq, h1, h2, h3, h4, h5, hn, rowsOf, owned, arrays, List.map_set,
      List.map_replicate, bytes_zeros']
    rfl
  have nil : AllRed v3.val := fun u hu => by rw [h3] at hu; rw [List.eq_of_mem_replicate hu]; exact RangeKeys.Red.nil
  refine (spec_ok _).2 ⟨hS.symm.trans ?_, ⟨⟨hm, hf⟩, ?_, j3, j4, ?_, by simp [dealtOf, h6, hn], by simp [dealtOf, owned, h4, hn],
    ?_⟩, ?_, ?_, c1⟩
  · simp only [dealtOf, dealOf, eh, o3]
    simp only [hl, o1, b7, c3, p5, p6, hsv, hj, alloc.vec.Vec.set_val_eq, h4, h6, hn, owned,
      List.map_replicate, show ∀ (l : List U8) k c, bytes (l.set k c) = (bytes l).set k (byte c) from fun _ _ _ => List.map_set,
      show ∀ n c, bytes (List.replicate n c) = List.replicate n (byte c) from fun _ _ => List.map_replicate]
    unfold party.GOOD party.MISSING; rfl
  · simp only [dealtOf, eh]
    exact held_own (s := sessionOf x.joined.session) (by omega) ((RangeKeys.fq_length _).trans p3) ((RangeKeys.fq_length _).trans p4)
      ((bytes_length _).trans ld) (by simp [o1, Setting.parties]) c2
  · simp [dealtOf, hl]
  · simp [dealtOf, owned, h4]
  · simp only [alloc.vec.Vec.set_val_eq]; exact allRed_set nil _ p1
  · simp only [alloc.vec.Vec.set_val_eq]; exact allRed_set nil _ p2

end Refine.Freshet.Prepare.Dealings
