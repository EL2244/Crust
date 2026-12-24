import Refine.Freshet.Proof.Prepare.Dealings.Keys
/-! # Round 3, second half: parcels, roots and links -/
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

theorem serve_spec [X : Ext] (U : On X O grp g) (x : party.Drawn) (hx : DrawnGood g x) (l : Usize) (hl : l.val ∈ g.s.parties)
    (roots : alloc.vec.Vec U8) (hr : roots.val.length ≤ 2 ^ 20) : x.serve grp l roots ⦃ out roots' =>
      bytes out.val = (drawnOf x).parcel O g l.val ∧ out.val.length < 2 ^ 44 ∧
      bytes roots'.val = bytes roots.val ++ (drawnOf x).rootFor O g l.val ∧ roots'.val.length = roots.val.length + 48 ⦄ := by
  have hs := U.group.setting.ok
  have s2 := hs.2
  have big := usize_big
  obtain ⟨⟨⟨⟨hm, hf⟩, -⟩, -, ⟨-, k2, k3, k4⟩, -, hd⟩, red⟩ := hx
  dsimp only [drawnOf, joinedOf, sessionOf, keysOf] at hm hf k2 k3 k4 hd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, y1, y2, -⟩ := hf.sizes hs
  obtain ⟨m1, m2⟩ := mem_parties.1 hm
  obtain ⟨l1, l2⟩ := mem_parties.1 hl
  have cm := small_cast8 x.joined.session.me (by omega)
  have cl := small_cast8 l (by omega)
  rw [owned, List.length_map] at k2
  rw [RangeKeys.arrays_length] at k3
  obtain ⟨j, ej, hj⟩ := less l (k := l.val - 1) (by omega)
  unfold party.Drawn.serve Drawn.parcel Drawn.rootFor
  dsimp +instances only [drawnOf, joinedOf, sessionOf, keysOf]
  simp only [ej, bind_tc_ok, vget x.keys.ciphertexts hj (by omega), vget x.keys.secrets.val hj (by omega), vempty, lift, zref, znew]
  rw [owned_get, arrays_at _ (by omega), ← ite_and]
  have k5 := k4 _ (get_mem (l := owned x.keys.ciphertexts.val) (j := l.val - 1) (by rw [owned, List.length_map]; omega))
  rw [owned_get] at k5
  generalize x.keys.ciphertexts.val[l.val - 1]! = ct at k5
  generalize x.keys.secrets.val.val[l.val - 1]! = sec
  have e0 : bytes ct.val = [] ↔ ct.val = [] := by simp [bytes]
  have e1 : (l != x.joined.session.me) = true ↔ l.val ≠ x.joined.session.me.val := by scalar_tac
  split
  · rename_i c
    replace c : bytes ct.val = [] ∧ l.val ≠ x.joined.session.me.val := ⟨e0.2 (of_decide_eq_true c.1), e1.1 c.2⟩
    apply spec_bind (aext 48 roots _ (by omega))
    rintro r ⟨b1, b2⟩
    exact (spec_ok _).2 ⟨by rw [if_pos (Or.inl c.1)]; rfl, by simp, by rw [if_pos c, b1, bytes_zeros']; rfl, b2⟩
  rename_i c
  replace c : ¬ (bytes ct.val = [] ∧ l.val ≠ x.joined.session.me.val) := fun d => c ⟨decide_eq_true (e0.1 d.1), e1.2 d.2⟩
  rw [if_neg c]
  apply spec_bind (points_spec U.group x.dealing _ l hd red hm hl)
  rintro p ⟨p1, p2, p3, p4, p5, p6⟩
  apply spec_bind (label_sieve_spec U.runs U.wide _ _ _ sec)
  intro sv hsv
  apply spec_bind (leaves_spec U.at hf sv _ (by rw [deref_val]; exact p2) (by rw [deref_val]; exact p4))
  rintro lv ⟨h1, -⟩
  apply spec_bind (label_root_spec U.runs U.wide _)
  intro rt hrt
  rw [deref_val, h1, deref_val, hsv, p6, cm, cl] at hrt
  apply spec_bind (aext 48 roots _ (by omega))
  rintro r ⟨b1, b2⟩
  rw [hrt] at b1
  generalize hW : @ite Bytes (bytes ct.val = [] ∨ l.val = x.joined.session.me.val) _ _ _ = W
  refine spec_bind (Pₘ := fun out : alloc.vec.Vec U8 => bytes out.val = W ∧ out.val.length < 2 ^ 44) ?_ fun out ho => ?_
  swap
  · apply spec_bind (Refine.Nilas.vec_zeroize_spec _ _)
    intro _ _
    apply spec_bind (Refine.Nilas.vec_zeroize_spec _ _)
    intro _ _
    exact (spec_ok _).2 ⟨ho.1, ho.2, b1, b2⟩
  subst hW
  split
  swap
  · exact (spec_ok _).2 ⟨by rw [if_pos (Or.inr (not_not.1 fun d => ‹¬ _› (e1.2 d)))]; rfl, by simp⟩
  have ne := e1.1 ‹_›
  have full : bytes ct.val ≠ [] := fun d => c ⟨d, ne⟩
  rw [if_neg (not_or.2 ⟨full, ne⟩)]
  apply spec_bind (streams_spec U.group _ l hm hl)
  intro st hst
  refine spec_bind (Pₘ := fun n : Usize => st = false → n.val = p.low.val.length + p.high.val.length) ?_ fun n hn => ?_
  · split
    · exact (spec_ok _).2 (by simp [*])
    · step as ⟨n, hn⟩
      simpa using hn
  apply spec_bind (label_stream_spec U.runs U.wide _ _ _ sec n)
  rintro y ⟨q1, q2, q3⟩
  refine spec_mono (parcel_spec U.wide _ p y st p1 p2 q1 (by rw [deref_val, ← bytes_length]; exact k5.resolve_left full)
    (by omega) fun d => q2.trans (hn d)) ?_
  rintro out ⟨o1, o2⟩
  refine ⟨o1.trans ?_, o2⟩
  rw [deref_val]
  cases st
  · rw [if_neg (by simp), if_neg (by simpa using hst), q3, hn rfl, cm, cl, ← p5, ← p6]
    simp
  · rw [if_pos rfl, if_pos (hst.1 rfl)]

theorem seal_loop0_spec [X : Ext] (U : On X O grp g) (x : party.Drawn) (hx : DrawnGood g x) (e : Usize) (he : e.val = g.s.n + 1)
    (v : alloc.vec.Vec A98) (hv : v.val = []) (front : alloc.vec.Vec U8) (hf : front.val.length = 128) :
    party.Drawn.seal_loop0 ⟨1#usize, e⟩ x.joined.session.group x.joined.session.me x.joined.session.shape x.joined.session.sid
      x.joined.lives x.joined.once x.joined.seeds x.joined.keys x.present x.keys x.rnd x.dealing.low x.dealing.high
      x.dealing.digests x.dealing.back grp.setting.n grp.setting.f grp.setting.t grp.setting.slots grp.setting.degree
      grp.setting.groups grp.setting.bits grp.setting.span grp.setting.nonce_second grp.setting.inverses grp.members grp.basis
      v front (alloc.vec.Vec.new U8) (alloc.vec.Vec.new (alloc.vec.Vec U8)) ⦃ k out front' roots parcels =>
      let y := drawnOf x
      k = x.keys ∧ arrays out.val = (g.s.parties.map fun l => link O y.joined.session.sid y.joined.session.me l y.keys.secrets[l - 1]!) ∧
      bytes front'.val = bytes front.val ++ g.s.parties.flatMap (fun l =>
        if y.parcel O g l = [] then zeros 64 else parcelDig O y.keys.digests[l - 1]! (y.parcel O g l)) ∧
      front'.val.length = 128 + 64 * g.s.n ∧ bytes roots.val = g.s.parties.flatMap (y.rootFor O g) ∧
      roots.val.length = 48 * g.s.n ∧ owned parcels.val = g.s.parties.map (y.parcel O g) ⦄ := by
  have s2 := U.group.setting.ok.2
  have big := usize_big
  obtain ⟨⟨⟨⟨hm, -⟩, -⟩, -, ⟨k1, -, k3, -⟩, -⟩, -⟩ := id hx
  dsimp only [drawnOf, joinedOf, sessionOf, keysOf] at hm k1 k3
  rw [RangeKeys.arrays_length] at k1 k3
  have m2 := (mem_parties.1 hm).2
  unfold party.Drawn.seal_loop0
  refine party_loop _ (fun k (s : alloc.vec.Vec A98 × alloc.vec.Vec U8 × alloc.vec.Vec U8 × alloc.vec.Vec (alloc.vec.Vec U8)) =>
    let y := drawnOf x
    arrays s.1.val = ((List.range' 1 k).map fun l => link O y.joined.session.sid y.joined.session.me l y.keys.secrets[l - 1]!) ∧
      bytes s.2.1.val = bytes front.val ++ (List.range' 1 k).flatMap (fun l =>
        if y.parcel O g l = [] then zeros 64 else parcelDig O y.keys.digests[l - 1]! (y.parcel O g l)) ∧
      s.2.1.val.length = 128 + 64 * k ∧ bytes s.2.2.1.val = (List.range' 1 k).flatMap (y.rootFor O g) ∧
      s.2.2.1.val.length = 48 * k ∧ owned s.2.2.2.val = (List.range' 1 k).map (y.parcel O g)) _ g.s.n e _ he
    (by simp [hv, hf, arrays, owned]) ?_ ?_
  · rintro i k it it' ⟨out, fr, roots, ps⟩ hi hk e' ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    have lo : out.val.length = k := by simpa using congrArg List.length h1
    have lp : ps.val.length = k := by simpa [owned] using congrArg List.length h6
    obtain ⟨j, ej, hj⟩ := less i hi
    unfold party.Drawn.seal_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, lift, zref, ej, vget x.keys.secrets.val hj (by omega),
      vget x.keys.digests hj (by omega)]
    apply spec_bind (label_link_spec U.runs U.wide _ _ _ _)
    intro a ha
    rw [small_cast8 _ (by omega), small_cast8 i (by omega), ← arrays_at _ (by omega), hi] at ha
    apply spec_bind (vpush out a (by omega))
    rintro out1 ⟨o1, -⟩
    apply spec_bind (serve_spec U x hx i (mem_parties.2 (by omega)) roots (by omega))
    rintro ⟨pc, roots1⟩ ⟨q1, q2, q3, q4⟩
    rw [hi] at q1 q3
    simp only [uncurry_apply_pair]
    apply spec_bind (vpush ps pc (by omega))
    rintro ps1 ⟨o2, o3⟩
    have ep : ps1.val[k]! = pc := by rw [o2, get_last _ _ lp.symm]
    simp only [vget ps1 hj (by omega), ep, vempty, bind_tc_ok]
    have t1 : arrays out1.val = (List.range' 1 (k + 1)).map fun l =>
        link O (drawnOf x).joined.session.sid (drawnOf x).joined.session.me l (drawnOf x).keys.secrets[l - 1]! := by
      rw [o1, upto_succ, List.map_append, ← h1, arrays, List.map_append, List.map_singleton, ha]; rfl
    have t2 : bytes roots1.val = (List.range' 1 (k + 1)).flatMap ((drawnOf x).rootFor O g) := by
      rw [q3, h4, upto_succ, List.flatMap_append, List.flatMap_singleton]
    have t3 : owned ps1.val = (List.range' 1 (k + 1)).map ((drawnOf x).parcel O g) := by
      rw [o2, upto_succ, List.map_append, ← h6, owned, List.map_append, List.map_singleton, q1]; rfl
    have e0 : (drawnOf x).parcel O g (k + 1) = [] ↔ pc.val = [] := by rw [← q1]; simp [bytes]
    split
    · apply spec_bind (aext 64 fr _ (by omega))
      rintro f1 ⟨b1, b2⟩
      refine (spec_ok _).2 ⟨_, rfl, t1, ?_, by dsimp only; omega, t2, by dsimp only; omega, t3⟩
      dsimp only
      rw [b1, h2, upto_succ, List.flatMap_append, List.flatMap_singleton, if_pos (e0.2 (of_decide_eq_true ‹_›)), bytes_zeros',
        List.append_assoc]
      rfl
    · apply spec_bind (label_parcel_spec U.runs U.wide _ _ (by unfold Short; rw [RangeKeys.alen]; decide)
        (by unfold Short; rw [deref_val]; omega))
      intro d hd
      apply spec_bind (aext 64 fr _ (by omega))
      rintro f1 ⟨b1, b2⟩
      refine (spec_ok _).2 ⟨_, rfl, t1, ?_, by dsimp only; omega, t2, by dsimp only; omega, t3⟩
      dsimp only
      rw [b1, h2, upto_succ, List.flatMap_append, List.flatMap_singleton, if_neg fun c => ‹¬ _› (decide_eq_true (e0.1 c)), hd,
        to_slice_val, deref_val, q1, ← arrays_at _ (by omega), List.append_assoc]
      rfl
  · rintro it it' s e' h
    unfold party.Drawn.seal_loop0.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩

end Refine.Freshet.Prepare.Dealings
