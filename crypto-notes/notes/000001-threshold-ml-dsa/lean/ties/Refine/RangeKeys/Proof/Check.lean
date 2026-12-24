import Refine.RangeKeys.Proof.Dealt
/-! # Round 4: check -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem shownLen_le (hg : g.Ok) {sh : Shape} (hs : sh.Fits g) (i l : ℕ) : g.headerLen ≤ 2 ^ 14 ∧ 1568 ≤ parcelLen g sh i l ∧
    parcelLen g sh i l ≤ 2 ^ 26 ∧ shownLen g sh i l ≤ 2 ^ 27 := by
  obtain ⟨-, s2, -, -, s5, -, -, -, -, s10, -⟩ := sizes hg hs
  have h1 : g.headerLen ≤ 2 ^ 14 := by unfold Group.headerLen packedLen; omega
  have h2 : 1568 ≤ parcelLen g sh i l ∧ parcelLen g sh i l ≤ 2 ^ 26 := by
    unfold parcelLen packedLen Shape.values; split <;> omega
  exact ⟨h1, h2.1, h2.2, by unfold shownLen; omega⟩
theorem shown_len_spec (h : GroupIs grp g) (sh : shape.Shape) (hs : (shapeOf sh).Fits g) (i l : Usize) (hi : i.val ≤ g.n)
    (hl : l.val ≤ g.n) : keygen.shown_len grp sh i l ⦃ n => n.val = shownLen g (shapeOf sh) i.val l.val ⦄ := by
  obtain ⟨b1, -, b2, -⟩ := shownLen_le h.ok hs i.val l.val
  obtain ⟨-, -, -, -, -, -, -, -, -, s10, -⟩ := sizes h.ok hs
  have big := usize_big
  unfold keygen.shown_len shownLen
  apply spec_bind (header_len_spec h)
  intro a ha
  apply spec_bind SEAL_LEN_spec
  intro b hb
  step as ⟨c, hc⟩
  apply spec_bind (lots_spec h sh hs)
  intro d hd
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  apply spec_bind (parcel_len_spec h sh hs i l hi hl)
  intro p hp
  step as ⟨r, hr⟩
  omega

/-- The state after one verdict on dealer i. -/
def Spec.Dealt.apply (x : Dealt) (i : ℕ) : Verdict → Dealt
  | .good v k c h => { x with
      session := { x.session with links := { x.session.links with
        back := x.session.links.back.set (i - 1) k, heard := x.session.links.heard.set (i - 1) true } }
      held := ⟨x.held.points.set (i - 1) v, x.held.digests.set (i - 1) c, x.held.headers.set (i - 1) h⟩ }
  | _ => x
def Spec.Verdict.code : Verdict → Fin 256 | .good .. => 0 | .missing => 1 | .complaint => 2

theorem take_spec [X : Ext] (U : Under X O grp g) (x : keygen.Dealt) (hx : DealtGood g x) (i : Usize) (shown : Slice U8)
    (i1 : 1 ≤ i.val) (i2 : i.val ≤ g.n) (hl : shown.val.length = shownLen g (shapeOf x.session.shape) i.val x.session.links.me.val) :
    keygen.Dealt.take x grp i shown ⦃ c y => let V := (dealtOf x).verdict O g i.val (bytes shown.val)
      byte c = V.code ∧ dealtOf y = (dealtOf x).apply i.val V ∧ DealtGood g y ⦄ := by
  have good := hx
  obtain ⟨⟨⟨hf, ht, m1, m2, k1, k2, k3⟩, ⟨p1, p2, p3, p4⟩, red⟩, g1, g2, g3⟩ := hx
  simp only [sessionOf, linksOf, heldOf, arrays_length, rowsOf, owned, List.length_map] at hf ht m1 m2 k1 k2 k3 p1 p2 p3
  obtain ⟨b1, b2, b3, -⟩ := shownLen_le U.group.ok hf i.val x.session.links.me.val
  obtain ⟨-, s2, -, -, -, -, -, -, -, s10, -⟩ := sizes U.group.ok hf
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  have hh : 128 + 64 * g.n ≤ g.headerLen := by unfold Group.headerLen; omega
  unfold shownLen at hl
  generalize hS : Dealt.verdict O g _ _ _ = S
  unfold Dealt.verdict at hS
  dsimp only [dealtOf, sessionOf, linksOf] at hS
  unfold keygen.Dealt.take
  simp only [lift, bind_tc_ok, zref, zmut, uncurry_apply_pair]
  apply spec_bind (header_len_spec U.group)
  intro a ha
  apply spec_bind SEAL_LEN_spec
  intro sl hsl
  step as ⟨b, hb⟩
  apply spec_bind (lots_spec U.group _ hf)
  intro n hn
  step as ⟨n', hn'⟩
  step as ⟨c, hc⟩
  have eb : b.val = g.headerLen + 7219 := by omega
  have ec : c.val = g.headerLen + 7219 + 64 * (shapeOf x.session.shape).lots g := by omega
  rw [← ec, ← eb, ← ha] at hS
  step as ⟨i4, hi4⟩
  apply spec_bind (vidx _ i4 (by omega))
  intro on hon
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  apply spec_bind (vrange x.keys i6 i7 64 (by omega) (by omega))
  rintro s1 ⟨e1, n1⟩
  apply spec_bind (sto shown a (by omega))
  rintro s2' ⟨e2, n2⟩
  apply spec_bind (srange shown a b 7219 (by omega) (by omega))
  rintro s3 ⟨e3, n3⟩
  apply spec_bind (srange shown b c (c.val - b.val) (by omega) (by omega))
  rintro s4 ⟨e4, n4⟩
  apply spec_bind (sfrom shown c (by omega))
  rintro s5 ⟨e5, n5⟩
  apply spec_bind (authentic_spec U.runs U.wide _ i _ _ s1 s2' s3 s4 s5 (by omega) m1 (by omega) (by omega) (by omega) (by omega))
  intro ok' hok
  rw [to_slice_val, hon, hi4, ← arrays_get _ _ (by omega), e1, e2, e3, e4, e5, bytes_cut, bytes_cut, bytes_cut, bytes_take,
    bytes_drop, hi6, hi5] at hok
  split
  swap
  · rw [yes hS fun e => ‹¬ _› (hok.2 e)]
    exact (spec_ok _).2 ⟨by unfold keygen.MISSING; rfl, rfl, good⟩
  replace hS := no hS (not_not.2 (hok.1 ‹_›))
  step as ⟨i8, hi8⟩
  apply spec_bind (vidx _ i8 (by omega))
  intro sd hsd
  apply spec_bind (sfrom shown c (by omega))
  rintro s6 ⟨e6, n6⟩
  apply spec_bind (secret_of_spec U.runs sd s6 (by omega))
  intro sec hsec
  rw [hsd, hi8, ← arrays_get _ _ (by omega), e6, bytes_drop, ← cut] at hsec
  apply spec_bind (sto shown a (by omega))
  rintro s7 ⟨e7, n7⟩
  apply spec_bind (sfrom shown c (by omega))
  rintro s8 ⟨e8, n8⟩
  apply spec_bind (receive_spec U _ hf _ i _ s7 s8 sec i2 m2 (by omega) (by omega))
  intro r hr
  rw [e7, e8, bytes_take, bytes_drop, hsec] at hr
  apply spec_bind (label_tag_key_spec U.runs _ _ _ sec)
  intro key hkey
  rw [small_cast8 i (by omega), small_cast8 _ (by omega), hsec] at hkey
  apply spec_bind (Refine.Nilas.array_zeroize_spec _ sec)
  intro _ _
  rcases r with v | e
  swap
  · rw [show receive O g _ _ _ _ _ _ _ = _ from hr] at hS
    rw [← hS]
    exact (spec_ok _).2 ⟨by unfold keygen.COMPLAINT; rfl, rfl, good⟩
  obtain ⟨hr, r1, r2⟩ := hr
  rw [hr] at hS
  dsimp only at hS ⊢
  step as ⟨i11, hi11⟩
  apply spec_bind (vmut' _ i11 (by omega))
  rintro ⟨_, back1⟩ ⟨-, w1⟩
  step as ⟨i12, hi12⟩
  apply spec_bind (vmut' _ i12 (by omega))
  rintro ⟨_, back2⟩ ⟨-, w2⟩
  step as ⟨i13, hi13⟩
  apply spec_bind (vmut' _ i13 (by omega))
  rintro ⟨_, back3⟩ ⟨-, w3⟩
  apply spec_bind (srange shown b c (c.val - b.val) (by omega) (by omega))
  rintro s9 ⟨e9, n9⟩
  apply spec_bind (to_vec_spec s9)
  intro cms hcms
  step as ⟨i14, hi14⟩
  apply spec_bind (vmut' _ i14 (by omega))
  rintro ⟨_, back4⟩ ⟨-, w4⟩
  apply spec_bind (sto shown a (by omega))
  rintro s10' ⟨e10, n10⟩
  apply spec_bind (label_header_spec U.runs _ _ s10' U.wide (by omega))
  intro hd hhd
  rw [small_cast8 i (by omega), e10, bytes_take] at hhd
  step as ⟨i16, hi16⟩
  apply spec_bind (vmut' _ i16 (by omega))
  rintro ⟨_, back5⟩ ⟨-, w5⟩
  rw [← hS]
  refine (spec_ok _).2 ⟨by unfold keygen.GOOD; rfl, ?_, ⟨⟨hf, ht, m1, m2, by simpa [sessionOf, linksOf] using k1, ?_, ?_⟩,
    ⟨?_, ?_, ?_, fun j hj => ?_⟩, fun u hu => ?_⟩, g1, g2, g3⟩
  · simp only [dealtOf, sessionOf, linksOf, heldOf, Dealt.apply, w1, w2, w3, w4, w5, hi11, hi12, hi13, hi14, hi16, arrays, rowsOf,
      owned, List.map_set, hkey, hhd, hcms, e9, bytes_cut]
  · simp [sessionOf, linksOf, w1, k2]
  · simp [sessionOf, linksOf, w2, k3]
  · simp [heldOf, rowsOf, w3, p1]
  · simp [heldOf, owned, w4, p2]
  · simp [heldOf, w5, p3]
  · have := p4 j
    simp only [heldOf, rowsOf_get, owned_get, w3, w4, hi13, hi14] at hj this ⊢
    rw [set_get! _ _ _ (by omega)] at hj ⊢
    rw [set_get! _ _ _ (by omega)]
    split at hj
    · rw [if_pos ‹_›, if_pos ‹_›, fq_length, bytes_length, hcms]; exact ⟨r2, by omega⟩
    · rw [if_neg ‹_›, if_neg ‹_›]; exact this hj
  · dsimp only at hu
    rw [w3] at hu
    exact (List.mem_or_eq_of_mem_set hu).elim (red u) fun c => c ▸ r1

end Refine.RangeKeys
