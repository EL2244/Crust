import MoulinProg.OPhase0
import MoulinProg.OForm2
import MoulinProg.OForm9
import MoulinProg.SRead
/-! The entry free. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem j_free.none (o : Ops) (W : Num → Com) (U : Setup) (pub sec inp msg priv coins : Vec)
    (hr : Rep eng W U o Option.none (pub.toList, sec.toList)) :
    j_free.Gives O [pub, sec, inp, msg, priv, coins] fun tr => Idle (Rep eng W U o) (pub.toList, sec.toList) tr := by
  have h : pub.toList.headD 0 = 0 := hr.1
  have h0 : rd pub 0 = 0 := by rw [← getD_toList]; cases e : pub.toList <;> simp_all
  have r := idle_of (Rp := Rep eng W U o) (s := (pub.toList, sec.toList)) h hr
  vc_start
  vc_step 1
  · vc
    exact r
  vc_step 2
  · vc
    exact r
  · omega
theorem keyRead_some {b : Bytes} {x : List FP} : keyRead b = Option.some x ↔ x.length = 10 ∧ encP x = b := by
  unfold keyRead
  split
  · next h =>
    have s := choose_spec h
    exact ⟨fun e => Option.some.inj e ▸ s, fun e => congrArg _ (encP_inj (s.1.trans e.1.symm) (s.2.trans e.2.symm))⟩
  · next h => exact ⟨nofun, fun e => absurd ⟨x, e⟩ h⟩
theorem keyRead_size {inp : Vec} {x : List FP} (h : keyRead (inp.toList.drop 2) = Option.some x) : inp.size = 47 := by
  have := keyRead_some.1 h
  have l := congrArg List.length this.2
  rw [length_encP, this.1, List.length_drop, length_toList'] at l
  have : lenP 10 = 45 := rfl
  omega
theorem tail_slice {inp : Vec} (h : inp.size = 47) : (slice inp 2 45).toList = inp.toList.drop 2 := by
  rw [toList_slice]; exact List.take_of_length_le (by rw [List.length_drop, length_toList']; omega)
theorem segP_key {inp : Vec} (h : inp.size = 47) : Rd.SegP (slice inp 2 45) 0 10 0 16291530649 ↔ ∃ x, keyRead (inp.toList.drop 2) = Option.some x := by
  have z : (slice inp 2 45).size = 45 := size_slice (by omega)
  refine exists_congr fun x => ?_
  rw [keyRead_some, ← tail_slice h]
  refine and_congr_right fun l => ?_
  have le : (encP x).length = 45 := by rw [length_encP, l]; rfl
  constructor
  · intro g
    have := g.1.2
    rw [le, cut, List.drop_zero, List.take_of_length_le (by rw [length_toList']; omega)] at this
    exact this.symm
  · intro g
    exact ⟨⟨by omega, by rw [le, cut, List.drop_zero, List.take_of_length_le (by rw [length_toList']; omega), g]⟩,
      fun y _ => ⟨Nat.zero_le _, val_lt y⟩⟩
theorem some_y {a : Vec} {x : Nat} (h : x + 64 ≤ a.size) (b : Bnd a 256) : ∃ y : Y, Has a x (bytesOf y) := by
  refine ⟨fun k => ⟨rd a (x + k), b _⟩, has_iff.2 ⟨by simpa [bytesOf] using h, fun k hk => ?_⟩⟩
  have l : k < 64 := by simpa [bytesOf] using hk
  simp [bytesOf, List.getD_eq_getElem?_getD, l]
theorem Rests.wide {R : Par} {as ts ns : List Nat} {sx sx' : Vec} (h : Rests R as ts ns 0 0 sx sx') (lo hi : Nat) : Rests R as ts ns lo hi sx sx' :=
  ⟨h.1, h.2.1, fun z a b c _ => h.2.2 z a b c (.inr (Nat.zero_le _))⟩
theorem key_eq {a b : Vec} {f : Nat → FP} {x : List FP} (ha : IsV a 10 f) (hx : x.length = 10) (hb : IsV b 10 (x.getD · 0)) : a = b ↔ x = tab 10 f := by
  constructor
  · rintro rfl
    refine List.ext_getElem (by simp [tab, hx]) fun n h1 h2 => ?_
    have e := (ha.get (show n < 10 by omega)).symm.trans (hb.get (show n < 10 by omega))
    simp only [tab, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at e
    exact (Fin.ext e).symm
  · rintro rfl
    refine vec_ext (ha.size.trans hb.size.symm) fun n hn => ?_
    have l : n < 10 := ha.size ▸ hn
    rw [ha.get l, hb.get l]; simp [tab, List.getD_eq_getElem?_getD, l]
theorem free_core {os : Ops} (T : Tied O os) {U : Setup} {Q : SP} {V : List Nat} {rid : Y} {pub sec inp msg priv coins : Vec} (sh : Shown U Q V pub)
    (h4 : rd pub 0 = 4) (sz : Sizes U Q pub sec) (hx : HCtx U Q (hdOf pub) (sxOf sec)) (bp : Bnd pub 256) (bs : Bnd sec 256) (bi : Bnd inp 256)
    (al : rd sec 1184 ≤ 1) (hr : Has (hdOf pub) 480 (bytesOf rid)) (pk : ∀ j ∈ (U.par Q.hd).S, j ≠ Q.i → pkAt (ksOf sec) j = Q.pk j)
    (pv' : rd sec 1184 = 1 → Priv os U Q rid) (R : Events → Prop)
    (r0 : (∀ φ x, inp.size = 47 → Q.phases[rd inp 0]? = Option.some φ → keyRead (inp.toList.drop 2) = Option.some x → φ.over = false →
      rd inp 1 < 2 * (nonces φ.I).length ∧ φ.r ≠ 3) → R [.commit (pub.toList, sec.toList), .reply [] []])
    (r1 : ∀ φ x, inp.size = 47 → Q.phases[rd inp 0]? = Option.some φ → keyRead (inp.toList.drop 2) = Option.some x → φ.over = false →
      (∀ pub' sec', 2 * (nonces φ.I).length ≤ rd inp 1 → PhAfter U Q { Q with phases := Q.phases.set (rd inp 0) { φ with over := true } } V
        (nonces φ.I) (kitsOf V φ.I) [phNo φ.I] pub sec pub' sec' → R [.commit (pub'.toList, sec'.toList), .reply [] []]) ∧
      (∀ z : Vec, (∀ n, rd z n = 0) → rd inp 1 < 2 * (nonces φ.I).length → φ.r = 3 → ¬ (rd sec 1184 = 1 ∧ x = keyOf Q.out (phNo φ.I) (rd inp 1)) →
        R [.reveal [0], .commit ((wr pub 0 6).toList, z.toList), .reply [] []]) ∧
      ∀ pub' sec', rd inp 1 < 2 * (nonces φ.I).length → φ.r = 3 → rd sec 1184 = 1 → x = keyOf Q.out (phNo φ.I) (rd inp 1) →
        PhAfter U Q { Q with phases := Q.phases.set (rd inp 0) { φ with over := true }, unused := returns (used Q) Q.unused φ.I (rd inp 1) } V
          (burnt Q φ.I (rd inp 1)) [] [] pub sec pub' sec' → R [.reveal [1], .commit (pub'.toList, sec'.toList), .reply [] []]) :
    j_free.Gives O [pub, sec, inp, msg, priv, coins] R := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, -⟩ := id sz
  have cnt := (sh.count z1).2.1
  vc_start
  vc_step 1
  · vc
    rw [show ∀ {a : Vec}, a = pub → R [.commit (a.toList, sec.toList), .reply [] []] = R [.commit (pub.toList, sec.toList), .reply [] []]
      from fun h => h ▸ rfl]
    · exact r0 fun φ x h => by omega
    · first | rfl | omega
  have i46 : inp.size = 47 := by omega
  vc_step 2
  · exact absurd rfl hc
  vc_step 2
  · vc
    exact r0 fun φ _ _ h => by have := (List.getElem?_eq_some_iff.1 h).1; rw [sh.phases.1] at this; omega
  obtain ⟨φ, hφ⟩ : ∃ φ, Q.phases[rd inp 0]? = Option.some φ := ⟨_, List.getElem?_eq_getElem (by rw [sh.phases.1]; omega)⟩
  have pa := sh.phases.2 _ φ hφ
  obtain ⟨-, t21, -, -, en⟩ := sh.place z1 ⟨by omega, bp⟩ hφ
  have lp : lenP 10 = 45 := rfl
  have zx := size_sxOf (show 75040 ≤ sec.size by omega)
  have sx : ∀ {s' : Vec}, s'.size = sec.size - 75040 → sxOf (splice sec 75040 s') = s' := fun b => by
    rw [sxOf, size_splice]; exact slice_splice_same b (by omega)
  vc_step 2
  have ee : entry (rd inp 0) = e := he.symm
  vc_call JPf.j_okp.spec O (slice inp 2 45) 10 0 16291530649 (size_slice (by omega)) (by omega) bi.slice (Nat.le_refl _)
  rw [bit_inst (d' := propDecidable _), segP_key i46] at h_j_okp
  have pv0 := pa.over
  rw [ee] at pv0
  vc_step 1
  · vc
    refine r0 fun ψ x _ h hk ov => ?_
    cases hφ.symm.trans h
    rw [ov] at pv0
    rw [bit_pos ⟨x, hk⟩] at h_j_okp
    exact absurd hc (by simp [pv0, h_j_okp])
  have ov : φ.over = false := by
    cases e' : φ.over
    · rfl
    · rw [e'] at pv0; exact absurd (.inl (by rw [pv0]; decide)) hc
  obtain ⟨κ, hk⟩ : ∃ x, keyRead (inp.toList.drop 2) = Option.some x := Classical.byContradiction fun n => hc (.inr (by rw [h_j_okp]; exact bit_neg n))
  obtain ⟨E1, E2, E3⟩ := r1 φ κ i46 hφ hk ov
  have l0 := (pa.live ov).1
  have l2 := pa.set.1
  have l3 := pa.set.2.1
  have n4 := en.shape.2.2.1
  have p32 := en.shape.1.2.2.2.2.1
  rw [ee] at l0 l2 l3 en
  clear r1 hc h_j_okp
  vc_step 3
  · vc_call Does.args O (erase_spec O hx en) _ _ rfl (by first | rfl | simp only [sxOf, hdOf])
    vc
    have so := sh.over (pub₁ := pub) z1 hφ ov (by omega) ⟨rfl, fun _ _ => rfl⟩
    rw [ee] at so
    have ea := en.at'
    exact E1 _ _ (by omega) ⟨⟨size_wr, bp.wr (by decide)⟩, ⟨size_splice, bs.splice h_j_erase.2.1⟩, fun z hz => rd_wr_ne (by omega),
      fun z hz => rd_splice_out (.inl hz), so, by rw [sx sz_sec']; exact h_j_erase.wide _ _⟩
  have hj : rd inp 1 < 2 * (nonces φ.I).length := by omega
  vc_step 2
  · vc
    refine r0 fun ψ y _ h _ _ => ?_
    cases hφ.symm.trans h
    exact ⟨hj, by omega⟩
  have r3 : φ.r = 3 := by omega
  clear r0
  have kx := keyRead_some.1 hk
  vc_step 2
  vc_call Does.args O (unpack_spec O Md.P (a := zeros 10) (s := slice inp 2 45) (l := κ) (n := 10) size_zeros (size_slice (by omega)) (by omega)
    (by rw [tail_slice i46, encZ_P, kx.2]; exact List.prefix_refl _) (by decide)) _ _ rfl rfl
  vc_call Does.args O (keys_raw O T (xi := zeros 60) (ks := ksOf sec) (n := phNo φ.I) hx ⟨size_ksOf (by omega), bs.slice⟩ hr pk size_zeros p32) _ _
    (by rw [l3]) (by first | rfl | simp only [ksOf, hdOf])
  have k8 := IsV.slice (o := 10 * rd inp 1) (m := 10) h_j_keys (by omega)
  have b1 : Bnd (slice xi (10 * rd inp 1) 10) (2 ^ 64) := k8.bnd.mono (by decide)
  have b2 : Bnd x (2 ^ 64) := h_j_unpack.bnd.mono (by decide)
  vc_call j_same.spec O _ _ (k8.size.trans h_j_unpack.size.symm) b1 b2
  rw [bit_inst (d' := propDecidable _), key_eq k8 kx.1 h_j_unpack] at h_j_same
  have ek : rd sec 1184 = 1 → (tab 10 fun i => keyAmong (lateOf os Q rid) (U.par Q.hd).S Q.i (8192 * phNo φ.I + 7680 + (10 * rd inp 1 + i))) =
      keyOf Q.out (phNo φ.I) (rd inp 1) := fun a => by
    unfold keyOf tab
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    have := pv' a (8192 * phNo φ.I + 7680 + (10 * rd inp 1 + i)) (by omega)
    have em : (8192 * phNo φ.I + 7680 + (10 * rd inp 1 + i)) % 8192 = 7680 + (10 * rd inp 1 + i) := by
      rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [if_neg (by rw [em]; omega)] at this
    exact this.symm.trans (congrArg Q.out.p (by omega))
  have vv : ∀ v, v = rd sec 1184 &&& j_same_r → (v = 0 ∧ ¬ (rd sec 1184 = 1 ∧ κ = keyOf Q.out (phNo φ.I) (rd inp 1))) ∨
      (v = 1 ∧ rd sec 1184 = 1 ∧ κ = keyOf Q.out (phNo φ.I) (rd inp 1)) := fun v hv => by
    obtain a | a : rd sec 1184 = 0 ∨ rd sec 1184 = 1 := by omega
    · exact .inl ⟨by rw [hv, a, Nat.zero_and], fun g => by omega⟩
    · rw [ek a] at h_j_same
      by_cases g : κ = keyOf Q.out (phNo φ.I) (rd inp 1)
      · exact .inr ⟨by rw [hv, a, h_j_same, @bit_pos _ (_) g]; rfl, a, g⟩
      · exact .inl ⟨by rw [hv, a, h_j_same, @bit_neg _ (_) g]; rfl, fun c => g c.2⟩
  vc_step 1
  have v2 := vv _ rfl
  generalize rd sec 1184 &&& j_same_r = v at *
  vc_step 1
  · vc
    rw [hc]
    exact E2 _ (fun n => by first | exact rd_zeros | exact rd_wiped (by first | omega | (rw [size_slice (by omega)]; omega) | simp) n) hj r3
      (v2.elim (·.2) fun g => by omega)
  obtain ⟨v1, a1, ex⟩ := v2.resolve_left fun g => hc g.1
  vc_step 1
  vc_call Does.args O (return_spec O (j := rd inp 1) hx sh ⟨by omega, bp⟩ ⟨hφ, ov⟩ (bi _)) _ _ (by rw [ee]; try rfl) (by first | rfl | simp only [sxOf, hdOf])
  obtain ⟨q1, q2, q3, q4, q5⟩ := h_j_return
  vc
  have so := sh.back z1 hφ ov (by omega) ⟨q1, q3, q4⟩
  rw [ee] at so
  have ea := en.at'
  rw [v1]
  exact E3 _ _ hj r3 a1 ex ⟨⟨size_wr.trans q1, q2.wr (by decide)⟩, ⟨size_splice, bs.splice q5.2.1⟩, fun z hz => (rd_wr_ne (by omega)).trans (q3 z (by omega)),
    fun z hz => rd_splice_out (.inl hz), so, by rw [sx sz_sec']; exact q5.wide _ _⟩
theorem j_free.some {o : Ops} (T : Tied O o) (W : Num → Com) (U : Setup) (P : SP) (pub sec inp msg priv coins : Vec)
    (h : State eng W U o P pub sec) (bi : Bnd inp 256) (bm : Bnd msg 256) :
    j_free.Gives O [pub, sec, inp, msg, priv, coins] fun tr =>
      Acts W (Rep eng W U o) .free (pub.toList, sec.toList) (call o U P .free inp.toList msg.toList) tr := by
  obtain ⟨rp, p0⟩ := state_rep h
  by_cases h4 : rd pub 0 = 4
  case neg =>
    rw [(h.still4 h4 _ _).2.2]
    vc_start
    vc_step 1
    · vc
      exact acts_still rp
    vc_step 2
    · vc
      exact acts_still rp
    · omega
  obtain ⟨s4, hs⟩ := h.four h4
  have sz := s4.sizes
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, -⟩ := id sz
  have bp := s4.base.bnd.1
  have bs := s4.base.bnd.2
  have ok := s4.base.adm.ok
  have nb : ∀ pk, ¬ (wr pub 0 6).toList.take 1953 = 5 :: pk := not_born (by rw [rd_wr_same p0]; decide)
  have n4 : ∀ {a : Vec}, rd a 0 = rd pub 0 → ∀ pk, ¬ a.toList.take 1953 = 5 :: pk := fun g => not_born (by rw [g, h4]; decide)
  rcases hs with ⟨lv, rid, ky, rdy⟩ | ⟨dd, al, ⟨w, hw⟩, V, ph, un, sh⟩
  case inr =>
    obtain ⟨rid, hr⟩ := some_y (a := hdOf pub) (x := 480) (by rw [size_hdOf (by omega)]; omega) bp.slice
    rw [over_of_dead dd]
    refine free_core O T (Q := { P with phases := ph, unused := un, pk := pkAt (ksOf sec) }) (sh.other ⟨rfl, rfl, rfl⟩) h4 sz (s4.hctx _ _ _) bp bs bi
      (by omega) hr (fun _ _ _ => rfl) (fun g => by omega) _ (fun _ => acts_still rp) fun φ x _ hφ _ _ =>
      ⟨fun pub' sec' _ a => acts_of [] List.nil_prefix rfl nofun ?_ nofun fun pk c => absurd c (n4 (a.head 0 (by omega)) pk),
        fun z hz _ _ _ => acts_of [[0]] (List.prefix_refl _) rfl nofun (killed dd p0 hz) nofun fun pk c => absurd c (nb pk), fun _ _ _ _ g => by omega⟩
    have en := (sh.place z1 ⟨by omega, bp⟩ hφ).2.2.2.2
    exact (s4.keep P.phases P.unused P.psk P.dead a.hp a.hs (fun z _ _ => a.head z (by omega)) a.keys
      (a.room ok s4.batch.1 sz en.small.1 en.small.2.1 fun n hn => List.mem_singleton.1 hn ▸ en.small.2.2)).hidden dd ((a.keys _ (by omega)).trans al)
      ⟨⟨w, hw.keep a.hp.1 fun z _ _ => a.head z (.inr (by omega))⟩, V, _, un, a.shown.other ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨_, cs, k, ec, lc, ek, sh, -⟩ := rdy.batch
  have f := s4.fctx lv ky rdy
  have hd : inp.size = 47 → inp.toList.headD 255 = rd inp 0 := fun g => by
    rw [← getD_toList]; cases e : inp.toList with
    | nil => exact absurd (by rw [← length_toList', e] at g; exact g) (by decide)
    | cons => rfl
  have ce : call o U P .free inp.toList msg.toList = match P.phases[inp.toList.headD 255]?, keyRead (inp.toList.drop 2) with
      | Option.some φ, Option.some x => if φ.over then Spec.still P else Spec.free P (inp.toList.headD 255) φ (rd inp 1) x
      | _, _ => Spec.still P := by
    unfold call; dsimp only; rw [if_neg (by rw [lv.alive.1]; nofun), getD_toList]
    cases P.phases[inp.toList.headD 255]? <;> cases keyRead (inp.toList.drop 2) <;> rfl
  rw [ce]
  refine free_core O T sh h4 sz f.toHCtx bp bs bi (Nat.le_of_eq lv.alive.2) f.late.1 f.pk (fun _ => f.late.2) _ (fun g => ?_) fun φ x z hφ hx ov => ?_
  · split
    · next φ x hφ hx =>
      have z := keyRead_size hx
      rw [hd z] at hφ
      split
      · exact acts_still rp
      · next ov =>
        have := g φ x z hφ hx (by simpa using ov)
        rw [Spec.free, if_neg (by omega), if_pos this.2]; exact acts_still rp
    · exact acts_still rp
  simp only [hd z, hφ, hx, ov, Bool.false_eq_true, if_false]
  have en := (sh.place z1 ⟨by omega, bp⟩ hφ).2.2.2.2
  have ap := (sh.apart.shape φ (List.mem_of_getElem? hφ)).2.2.2.2.2.2 ov
  unfold Spec.free
  dsimp only
  refine ⟨fun pub' sec' hj a => ?_, fun z hz hj r3 ne => ?_, fun pub' sec' hj r3 _ ex a => ?_⟩
  · rw [if_pos hj]
    refine acts_of [] List.nil_prefix rfl nofun (s4.live (o := o) lv ky _ P.unused P.psk a.hp a.hs (fun z _ _ => a.head z (by omega)) a.keys
      (a.room ok s4.batch.1 sz en.small.1 en.small.2.1 fun n hn => List.mem_singleton.1 hn ▸ en.small.2.2)
      (ready_set (un := P.unused) rdy ok sz ec ⟨hφ, ov⟩ ⟨rfl, nofun⟩ (fun _ g => .inl g)
        (fun x g => ⟨g, rfl, fun c hc l e => ap c hc l (e ▸ g)⟩) ⟨fun _ g => g, fun _ g => List.mem_singleton.1 g, .inr (.inl rfl)⟩ a)) nofun
      fun pk c => absurd c (n4 (a.head 0 (by omega)) pk)
  · rw [if_neg (by omega), if_neg (not_not_intro r3), if_neg fun g => ne ⟨lv.alive.2, g⟩]
    exact acts_of [[0]] (List.prefix_refl _) rfl nofun (killed rfl p0 hz) nofun fun pk c => absurd c (nb pk)
  · rw [if_neg (by omega), if_neg (not_not_intro r3), if_pos ex]
    have bn : ∀ x ∈ burnt P φ.I (rd inp 1), x ∈ nonces φ.I ∧ ∀ c ∈ returns (used P) P.unused φ.I (rd inp 1), c < 1024 → c % 32 ≠ x :=
      fun x g => ⟨(List.mem_filter.1 g).1, of_decide_eq_true (List.mem_filter.1 g).2⟩
    refine acts_of [[1]] ⟨[_], rfl⟩ (congrArg (·, []) (encM_sum .nil []).symm) nofun (s4.live (o := o) lv ky _ _ P.psk a.hp a.hs (fun z _ _ => a.head z (by omega)) a.keys
      (a.room ok s4.batch.1 sz (fun x g => en.small.1 x (bn x g).1) (fun _ g => absurd g List.not_mem_nil) fun _ g => absurd g List.not_mem_nil)
      (ready_set rdy ok sz ec ⟨hφ, ov⟩ ⟨rfl, nofun⟩ (fun c g => ?_) (fun x g => ⟨(bn x g).1, rfl, (bn x g).2⟩) ⟨fun _ g => absurd g List.not_mem_nil, fun _ g => absurd g List.not_mem_nil, .inl ⟨rfl, rfl⟩⟩ a)) nofun
      fun pk c => absurd c (n4 (a.head 0 (by omega)) pk)
    refine (List.mem_append.1 g).imp id fun g => ?_
    obtain ⟨g1, g2⟩ := List.mem_filter.1 (List.mem_filter.1 g).1
    obtain ⟨u, u1, rfl⟩ := List.mem_map.1 g1
    exact ⟨of_decide_eq_true g2, List.mem_map.2 ⟨u, List.mem_of_mem_drop u1, by omega⟩⟩
end Threshold.JPf
