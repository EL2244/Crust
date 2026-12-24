import MoulinProg.OPhase0
import MoulinProg.OForm
import MoulinProg.SFormA
import MoulinProg.SRead
/-! The run of the entry phase. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {U : Setup} {Q : SP} {V : List Nat} {k : Key}

theorem core_plan {φ : RPhase} (hb : Q.hd.kind = .batch) {np key : Nat} (hn : np = phLen φ) (hk : key = if φ.r = 1 then 48 else 0) : (if 16 = 16 then
      { ent := on (span (U.par Q.hd) 0 (U.par Q.hd).S.length) (np, 0), tag := fun j => j ∈ span (U.par Q.hd) 0 (U.par Q.hd).S.length ∧ j ≠ Q.i,
        key := key, rc := 0 } else
      { sym := on ((span (U.par Q.hd) 0 (U.par Q.hd).S.length).filter (· ≠ Q.i)) (np, 0),
        tag := fun j => j ∈ span (U.par Q.hd) 0 (U.par Q.hd).S.length ∧ j ≠ Q.i, key := key, rc := 0 } : Plan) = phasePlan U Q φ := by
  have a := at_signers (U := U) hb
  rw [if_pos rfl, span, List.drop_zero, a.2.2, ← a.1, hn, hk, phasePlan, phLen]
  split <;> rfl
theorem core_facts (φ : RPhase) : (phasePlan U Q φ).roots = false ∧ ∀ j, (phasePlan U Q φ).tag j ↔ j ∈ (Q.at U).G.filter (· ≠ Q.i) := by
  unfold phasePlan
  split <;> simp [echoPlan]
theorem core_bad {o : Ops} (φ : RPhase) (x : RReply) : (((Q.at U).G.filter (· ≠ Q.i)).filter fun j =>
    x.tags j ≠ tag o Q φ.th (phName φ) j Q.i j (if 0 = 0 then x.x.com.ents j else x.x.prv.sym j)) = phBad o U Q φ x := by
  rw [List.filter_filter, phBad]
  refine List.filter_congr fun j _ => ?_
  by_cases e : j = Q.i <;> simp [e]
theorem core_cases {a own ok live good bad v : Nat} {p : Prop} [Decidable p] (ha : a ≤ 1) (h0 : own ≤ 1 ∧ (a = 1 → own = bit p))
    (hl : live = a &&& own) (hg : good = live &&& bit (bad = 256)) (hb : bad ≤ 256)
    (hv : (if live ^^^ good = 1 then 2 + bad else good &&& bit (ok = 1)) = v) :
    (a = 1 ∧ p ∧ bad < 256 ∧ v = 2 + bad) ∨ (a = 1 ∧ p ∧ bad = 256 ∧ good = 1 ∧ (ok = 1 → v = 1) ∧ (ok ≠ 1 → v = 0)) ∨
      (¬ (a = 1 ∧ p) ∧ good = 0 ∧ v = 0) := by
  subst hv hg hl
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · simp
  · rw [h0.2 rfl]
    by_cases hp : p <;> by_cases h : bad = 256 <;> by_cases g : ok = 1 <;> simp [bit, hp, h, g] <;> omega
theorem phase_core {os : Ops} {u : Nat → Fq} (T : Tied O os) {pub sec inp msg priv coins : Vec} (cx : PCtx U Q k u pub (hdOf pub)) (sh : Shown U Q V pub)
    (h4 : rd pub 0 = 4) (sz : Sizes U Q pub sec) (hx : HCtx U Q (hdOf pub) (sxOf sec))
    (bs : Bnd sec 256) (bi : Bnd inp 256) (al : rd sec 1184 ≤ 1) (pk : ∀ j ∈ (U.par Q.hd).S, j ≠ Q.i → pkAt (ksOf sec) j = Q.pk j)
    (hf : rd sec 1184 = 1 → (∃ rid, FCtx os U Q rid (hdOf pub) (sxOf sec) (ksOf sec) (word pub 6848)) ∧ ∀ (t : Nat) φ, Q.phases[t]? = some φ → φ.over = false →
      (∀ a ∈ nonces φ.I, Att Q a (sxOf sec) 0) ∧ (φ.r < 3 → (∀ v ∈ kitsOf V φ.I, NonceKit U Q v (sxOf sec) 0) ∧ Ext U Q (phNo φ.I) (sxOf sec) 0) ∧
      (φ.r = 1 → (Q.psk.getD t []).length = 48 ∧ Has (sxOf sec) (outEnd (U.par Q.hd) - 81920 + 64 * t) (Q.psk.getD t [])))
    (R : Events → Prop)
    (r0 : (∀ φ, inp.size ≠ 0 → Q.phases[rd inp 0]? = some φ → φ.over = false → φ.r < 3 → (phasePlan U Q φ).read inp.toList.tail = none) →
      R [.commit (pub.toList, sec.toList), .reply [] []])
    (r1 : ∀ φ y, inp.size ≠ 0 → Q.phases[rd inp 0]? = some φ → φ.over = false → φ.r < 3 → (phasePlan U Q φ).read inp.toList.tail = some y →
      Ends os U Q V k u (rd inp 0) φ y pub sec R) :
    j_phase.Gives O [pub, sec, inp, msg, priv, coins] R := by
  have bp := cx.bnd
  have hK := sz.1
  have cnt : rd pub 6571 ≤ 24 := (sh.count hK).2.1
  have ab := at_signers (U := U) cx.batch.1
  have n7 : rd pub 6567 = (U.par Q.hd).S.length := (cx.copy 7 (by omega)).trans cx.par.par.2.2.2.2.2.2.1
  have n2 : rd pub 6562 = Q.i.val := (cx.copy 2 (by omega)).trans cx.par.par.2.1
  have sS := signers_le cx.ok
  have oe : 81920 ≤ outEnd (U.par Q.hd) ∧ outEnd (U.par Q.hd) < 2 ^ 22 := by have := batch_places cx.ok cx.batch.1; omega
  have hold : j_hold.Does O [] [slice pub 6560 608] _ := hold_run O hx sz
  obtain ⟨-, z1, z2, z3, z4, z5, z6, z7, -, -⟩ := id sz
  vc_start
  vc_step 1
  · vc
    rw [show ∀ {a : Vec}, a = pub → R [.commit (a.toList, sec.toList), .reply [] []] = R [.commit (pub.toList, sec.toList), .reply [] []]
      from fun h => h ▸ rfl]
    · exact r0 fun φ h => by omega
    · first | rfl | omega
  vc_step 2
  · exact absurd rfl hc
  vc_step 2
  · vc
    exact r0 fun φ _ h => by have := (List.getElem?_eq_some_iff.1 h).1; rw [sh.phases.1] at this; omega
  obtain ⟨φ, hφ⟩ : ∃ φ, Q.phases[rd inp 0]? = some φ := ⟨_, List.getElem?_eq_getElem (by rw [sh.phases.1]; omega)⟩
  have pa := sh.phases.2 _ φ hφ
  obtain ⟨-, t21, ra, rb, en⟩ := sh.place hK ⟨by omega, bp⟩ hφ
  vc_step 3
  · vc
    refine r0 fun ψ _ h ov r3 => ?_
    cases hφ.symm.trans h
    have a := pa.over
    have b := (pa.live ov).1
    rw [ov, entry, ← he] at a
    rw [entry, ← he] at b
    exact absurd hc (by simp only [Bool.toNat_false] at a; omega)
  have ee : entry (rd inp 0) = e := he.symm
  have ov : φ.over = false := by
    have := pa.over
    rw [ee] at this
    cases e' : φ.over
    · rfl
    · rw [e'] at this; simp only [Bool.toNat_true] at this; omega
  obtain ⟨l0, l72, l136, lp, ls⟩ := pa.live ov
  have l2 := pa.set.1
  have n4 := en.shape.2.2.1
  rw [ee] at l0 l72 l136 l2
  have r3 : φ.r < 3 := by omega
  vc
  have er : r = φ.r := hr.trans l0
  have edd : d = data (rd inp 0) := hd
  have enp : np = phLen φ := by
    rw [hnp, er, phLen, l2]; split
    · rfl
    · exact (lp (by omega)).1.symm
  have np8 : np ≤ 10 := by rw [hnp, l2]; split <;> omega
  have dd : 22784 ≤ d ∧ d + 2048 ≤ 104704 := by omega
  subst er
  clear hr hd hnp
  have par : Params (U.par Q.hd) Q.i (slice pub 6560 608) := cx.par
  vc_call Does.args O (j_form.spec O _ _ (zeros 2320) _ 0 (U.par Q.hd).S.length np 0 16 (if φ.r = 1 then 48 else 0) 0 par cx.sorted rfl
    (by omega) (.inl rfl) ⟨by omega, by omega, by split <;> omega, by omega⟩) _ _ (by rw [n7]) rfl
  rw [core_plan cx.batch.1 enp rfl] at h_j_form
  have xt : (slice inp 1 (inp.size - 1)).toList = inp.toList.tail := by
    rw [toList_slice, List.drop_one]; exact List.take_of_length_le (by simp)
  vc_call j_read.spec O (phasePlan U Q φ) _ _ _ size_zeros h_j_form bi.slice
  obtain ⟨x1, x2, x3⟩ := h_j_read
  rw [xt] at x2 x3
  vc
  · refine r0 fun ψ _ h _ _ => ?_
    cases hφ.symm.trans h
    rw [x2, bit_eq_zero] at hc
    exact Option.not_isSome_iff_eq_none.1 hc
  rw [x2, bit_eq_zero, Classical.not_not] at hc
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hc
  have loc := x3 y hy
  have E := r1 φ y (by omega) hφ ov r3 hy
  clear r0 r1 x2 x3
  vc_call Does.args O (name_spec O (nm := zeros 1538) (r := φ.r) (m := 2 * rd pub (e + 2)) (d := d) (L := φ.picks) size_zeros bp z3
    fun g => ⟨by rw [l2]; exact (lp (by omega)).1.symm, by omega, edd ▸ (lp (by omega)).2.1, (lp (by omega)).2.2⟩) _ _ rfl rfl
  obtain ⟨m1, m2, m3, m4⟩ := h_j_name
  have nn : (if φ.r = 2 then Tn.gv φ.picks else .wListed) = phName φ := by
    unfold phName; by_cases g : φ.r = 1
    · rw [if_neg (by omega), if_pos g]
    · rw [if_pos (by omega), if_neg g]
  rw [nn] at m3 m4
  have pf := core_facts (U := U) (Q := Q) φ
  have t136 : (slice pub (e + 136) 64).toList = bytesOf φ.th := by
    have := l136.slice
    rwa [show (bytesOf φ.th).length = 64 by simp [bytesOf]] at this
  vc_call Does.args O (j_checks.spec O T Q (phasePlan U Q φ) y φ.th (phName φ) ((Q.at U).G.filter (· ≠ Q.i)) (slice sec 0 75040) _ _ _ _ _
    0 ⟨size_slice (by omega), bs.slice⟩ t136 ⟨m3, m4⟩ h_j_form loc (Nat.zero_le _)
    ⟨(ab.1 ▸ cx.ok.S_sorted).sublist List.filter_sublist, pf.2⟩ fun j hj => pk j (ab.1 ▸ (List.mem_filter.1 hj).1) (by simpa using (List.mem_filter.1 hj).2))
    _ _ (by rw [n2]) rfl
  rw [core_bad φ y.1] at h_j_checks
  have bb : bad ≤ 256 ∧ (bad = 256 ↔ phBad os U Q φ y.1 = []) ∧ ∀ j l, phBad os U Q φ y.1 = j :: l → bad = j.val := by
    rw [h_j_checks]
    cases phBad os U Q φ y.1 with
    | nil => exact ⟨Nat.le_refl _, ⟨fun _ => rfl, fun _ => rfl⟩, nofun⟩
    | cons j l => exact ⟨Nat.le_of_lt j.isLt, ⟨fun h => absurd h (Nat.ne_of_lt j.isLt), nofun⟩, fun _ _ h => by cases h; rfl⟩
  clear h_j_checks
  have xs : (slice inp 1 (inp.size - 1)).size = inp.size - 1 := size_slice (by omega)
  have zx := size_sxOf (show 75040 ≤ sec.size by omega)
  vc_call hold
  vc_call Does.args O (mine_spec O (al := rd sec 1184 = 1) (y := outEnd (U.par Q.hd) - 81920 + 64 * rd inp 0) hx en pa ⟨ov, ra, r3, t21⟩ loc (by omega)
    fun a g => ⟨(((hf a).2 _ φ hφ ov).2.1 r3).2, ((hf a).2 _ φ hφ ov).2.2 g⟩) _ _ (by rw [ee, edd, h_j_hold]) (by rfl)
  have mine := h_j_mine
  clear h_j_mine h_j_hold hold
  have cu := loc.cuts
  rw [pf.1] at cu
  have ck := Fm.com_ok h_j_form loc.fits []
  vc_call Does.args O (j_view.spec O T φ.th (bare y.1.x.com) (zeros 64) _ (slice inp 1 (inp.size - 1)) #[] #[] 8 (rd ix 4) 0 size_zeros t136
    ⟨Nat.le_refl _, by omega, by omega⟩ ⟨ck.1, ck.2.1, ck.2.2.1, Nat.zero_le _⟩
    (by rw [List.append_nil, cut, ← List.take_add, show 8 + (rd ix 4 - 8) = rd ix 4 by omega]; exact cu.2.2.2.2.2.2.2.1) rfl)
    _ _ rfl (by first | rfl | simp only [slice_zero])
  vc_call Does.args O (tests_spec O T cx sh ⟨hφ, ov, r3⟩ rfl loc) _ _ (by rw [ee, edd, enp]) (by rfl)
  obtain ⟨y1, y2, y3, y4⟩ := h_j_tests
  have ok2 : ok ≤ 2 := by
    split at y4
    · rw [y4.1]; split <;> omega
    · omega
  have ow := mine.1
  vc_step 4
  generalize hv : (if live ^^^ good = 1 then 2 + bad else good &&& bit (ok = 1)) = v
  have vc3 := core_cases al mine hlive hgood bb.1 hv
  have eo : word pub_0 6848 = o := (h_load64.1.trans word_slice).symm
  rw [eo] at z4 z5 hf
  clear hv hlive hgood h_load64 cu ck loc pf mine
  have fr : ∀ z, z < d ∨ d + 1536 ≤ z → rd pub z = rd pub_0 z := fun z hz => by
    split at y4
    · have := y4.2.2
      split at this
      · exact this.1.keep z (edd ▸ hz)
      · rw [this]
    · rw [y4.2]
  have sx : ∀ {s s' : Vec}, s.size = sec.size → s'.size = sec.size - 75040 → sxOf (splice s 75040 s') = s' := fun a b => by
    rw [sxOf, size_splice, a]; exact slice_splice_same b (by omega)
  have fit : ok ≠ 0 → FitV (Q.at U).f (Q.at U).G y.1.x.com.ents (phLen φ, 0) := fun g =>
    Classical.byContradiction fun n => by rw [if_neg n] at y4; exact g y4.1
  vc_step 1
  · obtain ⟨a1, ow1, b256, k1⟩ : rd sec 1184 = 1 ∧ Mine Q (rd inp 0) φ y ∧ bad = 256 ∧ ok = 1 := by
      rcases vc3 with g | g | g
      · omega
      · exact ⟨g.1, g.2.1, g.2.2.1, by omega⟩
      · omega
    have ft := fit (by omega)
    rw [if_pos ft] at y4
    have ne : ¬ phEnds os U Q k u φ y.1 := fun g => by have := y4.1; rw [if_pos g] at this; omega
    obtain ⟨⟨rid, fc⟩, hf⟩ := hf a1
    have hh := hf _ φ hφ ov
    vc_call Does.args O (form3_spec O T (pub₁ := pub) cx sh ⟨hφ, ov, r3⟩ fc ⟨hh.1, hh.2.1 r3⟩ ne y4.2.2 ⟨y3, y4.2.1⟩ h_j_view) _ _ (by rw [ee, edd]) (by rfl)
    obtain ⟨t1, t2, t5, t3, t4, t6⟩ := h_j_form3
    vc_step 1
    have ew : word pub_0 6832 = load64_r := (h_load64.1.trans word_slice).symm
    rw [ew] at z1 z2
    vc_step 2
    have zm : (slice sec' o l).size = l := size_slice (by omega)
    have em : (slice sec' o l).toList = _ := t1 ▸ t5.slice
    have hs2 : Has (splice pub w (slice sec' o l)) w (slice sec' o l).toList := Has.splice (by omega)
    have fin : ∀ q q' : Vec, q'.size = pub_0.size → (∀ z, 104704 ≤ z → rd q' z = rd (splice pub w (slice sec' o l)) z) → q.size = pub_0.size → Bnd q 256 → (∀ z, z < 13312 ∨ 104704 ≤ z → rd q z = rd (splice pub w (slice sec' o l)) z) →
        Shown U { Q with phases := Q.phases.set (rd inp 0) (phAfter os U Q V k u φ y.1) } V q →
        R [.reveal [v], .reveal (slice sec' o l).toList, .commit (q.toList, (splice sec 75040 sec').toList), .reply (slice q' w l).toList []] := by
      intro q q' q5 q6 q1 q2 q3 q4
      have eq : (slice q' w l).toList = (slice sec' o l).toList := by
        have := (hs2.keep (q5.trans (size_splice.trans y1).symm) fun z _ _ => q6 z (by omega)).slice
        rwa [length_toList', zm] at this
      rw [eq, em, hc]
      exact E.go _ _ a1 ow1 (bb.2.1.1 b256) ft ne ⟨⟨q1, q2⟩, ⟨size_splice, bs.splice t4⟩,
        fun z hz => ((q3 z (by omega)).trans (rd_splice_out (.inl (by omega)))).trans (fr z (by omega)),
        fun z hz => rd_splice_out (.inl hz), q4, by
          rw [sx rfl sz_sec', eo]; exact ⟨t3, t4, fun z a b c g => t6 z a b c (by omega)⟩⟩
    have b2 : Bnd (splice pub w (slice sec' o l)) 256 := y2.splice t4.slice
    have s2 : (splice pub w (slice sec' o l)).size = pub_0.size := size_splice.trans y1
    have f2 : ∀ z, z < w → rd (splice pub w (slice sec' o l)) z = rd pub z := fun z hz => rd_splice_out (.inl hz)
    generalize splice pub w (slice sec' o l) = p2 at *
    vc_split
    · have r1 : φ.r = 1 := hc
      rw [if_pos r1] at y4
      obtain ⟨L, hL⟩ : ∃ L, phPicks os U Q k u φ y.1 = some L := Option.ne_none_iff_exists'.1 fun g => ne ⟨r1, g⟩
      have ll := y4.2.2.2 L hL
      have pk1 := y4.2.2.1.picks L hL
      have vl := vOf_len (o := os) en ll
      have hb : Has p2 w (body (vOf os Q V φ.I L)) := by
        rw [em, phMsg, if_pos r1, hL, outOf] at hs2
        simp only [Option.getD_some, List.flatten_nil, List.append_nil] at hs2
        rw [(encM_tags _ _).1] at hs2
        exact (has_append.1 hs2).1
      have lb : (body (vOf os Q V φ.I L)).length = 9 * rd p2 (e + 2) := by
        rw [f2 _ (by omega), fr _ (by omega), l2, length_body, vl.1, vl.2, ll]; unfold lenP; dsimp only; omega
      have l22 : (body (vOf os Q V φ.I L)).length ≤ 27 := by rw [length_body, vl.1, vl.2, ll]; unfold lenP; dsimp only; omega
      have b9 := b2 (e + 2)
      vc_call Does.args O (move_run O (dst := d + 1536) hb b2 (by omega) (by omega) (d + 1536) (9 * rd p2 (e + 2)) rfl lb.symm) _ _ rfl rfl
      obtain ⟨⟨u1, u2⟩, u3, u4⟩ := h_j_move
      have bth : Bnd th 256 := Pf.bnd_of_bytes h_j_view (Pf.bytesOf_lt _)
      have sth : th.size = 64 := by rw [size_of_toList h_j_view]; simp [bytesOf]
      vc
      have ad := advance_one cx sh ⟨hφ, ov, r1⟩ ⟨hL, ll, pk1.2⟩ (u1.trans s2)
        ⟨pk1.1.keep (u1.trans (s2.trans y1.symm)) fun z _ g => by
          rw [length_chals, ll] at g; exact (u2 z (by omega)).trans (f2 z (by omega)), edd ▸ u4⟩
        (fun z a b => (u2 z (by omega)).trans ((f2 z (by omega)).trans (fr z (by omega)))) (show th.toList = bytesOf (phTh os φ y.1) from h_j_view)
      rw [ee] at ad
      rw [r1]
      exact fin _ _ (u1.trans s2) (fun z _ => u2 z (by omega)) (by rw [size_wr, size_splice, u1, s2]) ((u3.splice bth).wr (by decide))
        (fun z hz => by rw [rd_wr_ne (by omega), rd_splice_out (by omega), u2 z (by omega)]) ad
    · have r2 : φ.r = 2 := by omega
      rw [if_neg hc] at y4
      vc
      have ad := advance_two (o := os) (pub₂ := p2) (y := y.1) cx sh ⟨hφ, ov, r2⟩ s2 fun z a => (f2 z (by omega)).trans (by rw [y4.2.2])
      rw [ee] at ad
      rw [r2]
      exact fin _ _ s2 (fun _ _ => rfl) (by rw [size_wr, s2]) (b2.wr (by decide)) (fun z hz => rd_wr_ne (by omega)) ad
  vc_step 2
  · obtain ⟨ga, gb⟩ : good = bit (rd sec 1184 = 1 ∧ Mine Q (rd inp 0) φ y) ∧ (good = 1 → bad = 256) := by
      rcases vc3 with g | g | g
      · omega
      · exact ⟨g.2.2.2.1.trans (bit_pos ⟨g.1, g.2.1⟩).symm, fun _ => g.2.2.1⟩
      · exact ⟨g.2.1.trans (bit_neg g.1).symm, fun _ => by omega⟩
    have g1 : good ≤ 1 := ga ▸ bit_le
    have ft := fit (by omega)
    rw [if_pos ft] at y4
    have en' : phEnds os U Q k u φ y.1 := Classical.byContradiction fun g => by have := y4.1; rw [if_neg g] at this; omega
    have sw : sxOf (wr sec 1184 good) = sxOf sec := by rw [sxOf, sxOf, size_wr, slice_wr_out (by omega)]
    vc
    vc_call Does.args O (erase_spec O hx (en.keep ⟨y1, y2⟩ fun z _ _ => fr z (by omega))) _ _ (by rw [ee])
      (by first | rfl | rw [sxOf, slice_wr_out (by omega)])
    obtain ⟨t1, t2, t3⟩ := h_j_erase
    vc
    rw [hc.1]
    have so := sh.over (pub₁ := pub) hK hφ ov (by omega) ⟨y1, fun z hz => fr z (by omega)⟩
    rw [ee] at so
    exact E.quiet _ _ good ft en' ga (fun g => bb.2.1.1 (gb g)) ⟨⟨size_wr.trans y1, y2.wr (by decide)⟩, ⟨size_splice, (bs.wr (by omega)).splice t2⟩,
      fun z hz => (rd_wr_ne (by omega)).trans (fr z (by omega)), fun z hz => rd_splice_out (.inl hz), so, by
        rw [sx size_wr sz_sec', sw]; exact ⟨t1, t2, fun z a b c _ => t3 z a b c (by omega)⟩⟩
  vc
  · rw [hc]
    refine E.kill _ _ (fun n => by first | exact rd_zeros | exact rd_wiped (by first | omega | (rw [size_slice (by omega)]; omega) | simp) n) ?_ (by omega)
    rcases vc3 with g | g | g
    · omega
    · refine .inr ⟨bb.2.1.1 g.2.2.1, fun ft => ?_⟩
      rw [if_pos ft] at y4
      have := y4.1
      split at this <;> omega
    · exact .inl g.1
  · obtain ⟨a1, ow1, lt', ev⟩ : rd sec_0 1184 = 1 ∧ Mine Q (rd inp 0) φ y ∧ bad < 256 ∧ v = 2 + bad := by
      rcases vc3 with g | g | g
      · exact g
      · omega
      · omega
    cases eb : phBad os U Q φ y.1 with
    | nil => have := bb.2.1.2 eb; omega
    | cons j l =>
      have ej := bb.2.2 j l eb
      have : (wr (zeros 1) 0 ((v - 2) % 256)).toList = [j.val] := by
        rw [show (v - 2) % 256 = j.val by omega]; rfl
      rw [this, ev, ej]
      exact E.complain j l _ _ (fun n => by first | exact rd_zeros | exact rd_wiped (by first | omega | (rw [size_slice (by omega)]; omega) | simp) n) a1 ow1 eb (by omega)
end Threshold.JPf
