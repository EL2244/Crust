import MoulinProg.OPhase0
import MoulinProg.OForm
import MoulinProg.SFormA
import MoulinProg.SRead
/-! The run of a reply in a phase. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle) {U : Setup} {Q : SP} {V : List Nat} {k : Key}

theorem core_plan {φ : RPhase} (hb : Q.hd.kind = .batch) {np key : Nat} (hn : np = if φ.r = 1 then 10 else 2 * (nonces φ.I).length)
    (hk : key = if φ.r = 1 then 64 else 0) : (if 16 = 16 then
      { ent := on (span (U.par Q.hd) 0 (U.par Q.hd).S.length) (np, 0), tag := fun j => j ∈ span (U.par Q.hd) 0 (U.par Q.hd).S.length ∧ j ≠ Q.i,
        key := key, rc := 0 } else
      { sym := on ((span (U.par Q.hd) 0 (U.par Q.hd).S.length).filter (· ≠ Q.i)) (np, 0),
        tag := fun j => j ∈ span (U.par Q.hd) 0 (U.par Q.hd).S.length ∧ j ≠ Q.i, key := key, rc := 0 } : Plan) = phasePlan U Q φ := by
  have a := at_signers (U := U) hb
  rw [if_pos rfl, span, List.drop_zero, a.2.2, ← a.1, hn, hk, phasePlan]
  split <;> rfl
theorem core_roots (φ : RPhase) : (phasePlan U Q φ).roots = false := by
  unfold phasePlan
  split <;> rfl
theorem reply_core {os : Ops} {u : Nat → Fq} {rid : Y} {φ : RPhase} {t lk : Nat} (T : Tied O os) {pub sec inp : Vec}
    (cx : PCtx U Q k u pub (hdOf pub)) (sh : Shown U Q V pub) (sz : Sizes U Q pub sec)
    (fc : FCtx os U Q rid (hdOf pub) (sxOf sec) (ksOf sec) (word pub 9024)) (bs : Bnd sec 256) (bi : Bnd inp 256) (lk8 : lk < 256)
    (hφ : Q.phases[t]? = some φ) (ov : φ.over = false) (r3 : φ.r < 3)
    (hh : (∀ a ∈ nonces φ.I, Att Q a (sxOf sec) 0) ∧ (φ.r < 3 → (∀ v ∈ kitsOf V φ.I, NonceKit U Q v (sxOf sec) 0) ∧ Ext U Q (phNo φ.I) (sxOf sec) 0) ∧
      (φ.r = 1 → (Q.psk.getD t []).length = 64 ∧ Has (sxOf sec) (outEnd (U.par Q.hd) - 110592 + 64 * t) (Q.psk.getD t [])))
    (R : Vec → Vec → Nat → Events → Prop) (e0 : (phasePlan U Q φ).read inp.toList = none → R pub sec 0 [])
    (e1 : ∀ g, (phasePlan U Q φ).read inp.toList = some g → (¬ PhGood os U Q t φ g → R pub sec 0 [.reveal [0]]) ∧
      (PhGood os U Q t φ g → ∀ q : Vec, (phEnds os U Q k u φ g.1 → q.size = pub.size ∧ Bnd q 256 →
          (∀ z, z < data t ∨ data t + 1536 ≤ z → rd q z = rd pub z) → R q sec 0 [.reveal [1]]) ∧
        (¬ phEnds os U Q k u φ g.1 → ∀ s, PhAfter U Q { Q with phases := Q.phases.set t (phAfter os U Q V k u φ g.1) } V []
          (if φ.r = 1 then [] else kitsOf V φ.I) (if φ.r = 1 then [] else [phNo φ.I]) pub sec q s →
          Has q (108800 + word pub 9008) (outOf (phMsg os U Q V k u φ g.1 lk)) →
          R q s (outOf (phMsg os U Q V k u φ g.1 lk)).length [.reveal [1], .reveal (outOf (phMsg os U Q V k u φ g.1 lk))]))) :
    j_reply.Shows O [t, φ.r, lk] [pub, sec, slice pub 8736 608, inp] fun l out ms => R (out 0) (out 1) l ms := by
  have bp := cx.bnd
  have hK := sz.1
  have n7 : rd pub 8743 = (U.par Q.hd).S.length := (cx.copy 7 (by omega)).trans cx.par.par.2.2.2.2.2.2.1
  have sS := signers_le cx.ok
  have oe : 110592 ≤ outEnd (U.par Q.hd) := by unfold outEnd; rw [if_pos (show (U.par Q.hd).kind = .batch from cx.batch.1)]; omega
  have hold := hold_run O fc.toHCtx sz
  obtain ⟨-, z1, z2, z3, z4, z5, z6, z7, -, -⟩ := id sz
  have zx := size_sxOf (show 85672 ≤ sec.size by omega)
  have pa := sh.phases.2 _ φ hφ
  obtain ⟨-, t21, ra, rb, en⟩ := sh.place hK ⟨by omega, bp⟩ hφ
  obtain ⟨-, l72, l136, lp, -⟩ := pa.live ov
  have l2 := pa.set.1
  have n4 := en.shape.2.2.1
  have par : Params (U.par Q.hd) Q.i (slice pub 8736 608) := cx.par
  have shd := par.size
  have bhd := par.bnd
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = pub := ⟨_, rfl⟩
  vc_start
  vc_step 3
  have ee : entry t = e := he.symm
  have edd : d = data t := hd
  rw [ee] at l136 l2
  have enp0 : np = if φ.r = 1 then 10 else 2 * (nonces φ.I).length := by rw [hnp, l2]
  have enp : np = phLen φ := by
    rw [enp0, phLen]; split
    · rfl
    · exact (lp (by omega)).1.symm
  have np8 : np ≤ 10 := by rw [enp0]; split <;> omega
  have dd : 26880 ≤ d ∧ d + 2048 ≤ 108800 := by omega
  clear hd hnp
  vc_step 1
  vc_call Does.args O (j_form.spec O _ _ (zeros 2320) _ 0 (U.par Q.hd).S.length np 0 16 (if φ.r = 1 then 64 else 0) 0 par cx.sorted rfl
    (by omega) (.inl rfl) ⟨by omega, by omega, by split <;> omega, by omega⟩) _ _ (by rw [n7]) rfl
  rw [core_plan cx.batch.1 enp0 rfl] at h_j_form
  vc_call j_read.spec O (phasePlan U Q φ) _ _ _ size_zeros h_j_form bi
  obtain ⟨x1, x2, x3⟩ := h_j_read
  vc_split
  rotate_left
  · have E := e0 (Option.not_isSome_iff_eq_none.1 fun c => hc (x2.trans (bit_pos c)))
    vc
    vc_split
    · exact absurd hc (by omega)
    vc
    · exact absurd hc (by omega)
    · exact E
    · exact absurd hc (by omega)
  obtain ⟨g, hy⟩ := Option.isSome_iff_exists.1 (bit_eq_one.1 (x2.symm.trans hc))
  have loc := x3 g hy
  obtain ⟨E1, E2⟩ := e1 g hy
  clear e0 e1 x2 x3
  vc_step 1
  vc_call Does.args O (counted_spec O T (a := zeros 10) fc.toHCtx fc.ks_ok fc.pk en pa ⟨ov, ra, r3, t21⟩ z3 size_zeros h_j_form loc hold (by omega)
    fun c => ⟨(hh.2.1 r3).2, hh.2.2 c⟩) _ _ (by rw [enp]) (by rfl)
  obtain ⟨y0, y3, y4⟩ := h_j_counted
  vc_step 2
  by_cases pg : PhGood os U Q t φ g
  case neg =>
    have E := E1 pg
    rw [bit_neg pg] at y0
    vc
    vc_split
    · exact absurd hc (by omega)
    vc
    · exact absurd hc (by omega)
    · rw [y0]; exact E
    · exact absurd hc (by omega)
  rw [bit_pos pg] at y0
  have E := E2 pg
  have op := y4 y0
  clear E1 E2 y4 hold
  vc_cut go = bit (¬ phEnds os U Q k u φ g.1) ∧ if φ.r = 1 then Picked (data t) (phPicks os U Q k u φ g.1) p0 pub ∧
    ∀ z, phPicks os U Q k u φ g.1 = some z → z.length = 2 * (nonces φ.I).length else pub = p0
  · vc_split
    · have m8 : phLen φ = 10 := if_pos hc.2
      vc_call Does.args O (picks_spec O T (a := a) (ψ := phOpen U Q φ g.1) cx en l72 (edd ▸ dd) (by rw [phOpen, m8]; exact tab_len ..)
        ⟨y3, fun n hn => op n (by omega)⟩) _ _ (by rw [ee, edd]) rfl
      obtain ⟨p1, p2, p3⟩ := h_j_picks
      vc
      rw [if_pos hc.2, hp0]
      refine ⟨p1.trans (bit_congr ?_), p2, p3⟩
      unfold phEnds phPicks
      cases picksW os k u φ.μ (phOpen U Q φ g.1) φ.I <;> simp [hc.2]
    · have r2 : φ.r ≠ 1 := by omega
      vc
      rw [if_neg r2, bit_pos (show ¬ phEnds os U Q k u φ g.1 from fun c => r2 c.1)]
      exact ⟨by omega, hp0.symm⟩
  obtain ⟨c1, c2⟩ := hcut
  subst hp0
  obtain ⟨y1, y2, fr⟩ : pub.size = p0.size ∧ Bnd pub 256 ∧ ∀ z, z < d ∨ d + 1536 ≤ z → rd pub z = rd p0 z := by
    split at c2
    · exact ⟨c2.1.size.1, c2.1.size.2, fun z hz => c2.1.keep z (edd ▸ hz)⟩
    · rw [c2]; exact ⟨rfl, bp, fun _ _ => rfl⟩
  vc_split
  rotate_left
  · have E := (E pub).1 (Classical.byContradiction fun c => hc (c1.trans (bit_pos c))) ⟨y1, y2⟩ (edd ▸ fr)
    vc
    rw [y0]
    exact E
  have ne : ¬ phEnds os U Q k u φ g.1 := bit_eq_one.1 (c1.symm.trans hc)
  vc_step 1
  have eo : word p0 9024 = o := (h_load64.1.trans word_slice).symm
  rw [eo] at z4 z5 fc
  clear h_load64
  vc_step 1
  have ew : word p0 9008 = load64_r := (h_load64.1.trans word_slice).symm
  rw [ew] at z1 z2
  vc_step 1
  have y64 : (bytesOf φ.th).length = 64 := by simp [bytesOf]
  have t136 : (slice pub (e + 136) 64).toList = bytesOf φ.th := by
    have := (l136.keep y1 fun z _ c => fr z (by rw [y64] at c; omega)).slice
    rwa [y64] at this
  have cu := loc.cuts
  rw [core_roots] at cu
  have ck := Fm.com_ok h_j_form loc.fits []
  vc_call Does.args O (j_view.spec O T φ.th (bare g.1.x.com) (zeros 64) _ inp #[] #[] 8 (rd ix 4) 0 size_zeros t136
    ⟨Nat.le_refl _, by omega, by omega⟩ ⟨ck.1, ck.2.1, ck.2.2.1, Nat.zero_le _⟩
    (by rw [List.append_nil, cut, ← List.take_add, show 8 + (rd ix 4 - 8) = rd ix 4 by omega]; exact cu.2.2.2.2.2.2.2.1) rfl)
    _ _ rfl (by first | rfl | simp only [slice_zero])
  clear cu ck loc
  have sx : ∀ {s s' : Vec}, s.size = sec.size → s'.size = sec.size - 85672 → sxOf (splice s 85672 s') = s' := fun a b => by
    rw [sxOf, size_splice, a]; exact slice_splice_same b (by omega)
  vc_call Does.args O (form3_spec O T (pub₁ := pub) cx sh ⟨hφ, ov, r3⟩ fc ⟨hh.1, hh.2.1 r3⟩ ne c2 ⟨y3, op⟩ h_j_view lk8) _ _ (by rw [ee, edd]) (by rfl)
  obtain ⟨t1, t2, t5, t3, t4, t6⟩ := h_j_form3
  vc_step 1
  have zm : (slice sec' o l).size = l := size_slice (by omega)
  have em : (slice sec' o l).toList = outOf (phMsg os U Q V k u φ g.1 lk) := by rw [t1]; exact t5.slice
  have hs2 : Has (splice pub w (slice sec' o l)) w (slice sec' o l).toList := Has.splice (by omega)
  have fin : ∀ q : Vec, q.size = p0.size → Bnd q 256 → (∀ z, z < 17408 ∨ 108800 ≤ z → rd q z = rd (splice pub w (slice sec' o l)) z) →
      Shown U { Q with phases := Q.phases.set t (phAfter os U Q V k u φ g.1) } V q →
      R q (splice sec 85672 sec') l [.reveal [good], .reveal (slice sec' o l).toList] := by
    intro q q1 q2 q3 q4
    have hq := hs2.keep (q1.trans (size_splice.trans y1).symm) fun z _ _ => q3 z (by omega)
    rw [em] at hq
    rw [em, y0, t1]
    exact (E q).2 ne _ ⟨⟨q1, q2⟩, ⟨size_splice, bs.splice t4⟩,
      fun z hz => ((q3 z (by omega)).trans (rd_splice_out (.inl (by omega)))).trans (fr z (by omega)),
      fun z hz => rd_splice_out (.inl hz), q4, by
        rw [sx rfl sz_sec', eo]; exact ⟨t3, t4, fun z a b c g => t6 z a b c (by omega)⟩⟩ (by rw [ew, ← hw]; exact hq)
  have b2 : Bnd (splice pub w (slice sec' o l)) 256 := y2.splice t4.slice
  have s2 : (splice pub w (slice sec' o l)).size = p0.size := size_splice.trans y1
  have f2 : ∀ z, z < w → rd (splice pub w (slice sec' o l)) z = rd pub z := fun z hz => rd_splice_out (.inl hz)
  generalize splice pub w (slice sec' o l) = p2 at *
  vc_split
  · have r1 : φ.r = 1 := hc
    rw [if_pos r1] at c2
    obtain ⟨L, hL⟩ : ∃ L, phPicks os U Q k u φ g.1 = some L := Option.ne_none_iff_exists'.1 fun c => ne ⟨r1, c⟩
    have ll := c2.2 L hL
    have pk1 := c2.1.picks L hL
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
      ⟨pk1.1.keep (u1.trans (s2.trans y1.symm)) fun z _ c => by
        rw [length_chals, ll] at c; exact (u2 z (by omega)).trans (f2 z (by omega)), edd ▸ u4⟩
      (fun z a b => (u2 z (by omega)).trans ((f2 z (by omega)).trans (fr z (by omega)))) (show th.toList = bytesOf (phTh os φ g.1) from h_j_view)
    rw [ee] at ad
    have F := fin _ (by rw [size_wr, size_splice, u1, s2]) ((u3.splice bth).wr (by decide))
      (fun z hz => by rw [rd_wr_ne (by omega), rd_splice_out (by omega), u2 z (by omega)]) ad
    rw [r1]
    exact F
  · have r2 : φ.r = 2 := by omega
    rw [if_neg hc] at c2
    vc
    have ad := advance_two (o := os) (pub₂ := p2) (y := g.1) cx sh ⟨hφ, ov, r2⟩ s2 fun z a => (f2 z (by omega)).trans (by rw [c2])
    rw [ee] at ad
    have F := fin _ (by rw [size_wr, s2]) (b2.wr (by decide)) (fun z hz => rd_wr_ne (by omega)) ad
    rw [r2]
    exact F
end Threshold.JPf
