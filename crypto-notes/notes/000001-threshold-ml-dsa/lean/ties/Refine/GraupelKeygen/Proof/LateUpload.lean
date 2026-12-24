import Refine.GraupelKeygen.Proof.LateUploadOpen
import Refine.GraupelKeygen.Proof.LateUploadRows
/-! # src/late.rs: round 24 leaves -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
open Round24
variable {s : late.Late} {st : Late} {ch : Chan} {L : moulin_mpc.channel.Landed} {l : Landed}
theorem upload_spec (hU : Lawful U) (h : Moved U s st ch L l) (hr : st.round = 23) :
    late.Late.upload s L ⦃ r => Stepped U r (Late.upload calls U { st with ch, round := 24 } l) ⦄ := by
  obtain ⟨s₀, h, es, er, hc, ech, hl⟩ := h
  have ⟨w, _, _, hp, hf⟩ := hU
  obtain ⟨-, c2, c3, c4⟩ := h.channel
  obtain ⟨d1, d2, d3, d4, d5⟩ := h.held
  obtain ⟨k1, k2, -, -⟩ := h.coins
  have op := h.opened; have sh := h.shown; have tot := h.totals.1 (by omega); have rows := h.rows (by omega)
  have own := h.own; have pts := h.points; have ups := h.uploads
  rw [if_pos hr] at op
  rw [if_pos (by omega)] at sh
  have p2 : ch.party := by rw [ech]; exact c2
  have p3 : ch.parties = first st.com.N := by rw [ech]; exact c3
  have p4 : ch.task = none := by rw [ech]; exact c4
  have p5 : ch.sid = st.ch.sid := by rw [ech]
  have p6 : ch.place = st.ch.place := by rw [ech]
  have f1 : s.coins = s₀.coins ∧ s.committee = s₀.committee ∧ s.lasting = s₀.lasting ∧ s.trial = s₀.trial ∧ s.rows = s₀.rows ∧ s.own = s₀.own ∧
      s.opened = s₀.opened ∧ s.shift = s₀.shift ∧ s.public = s₀.public ∧ s.points = s₀.points ∧ s.totals = s₀.totals := by
    rw [es]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := f1
  rw [← g1] at d1; rw [← g2] at d2; rw [← g3] at d4; rw [← g4] at d5; rw [← g5] at rows; rw [← g6] at own
  rw [← g7, ← g8] at op; rw [← g9] at k1 sh; rw [← g10] at pts; rw [← g11] at tot
  rw [hr] at hl er
  clear es g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 h s₀
  have sits : Sits U s { st with ch } := ⟨hc, p2, p3, d2, d3⟩
  have me := sits.place
  unfold late.Late.upload
  refine spec_bind (take_opened_spec w s hl (by rw [p3]; simpa [Parties.IsNew, first] using me) st.pub op.1 op.2) ?_
  rintro ⟨r, s1⟩ h1
  rw [Std.uncurry_apply_pair, Late.upload]
  by_cases c : (l.values Moulin.P 0).getD At.bits 0 = 1 ∧ (l.values Moulin.P 0).getD (At.bits + 1) 0 = 1
  swap
  · rw [if_neg c] at h1
    obtain rfl : r = _ := h1
    rw [branch_err, bind_tc_ok]
    simp only [residual_err, bind_tc_ok, test, if_neg c]
    exact (spec_ok _).2 rfl
  rw [if_pos c] at h1
  obtain ⟨seed, o, sf, fm, om, ρ, tb, e, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  rw [branch_ok, bind_tc_ok]
  simp only [test, if_pos c, ok_bind]
  set v' := openedBy st.pub (l.values Moulin.P 0)
  refine spec_bind Refine.GraupelFhe.Ring.new_spec fun ring hring => ?_
  refine spec_bind (sizes_spec d2) ?_
  rintro ⟨t, n⟩ ⟨et, -⟩
  rw [Std.uncurry_apply_pair]
  refine spec_bind (streams_spec (st := { st with ch }) (p := st.points) hp (by exact ⟨hc, p2, p3, d2, d3⟩) hring t et (by exact pts)) ?_
  rintro _ ⟨z, rfl, hz⟩
  -- LateIs at round 24, for any coins, masks, errors and points
  have next (cs C ow e z p) (hcs : CoinsIs cs C) (hz : Limbs 15420 z.val.val p) (how : Option.Rel (fun o f => OwnIs o f ∧
      (24 ≤ 24 → ints o.errors.val.val = upTo (54 * 61440) (error e))) ow st.masks) : LateIs U
      { s with coins := cs, own := ow, opened := o, shift := sf, forms := fm, «public» := { s.public with omega := om, rho := ρ, table := tb }, points := z }
      { st with ch, round := 24, coins := C, errors := e, pub := v', forms := [1, 1], points := p } := {
    channel := ⟨hc, p2, p3, p4⟩, held := ⟨hcs, d2, d3, d4, d5⟩, round := ⟨er, by norm_num, by norm_num⟩
    waits := fun h => absurd rfl h
    rows := fun _ => by obtain ⟨y, hy, hk⟩ := rows; exact ⟨y, hy, by rw [Late.least, p6]; exact hk⟩
    uploads := up_keep ups (show st.round < 26 ↔ 24 < 26 by omega) (by rw [← p6])
    own := how, coins := ⟨k1, k2.trans p5.symm, e5, e6.trans (by norm_num)⟩, forms := ⟨e4, rfl⟩, points := hz
    opened := (if_neg (by norm_num)).mpr ⟨e2, e3, e7⟩
    table := ⟨fun _ => e8, fun h => absurd h (by norm_num)⟩
    matrix := fun h => absurd h (by norm_num)
    shown := (if_pos (by norm_num)).mpr sh
    totals := ⟨fun _ => tot, fun h => absurd h (by norm_num)⟩
    check := ⟨fun h => absurd h (by norm_num), fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩ }
  simp only [core.option.Option.take]
  cases em : st.masks with
  | none =>
    rw [em] at own next
    cases eo : s.own with
    | some _ => rw [eo] at own; cases own
    | none => exact (spec_ok _).2 ⟨trivial, _, rfl, next s.coins st.coins none st.errors z _ d1 hz .none⟩
  | some f =>
    rw [em] at own next
    cases eo : s.own with
    | none => rw [eo] at own; cases own
    | some ow =>
    rw [eo] at own
    have how : OwnIs ow f := by cases own with | some h => exact h.1
    refine spec_bind (own_rows_spec (st := { st with ch, pub := v' }) hU (by exact ⟨hc, p2, p3, d2, d3⟩) (by exact d1) ow f how seed e1 (by exact e7)) ?_
    rintro ⟨r1, s3, ow1⟩ h3
    dsimp only at h3 ⊢
    cases ek : st.coins.bytes calls .dither "dither" 0 [ch.dg] with
    | error a =>
      rw [ek] at h3
      obtain rfl : r1 = _ := h3
      simp only [Std.uncurry_apply_pair, branch_err, residual_err, bind_tc_ok]
      exact (spec_ok _).2 rfl
    | ok k =>
      rw [ek] at h3
      obtain ⟨y, cs, ze, e, hcs, hze, ly, hy⟩ := h3
      obtain ⟨rfl, e'⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
      refine spec_bind (deal_spec (st := { st with ch }) (p := st.points + ∑ i ∈ Finset.range st.com.T, early U { st with ch } i) hU
        (by exact ⟨hc, p2, p3, d2, d3⟩) hring { ow with errors := ze } f how (by exact hz) y ly) ?_
      rintro ⟨_, m⟩ ⟨⟨z', rfl, hz'⟩, hm⟩
      rw [Std.uncurry_apply_pair]
      refine spec_bind (ct.open_slice_spec _ _) fun _ _ => (spec_ok _).2 ⟨hm.trans (by rw [hy]; rfl), _, rfl, ?_⟩
      exact next cs _ (some { ow with errors := ze }) (lines calls k) z' _ hcs hz' (.some ⟨how, fun _ => hze⟩)
end Refine.GraupelKeygen
