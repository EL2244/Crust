-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Same.Link
import Refine.Flat203.Proof.Same.HeldAbs
/-! # The link on held keys -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_203
open Aggregate.Flat (cat eqR Digested)
variable [X : Ext] {c : Ctx} {a k k' : ℕ} {tr : Reader} {s : St c} {m : Prop}

omit X in
theorem log_words_spec (sh : link.Shape) (h4 : 4 ≤ sh.r.val) (hn : sh.r.val ≤ sh.n.val + 4) (hs : sh.n.val ≤ 64) :
    sh.log_words ⦃ i => i.val = sh.n.val + 4 - sh.r.val + 6 ⦄ := by
  unfold link.Shape.log_words link.LOG_BLOCKS
  have : planes.LOG_WORDS.val = 10 := by simp [planes.LOG_WORDS]
  have := usize_big
  step with high_spec sh h4 hn as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨l, hl⟩
  scalar_tac
omit X in
theorem roots_room (dig : Bool) {g r : ℕ} (hg : g ≠ 0) (hr : r ≤ 7) :
    wMap + wE * r + nw * (dq + if dig then dp else 0) ≤ afterGrind g cap := by
  have := hg
  cases dig <;> simp [afterGrind, wMap, wE, nw, dq, dp, *] <;> omega
omit X in
theorem point_row_spec {T R : Type} [Inhabited T] {I : T → R → Prop} (cp : core.marker.Copy T) (hcp : ∀ x, cp.cloneInst.clone x = ok x)
    (pt : link.Point T) (sh : link.Shape) {n : ℕ} {p q : ℕ → R} (hs : Pt I pt.slot.val n p) (hc : Pt I pt.coefficient.val 8 q)
    (h4 : 4 ≤ sh.r.val) (hn : sh.r.val ≤ n + 4) (h64 : n ≤ 64) :
    link.held.Point.row cp pt sh ⦃ v => Pt I v.val sh.r.val (cat 4 (fun k => q (4 + k)) p) ⦄ := by
  unfold link.held.Point.row
  have := usize_big
  have e4 : (4#usize : Usize).val = 4 := rfl
  step with vec_from hc 4#usize (by decide) as ⟨s0, h0⟩
  step with low_spec sh h4 as ⟨i, hi⟩
  step with vec_to hs i (by omega) as ⟨s1, h1⟩
  have := h0.1
  have := h1.1
  step with joined_spec cp hcp s0 s1 (by simp only [Slice.length]; omega) as ⟨v, hv⟩
  exact hv ▸ (h0.append h1).cast (by omega) fun _ _ => rfl
omit X in
theorem row_sums_spec {dig : Bool} {S : Digested} {x : Points Fq Fp} {pts : primes.Rounds} {start : Fp → Fp} {sh : link.Shape}
    {V : ℕ → ℕ → ℕ} (rows : Slice (Array U64 nRow)) (hsh : ShapeIs sh S)
    (hS : (S.n, S.r) ∈ [(6, 5), (8, 6), (10, 7), (10, 6)]) (hx : RoundsIs pts S.n 4 dig start x) (hr : RowsIs rows.val (2 ^ S.r) V) :
    link.held.row_sums rows sh pts.ring pts.digest ⦃ u v =>
      IsF u (∑ y ∈ range (2 ^ S.r), eqR S.r (cat 4 (fun k => x.xu (4 + k)) x.xs) y * A.of (V y)) ∧
      IsG v (if dig then ∑ y ∈ range (2 ^ S.r), eqR S.r (cat 4 (fun k => x.yu (4 + k)) x.ys) y * B.of fun t => V y (A.d + t)
        else 0) ⦄ := by
  obtain ⟨hn, hr', -⟩ := hsh
  have hb : 4 ≤ S.r ∧ S.r ≤ 7 ∧ 6 ≤ S.n ∧ S.n ≤ 10 := by simp at hS; omega
  unfold link.held.row_sums link.held.Point.is_absent
  step with point_row_spec _ fq_copy pts.ring sh hx.xs hx.xu (by omega) (by omega) (by omega) as ⟨v, hv⟩
  step with ring_rows_spec rows v.deref hr (by simpa [hr'] using hv) (by omega) as ⟨f, hf⟩
  step as ⟨b, hb'⟩
  cases dig
  · rw [if_pos (by simp [hb', (hx.plain (by simp)).2.1])]
    exact (WP.spec_ok _).2 ⟨hf, IsG.zero⟩
  · obtain ⟨h1, h2, -⟩ := hx.digest rfl
    rw [if_neg (by have := h2.1; simp only [hb', List.isEmpty_iff]; intro e; simp [e] at this)]
    step with point_row_spec _ fp_copy pts.digest sh h1 h2 (by omega) (by omega) (by omega) as ⟨v1, hv1⟩
    step with digest_rows_spec rows v1.deref hr (by simpa [hr'] using hv1) (by omega) as ⟨g, hg⟩
    exact ⟨hf, hg⟩
/-- The link, from the points of the rounds over the primes. -/
theorem link_rounds_spec {R : Type} (rn : run.Runner R) (u : R) {dig : Bool} {S : Digested} {x : Points Fq Fp}
    {pts : primes.Rounds} {start : Fp → Fp} {sh : link.Shape} (g : U32) (h : Rep c a k tr s m) (hsh : ShapeIs sh S)
    (hS : (S.n, S.r) ∈ [(6, 5), (8, 6), (10, 7), (10, 6)]) (hx : RoundsIs pts S.n 4 dig start x) (hg : GrindOk g.val)
    (hg0 : g.val ≠ 0) (hk : k' + wE * 2 ≤ cap) :
    link.held.rounds rn tr sh g pts.ring pts.digest u ⦃ o => Agrees (Rep c a k') m (fun lk l => LinkIs lk dig S x l) o.1 o.2
      ((tape c).link (A.d + if dig then B.d else 0) S.r S.wide g.val dig s) ⦄ := by
  have hn := hsh.1
  have hr := hsh.2.1
  have hb : 4 ≤ S.r ∧ S.r ≤ 7 ∧ 6 ≤ S.n ∧ S.n ≤ 10 := by simp at hS; omega
  have hwide : sh.n.val + 4 - sh.r.val + 6 = S.wide := by rw [hn, hr]; rfl
  have := dq_range
  have := usize_big
  unfold link.held.rounds link.held.Point.is_absent Tape.link
  step as ⟨b, hb'⟩
  cases dig
  · rw [if_neg (by simp [hb', (hx.plain (by simp)).2.1])]
    have h0 := read_short_rows_spec h sh.r fq.DEGREE (by omega) (by rw [fq_DEGREE]; omega) (by rw [fq_DEGREE]; omega)
    rw [hr, fq_DEGREE] at h0
    refine Agrees.seq h0 ?_ ?_
    swap
    · rintro ⟨r, tr2⟩ err (rfl : r = _)
      simp [branch_err, residual_err]
    rintro ⟨r, tr1⟩ rows v s1 m1 (rfl : r = _) hrows h1
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    have e1 := fun (k : (ℕ → L) → (ℕ → L) → Soft (St c) (Linked L)) => show ((tape c).grind g.val >>= fun _ =>
        many (tape c).drawWhole (dq + if false then dp else 0) >>= fun η => many (tape c).drawE S.r >>= k η) =
      ((tape c).grind g.val >>= fun _ => many (tape c).drawWhole (dq + if false then dp else 0) >>= fun η =>
        many (tape c).drawE S.r >>= fun τ => pure (η, τ)) >>= fun z => k z.1 z.2 by simp only [bind_assoc, pure_bind]
    have h5 := draw_roots_spec (k' := wMap) rn u h1 sh.r g false hg (roots_room false hg0 (by omega))
    rw [hr] at h5
    refine (congrFun (e1 _) s1).symm ▸ Agrees.seq h5 ?_ ?_
    swap
    · rintro ⟨r, tr2⟩ err (rfl : r = _)
      simp [branch_err, residual_err]
    rintro ⟨r, tr2⟩ ⟨gn, row⟩ ⟨η, τ⟩ s2 m2 (rfl : r = _) ⟨hgn, hτ, -⟩ h2
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
    step with roots_rows_spec rn hgn (by omega) (by simp) rows.deref (Std.Array.empty _).to_slice rfl u (by rw [deref_val]; exact hrows) as ⟨rt, hrt⟩
    step with mle_spec rt.deref row.deref (by rw [deref_val]; exact hrt) (by rw [deref_val]; exact hτ) le_rfl (by omega) as ⟨val, hval⟩
    step with log_words_spec sh (by omega) (by omega) (by omega) as ⟨lw, hlw⟩
    step as ⟨ht, hht⟩
    have hw : ht.val = S.wide + 4 := by omega
    rw [← hw, ← bind_assoc]
    refine Agrees.seq (trees_spec (k' := wMap) (nr := S.r) (w := S.wide) ht h2 ⟨hτ, Pt.nil, hval⟩ (by omega) (by omega)
      (by omega) (by omega) le_rfl caps) ?_ ?_
    swap
    · rintro ⟨r, tr2⟩ err (rfl : r = _)
      simp [branch_err, residual_err]
    rintro ⟨r, tr3⟩ ⟨bits, lvs⟩ o s3 m3 (rfl : r = _) ⟨b1, b2, b3, b4, hl⟩ h3
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Agrees.seq (hw ▸ table_spec false h3 hl (by omega) le_rfl hk) ?_ ?_
    swap
    · rintro ⟨r, tr2⟩ err (rfl : r = _)
      simp [branch_err, residual_err]
    rintro ⟨r, tr4⟩ ⟨pt, vl, mp⟩ z s4 m4 (rfl : r = _) ⟨t1, t2, t3⟩ h4
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step with row_sums_spec rows.deref hsh hS hx (by rw [deref_val]; exact hrows) as ⟨fr, gr, hfr, hgr⟩
    step with bit_claim_spec sh bits.row.deref bits.word.deref bits.bit bits.value (by omega) (by omega) (by omega)
      (by rw [deref_val, hr]; exact b1) (by rw [deref_val, hwide]; exact b2) b3 as ⟨bc, hbc⟩
    refine Agrees.pure ⟨hfr, hgr, ?_, hgn, t1.cast (by omega) fun _ _ => rfl, t2, t3⟩ h4
    rw [hr, hn, show toL bits.value = o.value from b4] at hbc
    exact hbc
  · rw [if_pos (by have := (hx.digest rfl).2.1.1; simp only [hb', List.isEmpty_iff]; intro e; simp [e] at this)]
    have h0 := read_rows_spec h sh.r (by omega)
    rw [hr] at h0
    refine Agrees.seq h0 ?_ ?_
    swap
    · rintro ⟨r, tr2⟩ err (rfl : r = _)
      simp [branch_err, residual_err]
    rintro ⟨r, tr1⟩ rows v s1 m1 (rfl : r = _) hrows h1
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    have e1 := fun (k : (ℕ → L) → (ℕ → L) → Soft (St c) (Linked L)) => show ((tape c).grind g.val >>= fun _ =>
        many (tape c).drawWhole (dq + if true then dp else 0) >>= fun η => many (tape c).drawE S.r >>= k η) =
      ((tape c).grind g.val >>= fun _ => many (tape c).drawWhole (dq + if true then dp else 0) >>= fun η =>
        many (tape c).drawE S.r >>= fun τ => pure (η, τ)) >>= fun z => k z.1 z.2 by simp only [bind_assoc, pure_bind]
    have h5 := draw_roots_spec (k' := wMap) rn u h1 sh.r g true hg (roots_room true hg0 (by omega))
    rw [hr] at h5
    refine (congrFun (e1 _) s1).symm ▸ Agrees.seq h5 ?_ ?_
    swap
    · rintro ⟨r, tr2⟩ err (rfl : r = _)
      simp [branch_err, residual_err]
    rintro ⟨r, tr2⟩ ⟨gn, row⟩ ⟨η, τ⟩ s2 m2 (rfl : r = _) ⟨hgn, hτ, -⟩ h2
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
    step with roots_rows_spec rn hgn (by omega) (by simp) rows.deref (Std.Array.empty _).to_slice rfl u (by rw [deref_val]; exact hrows) as ⟨rt, hrt⟩
    step with mle_spec rt.deref row.deref (by rw [deref_val]; exact hrt) (by rw [deref_val]; exact hτ) le_rfl (by omega) as ⟨val, hval⟩
    step with log_words_spec sh (by omega) (by omega) (by omega) as ⟨lw, hlw⟩
    step as ⟨ht, hht⟩
    have hw : ht.val = S.wide + 4 := by omega
    rw [← hw, ← bind_assoc]
    refine Agrees.seq (trees_spec (k' := wMap) (nr := S.r) (w := S.wide) ht h2 ⟨hτ, Pt.nil, hval⟩ (by omega) (by omega)
      (by omega) (by omega) le_rfl caps) ?_ ?_
    swap
    · rintro ⟨r, tr2⟩ err (rfl : r = _)
      simp [branch_err, residual_err]
    rintro ⟨r, tr3⟩ ⟨bits, lvs⟩ o s3 m3 (rfl : r = _) ⟨b1, b2, b3, b4, hl⟩ h3
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Agrees.seq (hw ▸ table_spec true h3 hl (by omega) le_rfl hk) ?_ ?_
    swap
    · rintro ⟨r, tr2⟩ err (rfl : r = _)
      simp [branch_err, residual_err]
    rintro ⟨r, tr4⟩ ⟨pt, vl, mp⟩ z s4 m4 (rfl : r = _) ⟨t1, t2, t3⟩ h4
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step with row_sums_spec rows.deref hsh hS hx (by rw [deref_val]; exact hrows) as ⟨fr, gr, hfr, hgr⟩
    step with bit_claim_spec sh bits.row.deref bits.word.deref bits.bit bits.value (by omega) (by omega) (by omega)
      (by rw [deref_val, hr]; exact b1) (by rw [deref_val, hwide]; exact b2) b3 as ⟨bc, hbc⟩
    refine Agrees.pure ⟨hfr, hgr, ?_, hgn, t1.cast (by omega) fun _ _ => rfl, t2, t3⟩ h4
    rw [hr, hn, show toL bits.value = o.value from b4] at hbc
    exact hbc

end Refine.Flat203.Code
