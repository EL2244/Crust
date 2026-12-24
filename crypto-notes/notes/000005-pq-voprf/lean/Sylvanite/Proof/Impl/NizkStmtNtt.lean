import Sylvanite.Proof.Impl.NizkStmtDefs
import Sylvanite.Proof.Impl.NizkVecF
/-! Transforms of several ring elements at once. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
variable {q N logn : ℕ} {ψ : ZMod q} {z : zq.Zq} {t : ntt.Ntt}

/-- The coefficients `a`, conjugated if `b`. -/
def cjf (b : Bool) (N : ℕ) (a : ℕ → ZMod q) (c : ℕ) : ZMod q := if b = true ∧ c ≠ 0 then -a (N - c) else a c

theorem lane_lt {c l n w : ℕ} (hc : c < n) (hl : l < w) : c * w + l < n * w := by nlinarith

theorem lane_inj {c c' l l' w : ℕ} (hl : l < w) (hl' : l' < w) : c * w + l = c' * w + l' ↔ c = c' ∧ l = l' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h1 : (c * w + l) / w = (c' * w + l') / w := by rw [h]
  have h2 : (c * w + l) % w = (c' * w + l') % w := by rw [h]
  simp only [Nat.add_comm (_ * w), Nat.add_mul_div_right _ _ (by omega : 0 < w), Nat.div_eq_of_lt hl,
    Nat.div_eq_of_lt hl', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl'] at h1 h2
  omega

theorem put_lane_spec (h : Zq.WF z q) (v out : Slice U64) (deg w l : Usize) (b : Bool) {f g} (hp : 0 < deg.val)
    (hv : IsVec q (w.val * deg.val) v.val f) (ho : IsVec q (deg.val * w.val) out.val g) (hl : l.val < w.val) :
    nizk_stmt.put_lane z v deg w l b out ⦃ r => ∃ g', IsVec q (deg.val * w.val) r.val g' ∧
      ∀ c < deg.val, ∀ l' < w.val, g' (c * w.val + l') =
        if l' = l.val then cjf b deg.val (fun c => f (l.val * deg.val + c)) c else g (c * w.val + l') ⦄ := by
  have lv := hv.len
  have lo := ho.len
  have b1 : (l.val + 1) * deg.val ≤ w.val * deg.val := Nat.mul_le_mul_right _ hl
  have b2 : l.val * deg.val ≤ (l.val + 1) * deg.val := Nat.mul_le_mul_right _ (by omega)
  have b0 : l.val < deg.val * w.val := by simpa using lane_lt hp hl
  unfold nizk_stmt.put_lane
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with range_spec v i i2 (by rw [hi, hi2, hi1]; exact b2) (by rw [hi2, hi1, lv]; exact b1) as ⟨a, ha⟩
  have hA : IsVec q deg.val a.val fun c => f (l.val * deg.val + c) := by
    rw [ha, hi]; exact (hv.slice (by rw [hi2, hi1]; exact b1)).cast (by rw [hi2, hi1]; ring_nf; omega)
  have la := hA.len
  step with idx_spec as ⟨x, hx⟩
  step with upd_spec as ⟨s, hs⟩
  have hx' := hA.get hp
  rw [← hx] at hx'
  unfold nizk_stmt.put_lane_loop
  apply loop.spec_decr_nat (fun (p : Slice U64 × Usize) => deg.val - p.2.val)
    (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ deg.val ∧ ∃ g', IsVec q (deg.val * w.val) p.1.val g' ∧
      ∀ c < deg.val, ∀ l' < w.val, g' (c * w.val + l') =
        if l' = l.val ∧ c < p.2.val then cjf b deg.val (fun c => f (l.val * deg.val + c)) c else g (c * w.val + l'))
  · rintro ⟨o, c⟩ ⟨h1, h2, g', h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold nizk_stmt.put_lane_loop.body
    split
    · have hc : c.val < deg.val := by scalar_tac
      have := lane_lt hc hl
      have lo' := h3.len
      have key : (if b then (do let i1 ← deg - c; let i2 ← Slice.index_usize a i1; zq.Zq.neg z i2)
          else Slice.index_usize a c) ⦃ y => y.val < q ∧
            (y.val : ZMod q) = cjf b deg.val (fun c => f (l.val * deg.val + c)) c.val ⦄ := by
        split
        · step as ⟨j, hj⟩
          step with idx_spec as ⟨u, hu⟩
          have := hA.get (i := j.val) (by omega)
          rw [← hu] at this
          step with neg_spec h u this.1 as ⟨y, hy, hy'⟩
          refine ⟨hy, ?_⟩
          rw [hy', this.2, cjf, if_pos ⟨‹_›, by omega⟩, hj]
        · step with idx_spec as ⟨u, hu⟩
          have := hA.get hc
          rw [← hu] at this
          refine ⟨this.1, ?_⟩
          rw [this.2, cjf, if_neg fun e => ‹¬_› e.1]
      step with key as ⟨y, hy, hy'⟩
      step as ⟨j, hj⟩
      step as ⟨j1, hj1⟩
      step with upd_spec as ⟨s', hs'⟩
      step as ⟨c1, hc1⟩
      refine ⟨by omega, by omega, ⟨_, hs' ▸ h3.set (by omega) hy, fun c' hc' l' hl' => ?_⟩, by omega⟩
      rw [hj1, hj, h4 c' hc' l' hl', hc1]
      simp only [lane_inj hl' hl]
      split_ifs <;> first | rfl | omega | (rename_i e _ _; rw [hy', e.1]) | (rename_i e _; rw [hy', e.1])
    · have : c.val = deg.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨g', h3, fun c' hc' l' hl' => ?_⟩
      rw [h4 c' hc' l' hl']; simp [this, hc']
  · refine ⟨le_rfl, hp, _, hs ▸ ho.set b0 hx'.1, fun c' hc' l' hl' => ?_⟩
    have e : c' * w.val + l' = l.val ↔ c' = 0 ∧ l' = l.val := by simpa using lane_inj (c' := 0) hl' hl
    simp only [e]
    have : (1#usize).val = 1 := rfl
    split_ifs with e1 e2
    · rw [hx'.2, e1.1]; simp [cjf]
    · omega
    · omega
    · rfl

theorem interleave_spec (h : Zq.WF z q) (v : Slice U64) (deg w : Usize) (b : Bool) {f} (hp : 0 < deg.val)
    (hv : IsVec q (w.val * deg.val) v.val f) :
    nizk_stmt.interleave z v deg w b ⦃ r => r.val.length = deg.val * w.val ∧ Bd q r.val ∧
      ∀ c < deg.val, ∀ l < w.val, vw q r.val (c * w.val + l) = cjf b deg.val (fun c => f (l * deg.val + c)) c ⦄ := by
  have lv := hv.len
  unfold nizk_stmt.interleave
  step as ⟨n, hn⟩
  step with zeros_isVec h.pos as ⟨o, ho⟩
  unfold nizk_stmt.interleave_loop
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => w.val - p.2.val)
    (fun p => p.2.val ≤ w.val ∧ ∃ g, IsVec q (deg.val * w.val) p.1.val g ∧
      ∀ c < deg.val, ∀ l < p.2.val, g (c * w.val + l) = cjf b deg.val (fun c => f (l * deg.val + c)) c)
  · rintro ⟨o, l⟩ ⟨h1, g, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold nizk_stmt.interleave_loop.body
    split
    · have hl : l.val < w.val := by scalar_tac
      step with deref_mut_spec as ⟨s, back, hs, hb⟩
      step with put_lane_spec h v s deg w l b hp hv (hs ▸ h2) hl as ⟨g', s1, h4, h5⟩
      step as ⟨l1, hl1⟩
      refine ⟨by omega, ⟨g', by rw [hb]; exact h4, fun c hc l' hl' => ?_⟩, by omega⟩
      rw [h5 c hc l' (by omega)]
      split_ifs with e
      · rw [e]
      · exact h3 c hc l' (by omega)
    · have : l.val = w.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨h2.len, h2.bd, fun c hc l' hl' => (h2.val _ (lane_lt hc hl')).trans (h3 c hc l' (by omega))⟩
  · exact ⟨by simp, _, hn ▸ ho, fun _ _ _ hl => absurd hl (by simp)⟩

theorem get_lane_spec (v : Slice U64) (deg w l : Usize) (hv : v.val.length = deg.val * w.val) (hb : Bd q v.val)
    (hl : l.val < w.val) :
    nizk_stmt.get_lane v deg w l ⦃ r => IsVec q deg.val r.val fun c => vw q v.val (c * w.val + l.val) ⦄ := by
  unfold nizk_stmt.get_lane nizk_stmt.get_lane_loop
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => deg.val - p.2.val)
    (fun p => p.2.val ≤ deg.val ∧ IsVec q p.2.val p.1.val fun c => vw q v.val (c * w.val + l.val))
  · rintro ⟨o, c⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_stmt.get_lane_loop.body
    split
    · have hc : c.val < deg.val := by scalar_tac
      have := lane_lt hc hl
      have := h2.len
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step with idx_spec as ⟨x, hx⟩
      step as ⟨o1, ho1⟩
      step as ⟨c1, hc1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, hc1]
      exact h2.push (hx ▸ hb _ (by omega)) (by rw [hx, hi1, hi]; rfl)
    · have : c.val = deg.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, by simpa using IsVec.nil _⟩

theorem push_lane_spec (h : Zq.WF z q) (v : Slice U64) (deg w l : Usize) (b : Bool) (out : VecU) {n g}
    (hp : 0 < deg.val) (hv : v.val.length = deg.val * w.val) (hb : Bd q v.val) (hl : l.val < w.val)
    (ho : IsVec q n out.val g) (hn : n + deg.val ≤ Usize.max)
    (hg : ∀ c < deg.val, g (n + c) = cjf b deg.val (fun c => vw q v.val (c * w.val + l.val)) c) :
    nizk_stmt.push_lane z v deg w l b out ⦃ r => IsVec q (n + deg.val) r.val g ⦄ := by
  have b0 : l.val < deg.val * w.val := by simpa using lane_lt hp hl
  have lo := ho.len
  unfold nizk_stmt.push_lane
  step with idx_spec as ⟨x, hx⟩
  step as ⟨o1, ho1⟩
  unfold nizk_stmt.push_lane_loop
  apply loop.spec_decr_nat (fun (p : Bool × VecU × Usize) => deg.val - p.2.2.val)
    (fun p => p.1 = b ∧ 1 ≤ p.2.2.val ∧ p.2.2.val ≤ deg.val ∧ IsVec q (n + p.2.2.val) p.2.1.val g)
  · rintro ⟨b', o, c⟩ ⟨rfl, h0, h1, h2⟩
    dsimp only at h0 h1 h2 hg ⊢
    unfold nizk_stmt.push_lane_loop.body
    split
    · have hc : c.val < deg.val := by scalar_tac
      have := h2.len
      split
      · have := lane_lt (c := deg.val - c.val) (n := deg.val) (by omega) hl
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step with idx_spec v i2 (by rw [hi2, hi1, hi]; scalar_tac) as ⟨u, hu⟩
        step with neg_spec h u (hu ▸ hb _ (by rw [hi2, hi1, hi]; omega)) as ⟨y, hy, hy'⟩
        step as ⟨o2, ho2⟩
        step as ⟨c1, hc1⟩
        refine ⟨‹_ = true›.symm, by omega, by omega, ?_, by omega⟩
        rw [ho2, hc1]
        refine h2.push hy ?_
        rw [hg _ hc, cjf, if_pos ⟨‹_›, by omega⟩, hy', hu, hi2, hi1, hi]; rfl
      · have := lane_lt hc hl
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        step with idx_spec as ⟨u, hu⟩
        step as ⟨o2, ho2⟩
        step as ⟨c1, hc1⟩
        refine ⟨(Bool.eq_false_iff.2 ‹_›).symm, by omega, by omega, ?_, by omega⟩
        rw [ho2, hc1]
        refine h2.push (hu ▸ hb _ (by omega)) ?_
        rw [hg _ hc, cjf, if_neg fun e => ‹¬_› e.1, hu, hi1, hi]; rfl
    · have : c.val = deg.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · refine ⟨rfl, le_rfl, hp, ?_⟩
    rw [ho1]
    refine ho.push (hx ▸ hb _ (by omega)) ?_
    have := hg 0 hp
    simp only [cjf, ne_eq, not_true, and_false, if_false, zero_mul, zero_add, add_zero] at this
    rw [this, hx]; rfl

variable [NeZero N]

theorem coeff_cj (b : Bool) (a : Neg (ZMod q) N) (c : ℕ) (hc : c < N) :
    Neg.coeff (cj b a) ⟨c, hc⟩ = cjf b N (ext0 (Neg.coeff a)) c := by
  unfold cj cjf
  cases b
  · simp [ext0, hc]
  · simp only [if_true, true_and, Neg.coeff_conj, Fin.ext_iff, Fin.val_zero]
    split_ifs with e1 e2
    · exact absurd e1 e2
    · subst e1; simp only [ext0, hc, dif_pos]; rfl
    · have : N - c < N := by omega
      simp only [ext0, this, dif_pos]
      exact congrArg (fun i => -Neg.coeff a i) (Fin.ext (by simp [Fin.neg_def, Nat.mod_eq_of_lt this]))

theorem nv_eq (h : ψ ^ N = -1) (c : ℕ) (a : Neg (ZMod q) N) :
    nv logn h c a = ∑ j ∈ range N, ext0 (Neg.coeff a) j * nttPoint logn ψ c ^ j := by
  conv_lhs => rw [← Neg.ofCoeff_coeff a]
  rw [nv, Neg.evalAt_ofCoeff, Finset.sum_range]
  simp [ext0]

omit [NeZero N] in
theorem cjf_congr (b : Bool) {a a' : ℕ → ZMod q} (h : ∀ c < N, a c = a' c) {c} (hc : c < N) :
    cjf b N a c = cjf b N a' c := by
  unfold cjf; split_ifs with e
  · rw [h _ (by omega)]
  · exact h _ hc

theorem ntt_many_spec (h : NttOk z t q N logn ψ) (v : Slice U64) (deg w : Usize) (conj : Bool) {f}
    (hd : deg.val = N) (hv : IsVec q (w.val * N) v.val f) :
    nizk_stmt.ntt_many z t v deg w conj
      ⦃ o => HatRows logn h.root w.val o.val fun i => cj conj (ringF N f i) ⦄ := by
  subst hd
  have hp := NeZero.pos deg.val
  unfold nizk_stmt.ntt_many
  step with interleave_spec h.zq v deg w conj hp hv as ⟨x, x1, x2, x3⟩
  step with deref_mut_spec as ⟨s, back, hs, hb⟩
  step with h.does.fwd s w.val (by rw [hs, x1, ← h.hN]) (hs ▸ x2) as ⟨s1, y1, y2, y3⟩
  rw [← h.hN] at y3
  unfold nizk_stmt.ntt_many_loop HatRows
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec VecU × Usize) => w.val - p.2.val)
    (fun p => p.2.val ≤ w.val ∧ IsMat q p.2.val deg.val p.1.val
      fun i c => nv logn h.root c (cj conj (ringF deg.val f i)))
  · rintro ⟨o, l⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_stmt.ntt_many_loop.body
    split
    · have hl : l.val < w.val := by scalar_tac
      have := h2.len
      step with get_lane_spec (q := q) _ deg w l (by rw [val_deref, hb, y1, hs, x1]) (by rw [val_deref, hb]; exact y2) hl
        as ⟨r, hr⟩
      step as ⟨o1, ho1⟩
      step as ⟨l1, hl1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, hl1]
      refine h2.push (hr.congr fun c hc => ?_)
      rw [val_deref, hb, y3 c hc _ hl, nv_eq]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      rw [hs, x3 j hj _ hl, ext0, dif_pos hj, coeff_cj]
      congr 1
      exact cjf_congr _ (fun c hc => by simp [ext0, hc, ringF]) hj
    · have : l.val = w.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, by simpa using IsMat.nil _ _⟩

theorem intt_many_spec (h : NttOk z t q N logn ψ) (v : Slice U64) (deg w : Usize) (conj : Bool) {a}
    (hd : deg.val = N) (hv : HatFlat logn h.root w.val v.val a) :
    nizk_stmt.intt_many z t v deg w conj
      ⦃ o => IsVec q (w.val * N) o.val (coefF fun i => cj conj (a i)) ⦄ := by
  subst hd
  have hp := NeZero.pos deg.val
  have dv (l c : ℕ) (hc : c < deg.val) : (l * deg.val + c) / deg.val = l ∧ (l * deg.val + c) % deg.val = c := by
    simp [Nat.add_comm (l * _), Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]
  unfold nizk_stmt.intt_many
  step with interleave_spec h.zq v deg w false hp hv as ⟨x, x1, x2, x3⟩
  step with deref_mut_spec as ⟨s, back, hs, hb⟩
  step with h.does.inv s w.val (fun l => ext0 (Neg.coeff (a l))) (by rw [hs, x1, ← h.hN]) (hs ▸ x2)
    (by
      rw [← h.hN]
      intro i hi l hl
      rw [hs, x3 i hi l hl, ← nv_eq h.root]
      simp [cjf, dv l i hi]) as ⟨s1, y1, y2, y3⟩
  rw [← h.hN] at y3
  have lm : deg.val * w.val ≤ Usize.max := by rw [← x1]; scalar_tac
  step as ⟨n, hn⟩
  unfold nizk_stmt.intt_many_loop
  apply loop.spec_decr_nat (fun (p : VecU × Usize) => w.val - p.2.val)
    (fun p => p.2.val ≤ w.val ∧ IsVec q (p.2.val * deg.val) p.1.val (coefF fun i => cj conj (a i)))
  · rintro ⟨o, l⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_stmt.intt_many_loop.body
    split
    · have hl : l.val < w.val := by scalar_tac
      step with push_lane_spec h.zq _ deg w l conj o hp (by rw [val_deref, hb, y1, hs, x1])
        (by rw [val_deref, hb]; exact y2) hl h2 (by nlinarith) (fun c hc => by
          rw [coefF, (dv _ c hc).1, (dv _ c hc).2, ext0, dif_pos hc, coeff_cj]
          exact cjf_congr _ (fun c hc => by rw [val_deref, hb, y3 c hc _ hl]) hc) as ⟨r, hr⟩
      step as ⟨l1, hl1⟩
      exact ⟨by omega, hr.cast (by rw [hl1]; ring), by omega⟩
    · have : l.val = w.val := by scalar_tac
      simp only [WP.spec_ok]
      exact this ▸ h2
  · exact ⟨by simp, by simpa using IsVec.nil _⟩

end Sylvanite.Impl
