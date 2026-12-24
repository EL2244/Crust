import Refine.NunatakCores.Proof.View.Base
/-! # The tests -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
open Fips204 (R Rq ml65 real power2Round w1Encode toRq sampleInBall)
open Refine.Mldsa (vi vq rq si centre1 norm1 intProduct AllUnder AllRed used ballLoop)
variable {L : view.Limits} {p : Profile} {t : Vector Rq 6}

theorem exact_iff (p : Profile) : p.form = .Exact ↔ ¬ p.form = .Coarse := by cases p.form <;> simp
theorem rule_spec (k : I32) (h : 0 ≤ k.val ∧ k.val < 64) : (1#u64 <<< k : Result U64) ⦃ _ => True ⦄ := by
  step as ⟨a, b⟩

@[step] theorem nonce_passes_spec (v : view.View) (h : Row p) (hL : IsLimits L p t) (hv : FitView v) :
    view.View.nonce_passes v L ⦃ r => (r = true ↔ NoncePasses p (shown v)) ⦄ := by
  unfold view.View.nonce_passes view.View.nonce_passes_loop
  have n := NONCE_val
  have g := G_val
  have be := BETA_val
  have bo := BOUND_val
  have ms := h.maskSum_le
  have fl := h.f_le
  refine spec_bind (all_loop _ (fun l => let ψ : ℤ := (place (shown v).psi l).val; let κ := atNonce p l
    κ.nonce.2 + 8 * β ≤ ψ ∧ ψ < q - κ.nonce.1 - 8 * β ∧
    (p.form = .Exact → 8 * (G + maskSum p 0 - κ.centres.1 - B) + 7 * T p ≤ ψ ∧ ψ < 8 * (G - κ.centres.1 + B) - 6)) _ _ _ (by simp) ?_ ?_)
    fun good hg => ?_
  · intro l it it' x _ hl e
    rw [n] at hl
    simp only [view.View.nonce_passes_loop.body, e, bind_tc_ok]
    refine spec_bind (at_nonce_spec l hL hl) fun y hy => ?_
    have sm := h.atNonce_small hl
    obtain ⟨⟨k0, k1⟩, y2, c0, c1⟩ := y
    rw [← hy] at sm ⊢
    simp only [Small, ranges, abs_lt] at sm
    simp only [ranges]
    refine word_spec v.psi l (by simpa using hl) ?_
    have ew : (place (shown v).psi l.val).val = ((v.psi.val[l.val / 256]!).val[l.val % 256]!).val := place_vq_val hv.psi (by omega)
    rw [ew]
    generalize (v.psi.val[l.val / 256]!).val[l.val % 256]! = w
    refine spec_bind (cast32 w) fun psi hp => ?_
    have : w.val < 2 ^ 32 := by scalar_tac
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ k1.val + 8 * 196 ≤ (w.val : ℤ) ∧ (w.val : ℤ) < 8380417 - k0.val - 8 * 196) ?_ fun b hb => ?_
    · split
      · refine spec_bind castQ fun i8 h8 => ?_
        step as ⟨i9, h9⟩
        step as ⟨i10, h10⟩
        step as ⟨i11, h11⟩
        rw [decide_eq_true_iff]; scalar_tac
      · simp only [spec_ok]; scalar_tac
    rw [hL.profile]
    step as ⟨b1, hb1⟩
    split
    · have e := hb1.1 ‹_›
      step as ⟨i8, i8', h8, h8'⟩
      step as ⟨i9, h9⟩
      step as ⟨i10, h10⟩
      step as ⟨i11, h11⟩
      step as ⟨i12, h12⟩
      step as ⟨i13, h13⟩
      have tl : T p ≤ 9 := by unfold T; omega
      refine spec_bind (castSize i13 (by omega)) fun i14 h14 => ?_
      step as ⟨i15, h15⟩
      step as ⟨least, hl'⟩
      refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 8 * (523776 + maskSum p 0 - c0.val - 524091) + 7 * T p ≤ (w.val : ℤ) ∧
        (w.val : ℤ) < 8 * (523776 - c0.val + 524091) - 6) ?_ fun b2 hb2 => ?_
      · split
        · step as ⟨i16, h16⟩
          step as ⟨i17, h17⟩
          step as ⟨i18, h18⟩
          step as ⟨i19, h19⟩
          rw [decide_eq_true_iff]; scalar_tac
        · simp only [spec_ok]; scalar_tac
      refine ⟨_, rfl, ?_⟩
      simp only [Bool.and_eq_true, hb, hb2, e, true_implies, and_assoc]
      rfl
    · have e := mt hb1.2 ‹_›
      refine ⟨_, rfl, ?_⟩
      simp only [Bool.and_eq_true, hb, e, false_implies, and_true]
      rfl
  · intro it it' x e
    simp [view.View.nonce_passes_loop.body, e]
  · have key : good = true ↔ NoncePasses p (shown v) := by
      rw [hg, n]; simp [NoncePasses]
    split
    · rw [← key]; simp [*]
    · unfold rule.NONCE_RANGE
      refine spec_bind (rule_spec _ (by simp)) fun i _ => ?_
      step as ⟨b, hb⟩
      rw [← key]; simp [*]

@[step] theorem block_passes_spec (v : view.View) (first n : Usize) (i : ℕ) (h : Row p) (hL : IsLimits L p t) (hv : FitView v)
    (hi : i < p.stages.val) (hf : first.val = i * block p) (hn : n.val = block p) :
    view.View.block_passes v L first n ⦃ r => (r = true ↔ BlockPasses p (shown v) i) ⦄ := by
  unfold view.View.block_passes rule.MARGIN
  have be := BETA_val
  have top : (i + 1) * block p ≤ 1536 := by rw [← h.block_eq.1]; exact Nat.mul_le_mul_right _ hi
  have top' : (i + 1) * block p = i * block p + block p := by ring
  refine spec_bind (rule_spec _ (by simp)) fun k _ => ?_
  step as ⟨b, hb⟩
  simp only [hb, if_true]
  step as ⟨margin, hm⟩
  step as ⟨last, hl⟩
  unfold view.View.block_passes_loop
  let P : ℕ → Prop := fun l => (shown v).rest[l]! + (atCore p l).block.2 + 16 * β ≤ lowPart (shown v) l ∧
    lowPart (shown v) l < (shown v).rest[l]! + q - (atCore p l).block.1 - 16 * β ∧
    (p.form = .Exact → β - γ₂ < (ends p (shown v) l).2 ∧ (ends p (shown v) l).1 < γ₂ - β)
  refine index_loop _ (fun k (s : view.View × Bool) => first.val ≤ k ∧ s.1 = v ∧ (s.2 = true ↔ ∀ l, first.val ≤ l → l < k → P l)) _ _ _ _
    (by omega) ⟨le_rfl, rfl, by simp; omega⟩ ?_ ?_
  · rintro l it it' ⟨v', x⟩ hl' e ⟨h1, rfl, h2⟩
    have next : ∀ y : Bool, (y = true ↔ x = true ∧ P l.val) → (y = true ↔ ∀ j, first.val ≤ j → j < l.val + 1 → P j) := fun y hy => by
      rw [hy, h2]
      refine ⟨fun ⟨u, w⟩ j hj hj' => ?_, fun u => ⟨fun j hj hj' => u j hj (by omega), u _ h1 (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with c | rfl
      exacts [u j hj c, w]
    have l1 : l.val < 1536 := by omega
    simp only [view.View.block_passes_loop.body, e, bind_tc_ok]
    step as ⟨low, hlow⟩
    have r := lowPart_range (shown v') l.val
    refine spec_bind (at_core_spec l hL l1) fun y hy => ?_
    have sm := h.atCore_small l.val
    obtain ⟨y1, ⟨below, above⟩, y3⟩ := y
    have e1 : (atCore p l.val).block.1 = below.val := by rw [← hy]; rfl
    have e2 : (atCore p l.val).block.2 = above.val := by rw [← hy]; rfl
    obtain ⟨-, -, s1, s2, -⟩ := sm
    rw [e1, abs_lt] at s1
    rw [e2, abs_lt] at s2
    unfold rule.REMAINDER rule.MASK_RANGE
    refine spec_bind (rule_spec _ (by simp)) fun k _ => ?_
    step as ⟨b, hb⟩
    simp only [hb, if_true]
    have h0 := hv.rest.1
    step as ⟨rest, hr⟩
    have er : (shown v').rest[l.val]! = rest.val := by rw [hr]; exact ints_get v'.rest.val (by rw [hv.rest.1]; exact l1)
    have br : |rest.val| ≤ 2 ^ 23 := hv.rest.2 _ (by rw [hr]; exact List.getElem_mem _)
    rw [abs_le] at br
    step as ⟨i1, h1'⟩
    step as ⟨i2, h2'⟩
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ rest.val + above.val + 16 * 196 ≤ low.val ∧
      low.val < rest.val + 8380417 - below.val - 16 * 196) ?_ fun b1 hb1 => ?_
    · split
      · refine spec_bind castQ fun i3 h3 => ?_
        step as ⟨i4, h4⟩
        step as ⟨i5, h5⟩
        step as ⟨i6, h6⟩
        rw [decide_eq_true_iff]; scalar_tac
      · simp only [spec_ok]; scalar_tac
    rw [hL.profile]
    step as ⟨b2, hb2⟩
    split
    · have e := hb2.1 ‹_›
      refine spec_bind (rule_spec _ (by simp)) fun k _ => ?_
      step as ⟨b3, hb3⟩
      simp only [hb3, if_true]
      step as ⟨most, least, he, hm1, hm2⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 196 - 261888 < least.val ∧ most.val < 261888 - 196) ?_ fun b4 hb4 => ?_
      · split
        · step as ⟨i6, h6⟩
          step as ⟨i7, h7⟩
          rw [decide_eq_true_iff]; scalar_tac
        · simp only [spec_ok]; scalar_tac
      refine ⟨_, rfl, by omega, rfl, next _ ?_⟩
      simp only [P, Bool.and_eq_true, hb1, hb4, e, true_implies, and_assoc, er, e1, e2, ← hlow, ← he]
      rfl
    · have e := mt hb2.2 ‹_›
      refine ⟨_, rfl, by omega, rfl, next _ ?_⟩
      simp only [P, Bool.and_eq_true, hb1, e, false_implies, and_true, er, e1, e2, ← hlow]
      rfl
  · rintro it it' ⟨v', x⟩ e ⟨-, rfl, h2⟩
    simp only [view.View.block_passes_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [h2, hl, hf, hn, ← top']
    rfl

/-- The test on hints at place l. -/
def Out (p : Profile) (t : Vector Rq 6) (s : Shown) (l : ℕ) : Prop :=
  γ₂ < (ends p s l).1 + place (shift t s) l ∨ (ends p s l).2 + place (shift t s) l ≤ -γ₂
theorem count_succ (P : ℕ → Prop) (k : ℕ) :
    ((Finset.range (k + 1)).filter P).card = ((Finset.range k).filter P).card + (decide (P k)).toNat := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]; simp [*]
  · simp [*]
theorem count_le (P : ℕ → Prop) (k : ℕ) : ((Finset.range k).filter P).card ≤ k := (Finset.card_filter_le ..).trans (by simp)
theorem hints_row (v : view.View) (i count : Usize) (sh : Mldsa.SignedPoly) (h : Row p) (hL : IsLimits L p t) (hv : FitView v) (hi : i.val < 6)
    (hs : ∀ j < 256, (sh.val[j]!).val = place (shift t (shown v)) (256 * i.val + j))
    (hc : count.val = ((Finset.range (256 * i.val)).filter (Out p t (shown v))).card) :
    view.View.hints_pass_loop0_loop0 ⟨0#usize, 256#usize⟩ v.mu v.x0 v.high v.rest v.top v.w1 v.c_tilde v.c v.low v.psi L.profile L.ranges L.t0
      L.slots L.without count i sh ⦃ r => r.val = ((Finset.range (256 * (i.val + 1))).filter (Out p t (shown v))).card ⦄ := by
  unfold view.View.hints_pass_loop0_loop0
  refine index_loop _ (fun k (c : Usize) => c.val = ((Finset.range (256 * i.val + k)).filter (Out p t (shown v))).card) _ _ _ _
    (by simp) hc ?_ ?_
  · intro j it it' c hj e hc
    have hj : j.val < 256 := by simpa using hj
    simp only [view.View.hints_pass_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i2, h2⟩
    step as ⟨l, hl⟩
    step with ends_spec v l h hL hv (by omega) as ⟨most, least, he, m1, m2⟩
    rw [abs_lt] at m1 m2
    have el : l.val = 256 * i.val + j.val := by omega
    refine spec_bind (Mldsa.read_spec sh j (by simpa using hj)) fun i4 h4 => ?_
    have e4 : i4.val = place (shift t (shown v)) l.val := by rw [h4, hs _ hj, el]
    have b4 : -2 ^ 31 ≤ i4.val ∧ i4.val < 2 ^ 31 := by scalar_tac
    refine spec_bind (widen i4) fun i5 h5 => ?_
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 261888 < most.val + i4.val ∨ least.val + i4.val ≤ -261888) ?_ fun b hb => ?_
    · split
      · simp only [spec_ok]; scalar_tac
      · refine spec_bind (Mldsa.read_spec sh j (by simpa using hj)) fun i8 h8 => ?_
        rw [← h4] at h8
        subst h8
        refine spec_bind (widen i8) fun i9 h9 => ?_
        step as ⟨i10, h10⟩
        step as ⟨i11, h11⟩
        step as ⟨i12, h12⟩
        rw [decide_eq_true_iff]; scalar_tac
    have eb : b = decide (Out p t (shown v) (256 * i.val + j.val)) := by
      rw [← el, Bool.eq_iff_iff, decide_eq_true_iff, hb, Out, ← he, ← e4]
    step as ⟨i8, h8⟩
    have := count_le (Out p t (shown v)) (256 * i.val + j.val)
    have : b.toNat ≤ 1 := Bool.toNat_le b
    step as ⟨c1, h1⟩
    refine ⟨_, rfl, ?_⟩
    rw [h1, h8, hc, eb, ← add_assoc, count_succ]
  · intro it it' c e hc
    simp only [view.View.hints_pass_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hc⟩

theorem hints_rows (v : view.View) (h : Row p) (hL : IsLimits L p t) (hv : FitView v) :
    view.View.hints_pass_loop0 ⟨0#usize, 6#usize⟩ v L 0#usize
      ⦃ L' c => L' = L ∧ c.val = ((Finset.range 1536).filter (Out p t (shown v))).card ⦄ := by
  unfold view.View.hints_pass_loop0
  refine index_loop _ (fun k (c : Usize) => c.val = ((Finset.range (256 * k)).filter (Out p t (shown v))).card) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' c hi e hc
    have hi : i.val < 6 := by simpa using hi
    simp only [view.View.hints_pass_loop0.body, e, bind_tc_ok]
    refine spec_bind (Mldsa.read_spec L.t0 i (by simpa using hi)) fun a ha => ?_
    have ea : si a = t[i.val].map fun x => (power2Round x).2 := by rw [ha]; exact hL.t0 ⟨i.val, hi⟩
    have na : norm1 (si a) ≤ 4096 := by
      rw [ea, Mldsa.norm1_le]
      intro j
      rw [Fin.getElem_fin, Vector.getElem_map]
      exact (Mldsa.power2Round_range _).2
    refine spec_bind (Mldsa.challenge_times_spec v.c a hv.c.1 hv.c.2.1 ((Nat.mul_le_mul hv.c.2.2 na).trans_lt (by norm_num))) fun sh hs => ?_
    refine spec_bind (hints_row v i c sh h hL hv hi (fun j hj => ?_) hc) fun r hr => ⟨_, rfl, hr⟩
    rw [← Mldsa.si_getElem sh j hj, hs, ea, place, show (256 * i.val + j) / 256 = i.val by omega, show (256 * i.val + j) % 256 = j by omega,
      getElem!_pos (shift t (shown v)) _ hi, getElem!_pos _ j hj]
    simp only [shift, Vector.getElem_map]
    rfl
  · intro it it' c e hc
    simp only [view.View.hints_pass_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, rfl, hc⟩

@[step] theorem hints_pass_spec (v : view.View) (h : Row p) (hL : IsLimits L p t) (hv : FitView v) :
    view.View.hints_pass v L ⦃ r => (r = true ↔ HintsPass p t (shown v)) ⦄ := by
  unfold view.View.hints_pass
  step with hints_rows v h hL hv as ⟨L', c, hL', hc⟩
  have o : view.OMEGA.val = 55 := by simp [view.OMEGA]
  have key : HintsPass p t (shown v) ↔ c.val ≤ 55 := by
    unfold HintsPass
    rw [hc]
    exact iff_of_eq (congrArg (fun s : Finset ℕ => s.card ≤ 55) (Finset.filter_congr fun _ _ => Iff.rfl))
  rw [key]
  clear key hc
  split
  · simp only [spec_ok]; scalar_tac
  · unfold rule.HINTS
    refine spec_bind (rule_spec _ (by simp)) fun i _ => ?_
    step as ⟨b, hb⟩
    simp only [hb]; scalar_tac

end Refine.NunatakCores.Proof
