import Common.KeyOnly.Proof.Written
import Common.KeyOnly.Proof.Whole
import Common.Ladder.Proof.Forgery
import Common.Tools.Ratio
/-! # From the written game to key-only forgery -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
open scoped ENNReal
variable (F : Signer) (C : Caps) (χ : PMF Pair) (A : Forger F)

def forging : P Prop := do
  let k ← sample (ideal χ); let a ← toNma F A k.pub
  accepts call 55 k.pub.pk a.1 a.2
def seen (l : List Bytes) : P (List (Bytes × Out)) := l.mapM fun x => (x, ·) <$> call x
def clashing : P Prop := do
  let k ← sample (ideal χ); let o ← call k.pub.pk.encode
  let r ← A.serve (simHost F k.pub) (F.simStart, [], fun _ => none)
  let l ← seen (points k.pub.pk (take 64 o) (r.1.1 :: r.2.2.1))
  pure (∃ a ∈ l, ∃ b ∈ l, take 64 a.2 = take 64 b.2 ∧ a.1 ≠ b.1)
def looping : P Prop := do
  let k ← sample (ideal χ); let o ← call k.pub.pk.encode
  pure (take 64 o = k.pub.pk.encode.take 64)

theorem bind_true {β : Type} (p : PMF β) (f : β → PMF Prop) : p.bind f True = mean p fun b => f b True := rfl
theorem pure_true (a : Prop) : (PMF.pure a : PMF Prop) True = ind a := by
  simp only [PMF.pure_apply, eq_iff_iff, true_iff, ind]
theorem mean_map' {β γ : Type} (p : PMF β) (f : β → γ) (φ : γ → ℝ≥0∞) : mean (p.map f) φ = mean p fun b => φ (f b) :=
  tsum_map_mul p f φ
variable (g : Bytes → Out)
theorem fixed_seen (l : List Bytes) : fixed (V := fun _ => Out) g (seen l) = .pure (l.map fun x => (x, g x)) := by
  unfold seen
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.mapM_cons, fixed_bind, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind, ih, fixed_pure, List.map_cons]
/-- The run beside the simulator. -/
def simRun (k : Public) := fixed (V := fun _ => Out) g (A.serve (simHost F k) (F.simStart, [], fun _ => none))
theorem sim_le (k : Public) : mean (simRun F A g k) (fun r => ind (wins g k.pk r.1 r.2.2)) ≤
    mean (simRun F A g k) (fun r => ind (acc g k.pk r.1.1 r.1.2)) +
    mean (simRun F A g k) (fun r => ind (Clash g k.pk (r.1.1 :: r.2.2.1))) + ind (Self g k.pk) := by
  rw [← mean_add, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  have tidy : Tidy g k.pk r.2.2 := by
    refine fixed_keeps g (simHost F k) (fun s => Tidy g k.pk s.2) (fun x s hs r hr => ?_) A _ tidy_start r hr
    rcases x with x | c
    · rw [simHost, fixed_map, fixed_read, PMF.pure_map, PMF.mem_support_pure_iff] at hr; exact hr ▸ hs
    · simp only [simHost, fixed_bind, fixed_record, PMF.pure_bind, fixed_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hr
      obtain ⟨y, -, rfl⟩ := hr; exact hs.recorded _
  exact (ind_mono fun w => or_assoc.2 (forward tidy w)).trans ((ind_or_le ..).trans (by gcongr; exact ind_or_le ..))
theorem fixed_forging : fixed (V := fun _ => Out) g (forging F χ A) True =
    mean (ideal χ) fun k => mean (simRun F A g k.pub) fun r => ind (acc g k.pub.pk r.1.1 r.1.2) := by
  simp only [forging, toNma, fixed_bind, fixed_sample, fixed_map, fixed_accepts (fixed_call g), bind_true, pure_true,
    mean_map', simRun]
theorem fixed_clashing : fixed (V := fun _ => Out) g (clashing F χ A) True =
    mean (ideal χ) fun k => mean (simRun F A g k.pub) fun r => ind (Clash g k.pub.pk (r.1.1 :: r.2.2.1)) := by
  simp only [clashing, fixed_bind, fixed_sample, fixed_call, fixed_seen, PMF.pure_bind, fixed_pure, bind_true, pure_true,
    simRun, Clash, tr, List.mem_map, exists_exists_and_eq_and]
theorem fixed_looping : fixed (V := fun _ => Out) g (looping χ) True = mean (ideal χ) fun k => ind (Self g k.pub.pk) := by
  simp only [looping, fixed_bind, fixed_sample, fixed_call, PMF.pure_bind, fixed_pure, bind_true, pure_true, Self, tr]
theorem around_law {τ : Type} (pk : PK) (H : (c : F.Call) → τ → PMF (Shown F c × τ)) (t : τ) (E : τ → Prop) :
    (lawWith H (around g F pk A) t).toOuterMeasure {r | r.1 ∧ E r.2} =
      mean (lawWith H (A.serve (inner g F pk) ([], fun _ => none)) t) fun r => ind (wins g pk r.1.1 r.1.2 ∧ E r.2) := by
  rw [← mean_ind (E := fun r : Prop × τ => r.1 ∧ E r.2), around, lawWith_map, mean_map']
theorem fixed_written : fixed (V := fun _ => Out) g (written F C A) True = mean F.key fun k =>
    (lawWith (detached F C (fun ct => g (List.ofFn ct)) k) (around g F k.pub.pk A) (F.start, 0)).toOuterMeasure
      {r | r.1 ∧ F.valid r.2.1} := by
  simp only [written, fixed_bind, fixed_sample, bind_true, fixed_writing, mean_map', fixed_accepts (fixed_read g _),
    PMF.pure_bind, fixed_pure, pure_true, around_law F A g _ _ _ fun s : F.State × ℕ => F.valid s.1]
  refine mean_congr _ fun k _ => mean_congr _ fun r _ => ind_congr ?_
  unfold wins; tauto
theorem sim_eq (k : Public) : (lawWith (fun x s => fixed (fun ct => g (List.ofFn ct)) (F.sim k x s)) (around g F k.pk A)
    F.simStart).toOuterMeasure {r | r.1} = mean (simRun F A g k) fun r => ind (wins g k.pk r.1 r.2.2) := by
  have := around_law F A g k.pk (fun x s => fixed (fun ct => g (List.ofFn ct)) (F.sim k x s)) F.simStart fun _ => True
  simp only [and_true] at this
  rw [this, simRun, fixed_sim, mean_map']
theorem measure_le_one {β : Type} (p : PMF β) (E : Set β) : p.toOuterMeasure E ≤ 1 :=
  (mean_ind p (· ∈ E)).ge.trans (mean_ind_le_one ..)
variable {F C χ} {good : Key → Prop} {Φ : ℝ → ℝ} {κ c d : ℝ}
theorem fixed_swap (close : Close F C good Φ) (ratio : RatioLe (.ofReal κ) F.key (ideal χ)) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (line : ∀ x, 0 ≤ x → Φ x ≤ c * x + d) : fixed (V := fun _ => Out) g (written F C A) True ≤
    .ofReal c * .ofReal κ * (fixed (V := fun _ => Out) g (forging F χ A) True + fixed (V := fun _ => Out) g (clashing F χ A) True +
      fixed (V := fun _ => Out) g (looping χ) True) + (.ofReal d + F.key.toOuterMeasure {k | ¬ good k}) := by
  rw [fixed_written, fixed_forging, fixed_clashing, fixed_looping, ← mean_add, ← mean_add, ← add_assoc, ← mean_ind]
  refine (mean_le_add_bad _ (B := fun k => ¬ good k)
    (g' := fun k => .ofReal c * mean (simRun F A g k.pub) (fun r => ind (wins g k.pub.pk r.1 r.2.2)) + .ofReal d)
    (fun _ => measure_le_one ..) fun k _ hk => ?_).trans ?_
  · have h := (close (fun ct => g (List.ofFn ct)) k (around g F k.pub.pk A) (not_not.1 hk)).trans (line _ ENNReal.toReal_nonneg)
    rw [sim_eq] at h
    rw [← ENNReal.ofReal_toReal (mean_ind_ne_top (simRun F A g k.pub) _), ← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_add (by positivity) hd]
    exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..))).ge.trans
      (ENNReal.ofReal_le_ofReal h)
  · rw [mean_add_const, mean_mul, mul_assoc]
    gcongr
    exact (ratio.mean_le _).trans (by gcongr; exact mean_mono _ fun k _ => sim_le F A g k.pub)

/-- A chain of stages lies under a line that touches it at a given point. -/
theorem tangent {l : List Stage} (ok : ∀ s ∈ l, s.Ok) {y : ℝ} (hy : 0 < y) : 0 < chain l y ∧ (∀ x, 0 ≤ x → 0 ≤ chain l x) ∧
    ∃ c d, 0 ≤ c ∧ 0 ≤ d ∧ (∀ x, 0 ≤ x → chain l x ≤ c * x + d) ∧ c * y + d = chain l y := by
  induction l with
  | nil => exact ⟨hy, fun _ h => h, 1, 0, zero_le_one, le_rfl, fun x _ => by simp [chain], by simp [chain]⟩
  | cons s l ih =>
    obtain ⟨pos, nonneg, c, d, hc, hd, line, touch⟩ := ih fun s hs => ok s (List.mem_cons_of_mem _ hs)
    obtain ⟨hF, h0, h1, he⟩ := ok s List.mem_cons_self
    set u := chain l y
    have up : 0 < u ^ s.power := Real.rpow_pos_of_pos pos _
    have key (t : ℝ) (ht : 0 ≤ t) : t ^ s.power ≤ s.power * (u ^ s.power / u) * t + (1 - s.power) * u ^ s.power := by
      have := Real.geom_mean_le_arith_mean2_weighted h0.le (sub_nonneg.2 h1) (div_nonneg ht pos.le) zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow ht pos.le, div_le_iff₀ up] at this
      refine this.trans (le_of_eq ?_); field_simp
    have h1' := sub_nonneg.2 h1
    refine ⟨by rw [chain]; positivity, fun x hx => by have := nonneg x hx; rw [chain]; positivity,
      s.factor * (s.power * (u ^ s.power / u)) * c,
      s.factor * (s.power * (u ^ s.power / u) * d + (1 - s.power) * u ^ s.power) + s.error,
      by positivity, by positivity, fun x hx => ?_, ?_⟩
    · have a := key _ (nonneg x hx)
      have b := mul_le_mul_of_nonneg_left (line x hx) (show 0 ≤ s.power * (u ^ s.power / u) by positivity)
      rw [chain]; nlinarith [mul_le_mul_of_nonneg_left (a.trans (add_le_add_left b _)) hF.le]
    · rw [chain]
      have : c * y = u - d := by linarith
      rw [mul_assoc _ c, this]; field_simp; ring
theorem forging_eq : Pr (forging F χ A) = World.rom.nma true χ 55 (toNma F A) := by
  refine Eq.trans ?_ (Ladder.nma_eq (W := World.rom) true χ 55 (toNma F A)).symm
  rw [← Ladder.rom_pr]
  refine Ladder.Same.pr ?_ _
  refine Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun a => ?_)
  exact Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun s => Ladder.Same.sample_pure _ _)
theorem looping_le : Pr (looping χ) ≤ 1 / 2 ^ 512 := by
  have : law (looping χ) (fun _ => none) True ≤ 1 / 2 ^ 512 := by
    refine mean_le (ideal χ) (g := fun k => law _ _ True) fun k _ => ?_
    refine le_trans (le_of_eq ?_) ((mean_take_set 64 (by norm_num) {k.pub.pk.encode.take 64} 1 (by simp)).trans (le_of_eq ?_))
    · exact mean_congr _ fun o _ => pure_true _
    · norm_num
  refine (ENNReal.toReal_mono (by simp) this).trans (le_of_eq ?_); simp
/-- The written game, bounded by key-only forgery and two events on the hash. -/
theorem swap {l : List Stage} (ok : ∀ s ∈ l, s.Ok) (close : Close F C good (chain l)) (hκ : 0 ≤ κ)
    (ratio : RatioLe (.ofReal κ) F.key (ideal χ)) {y : ℝ} (hy : 0 < y)
    (bound : κ * (World.rom.nma true χ 55 (toNma F A) + Pr (clashing F χ A) + 1 / 2 ^ 512) ≤ y) :
    Pr (written F C A) ≤ chain l y + (F.key.toOuterMeasure {k | ¬ good k}).toReal := by
  obtain ⟨-, -, c, d, hc, hd, line, touch⟩ := tangent ok hy
  have h := Whole.lift (fun _ : Bytes => unif Out) _ _ _ _ _ _ fun g => fixed_swap A g close ratio hc hd line
  simp only [← Ladder.law_eq_lazy] at h
  have top (p : P Prop) : law p (fun _ => none) True ≠ ⊤ := PMF.apply_ne_top _ _
  have bad := ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one F.key {k | ¬ good k})
  have t1 := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) (ENNReal.ofReal_ne_top (r := κ)))
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨top (forging F χ A), top (clashing F χ A)⟩, top (looping χ)⟩)
  have t2 := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top (r := d), bad⟩
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t1, t2⟩) h
  rw [ENNReal.toReal_add t1 t2, ENNReal.toReal_add ENNReal.ofReal_ne_top bad, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨top _, top _⟩) (top _), ENNReal.toReal_add (top _) (top _),
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hκ, ENNReal.toReal_ofReal hd] at h
  have e := forging_eq (χ := χ) A; have e' := looping_le (χ := χ)
  rw [← e] at bound
  generalize (1 : ℝ) / 2 ^ 512 = u at *
  unfold Pr at *
  nlinarith [mul_le_mul_of_nonneg_left bound hc, mul_le_mul_of_nonneg_left e' (mul_nonneg hc hκ)]
end Common.KeyOnly
