import NunatakCores.Proof.Swap.Written
import NunatakCores.Proof.Swap.Local
import NunatakCores.Proof.Swap.Runs
import Common.Tools.Norm
/-! # Each attempt in turn is simulated -/
noncomputable section
namespace NunatakCores.Swap
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} (g : Bytes → Out) (Q : ℕ) (A : Adversary p (Bytes × Sig))

/-- The game beside the programmed answers. -/
def progPlay (k : Public) (settle : Settle p) : P Prop := do
  let ((msg, σ), _, log, T) ← A.serve (simHost (programmed Q fun _ => settle) k) (({}, fun _ => (0, none)), [], fun _ => none)
  pure ((← accepts (read T) 55 k.pk msg σ) ∧ msg ∉ log)
/-- Attempts before `k` are simulated, attempt `k` follows `X`, and later ones are true. -/
def blend (key : Key) (k : ℕ) (X : Settle p) : Settle p :=
  fun j => if j < k then simSettle key.pub j else if j = k then X j else trueSettle key j
/-- The game in which the first `k` attempts are simulated. -/
def hybrid (k : ℕ) : P Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample Stock.key
  progPlay Q A (Key.pub (a, s)) fun j => if j < k then simSettle (Key.pub (a, s)) j else trueSettle (a, s) j
theorem swap_eq (k : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) : swap Q A k a b =
    sample Stock.key >>= fun s => progPlay Q A (Key.pub (a, s)) (blend (a, s) k (probeSettle (a, s) b)) := by
  have (S : Public → Settle p) (k : Public) : simHost (programmed Q S) k = simHost (programmed Q fun _ => S k) k := by
    funext x s; cases x <;> rfl
  unfold swap progPlay
  refine congrArg _ (funext fun s => ?_)
  dsimp only
  rw [this]
  rfl

def ends (pk : PK) (r : (Bytes × Sig) × St p) : ℝ≥0∞ :=
  fixed (V := fun _ => Out) g (accepts (read r.2.2.2) 55 pk r.1.1 r.1.2) True * ind (r.1.1 ∉ r.2.2.1)
theorem ends_le_one (pk : PK) (r : (Bytes × Sig) × St p) : ends g pk r ≤ 1 := mul_le_one' (PMF.coe_le_one _ _) (ind_le_one _)
/-- The chance of a win under `g`. -/
def chance (k : Public) (settle : Settle p) : ℝ≥0∞ :=
  mean (lawWith (progHost g Q k settle) A (({}, fun _ => (0, none)), [], fun _ => none)) (ends g k.pk)
theorem progPlay_eq (k : Public) (settle : Settle p) :
    fixed (V := fun _ => Out) g (progPlay Q A k settle) True = chance g Q A k settle := by
  rw [progPlay, fixed_seq, fixed_serve, ← mean_ind_true, mean_bind]
  refine congrArg _ (funext fun ⟨⟨msg, σ⟩, s, l, T⟩ => ?_)
  simp only [fixed_seq, fixed_ret, mean_bind, mean_pure, ends, ← mean_ind_true, ind_and, mean_mul_const]
theorem fixed_sampled {β : Type} (l : PMF β) (f : β → P Prop) :
    fixed (V := fun _ => Out) g (sample l >>= f) True = mean l fun b => fixed (V := fun _ => Out) g (f b) True := by
  rw [fixed_seq, fixed_draw, ← mean_ind_true, mean_bind]; simp only [mean_ind_true]
theorem chance_congr (k : Public) {X Y : Settle p} (e : ∀ j < Q, X j = Y j) : chance g Q A k X = chance g Q A k Y := by
  rw [chance, chance, lawWith_congr (Inv := Fine Q) (fun x s f => host_congr g k X x s fun a msg ρ _ h => ?_)
    (host_fine g k X) A Fine.start]
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (f.wf.entered h.1)
  exact e _ (by rw [hi]; exact (f.wf.below a i hi).trans_le f.wf.count)

variable (key : Key) (k : ℕ)
theorem blend_at (X : Settle p) : blend key k X k = X k := by simp [blend]
theorem blend_off (X Y : Settle p) {j : ℕ} (h : j ≠ k) : blend key k X j = blend key k Y j := by simp [blend, h]
/-- The sample may be drawn when attempt `k` is settled. -/
theorem chance_once {γ : Type} (μ : PMF γ) (X : γ → Settle p) :
    mean μ (fun b => chance g Q A key.pub (blend key k (X b))) =
      chance g Q A key.pub (blend key k fun j t c => μ.bind fun b => X b j t c) := by
  refine mean_once_inv (Inv := Fine Q) (After := Done k) μ (host_fine g _ _) (fun x s _ => host_done g _ _ k x s)
    (fun x s f => ?_) A _ Fine.start
  rcases settles_cases g key.pub k x f with n | ⟨a, msg, ρ, rfl, h, e, d, d'⟩
  · exact .inl fun b => host_congr g _ _ x s fun a msg ρ e h => blend_off key k _ _ (n a msg ρ e h)
  · refine .inr ⟨d, ?_, fun r hr => ?_⟩
    · simp only [host_settle g _ _ h, e, blend_at, PMF.map_bind]
      exact PMF.bind_comm _ _ _
    · rw [host_settle g _ _ h, PMF.mem_support_bind_iff] at hr
      obtain ⟨o, -, hr⟩ := hr
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact d' o y
/-- One hop under one key. -/
theorem chance_hop (law : OneLaw) (views : UniformViews) (rare : Rare) (ok : p.Ok) (short : Short key.2) :
    chance g Q A key.pub (blend key k (trueSettle key)) +
        mean (unif _) (fun b => chance g Q A key.pub (blend key k (probeSettle key b))) ≤
      chance g Q A key.pub (blend key k (simSettle key.pub)) +
        mean p.mask (fun e => chance g Q A key.pub (blend key k (probeSettle key (image key.1.2 e)))) + .ofReal (1 / 2 ^ 300) := by
  rw [chance_once, chance_once]
  refine mean_four (Inv := Fine Q) (After := Done k) (host_fine g _ _) (fun x s _ => host_done g _ _ k x s)
    (fun x s f => ?_) A (ends_le_one g _) Fine.start
  rcases settles_cases g key.pub k x f with n | ⟨a, msg, ρ, rfl, h, e, d, d'⟩
  · have same (X Y : Settle p) := host_congr g key.pub (blend key k X) (settle' := blend key k Y) x s
      fun a msg ρ e h => blend_off key k _ _ (n a msg ρ e h)
    exact .inl ⟨same _ _, same _ _, same _ _⟩
  · have ends (X : Settle p) (r) (hr : r ∈ (progHost g Q key.pub X (.inr (.settle a msg ρ)) s).support) : Fine Q r.2 ∧ Done k r.2 := by
      refine ⟨host_fine g _ _ _ s f r hr, ?_⟩
      rw [host_settle g _ _ h, PMF.mem_support_bind_iff] at hr
      obtain ⟨o, -, hr⟩ := hr
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact d' o y
    refine .inr ⟨d, fun r hr => by rcases hr with hr | hr | hr | hr <;> exact ends _ r hr, fun φ one => ?_⟩
    simp only [host_settle g _ _ h, e, blend_at, mean_bind (unif Out), mean_map]
    rw [← mean_add, ← mean_add, ← mean_add_const]
    exact mean_mono _ fun o _ => settle_le key k { s.1.1.tries a with round := ρ } _ law views rare ok short h.2.2.2 _ fun _ => one _

theorem blend_true : blend (p := p) key k (trueSettle key) = fun j => if j < k then simSettle key.pub j else trueSettle key j := by
  funext j; simp only [blend, ite_self]
theorem blend_sim : blend (p := p) key k (simSettle key.pub) =
    fun j => if j < k + 1 then simSettle key.pub j else trueSettle key j := by
  funext j
  simp only [blend, Nat.lt_succ_iff_lt_or_eq]
  by_cases h : j < k <;> by_cases e : j = k <;> simp [h, e]

theorem hop (law : OneLaw) (views : UniformViews) (rare : Rare) (ok : p.Ok) :
    Pr (hybrid Q A k) ≤ Pr (hybrid Q A (k + 1)) + World.rom.mlwe p.mask (swap Q A k) + 1 / 2 ^ 300 := by
  have := pr_add_le (hybrid Q A k) (do let a ← sample (unif (Rho × Mat)); swap Q A k a (← sample (unif _)))
    (hybrid Q A (k + 1)) (do let a ← sample (unif (Rho × Mat)); swap Q A k a (image a.2 (← sample p.mask)))
    (d := 1 / 2 ^ 300) (by positivity) fun g => by
      simp only [hybrid, swap_eq, fixed_sampled, progPlay_eq]
      rw [← mean_add, ← mean_add, ← mean_add_const]
      refine mean_mono _ fun a _ => ?_
      rw [mean_comm (unif _) Stock.key, mean_comm p.mask Stock.key, ← mean_add, ← mean_add, ← mean_add_const]
      refine mean_mono _ fun s hs => ?_
      rw [← blend_true (a, s) k, ← blend_sim (a, s) k]
      exact chance_hop g Q A (a, s) k law views rare ok (Stock.key_short hs)
  have e : World.rom.mlwe p.mask (swap Q A k) =
      Pr (do let a ← sample (unif (Rho × Mat)); swap Q A k a (image a.2 (← sample p.mask))) -
        Pr (do let a ← sample (unif (Rho × Mat)); swap Q A k a (← sample (unif _))) := by
    rw [← World.rom_pr, ← World.rom_pr]; rfl
  generalize (1 : ℝ) / 2 ^ 300 = u at *
  linarith

theorem mean_ideal (φ : Key → ℝ≥0∞) : mean (ideal Stock.key) φ = mean (unif _) fun a => mean Stock.key fun s => φ (a, s) := by
  show mean ((unif _).bind fun a => Stock.key.bind fun s => PMF.pure (a, s)) φ = _
  simp only [mean_bind, mean_pure]
theorem first : Pr (writtenAll (late p Q) (lateCaps Q) A) ≤ Pr (hybrid Q A 0) := pr_le _ _ fun g => le_of_eq <| by
  simp only [hybrid, writtenAll, fixed_sampled, progPlay_eq, Nat.not_lt_zero, if_false]
  refine (mean_ideal _).trans (congrArg _ (funext fun a => congrArg _ (funext fun s => ?_)))
  rw [fixed_seq, fixed_serve, ← mean_ind_true, mean_bind, chance,
    ← lawWith_congr (Inv := Fine Q) (fun x s f => (written_eq g _ x f).symm) (host_fine g _ _) A Fine.start]
  refine congrArg _ (funext fun ⟨⟨msg, σ⟩, s, l, T⟩ => ?_)
  simp only [fixed_seq, fixed_ret, mean_bind, mean_pure, ends, ← mean_ind_true, ind_and, mean_mul_const, true_and]
theorem last : Pr (hybrid Q A Q) ≤ Pr (KeyOnly.simulated (late p Q) Stock.key A) := pr_le _ _ fun g => le_of_eq <| by
  have e : KeyOnly.simulated (late p Q) Stock.key A =
      sample (ideal Stock.key) >>= fun key => progPlay Q A key.pub (simSettle key.pub) := by
    have (k : Public) : simHost (late p Q) k = simHost (programmed Q fun _ => simSettle k) k := by
      funext x s; cases x <;> rfl
    simp only [KeyOnly.simulated, this]; rfl
  simp only [hybrid, e, fixed_sampled, progPlay_eq, mean_ideal]
  exact congrArg _ (funext fun a => congrArg _ (funext fun s => chance_congr g Q A _ fun j h => if_pos h))

theorem _root_.NunatakCores.stepSwap (law : OneLaw) (views : UniformViews) (rare : Rare) : StepSwap := fun p Q A ok => by
  have all (n : ℕ) : Pr (hybrid Q A 0) ≤
      Pr (hybrid Q A n) + ∑ k ∈ range n, World.rom.mlwe p.mask (swap Q A k) + n / 2 ^ 300 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := hop Q A n law views rare ok
      rw [sum_range_succ, Nat.cast_succ, add_div]
      generalize (2 : ℝ) ^ 300 = u at *
      linarith
  have := first Q A
  have := last Q A
  have := all Q
  generalize (2 : ℝ) ^ 300 = u at *
  linarith
end NunatakCores.Swap
