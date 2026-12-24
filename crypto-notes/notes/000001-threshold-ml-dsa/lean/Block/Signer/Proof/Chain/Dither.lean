import Block.Signer.Proof.Chain.DitherStep
/-! # The dither drawn late, and the response drawn first, over a whole run -/
open Common Common.Hop Shared.Games.Lifted Shared.Gauss Moulin.Proof.Lines Moulin.Proof.Lines.Chain Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain.Dither
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit] [BlockSigner.Chain.Steer]
noncomputable section
namespace BlockSigner.Chain.Dith
open Classical Function Shared.Games
open scoped ENNReal

theorem step_draw {κ κ' : ℕ → Kernel} {W : Weight} {C : Caps} {no} : Mix.Step κ κ' W (onDraw C no) (onDraw C no) := by
  intro F F' H t set k
  by_cases ok : Draws C t no
  · have run {κ : ℕ → Kernel} (F) : mean (Mix.fillT κ t) (fun u => mean (onDraw C no (u, set)) F) =
        mean (unif Kit.Pub) fun p => mean (Mix.fillT κ ⟨t.blocks, t.mus, t.drawn ++ [(no, p)]⟩) fun u => F (some p, u, set) := by
      have ok' (l) : Draws C ⟨l, t.mus, t.drawn⟩ no := ok
      simp only [Mix.fillT, mean_map, onDraw, if_pos (ok' _)]
      rw [mean_comm (Mix.fillL κ t.blocks)]
    rw [run, run, ← mean_mul]
    exact mean_mono _ fun p _ => H (some p) ⟨t.blocks, t.mus, t.drawn ++ [(no, p)]⟩ set k
  · have off {κ : ℕ → Kernel} (F) : mean (Mix.fillT κ t) (fun u => mean (onDraw C no (u, set)) F) =
        mean (Mix.fillT κ t) fun u => F (none, u, set) := by
      have ok' (l) : ¬ Draws C ⟨l, t.mus, t.drawn⟩ no := ok
      simp only [Mix.fillT, mean_map]
      exact mean_congr _ fun l _ => by simp only [onDraw, if_neg (ok' _), mean_pure]
    rw [off, off]; exact H none t set k
theorem split_step (C : Caps) (g) (rho A s u) (hF : Fits) (G : Good A) :
    Mix.Step (fun no => unseen (rowOf no) s A) (fun _ => stripped) (ditherWeight C)
      (ans (code C .real s (rowOf (number u)) ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (ans (code C .split s (rowOf (number u)) ⟨rho, A, high (image A s)⟩ (image A s)) g u) := by
  let pk : PK := ⟨rho, A, high (image A s)⟩
  have e := real_form C g s (rowOf (number u)) pk (image A s) u
  have e' := split_form C g s (rowOf (number u)) pk (image A s) u
  cases u with
  | draw no => exact Mix.Step.congr e e' step_draw
  | block no a =>
    exact Mix.Step.congr e e' (Mix.step_block (fun p => block_le s (hF _) G.1 p a) (fun _ _ _ h => (unseen_support h).2)
      (fun _ _ h k => by rw [stripped, (made_blank h k).1]) fun n m l => le_of_eq (by
        rw [ditherWeight, ditherWeight, ← pow_add, show Kit.m + Kit.m * (C.blocks - (n + 1)) = Kit.m * (C.blocks - n) by
          rw [show C.blocks - n = C.blocks - (n + 1) + 1 by omega, Nat.mul_succ, add_comm]]))
  | commit no i m aw sh => exact Mix.step_try e e' fun _ => split_first s (hF _) (pk := pk) _ m aw sh
  | test no i c => exact Mix.step_try e e' fun _ => split_second s c
  | release no i => exact Mix.step_try e e' fun _ => split_third s (hF _) (pk := pk)
theorem swap_step (C : Caps) (g) (rho A s u) (hF : Fits) (G : Good A) :
    Mix.Step (fun _ => stripped) (fun no => drawn (rowOf no) s A) (swapWeight C)
      (ans (code C .set s (rowOf (number u)) ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (ans (code C .first s (rowOf (number u)) ⟨rho, A, high (image A s)⟩ (image A s)) g u) := by
  have e := set_form C g s (rowOf (number u)) ⟨rho, A, high (image A s)⟩ (image A s) u
  have e' := first_form C g s (rowOf (number u)) ⟨rho, A, high (image A s)⟩ (image A s) u
  cases u with
  | draw no => exact Mix.Step.congr e e' step_draw
  | block no a =>
    refine Mix.Step.congr e e' (Mix.step_block (c := 1) (fun p Ψ => ?_) (fun k τ b hb => ?_)
      (fun p τ hτ k => drawn_made _ s A (made_blank hτ k).2) fun n m _ => (one_mul _).le)
    · rw [one_mul]
      refine mean_mono _ fun τ hτ => le_of_eq ?_
      simp only [stripped, Core.each_pmf_pure, mean_pure, (made_blank hτ _).1]
    · exact (PMF.mem_support_pure_iff _ _).1 hb ▸ rfl
  | commit no i m aw sh => exact Mix.step_try e e' fun n => swap_first s (hF _) G C g rho _ i _ m aw sh n
  | test no i c => exact Mix.step_try e e' fun _ => swap_second _ s A _ i c
  | release no i => exact Mix.step_try e e' fun _ => swap_third _ s A _ rho _ i

export Moulin.Proof.Lines.Chain.Dither.OnCore (start Inv)
def host (C : Caps) (m : Mode) (x : Chain.Ask) (σ : Pair × State) : Common.P (x.Reply × Pair × State) :=
  (fun y => (y.1, σ.1, y.2)) <$> reply (code C m σ.1) x σ.2
def last (good : Bool) (o : Claim) (σ : Pair × State) : Common.P Bool :=
  (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (good → Good σ.2.A))) <$> ending o σ.2
theorem core_eq (C m good) : core C m good = Game.on (fun _ : Bytes => unif Out) start (host C m) (last good) := rfl
variable (C : Caps) (m : Mode) (g : Bytes → Out) (s : Pair) (A : Mat) (T : Vec 6 Fq) (t : Attempts) (set : Cover)
def run (x : Chain.Ask) (σ : Pair × State) : PMF (x.Reply × Pair × State) := fixed g (host C m x σ)
theorem run_f (y σ) : run C m g (.f y) σ = PMF.pure ((σ.2.set y).getD (g y), σ) := by
  simp only [run, host, reply, Chain.read]
  cases σ.2.set y <;> rfl
theorem run_opens (cls rho) : run C m g (.opens cls rho) (s, ⟨A, T, none, t, set⟩) =
    PMF.pure (some T, s, ⟨A, T, some (cls, rho), t, set⟩) := by
  simp only [run, host, reply, if_true]; rfl
theorem run_named (cls rho n) : run C m g (.opens cls rho) (s, ⟨A, T, some n, t, set⟩) =
    PMF.pure (none, s, ⟨A, T, some n, t, set⟩) := by
  simp only [run, host, reply, reduceCtorEq, if_false]; rfl
theorem run_unnamed (u) : run C m g (.use u) (s, ⟨A, T, none, t, set⟩) = PMF.pure (none, s, ⟨A, T, none, t, set⟩) := rfl
theorem run_use (u n) : run C m g (.use u) (s, ⟨A, T, some n, t, set⟩) =
    (ans (code C m s (rowOf (number u)) ⟨n.2, A, high T⟩ T) g u (t, set)).map fun o => (o.1, s, ⟨A, T, some n, o.2.1, o.2.2⟩) := by
  obtain ⟨cls, rho⟩ := n
  simp only [run, host, reply, ans, fixed_map', PMF.map_comp, State.pk]
  congr 1
  funext o; cases o <;> rfl

def Dead (σ : Pair × State) : Prop := ∃ n, σ.2.named = some n ∧ ¬ Good σ.2.A
theorem stay (x σ) (d : Dead σ) : ∀ r ∈ (run C m g x σ).support, Dead r.2 := by
  obtain ⟨s, A, T, _, t, set⟩ := σ
  obtain ⟨n, rfl, bad⟩ := d
  intro r hr
  cases x with
  | f y => rw [run_f] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨n, rfl, bad⟩
  | opens cls rho => rw [run_named] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨n, rfl, bad⟩
  | use u => rw [run_use] at hr; obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨n, rfl, bad⟩
theorem lost (o σ) (d : Dead σ) : fixed g (last true o σ) true = 0 := by
  obtain ⟨n, e, bad⟩ := d
  rw [last, decide_eq_false fun h => bad ((h n e).2 rfl), fixed_map', PMF.apply_eq_zero_iff]
  intro h
  obtain ⟨b, -, hb⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  simp at hb

variable (κ : Row → Pair → Mat → Kernel)
def filled (j : Pair × State) : PMF (Pair × State) := match j.2.named with
  | some _ => (Mix.fillT (fun no => κ (rowOf no) j.1 j.2.A) j.2.tries).map fun t => (j.1, { j.2 with tries := t })
  | none => PMF.pure j
theorem mean_named (n) (G : Pair × State → ℝ≥0∞) : mean (filled κ (s, ⟨A, T, some n, t, set⟩)) G =
    mean (Mix.fillT (fun no => κ (rowOf no) s A) t) fun u => G (s, ⟨A, T, some n, u, set⟩) := mean_map _ _ _
theorem mean_unnamed (G : Pair × State → ℝ≥0∞) : mean (filled κ (s, ⟨A, T, none, t, set⟩)) G =
    G (s, ⟨A, T, none, t, set⟩) := mean_pure _ _
theorem mean_empty (n) (G : Pair × State → ℝ≥0∞) : mean (filled κ (s, ⟨A, T, some n, ⟨[], [], []⟩, set⟩)) G =
    G (s, ⟨A, T, some n, ⟨[], [], []⟩, set⟩) := by
  simp only [mean_named, Mix.fillT, Mix.fillL, mean_map, mean_pure]
theorem mean_last (good o j) : mean (filled κ j) (fun σ => fixed g (last good o σ) true) = fixed g (last good o j) true := by
  obtain ⟨s, A, T, _ | n, t, set⟩ := j
  · exact mean_pure _ _
  · rw [mean_named, Mix.fillT, mean_map]
    exact (mean_congr _ fun _ _ => (rfl : _ = fixed g (last good o (s, ⟨A, T, some n, t, set⟩)) true)).trans (mean_const _ _)
theorem mean_f (y j) (F : (Chain.Ask.f y).Reply × Pair × State → ℝ≥0∞) :
    mean (filled κ j) (fun σ => mean (run C m g (.f y) σ) F) =
    mean (filled κ j) fun σ => F ((j.2.set y).getD (g y), σ) := by
  obtain ⟨s, A, T, _ | n, t, set⟩ := j <;> simp only [run_f, mean_pure, mean_named, mean_unnamed]

theorem core_le (T : Tools) (C : Caps) (m m' : Mode) (κ κ' : Row → Pair → Mat → Kernel) (W : Weight)
    (one : ∀ n k, 1 ≤ W n k) (top : W 0 0 ≠ ⊤)
    (step : ∀ g rho A s u, Good A → Mix.Step (fun no => κ (rowOf no) s A) (fun no => κ' (rowOf no) s A) W
      (ans (code C m s (rowOf (number u)) ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (ans (code C m' s (rowOf (number u)) ⟨rho, A, high (image A s)⟩ (image A s)) g u)) (B : Inner) :
    (core C m true).chance B ≤ (W 0 0).toReal * (core C m' true).chance B := by
  have a := T.fixes _ _ _ _ _ _ _ (fun _ : Bytes => unif Out) start (host C m) (last true) B
  have b := T.fixes _ _ _ _ _ _ _ (fun _ : Bytes => unif Out) start (host C m') (last true) B
  have := a.2.2 (play start (host C m) (last true) B) (play start (host C m') (last true) B) (pure false)
    (W 0 0) 0 top ENNReal.zero_ne_top fun g => by
    rw [a.1 g, b.1 g, ← Core.avg_mul]
    refine le_add_right (le_add_right (Core.avg_mono_on fun y hy => ?_))
    simp only [start, fixed_bind', fixed_sample', fixed_pure', PMF.mem_support_bind_iff] at hy
    obtain ⟨A, -, s, -, hy⟩ := hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    have := val_fill (h := run C m g) (h' := run C m' g)
      (fin := fun o σ => fixed g (last true o σ) true) (fin' := fun o σ => fixed g (last true o σ) true)
      (filled κ) (filled κ') (fun j => W j.2.tries.blocks.length j.2.tries.mus.length) Dither.OnCore.Inv Dead (stay C m g) (lost g)
      (fun o j _ => by rw [mean_last, mean_last]; exact le_mul_of_one_le_left' (one _ _)) ?_ (B A)
      (s, State.start A (image A s)) ⟨fun _ => rfl, List.nodup_nil, rfl⟩
    · rwa [State.start, mean_unnamed, mean_unnamed] at this
    rintro x F F' dead H ⟨s, A, T, n, t, set⟩ ⟨empty, k, (rfl : T = image A s)⟩
    cases x with
    | f y => rw [mean_f, mean_f]; exact H _ _ ⟨empty, k, rfl⟩
    | opens cls rho =>
      rcases n with _ | n
      · obtain rfl := empty rfl
        have := H (some (image A s)) (s, ⟨A, image A s, some (cls, rho), ⟨[], [], []⟩, set⟩) ⟨nofun, k, rfl⟩
        simpa only [mean_empty, mean_unnamed, run_opens, mean_pure] using this
      · have := H none (s, ⟨A, image A s, some n, t, set⟩) ⟨nofun, k, rfl⟩
        simpa only [mean_named, run_named, mean_pure] using this
    | use u =>
      rcases n with _ | n
      · have := H none (s, ⟨A, image A s, none, t, set⟩) ⟨empty, k, rfl⟩
        simpa only [mean_unnamed, run_unnamed, mean_pure] using this
      simp only [mean_named, run_use, mean_map]
      by_cases G : Good A
      · refine step g n.2 A s u G (fun o => F (o.1, s, ⟨A, image A s, some n, o.2.1, o.2.2⟩))
          (fun o => F' (o.1, s, ⟨A, image A s, some n, o.2.1, o.2.2⟩)) (fun v t set k => ?_) t set k
        have := H v (s, ⟨A, image A s, some n, t, set⟩) ⟨nofun, k, rfl⟩
        simpa only [mean_named] using this
      · refine le_trans (mean_le _ fun _ _ => mean_le _ fun o _ => ?_) zero_le
        exact (dead (o.1, s, ⟨A, image A s, some n, o.2.1, o.2.2⟩) ⟨n, rfl, G⟩).le
  rw [core_eq, core_eq, a.2.1, b.2.1]
  simpa [lazy_pure] using this
end BlockSigner.Chain.Dith
namespace BlockSigner.Chain
theorem dithers (T : Tools) : Dithers := fun hF C B => by
  have := Dith.core_le T C .real .split unseen (fun _ _ _ => stripped) (ditherWeight C)
    (fun _ _ => one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_dithered)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (fun g rho A s u => Dith.split_step C g rho A s u hF) B
  rwa [ditherWeight, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_dithered)] at this
theorem swaps (T : Tools) : Swaps := fun hF C B => by
  have := Dith.core_le T C .set .first (fun _ _ _ => stripped) drawn (swapWeight C)
    (fun _ _ => one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_swapped)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (fun g rho A s u => Dith.swap_step C g rho A s u hF) B
  rwa [swapWeight, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_swapped)] at this
end BlockSigner.Chain
