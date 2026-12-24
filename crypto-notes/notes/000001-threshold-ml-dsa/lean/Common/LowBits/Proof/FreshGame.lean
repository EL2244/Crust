import Common.LowBits.Proof.FreshProbe
/-! # Stock keys under a random oracle -/
set_option exponentiation.threshold 1300
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators ENNReal
variable {W : World} {μ : PMF (Rho × Mat)} {α : Type}

theorem play_silent (full : Bool) (χ : PMF Pair) (L : ℕ) (ℬ : (Rho × Mat) × Vec 6 Fq → W.Prog (Bytes × Sig)) :
    play W full χ L (fun x log => x.1 ∉ log.map Prod.fst) (silent W ℬ) = W.matrix >>= fun a => sample χ >>= fun k =>
      ℬ (a, shown full (image a.2 k)) >>= fun x => accepts W.hash 55 (.of a (shown full (image a.2 k))) x.1 x.2 := by
  simp only [play, silent, serve_up, bind_map_left, List.map_nil, List.not_mem_nil, not_false_eq_true, and_true, bind_pure]
theorem keyOnly : KeyOnly := by
  intro W full χ L ℬ
  refine Eq.trans ?_ ((euf_eq full χ L _).trans (congrArg W.Pr (play_silent full χ L ℬ))).symm
  exact congrArg W.env.Pr ((bind_assoc ..).trans (congrArg _ (funext fun a => (bind_assoc ..).trans
    (congrArg _ (funext fun k => pure_bind ..)))))

theorem mean_each_all (p : PMF α) (E : α → Prop) (m : ℕ) :
    mean (each m fun _ => p) (fun v => oneIf (∀ i, E (v i))) = mean p (fun a => oneIf (E a)) ^ m := by
  induction m with
  | zero => exact (mean_pure ..).trans (by simp [oneIf])
  | succ m ih =>
    rw [each_succ, mean_bind, pow_succ, ← ih, ← mean_mul]
    refine congrArg _ (funext fun a => ?_)
    rw [mean_map, mul_comm, ← mean_mul]
    refine congrArg _ (funext fun v => ?_)
    rw [Fin.forall_fin_succ, Fin.cons_zero]
    by_cases c : E a <;> simp [oneIf, c]

theorem miss_fixed_pow (fits : AlwaysFits) (pinned : Pinned) (H : Bytes → Out) (pre : Bytes) (L : ℕ) (a : Rho × Mat)
    {k : Pair} (hk : ShortKey k) (hA : L * 2 ^ 27 * fine a.2 ≤ 1) (S : Solver) (N m : ℕ) :
    mean (each N fun _ => probeLaw H pre L a k) (fun rows => oneIf (guess S (image a.2 k) rows ≠ image a.2 k)) ≤
      2 ^ m * mean (each m fun _ => probeLaw H pre L a k) (fun v => oneIf (∀ i, ∀ x ∈ v i, x.c = 0)) + .ofReal (cone N) := by
  by_cases h2 : failAt H pre L a k ≤ 1 / 2; swap
  · refine (mean_le fun _ _ => oneIf_le_one _).trans (le_trans ?_ le_self_add)
    rw [mean_each_all _ (fun r : Option Row => ∀ x ∈ r, x.c = 0), ← mul_pow]
    refine one_le_pow₀ ?_
    rw [mean_oneIf, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ENNReal.one_le_ofReal]
    have := not_le.1 h2
    unfold failAt at this
    linarith
  refine le_trans ?_ le_add_self
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (pinned H pre L a k N hk hA h2))
  rw [ofReal_chance, outer_eq]
  exact mean_mono_on fun rows hr => oneIf_mono (second_point fits hk S hr)

/-- The chance that the solver misses, from the state `s`. -/
def missAt (W : World) (pre : Bytes) (L : ℕ) (S : Solver) (N : ℕ) (a : Rho × Mat) (k : Pair) (s : W.env.σ) : ℝ≥0∞ :=
  val W.env.answer (each N fun _ => probeAt W.hash pre L a k) s
    fun v => oneIf (guess S (image a.2 k) (fun i => (v i).1) ≠ image a.2 k)

theorem miss_pow (T : Settles W μ) (fits : AlwaysFits) (pinned : Pinned) (pre : Bytes) (L : ℕ) (a : Rho × Mat) {k : Pair}
    (hk : ShortKey k) (hA : L * 2 ^ 27 * fine a.2 ≤ 1) (S : Solver) (N m : ℕ) (s : W.env.σ) :
    missAt W pre L S N a k s ≤ 2 ^ m * val W.env.answer (each m fun _ => probeAt W.hash pre L a k) s
      (fun v => oneIf (∀ i, ∀ x ∈ (v i).1, x.c = 0)) + .ofReal (cone N) := by
  obtain ⟨D₁, w₁⟩ := (Narrow.each fun _ : Fin m => narrow_probeAt pre L a k).within
  obtain ⟨D₂, w₂⟩ := (Narrow.each fun _ : Fin N => narrow_probeAt pre L a k).within
  obtain ⟨τ, hτ⟩ := T.eager (D₁ ++ D₂) s
  rw [missAt, ← probeAt_via, ← via_each, ← via_each, hτ _ _ _ (w₁.mono fun _ => List.mem_append_left _),
    hτ _ _ _ (w₂.mono fun _ => List.mem_append_right _), ← mean_mul, ← mean_const τ (.ofReal _), ← mean_add]
  refine mean_mono fun H => ?_
  have := miss_fixed_pow fits pinned H pre L a hk hA S N m
  rwa [← fixed_probeAt, each_map, each_map, mean_map, mean_map, ← fixed_each, ← fixed_each] at this

theorem key_step_miss (T : Settles W μ) (pre : Bytes) (L : ℕ) (S : Solver) (N : ℕ)
    (𝒜 : Forger W (Bytes × Sig)) {new : Bytes × Sig → List Entry → Prop}
    (fresh : ∀ x l log, x.1 ∉ log.map Prod.fst → new x l → new x (l ++ log)) (a : Rho × Mat) (k : Pair) (s : W.env.σ) :
    val W.env.answer (do
      let r ← (𝒜 (a, shown true (image a.2 k))).serve (signer (Stock.sign W.hash 55 L a k)) []
      pure ((← accepts W.hash 55 (.of a (shown true (image a.2 k))) r.1.1 r.1.2) ∧ new r.1 r.2)) s oneIf ≤
    val W.env.answer (do
      let r ← (reduce W pre S N 𝒜 (a, shown false (image a.2 k))).serve (signer (Stock.sign W.hash 55 L a k)) []
      pure ((← accepts W.hash 55 (.of a (shown false (image a.2 k))) r.1.1 r.1.2) ∧ new r.1 r.2)) s oneIf +
    (missAt W pre L S N a k s + N * (1 / 2 ^ 512)) := by
  have step := ending_le T.forgets (fun t => (𝒜 (a, t)).serve (signer (Stock.sign W.hash 55 L a k)) [])
    (fun x => accepts W.hash 55 (.of a (image a.2 k)) x.1 x.2) new (image a.2 k)
    (each N fun _ => probeAt W.hash pre L a k) (fun v => guess S (image a.2 k) fun i => (v i).1)
    (fun v => (List.ofFn fun i => (v i).2).reverse) (fun v x => ∃ i, (v i).2.1 = x.1)
    (fun v x l m w => fresh x l _ (by simpa [List.mem_ofFn] using m) (by simpa using w)) s
  have hit := hit_probes T.forgets W.hash pre L a k
    ((𝒜 (a, image a.2 k)).serve (signer (Stock.sign W.hash 55 L a k)) []) (fun x => x.1.1) N s
  have pk : PK.of a (shown false (image a.2 k)) = .of a (image a.2 k) := by
    simp only [PK.of, shown, Bool.false_eq_true, if_false, high_scaleUp]
  have log (t) (l : List Entry) := serve_log (Stock.sign W.hash 55 L a k) (𝒜 (a, t)) [] l
  simp only [List.nil_append] at log
  rw [pk]
  simp only [ending, List.append_nil] at step
  refine le_trans (le_trans step (add_le_add le_rfl hit)) (le_of_eq ?_)
  simp only [add_assoc, missAt]
  congr 2
  simp only [reduce, shown, Bool.false_eq_true, if_false, serve_bind, serve_each (serve_probe W pre L a k), bind_map_left,
    bind_assoc, List.append_nil]
  refine congrArg _ (funext fun v => ?_)
  rw [log _ (List.reverse _), bind_map_left]
  rfl

theorem play_le_miss (T : Settles W μ) {L : ℕ} {χ : PMF Pair} (pre : Bytes) (S : Solver) (N : ℕ) {ε : ℝ} (h0 : 0 ≤ ε)
    (miss : ∀ s ∈ W.env.start.support, mean μ (fun a => mean χ fun k => missAt W pre L S N a k s) ≤ .ofReal ε)
    (𝒜 : Forger W (Bytes × Sig)) {new : Bytes × Sig → List Entry → Prop}
    (fresh : ∀ x l log, x.1 ∉ log.map Prod.fst → new x l → new x (l ++ log)) :
    W.Pr (play W true χ L new 𝒜) ≤ W.Pr (play W false χ L new (reduce W pre S N 𝒜)) + (ε + N / 2 ^ 512) := by
  have top (p : W.Prog Prop) : mean W.env.start (fun s => val W.env.answer p s oneIf) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le fun _ _ => val_le oneIf_le_one)
  rw [World.Pr, World.Pr, Pr_eq, Pr_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add h0 (by positivity),
    ENNReal.ofReal_toReal (top _),
    show ENNReal.ofReal (N / 2 ^ 512) = N * (1 / 2 ^ 512) by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, mul_one_div],
    ← mean_const W.env.start (.ofReal ε + _), ← mean_add]
  refine mean_mono_on fun s hs => ?_
  unfold play
  rw [T.keys, T.keys]
  refine le_trans (mean_mono fun a => mean_mono fun k => key_step_miss T pre L S N 𝒜 fresh a k s) ?_
  simp only [mean_add, mean_const]
  exact add_le_add le_rfl (add_le_add (miss s hs) le_rfl)
end Common.LowBits
