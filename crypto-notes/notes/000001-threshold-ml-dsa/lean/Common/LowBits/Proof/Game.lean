import Common.LowBits.Proof.GameStep
import Common.LowBits.Proof.GameMiss
/-! # The two games, joined -/
noncomputable section
namespace Common.LowBits
open Classical Function Regularity
open scoped ENNReal BigOperators
variable {W : World} {μ : PMF (Rho × Mat)} {α : Type}

/-- The forging game, with the test `new` of the output against the log. -/
def play (W : World) (full : Bool) (χ : PMF Pair) (L : ℕ) (new : Bytes × Sig → List Entry → Prop)
    (𝒜 : Forger W (Bytes × Sig)) : W.Prog Prop := do
  let a ← W.matrix; let k ← sample χ
  let r ← (𝒜 (a, shown full (image a.2 k))).serve (signer (Stock.sign W.hash 55 L a k)) []
  pure ((← accepts W.hash 55 (.of a (shown full (image a.2 k))) r.1.1 r.1.2) ∧ new r.1 r.2)
theorem euf_eq (full : Bool) (χ : PMF Pair) (L : ℕ) (𝒜 : Forger W (Bytes × Sig)) :
    (W.mldsa full χ L 55).euf W.env 𝒜 = W.Pr (play W full χ L (fun x log => x.1 ∉ log.map Prod.fst) 𝒜) := by
  refine congrArg W.env.Pr ((bind_assoc ..).trans (congrArg _ (funext fun a => (bind_assoc ..).trans
    (congrArg _ (funext fun k => (pure_bind ..).trans ?_)))))
  rw [oracle_eq]
  rfl
theorem suf_eq (full : Bool) (χ : PMF Pair) (L : ℕ) (𝒜 : Forger W (Bytes × Sig)) :
    (W.mldsa full χ L 55).suf W.env 𝒜 = W.Pr (play W full χ L (fun x log => (x.1, some x.2) ∉ log) 𝒜) := by
  refine congrArg W.env.Pr ((bind_assoc ..).trans (congrArg _ (funext fun a => (bind_assoc ..).trans
    (congrArg _ (funext fun k => (pure_bind ..).trans ?_)))))
  rw [oracle_eq]
  rfl

theorem Settles.keys (T : Settles W μ) (χ : PMF Pair) (F : Rho × Mat → Pair → W.Prog α) (s : W.env.σ) (f : α → ℝ≥0∞) :
    val W.env.answer (W.matrix >>= fun a => sample χ >>= F a) s f =
      mean μ fun a => mean χ fun k => val W.env.answer (F a k) s f := by
  rw [val_bind, T.matrix, mean_map]
  exact congrArg _ (funext fun a => val_sample_bind ..)
theorem fail_eq (pre : Bytes) (χ : PMF Pair) (L : ℕ) : fail W pre χ L = W.Pr (W.matrix >>= fun a => sample χ >>= fun k =>
    (fun v => ∀ x ∈ v.1, x.c = 0) <$> probeAt W.hash pre L a k) := by
  simp only [fail, probeAt, map_bind]
  refine congrArg W.Pr (congrArg _ (funext fun a => congrArg _ (funext fun k => congrArg _ (funext fun m => ?_))))
  show _ = _ <$> probeOn W.hash L a k m
  simp only [probeOn, map_bind, map_pure]
  refine congrArg _ (funext fun answer => ?_)
  cases answer with
  | none => simp [Option.elim]
  | some σ => simp only [Option.elim, Row.of, map_bind, map_pure, bind_assoc, pure_bind, Option.mem_some, forall_eq']

theorem key_step (T : Settles W μ) (fits : AlwaysFits) (pinned : Pinned) (pre : Bytes) (L : ℕ) (S : Solver) (N : ℕ)
    (𝒜 : Forger W (Bytes × Sig)) {new : Bytes × Sig → List Entry → Prop}
    (fresh : ∀ x l log, x.1 ∉ log.map Prod.fst → new x l → new x (l ++ log)) (a : Rho × Mat) {k : Pair} (hk : ShortKey k)
    (s : W.env.σ) :
    val W.env.answer (do
      let r ← (𝒜 (a, shown true (image a.2 k))).serve (signer (Stock.sign W.hash 55 L a k)) []
      pure ((← accepts W.hash 55 (.of a (shown true (image a.2 k))) r.1.1 r.1.2) ∧ new r.1 r.2)) s oneIf ≤
    val W.env.answer (do
      let r ← (reduce W pre S N 𝒜 (a, shown false (image a.2 k))).serve (signer (Stock.sign W.hash 55 L a k)) []
      pure ((← accepts W.hash 55 (.of a (shown false (image a.2 k))) r.1.1 r.1.2) ∧ new r.1 r.2)) s oneIf +
    (2 * val W.env.answer ((fun v => ∀ x ∈ v.1, x.c = 0) <$> probeAt W.hash pre L a k) s oneIf +
      (.ofReal (min 1 (L * 2 ^ 27 * fine a.2)) + (.ofReal (cone N) + N * (1 / 2 ^ 512)))) := by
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
  rw [pk, val_map]
  simp only [ending, List.append_nil] at step
  refine le_trans (le_trans step (add_le_add (add_le_add le_rfl (miss_le T fits pinned pre L a hk S N s)) hit)) (le_of_eq ?_)
  simp only [add_assoc]
  congr 2
  simp only [reduce, shown, Bool.false_eq_true, if_false, serve_bind, serve_each (serve_probe W pre L a k), bind_map_left,
    bind_assoc, List.append_nil]
  refine congrArg _ (funext fun v => ?_)
  rw [log _ (List.reverse _), bind_map_left]
  rfl

theorem play_le (T : Settles W μ) (fits : AlwaysFits) (pinned : Pinned) {L : ℕ} {irregular : ℝ} (h0 : 0 ≤ irregular)
    (hi : mean μ (fun a => .ofReal (min 1 (L * 2 ^ 27 * fine a.2))) ≤ .ofReal irregular) {χ : PMF Pair} (hχ : Short χ)
    (pre : Bytes) (S : Solver) (N : ℕ) (𝒜 : Forger W (Bytes × Sig)) {new : Bytes × Sig → List Entry → Prop}
    (fresh : ∀ x l log, x.1 ∉ log.map Prod.fst → new x l → new x (l ++ log)) :
    W.Pr (play W true χ L new 𝒜) ≤
      W.Pr (play W false χ L new (reduce W pre S N 𝒜)) + (2 * fail W pre χ L + irregular + cone N + N / 2 ^ 512) := by
  have top (p : W.Prog Prop) : mean W.env.start (fun s => val W.env.answer p s oneIf) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le fun _ _ => val_le oneIf_le_one)
  have cone0 := cone_nonneg N
  rw [fail_eq, World.Pr, World.Pr, World.Pr, Pr_eq, Pr_eq, Pr_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) cone0, ENNReal.ofReal_add (by positivity) h0, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_toReal (top _), ENNReal.ofReal_toReal (top _), ENNReal.ofReal_ofNat,
    show ENNReal.ofReal (N / 2 ^ 512) = N * (1 / 2 ^ 512) by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, mul_one_div],
    add_assoc, add_assoc, ← mean_mul, ← mean_const W.env.start (.ofReal irregular + _), ← mean_add, ← mean_add]
  refine mean_mono fun s => ?_
  unfold play
  rw [T.keys, T.keys, T.keys]
  refine le_trans (mean_mono fun a => mean_mono_on fun k hk => key_step T fits pinned pre L S N 𝒜 fresh a (hχ k hk) s) ?_
  simp only [mean_add, mean_mul, mean_const]
  gcongr

theorem holds (T : Settles W μ) (fits : AlwaysFits) (pinned : Pinned) {L : ℕ} {irregular : ℝ} (h0 : 0 ≤ irregular)
    (hi : mean μ (fun a => .ofReal (min 1 (L * 2 ^ 27 * fine a.2))) ≤ .ofReal irregular) : Holds W L irregular := by
  intro χ pre S N 𝒜 hχ
  refine ⟨?_, ?_⟩
  · refine (euf_eq ..).trans_le (le_trans (play_le T fits pinned h0 hi hχ pre S N 𝒜 fun x l log a b c => ?_)
      (add_le_add_left (euf_eq ..).ge _))
    rw [List.map_append] at c
    exact (List.mem_append.1 c).elim b a
  · refine (suf_eq ..).trans_le (le_trans (play_le T fits pinned h0 hi hχ pre S N 𝒜 fun x l log a b c => ?_)
      (add_le_add_left (suf_eq ..).ge _))
    exact (List.mem_append.1 c).elim b fun d => a (List.mem_map.2 ⟨_, d, rfl⟩)

theorem mean_unif_ofReal {β : Type} [Fintype β] [Nonempty β] {g : β → ℝ} (h : ∀ b, 0 ≤ g b) :
    mean (unif β) (fun b => .ofReal (g b)) = .ofReal (𝔼 b, g b) := by
  rw [mean, tsum_fintype, Finset.expect_eq_sum_div_card, Finset.card_univ,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_sum_of_nonneg fun b _ => h b,
    ENNReal.ofReal_natCast, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [PMF.uniformOfFintype_apply, mul_comm]

theorem forFixedHash (fits : AlwaysFits) (pinned : Pinned) (h0 : ∀ A, 0 ≤ fine A) : ForFixedHash := fun H E L => by
  have pos (rho : Rho) : 0 ≤ min 1 (L * 2 ^ 27 * fine (E rho)) := le_min zero_le_one (mul_nonneg (by positivity) (h0 _))
  refine holds (settlesPlain H E) fits pinned (Finset.expect_nonneg fun rho _ => pos rho) ?_
  rw [mean_map, mean_unif_ofReal pos]

theorem forRandomOracle (fits : AlwaysFits) (pinned : Pinned) (fine_mean : MeanFine) : ForRandomOracle := fun L => by
  have hi : mean (unif (Rho × Mat)) (fun a => .ofReal (min 1 (L * 2 ^ 27 * fine a.2))) ≤ .ofReal (L / 2 ^ 368) := by
    refine le_trans (mean_mono fun a => ENNReal.ofReal_le_ofReal (min_le_right _ _)) ?_
    rw [mean_unif_ofReal fun a => mul_nonneg (by positivity) (fine_mean.1 _), ← Finset.mul_expect,
      ← Finset.univ_product_univ, Finset.expect_product]
    dsimp only
    rw [Finset.expect_const Finset.univ_nonempty]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left fine_mean.2 (by positivity)).trans (le_of_eq ?_))
    rw [show (395 : ℕ) = 27 + 368 from rfl, pow_add]
    field_simp
  exact ⟨holds settlesRom fits pinned (by positivity) hi, fun _ _ ν => holds (settlesRomWith ν) fits pinned (by positivity) hi⟩
end Common.LowBits
