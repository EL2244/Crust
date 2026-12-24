import Common.LowBits.Proof.FreshGame
/-! # The form that pays for atypical keys alone -/
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators ENNReal

theorem failKey_eq (W : World) (pre : Bytes) (L : ℕ) (a : Rho × Mat) (k : Pair) :
    failKey W pre L a k = W.Pr ((fun v => ∀ x ∈ v.1, x.c = 0) <$> probeAt W.hash pre L a k) := by
  simp only [failKey, probeAt, map_bind]
  refine congrArg W.Pr (congrArg _ (funext fun m => ?_))
  show _ = _ <$> probeOn W.hash L a k m
  simp only [probeOn, map_bind, map_pure]
  refine congrArg _ (funext fun answer => ?_)
  cases answer with
  | none => simp [Option.elim]
  | some σ => simp [Option.elim, show ∀ A t s c, (Row.of A t s c).c = c from fun _ _ _ _ => rfl]

variable (H : Bytes → Out) (E : Rho → Mat)
theorem val_plain {α : Type} {p : P α} (n : Narrow p) (f : α → ℝ≥0∞) :
    val (World.plain H E).env.answer (p.via (World.plain H E).hash) () f = mean (fixed H p) f := by
  obtain ⟨D, w⟩ := n.within
  exact (settlesPlain H E).settled (fun _ _ => rfl) p w f
theorem failKey_plain (pre : Bytes) (L : ℕ) (a : Rho × Mat) (k : Pair) :
    failKey (.plain H E) pre L a k = failAt H pre L a k := by
  rw [failKey_eq, World.Pr, Pr_eq, failAt, chance, outer_eq, ← fixed_probeAt, mean_map, ← probeAt_via,
    ← val_plain H E (narrow_probeAt pre L a k)]
  exact congrArg _ ((mean_pure ..).trans (val_map ..))

theorem miss_typical (fits : AlwaysFits) (pinned : Pinned) (pre : Bytes) (L : ℕ) (S : Solver) (N : ℕ) (a : Rho × Mat)
    {k : Pair} (hk : ShortKey k) (s : (World.plain H E).env.σ) : missAt (.plain H E) pre L S N a k s ≤
      oneIf (1 / 2 < failKey (.plain H E) pre L a k ∨ 1 < L * 2 ^ 27 * fine a.2) + .ofReal (cone N) := by
  by_cases odd : 1 / 2 < failKey (.plain H E) pre L a k ∨ 1 < L * 2 ^ 27 * fine a.2
  · exact (val_le fun _ => oneIf_le_one _).trans (le_trans (if_pos odd).ge le_self_add)
  obtain ⟨h1, h2⟩ := not_or.1 odd
  rw [failKey_plain] at h1
  refine le_trans ?_ ((ENNReal.ofReal_le_ofReal (pinned H pre L a k N hk (not_lt.1 h2) (not_lt.1 h1))).trans le_add_self)
  rw [missAt, ← probeAt_via, ← via_each]
  refine (val_plain H E (Narrow.each fun _ => narrow_probeAt pre L a k) _).trans_le ?_
  rw [fixed_each, ofReal_chance, outer_eq, ← fixed_probeAt, each_map, mean_map]
  refine mean_mono_on fun v hv => oneIf_mono (second_point fits (H := H) (pre := pre) (L := L) hk S ?_)
  rw [← fixed_probeAt, each_map]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨v, hv, rfl⟩

variable {W : World} {μ : PMF (Rho × Mat)}
/-- The share of keys with a property, as a mean. -/
theorem share_eq (T : Settles W μ) (χ : PMF Pair) (bad : Rho × Mat → Pair → Prop) :
    ENNReal.ofReal (W.Pr do let a ← W.matrix; let s ← sample χ; pure (bad a s)) =
      mean μ fun a => mean χ fun k => oneIf (bad a k) := by
  rw [World.Pr, Pr_eq, ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le fun _ _ => val_le oneIf_le_one))]
  refine (congrArg _ (funext fun s => (T.keys χ _ s _).trans ?_)).trans (mean_const _ _)
  exact congrArg _ (funext fun a => congrArg _ (funext fun k => val_pure ..))
/-- A bound on the miss for each key gives both games. -/
theorem both_le (T : Settles W μ) {χ : PMF Pair} {L : ℕ} (pre : Bytes) (S : Solver) (N : ℕ) {bad : Rho × Mat → Pair → Prop}
    {ε : ℝ} (h0 : 0 ≤ ε) (miss : ∀ s ∈ W.env.start.support, ∀ a, ∀ k ∈ χ.support,
      missAt W pre L S N a k s ≤ oneIf (bad a k) + .ofReal ε) (𝒜 : Forger W (Bytes × Sig)) :
    let loss := (W.Pr do let a ← W.matrix; let s ← sample χ; pure (bad a s)) + ε + N / 2 ^ 512
    (W.mldsa true χ L 55).euf W.env 𝒜 ≤ (W.mldsa false χ L 55).euf W.env (reduce W pre S N 𝒜) + loss ∧
    (W.mldsa true χ L 55).suf W.env 𝒜 ≤ (W.mldsa false χ L 55).suf W.env (reduce W pre S N 𝒜) + loss := by
  have a0 : 0 ≤ W.Pr (do let a ← W.matrix; let s ← sample χ; pure (bad a s)) := ENNReal.toReal_nonneg
  have all : ∀ s ∈ W.env.start.support, mean μ (fun a => mean χ fun k => missAt W pre L S N a k s) ≤
      .ofReal ((W.Pr do let a ← W.matrix; let s ← sample χ; pure (bad a s)) + ε) := by
    intro s hs
    rw [ENNReal.ofReal_add a0 h0, share_eq T, ← mean_const μ (.ofReal ε), ← mean_add]
    refine mean_mono fun a => ?_
    rw [← mean_const χ (.ofReal ε), ← mean_add]
    exact mean_mono_on (miss s hs a)
  refine ⟨?_, ?_⟩
  · refine (euf_eq ..).trans_le (le_trans (play_le_miss T pre S N (add_nonneg a0 h0) all 𝒜
      fun x l log a b c => ?_) (add_le_add_left (euf_eq ..).ge _))
    rw [List.map_append] at c
    exact (List.mem_append.1 c).elim b a
  · refine (suf_eq ..).trans_le (le_trans (play_le_miss T pre S N (add_nonneg a0 h0) all 𝒜
      fun x l log a b c => ?_) (add_le_add_left (suf_eq ..).ge _))
    exact (List.mem_append.1 c).elim b fun d => a (List.mem_map.2 ⟨_, d, rfl⟩)

theorem forTypicalKeys (fits : AlwaysFits) (pinned : Pinned) : ForTypicalKeys := fun H E _ L pre S N 𝒜 hχ =>
  both_le (settlesPlain H E) pre S N (cone_nonneg N) (fun s _ a k hk => miss_typical H E fits pinned pre L S N a (hχ k hk) s) 𝒜
end Common.LowBits
