import Common.LowBits.Proof.Typical
import Common.LowBits.Proof.Fresh
/-! # Any distribution of the matrix, and keys drawn together with it -/
set_option exponentiation.threshold 1300
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity
open scoped BigOperators ENNReal
variable {W : World} {μ : PMF (Rho × Mat)}

theorem miss_unusual {T : Settles W μ} (Z : Lazy T) (fits : AlwaysFits) (pinned : Pinned) (moment : BallMoment) (zero : BallZero)
    (fixedC : FixedChallenge) {L : ℕ} (lo : 814 ≤ L) (hi : L ≤ 2 ^ 64) (pre : Bytes) (S : Solver) (N : ℕ) {s : W.env.σ}
    (hs : s ∈ W.env.start.support) (a : Rho × Mat) {k : Pair} (hk : ShortKey k) :
    missAt W pre L S N a k s ≤ oneIf (Unusual a k) + .ofReal (1 / 2 ^ 205 + cone N) := by
  have few : Few T s 0 := ⟨∅, le_rfl, fun x o h => absurd h (Z.start s hs x o)⟩
  by_cases odd : Unusual a k
  · exact (val_le fun _ => oneIf_le_one _).trans (le_trans (if_pos odd).ge le_self_add)
  obtain ⟨light, hA⟩ := not_or.1 odd
  replace hA := not_lt.1 hA
  refine le_trans ?_ le_add_self
  have regular : L * 2 ^ 27 * fine a.2 ≤ 1 := by
    have : (L : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
    have f0 := Main.meanFine.1 a.2
    calc _ ≤ 2 ^ 64 * 2 ^ 27 * (1 / 2 ^ 190 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right this (by positivity)) hA f0 (by positivity)
      _ ≤ 1 := by norm_num
  rw [ENNReal.ofReal_add (by positivity) (cone_nonneg N)]
  refine (miss_pow T fits pinned pre L a hk regular S N 1200 s).trans (add_le_add (le_trans ?_ power_le) le_rfl)
  exact mul_le_mul_right (probes_fail Z moment zero fixedC hk (not_lt.1 light) hA pre lo hi 1200 few (table_le hi)) _

theorem rare (keys : MostKeysLight) : Rare := by
  have heavy : mean (unif Mat) (fun A => mean Stock.key fun k => oneIf (¬ Light (low (image A k)))) ≤
      .ofReal (1 / 2 ^ 205) := by
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal keys)
    rw [← mean_oneIf, mean_bind]
    exact congrArg _ (funext fun A => (mean_map Stock.key (fun s => low (image A s)) fun t => oneIf (¬ Light t)).symm)
  have each (a : Rho × Mat) : mean Stock.key (fun k => oneIf (Unusual a k)) ≤
      mean Stock.key (fun k => oneIf (¬ Light (low (image a.2 k)))) + oneIf (¬ fine a.2 ≤ 1 / 2 ^ 190) := by
    rw [← mean_const Stock.key (oneIf (¬ fine a.2 ≤ _)), ← mean_add]
    exact mean_mono fun k => (oneIf_mono (Or.imp not_le.2 not_le.2)).trans (oneIf_or _ _)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((share_eq settlesRom Stock.key Unusual).trans_le ?_)
  refine (mean_mono each).trans ?_
  rw [mean_add, Common.mean_unif_prod, Common.mean_unif_prod]
  dsimp only
  rw [mean_const, mean_const]
  refine (add_le_add heavy irregular_le).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

section Drawn
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (law : PMF (Rho × Mat))
def settlesDrawn : Settles { World.romWith ν with matrix := sample law } law where
  forgets := forgets_tabled _
  matrix _ := rfl
  Has T x o := T (.inl x) = some o
  known _ _ _ h := (lawWith_call ..).trans (random_some _ h)
  learns T x r hr := by
    have := tabled_learns _ T (Sum.inl x) r ((lawWith_call ..).symm.trans rfl ▸ hr)
    exact ⟨this.1, fun y o => this.2 (.inl y) o⟩
theorem lazyDrawn : Lazy (settlesDrawn ν law) where
  start s hs x o h := by
    obtain rfl : s = fun _ => none := (PMF.mem_support_pure_iff ..).1 hs
    cases h
  fresh T x h := ⟨_, (lawWith_call ..).trans (random_none _ (Option.eq_none_iff_forall_ne_some.2 h))⟩
  only T x r hr y o h :=
    (tabled_only _ T (Sum.inl x) r ((lawWith_call ..).symm.trans rfl ▸ hr) (.inl y) o h).imp_left Sum.inl.inj
end Drawn

theorem forAnyMatrix (fits : AlwaysFits) (pinned : Pinned) (moment : BallMoment) (zero : BallZero)
    (fixedC : FixedChallenge) : ForAnyMatrix := by
  intro Z V ν law χ L pre S N hχ lo hi W 𝒜 loss
  have c0 := cone_nonneg N
  have := both_le (settlesDrawn ν law) pre S N (bad := Unusual) (ε := 1 / 2 ^ 205 + cone N) (by positivity)
    (fun s hs a k hk => miss_unusual (lazyDrawn ν law) fits pinned moment zero fixedC lo hi pre S N hs a (hχ k hk)) 𝒜
  simp only [loss, add_assoc] at this ⊢
  exact this

/-! ## Keys drawn together with the matrix -/
/-- The forging game under such keys. -/
def playJoint (W : World) (full : Bool) (κ : PMF ((Rho × Mat) × Pair)) (L : ℕ) (new : Bytes × Sig → List Entry → Prop)
    (𝒜 : Forger W (Bytes × Sig)) : W.Prog Prop := do
  let k ← sample κ
  let r ← (𝒜 (k.1, shown full (image k.1.2 k.2))).serve (signer (Stock.sign W.hash 55 L k.1 k.2)) []
  pure ((← accepts W.hash 55 (.of k.1 (shown full (image k.1.2 k.2))) r.1.1 r.1.2) ∧ new r.1 r.2)
theorem oracle_joint (full : Bool) (κ : PMF ((Rho × Mat) × Pair)) (L : ℕ) (k : (Rho × Mat) × Pair) :
    (jointly W full κ L).oracle k = signer (Stock.sign W.hash 55 L k.1 k.2) :=
  funext fun x => by cases x <;> rfl
theorem euf_joint (full : Bool) (κ : PMF ((Rho × Mat) × Pair)) (L : ℕ) (𝒜 : Forger W (Bytes × Sig)) :
    (jointly W full κ L).euf W.env 𝒜 = W.Pr (playJoint W full κ L (fun x log => x.1 ∉ log.map Prod.fst) 𝒜) := by
  refine congrArg W.env.Pr (congrArg (Prog.draw κ) (funext fun k : (Rho × Mat) × Pair => ?_))
  exact congrArg (fun h => (𝒜 (k.1, shown full (image k.1.2 k.2))).serve h [] >>= _) (oracle_joint full κ L k)
theorem suf_joint (full : Bool) (κ : PMF ((Rho × Mat) × Pair)) (L : ℕ) (𝒜 : Forger W (Bytes × Sig)) :
    (jointly W full κ L).suf W.env 𝒜 = W.Pr (playJoint W full κ L (fun x log => (x.1, some x.2) ∉ log) 𝒜) := by
  refine congrArg W.env.Pr (congrArg (Prog.draw κ) (funext fun k : (Rho × Mat) × Pair => ?_))
  exact congrArg (fun h => (𝒜 (k.1, shown full (image k.1.2 k.2))).serve h [] >>= _) (oracle_joint full κ L k)

theorem joint_le (T : Settles W μ) {κ : PMF ((Rho × Mat) × Pair)} {L : ℕ} (pre : Bytes) (S : Solver) (N : ℕ)
    {bad : Rho × Mat → Pair → Prop} {ε : ℝ} (h0 : 0 ≤ ε) (miss : ∀ s ∈ W.env.start.support, ∀ k ∈ κ.support,
      missAt W pre L S N k.1 k.2 s ≤ oneIf (bad k.1 k.2) + .ofReal ε) (𝒜 : Forger W (Bytes × Sig))
    {new : Bytes × Sig → List Entry → Prop} (fresh : ∀ x l log, x.1 ∉ log.map Prod.fst → new x l → new x (l ++ log)) :
    W.Pr (playJoint W true κ L new 𝒜) ≤ W.Pr (playJoint W false κ L new (reduce W pre S N 𝒜)) +
      ((W.Pr do let k ← sample κ; pure (bad k.1 k.2)) + ε + N / 2 ^ 512) := by
  have top (p : W.Prog Prop) : mean W.env.start (fun s => val W.env.answer p s oneIf) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le fun _ _ => val_le oneIf_le_one)
  rw [World.Pr, World.Pr, World.Pr, Pr_eq, Pr_eq, Pr_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) h0, ENNReal.ofReal_toReal (top _), ENNReal.ofReal_toReal (top _),
    show ENNReal.ofReal (N / 2 ^ 512) = N * (1 / 2 ^ 512) by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, mul_one_div],
    add_assoc, ← mean_const W.env.start (.ofReal ε + _), ← mean_add, ← mean_add]
  refine mean_mono_on fun s hs => ?_
  unfold playJoint
  rw [val_sample_bind, val_sample_bind, val_sample_bind, ← mean_const κ (.ofReal ε + _), ← mean_add, ← mean_add]
  refine mean_mono_on fun k hk => (key_step_miss T pre L S N 𝒜 fresh k.1 k.2 s).trans (add_le_add le_rfl ?_)
  rw [val_pure, ← add_assoc]
  exact add_le_add (miss s hs k hk) le_rfl

theorem joint_both (T : Settles W μ) {κ : PMF ((Rho × Mat) × Pair)} {L : ℕ} (pre : Bytes) (S : Solver) (N : ℕ)
    (bad : Rho × Mat → Pair → Prop) {ε : ℝ} (h0 : 0 ≤ ε) (miss : ∀ s ∈ W.env.start.support, ∀ k ∈ κ.support,
      missAt W pre L S N k.1 k.2 s ≤ oneIf (bad k.1 k.2) + .ofReal (ε + cone N)) (𝒜 : Forger W (Bytes × Sig)) :
    let loss := (W.Pr do let k ← sample κ; pure (bad k.1 k.2)) + ε + cone N + N / 2 ^ 512
    (jointly W true κ L).euf W.env 𝒜 ≤ (jointly W false κ L).euf W.env (reduce W pre S N 𝒜) + loss ∧
    (jointly W true κ L).suf W.env 𝒜 ≤ (jointly W false κ L).suf W.env (reduce W pre S N 𝒜) + loss := by
  intro loss
  have c0 := add_nonneg h0 (cone_nonneg N)
  have e : loss = (W.Pr do let k ← sample κ; pure (bad k.1 k.2)) + (ε + cone N) + N / 2 ^ 512 := by
    simp only [loss, add_assoc]
  rw [e]
  refine ⟨((euf_joint true κ L 𝒜).trans_le (joint_le T pre S N c0 miss 𝒜 fun x l log a b c => ?_)).trans_eq
      (congrArg (· + _) (euf_joint false κ L (reduce W pre S N 𝒜)).symm),
    ((suf_joint true κ L 𝒜).trans_le (joint_le T pre S N c0 miss 𝒜 fun x l log a b c => ?_)).trans_eq
      (congrArg (· + _) (suf_joint false κ L (reduce W pre S N 𝒜)).symm)⟩
  · rw [List.map_append] at c
    exact (List.mem_append.1 c).elim b a
  · exact (List.mem_append.1 c).elim b fun d => a (List.mem_map.2 ⟨_, d, rfl⟩)

theorem forAnyKeys (fits : AlwaysFits) (pinned : Pinned) (moment : BallMoment) (zero : BallZero)
    (fixedC : FixedChallenge) : ForAnyKeys := by
  intro κ L pre S N hκ Loses
  have pos : (0 : ℝ) ≤ 1 / 2 ^ 205 := by positivity
  refine ⟨fun H E => joint_both (settlesPlain H E) pre S N
      (fun a s => 1 / 2 < failKey (.plain H E) pre L a s ∨ 1 < L * 2 ^ 27 * fine a.2) le_rfl fun s _ k hk => ?_,
    fun lo hi => ⟨joint_both settlesRom pre S N Unusual pos fun s hs k hk => ?_,
      fun _ _ ν => joint_both (settlesRomWith ν) pre S N Unusual pos fun s hs k hk => ?_⟩⟩
  · rw [zero_add]
    exact miss_typical H E fits pinned pre L S N k.1 (hκ k hk) s
  · exact miss_unusual lazyRom fits pinned moment zero fixedC lo hi pre S N hs k.1 (hκ k hk)
  · exact miss_unusual (lazyRomWith ν) fits pinned moment zero fixedC lo hi pre S N hs k.1 (hκ k hk)

theorem total (count : Count) : Total := by
  have : (1 / 2 ^ 200 + 1 / 2 ^ 256 + (2 ^ 38 : ℕ) / 2 ^ 512 : ℝ) ≤ 1 / 2 ^ 199 := by norm_num
  unfold Total Count at *
  linarith
end Common.LowBits
