import LowerBounds.Rounds.Proof.WholeNetwork
import LowerBounds.Rounds.Witness.Triangle
/-! # One round on the whole oracle

The protocol `oneRound` of `Witness/Triangle`, with its signers hashing the point `(μ, default)` of the whole oracle. It
meets every hypothesis of `FreshOneCorrupt65` with ML-DSA-65's number of challenges and messages of 64 bytes or more, so
that bound is not empty either. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle
variable (M W Y : Type) [Inhabited W] [Inhabited Y]

/-- One round at the public commitment `default`, on the whole oracle. -/
def oneRoundW : WholeNetwork 4 Unit Unit (Option (Y × Y × Y × Y)) Y M W Y Y (Y × Y × Y) where
  G := ⊤
  connected := SimpleGraph.connected_top
  coord := 0
  setup _ := .ret ((), fun _ => none)
  fmt _ := ⟨id, fun c z => if z = (c, c, c) then some default else none⟩
  step μ h s box :=
    if h = 0 then
      .ret ((box 1).bind fun a => (box 2).bind fun b => (box 3).map fun c => (a, a, b, c), fun _ => some default)
    else .ask () (μ, default) fun y => .ret (s, fun b => if b = 0 then some y else none)
  out s := s

theorem oneRoundW_useful (μ : M) (st : Fin 4 → Option (Y × Y × Y × Y)) :
    (oneRoundW M W Y).net.session μ ((oneRoundW M W Y).net.Useful 2) st 2 =
      .ask 1 (μ, default) fun a => .ask 2 (μ, default) fun b => .ask 3 (μ, default) fun c => .ret (some (a, a, b, c)) := by
  simp [Network.session, Network.upTo, Network.tick, Network.wakes, Network.inbox, Network.Useful, oneRoundW,
    WholeNetwork.net, Tree.all, Tree.bind, Oracle.Tree.map, Tree.relabel, SimpleGraph.dist_top, Fin.exists_fin_succ]
  rfl

theorem oneRoundW_full (μ : M) (st : Fin 4 → Option (Y × Y × Y × Y)) (H : M × W → Y) :
    (((oneRoundW M W Y).net.session μ (fun _ _ => True) st 2).tr H).length = 6 := by
  simp [Network.session, Network.upTo, Network.tick, Network.wakes, Network.inbox, oneRoundW,
    WholeNetwork.net, Tree.all, Tree.bind, Oracle.Tree.map, Tree.relabel, Fin.exists_fin_succ, Tree.tr]

/-- The set-up makes no call, and a session of three ticks makes six. -/
theorem oneRoundW_calls : (oneRoundW M W Y).Calls 2 6 :=
  ⟨fun _ _ => by simp [oneRoundW, Tree.tr], fun st μ H => (oneRoundW_full M W Y μ st H).le⟩

theorem redirect_hon {L X Y O : Type} (hon : L → Prop) (R R' : X → Y) (n : ℕ) (l : L) (x : X) (k : Y → Tree L X Y O)
    (h : hon l) : redirect hon R R' n (.ask l x k) = redirect hon R R' n (k (R x)) := by
  cases n <;> simp [redirect, h]

theorem oneRoundW_setup (ω : Unit) : (oneRoundW M W Y).setup ω = .ret ((), fun _ => none) := rfl

theorem oneRoundW_prog (μ : M) : (oneRoundW M W Y).prog 2 () μ =
    .ask (some 1) (μ, default) fun a => .ask (some 2) (μ, default) fun b => .ask (some 3) (μ, default) fun c =>
      .ret ((), some (a, a, b, c), []) := by
  simp only [WholeNetwork.prog, oneRoundW_setup, Tree.relabel, Tree.logged, Tree.bind]
  rw [oneRoundW_useful]
  rfl

omit [Inhabited W] [Inhabited Y] in
/-- Two rows agree at a point with chance at most one over the number of hash values. -/
theorem rows_agree [Fintype M] [Nonempty M] [Fintype W] [Fintype Y] [Nonempty Y] (d : W) :
    pr (fun x : M × Unit × M × (M → W → Y) => x.1 ≠ x.2.2.1 ∧ x.2.2.2 x.2.2.1 d = x.2.2.2 x.1 d) ≤
      1 / Fintype.card Y := by
  rw [pr_eq, avg_prod]
  refine avg_le fun μ' => ?_
  rw [avg_prod]
  refine avg_le fun _ => ?_
  rw [avg_prod]
  refine avg_le fun μ => ?_
  by_cases hμ : μ' = μ
  · refine avg_le fun _ => ?_
    rw [ind_neg fun h => h.1 hμ]; positivity
  · rw [avg_update μ']
    refine avg_le fun H => ?_
    simp only [update_self, update_of_ne (Ne.symm hμ)]
    rw [avg_eval d fun y => ind (μ' ≠ μ ∧ H μ d = y)]
    have := avg_single (H μ d) fun _ => (1 : ℝ)
    simp only [mul_one] at this
    simp only [ne_eq, hμ, not_false_eq_true, true_and]
    rw [this]

theorem oneRoundW_omitted [Fintype M] [Nonempty M] [Fintype W] [Fintype Y] :
    (oneRoundW M W Y).omitted 2 (· ≠ (oneRoundW M W Y).coord) 9 ≤ 10 / Fintype.card Y := by
  unfold WholeNetwork.omitted
  refine (sum_le_sum fun t _ => (pr_mono ?_).trans (rows_agree M W Y default)).trans (le_of_eq ?_)
  · rintro ⟨μ', ω, μ, H⟩ hx
    cases ω
    dsimp only at hx ⊢
    obtain ⟨hne, -, w, z, h1, h2⟩ := hx
    let hon : Option (Fin 4) → Prop := fun l => ∃ h, l = some h ∧ h ≠ (oneRoundW M W Y).coord
    have ho : ∀ i : Fin 4, i ≠ 0 → hon (some i) := fun i hi => ⟨i, rfl, hi⟩
    rw [oneRoundW_prog] at h1 h2
    simp only [onRow, if_true] at h1 h2
    rw [redirect_hon hon _ _ _ _ _ _ (ho 1 (by decide)), redirect_hon hon _ _ _ _ _ _ (ho 2 (by decide)),
      redirect_hon hon _ _ _ _ _ _ (ho 3 (by decide))] at h1 h2
    cases t <;> simp [redirect] at h1 h2 <;>
    · obtain ⟨h3, rfl⟩ := h1
      have hw : w = default := by simp [oneRoundW] at h2; exact h2.2.symm
      subst hw
      exact ⟨hne, h3⟩
  · simp; ring

theorem oneRoundW_signs [Fintype M] [Nonempty M] [Fintype W] [Fintype Y]
    (E : Unit × (Fin 4 → Option (Y × Y × Y × Y)) → M → (M → W → Y) → W → Prop)
    (hE : ∀ s μ H, ((oneRoundW M W Y).fmt s.1).Lands (H μ) ((oneRoundW M W Y).sig 2 s μ H) default → E s μ H default) :
    (oneRoundW M W Y).signs 2 E = 1 := by
  rw [WholeNetwork.signs, pr_eq, ← avg_const (α := M × Unit × (M → W → Y)) 1]
  congr 1; funext x
  obtain ⟨μ, ω, H⟩ := x
  dsimp only
  refine ind_pos ⟨default, (and_iff_left_of_imp (hE _ _ _)).2
    ⟨(H μ default, H μ default, H μ default), ?_, by simp [oneRoundW]⟩⟩
  rw [WholeNetwork.sig, ← WholeNetwork.useful_run, oneRoundW_useful]
  rfl

theorem smallW {p : ℝ} (hp : 1 / 6 ≤ p) : ((1 : ℕ) : ℝ) * (3 : ℕ) * Fintype.card Unit / p ^ 2 ≤ 128 := by
  rw [div_le_iff₀ (by positivity)]
  simp only [Fintype.card_unit, Nat.cast_one, Nat.cast_ofNat]
  nlinarith

set_option exponentiation.threshold 600 in
/-- **The bound is not empty on the whole oracle.** With ML-DSA-65's number of challenges and at least $2^{512}$ messages,
the one-round protocol meets the hypotheses of `FreshOneCorrupt65` at `K = 1`, `q = 3`, `Q = 6` and `P = 1`. So the
coordinator with one of the three signers forges at a cost under $2^{192}$ calls for each success. -/
theorem oneRoundW_falls [Fintype M] [Nonempty M] [Fintype W] [Fintype Y] (hY : Fintype.card Y = ballSize 49)
    (hM : 2 ^ 512 ≤ Fintype.card M) :
    let m := requests 1 3 (Fintype.card Unit) (ballSize 49)
    let m' := targets 1 3 (Fintype.card Unit) (ballSize 49)
    ∃ g, g ≠ 0 ∧ ∃ Λ : ((oneRoundW M W Y).against 2 ((oneRoundW M W Y).others g) (oneRoundW_calls M W Y)).Lister 1 3,
      (2 * (6 : ℕ) + m * (3 : ℕ) + m' : ℝ) < 2 ^ 192 * Whole.success Λ (same _ W Y _) m m' := by
  intro m m'
  have hB : (40 : ℝ) ≤ Fintype.card Y := by
    have : 40 ≤ ballSize 49 := by rw [ball49]; norm_num
    rw [hY]; exact_mod_cast this
  have hM' : (76 : ℝ) ≤ Fintype.card M := by
    have : (76 : ℕ) ≤ 2 ^ 512 :=
      le_trans (by norm_num : (76 : ℕ) ≤ 2 ^ 7) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    exact_mod_cast this.trans hM
  have hη : (10 : ℝ) / Fintype.card Y ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hδ : (19 : ℝ) / Fintype.card M ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hp : (1 : ℝ) / 6 ≤ (1 - 10 / Fintype.card Y - (2 * (((6 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) + 1) / Fintype.card M) /
      (((4 : ℕ) : ℝ) - 1) := by
    rw [le_div_iff₀ (by norm_num)]
    norm_num
    linarith
  have h8 : (128 : ℝ) ≤ 2 ^ (154.6 : ℝ) := by
    calc (128 : ℝ) = 2 ^ (7 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  obtain ⟨g, hg, Λ, -, h⟩ := fresh_one_corrupt65_proof 4 Unit Unit _ Y M W Y Y _ Unit (oneRoundW M W Y) 2 1 3 6
    (oneRoundW_calls M W Y) (same _ W Y _) 1 (10 / Fintype.card Y) hM
    (fun j g hg hj => by
      have := (triangle 4 _ _ _ _ _ _ _ _ _ (oneRoundW M W Y).net j g hj.1 hg hj.2).1
      omega)
    (fun g hg s μ H => by
      rw [oneRoundW_useful]
      fin_cases g <;> simp [Tree.tr, same] at hg ⊢)
    (fun k c => by
      have := balanced W Y (fun c z => if z = (c, c, c) then some default else none) c
      rw [← hY]
      exact ⟨le_trans (div_le_div_of_nonneg_right (by norm_num) (by linarith)) this.1,
        this.2.trans (div_le_div_of_nonneg_right (by norm_num) (by linarith))⟩)
    (by norm_num) one_pos (by norm_num) (by norm_num) (lt_of_lt_of_le (by norm_num) hp)
    (oneRoundW_signs M W Y _ fun _ _ _ h _ _ _ => same_moves _ h).ge (oneRoundW_omitted M W Y) ((smallW hp).trans h8)
  exact ⟨g, hg, Λ, h⟩

end LowerBounds.Rounds.Witness
