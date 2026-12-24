import LowerBounds.Rounds.Statement.Distinct
import LowerBounds.Rounds.Proof.Few
/-! A program that keeps its answers, and the bounds on delays in distinct points. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

section
variable {L X Y O : Type} (R : X → Y)

theorem seen_update {seen : X → Option Y} (hs : ∀ x y, seen x = some y → y = R x) (x : X) :
    ∀ x' y, update seen x (some (R x)) x' = some y → y = R x' := fun x' y h => by
  by_cases e : x' = x
  · subst e
    rw [update_self] at h
    exact (Option.some.inj h).symm
  · rw [update_of_ne e] at h
    exact hs _ _ h

/-- With true answers in the table, the result is the same, and the queries are the new points, each once. -/
theorem once_spec : ∀ (P : Tree L X Y O) (seen : X → Option Y), (∀ x y, seen x = some y → y = R x) →
    (once P seen).run R = P.run R ∧ (((once P seen).tr R).map Prod.fst).Nodup ∧
      ∀ w, w ∈ ((once P seen).tr R).map Prod.fst ↔ w ∈ (P.tr R).map Prod.fst ∧ seen w = none
  | .ret o, _, _ => by simp [once, Tree.run, Tree.tr]
  | .ask l x k, seen, hs => by
    cases e : seen x with
    | none =>
      obtain ⟨h1, h2, h3⟩ := once_spec (k (R x)) _ (seen_update R hs x)
      simp only [once, e, Option.elim_none, Tree.run, Tree.tr, List.map_cons, List.nodup_cons, List.mem_cons]
      refine ⟨h1, ⟨fun h => by simpa using ((h3 x).1 h).2, h2⟩, fun w => ?_⟩
      by_cases hw : w = x
      · simp [hw, e]
      · rw [h3, update_of_ne hw]
        simp only [hw, false_or]
    | some y =>
      obtain rfl := hs x y e
      obtain ⟨h1, h2, h3⟩ := once_spec (k (R x)) seen hs
      simp only [once, e, Option.elim_some, Tree.run, Tree.tr, List.map_cons, List.mem_cons]
      refine ⟨h1, h2, fun w => ?_⟩
      rw [h3]
      by_cases hw : w = x
      · simp [hw, e]
      · simp only [hw, false_or]
end

theorem length_le_ncard {α : Type} [Finite α] {l : List α} (h : l.Nodup) {s : Set α} (hs : ∀ a ∈ l, a ∈ s) :
    l.length ≤ s.ncard := by
  rw [← List.toFinset_card_of_nodup h, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun a ha => hs a (by simpa using ha)) (Set.toFinite s)

theorem listing_once {n : ℕ} {Ω Key St Msg M W Y C Z Cl : Type} [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype W]
    [Fintype Y] [Nonempty Y] (N : Network n Ω Key St Msg M W Y C Z) {D K L : ℕ} {J F : Fin n → Prop}
    (T : Convert (Key × (Fin n → St)) W C Z Cl) (hD : ∀ j g, J j → F g → D < N.triangle j g)
    (hb : N.Distinct D J F T.cls K L) :
    ∃ Λ : Lister (N.against D J) K L, Λ.prog = N.listerOnce D J F T.cls ∧
      ∀ μ, N.hashes D F (N.Moves D J T μ) μ ≤ ends Λ T μ := by
  have spec := fun v μ R => once_spec R ((N.lister D J F T.cls v μ).map List.dedup) (fun _ => none) (by simp)
  have mem : ∀ v μ R e, e ∈ (N.listerOnce D J F T.cls v μ).run R ↔ (∃ g, F g ∧ (e.1, g) ∈ (N.session μ
      (fun r h => N.Useful D r h ∧ N.Clean J r h) v.2 D).tr R) ∧ T.cls v e.1 ≠ none ∧ e.2 = R e.1 := by
    intro v μ R e
    rw [Network.listerOnce, (spec v μ R).1, Tree.run_map, List.mem_dedup]
    simp only [Network.lister, Tree.run_relabel, Tree.run_map, Tree.run_logged, comp_id, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨⟨x, hx, rfl⟩, h1, h2⟩, rfl⟩
      exact ⟨⟨x.2, h1, hx⟩, h2, rfl⟩
    · rintro ⟨⟨g, h0, h1⟩, h2, h3⟩
      exact ⟨_, ⟨⟨_, h1, rfl⟩, h0, h2⟩, Prod.ext rfl h3.symm⟩
  have pts : ∀ v μ R w, w ∈ ((N.listerOnce D J F T.cls v μ).tr R).map Prod.fst ↔ ∃ g, (w, g) ∈ (N.session μ
      (fun r h => N.Useful D r h ∧ N.Clean J r h) v.2 D).tr R := by
    intro v μ R w
    rw [Network.listerOnce, (spec v μ R).2.2]
    simp [Network.lister, Tree.tr_relabel, Tree.tr_map, Tree.tr_logged]
  refine ⟨⟨N.listerOnce D J F T.cls, fun ω μ R => ?_, fun ω μ R => ?_, fun ω μ R e he => ?_⟩, rfl, fun μ => ?_⟩
  · rw [← List.length_map Prod.fst]
    exact (length_le_ncard (spec _ μ R).2.1 fun w hw => (pts _ μ R w).1 hw).trans (hb ω μ R).1
  · rw [← List.length_map Prod.fst]
    refine (length_le_ncard ?_ fun w hw => ?_).trans (hb ω μ R).2
    · refine List.Nodup.map_on (fun a ha b hb h => ?_) ?_
      · exact Prod.ext h (by rw [((mem _ μ R a).1 ha).2.2, ((mem _ μ R b).1 hb).2.2, h])
      · rw [Network.listerOnce, (spec _ μ R).1, Tree.run_map]
        exact List.nodup_dedup _
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
      exact ⟨((mem _ μ R e).1 he).1, ((mem _ μ R e).1 he).2.1⟩
  · obtain ⟨⟨g, -, h1⟩, -, h3⟩ := (mem _ μ R e).1 he
    obtain ⟨⟨w, _⟩, hq, rfl⟩ := List.mem_map.1 ((pts _ μ R e.1).2 ⟨g, h1⟩)
    exact ⟨hq, h3⟩
  · refine pr_mono ?_
    rintro ⟨ω, R⟩ ⟨w, h1, h2, g, hg, hm⟩
    exact ⟨w, h1, h2, (mem _ μ R (w, R w)).2 ⟨⟨g, hg, (light_cone_proof n Ω Key St Msg M W Y C Z N D J g μ (N.init ω)
      R).2 (fun j hj => hD j g hj hg) w hm⟩, Convert.Moves.cls_ne h2, rfl⟩⟩

theorem named_points65_proof : NamedPoints65 := by
  intro n Ω Key St Msg M W Y C Z Cl _ _ _ _ _ _ _ _ _ N D K L Q J F T σ P B m m' μ μ' hinj hD hb hB hK0 hKL hQ h0 hσ hbits
  obtain ⟨Λ, hΛ, hp⟩ := listing_once N T hD hb
  refine ⟨Λ, hΛ, levels_proof.1 Ω _ M W Y C Z Cl _ K L Q Λ T σ μ μ' hinj (fun v => hB v.1) hK0 hKL hQ h0 ?_ hbits⟩
  calc (m : ℝ) * σ = ∑ _i : Fin m, σ := by simp
    _ ≤ _ := sum_le_sum fun i _ => (hσ _).trans (hp _)

/-- Some set of `f` hosts hashes the point with at least a share `f / (n - 1)` of the chance, in the mean over requests. -/
theorem best_set {n : ℕ} {Ω Key St Msg M W Y C Z Cl : Type} [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype W]
    [Fintype Y] [Nonempty Y] (N : Network n Ω Key St Msg M W Y C Z) {f D q m : ℕ}
    (T : Convert (Key × (Fin n → St)) W C Z Cl) {σ η : ℝ} (μ : Fin m → M)
    (hq : ∀ ω μ R, ((N.session μ (N.Useful D) (N.init ω) D).tr R).length ≤ q) (hf : 0 < f) (hfn : f + 1 < n)
    (hσ : ∀ μ, σ ≤ N.signs D (fun ω R w => ∀ F ∈ (univ.erase N.coord).powersetCard f, N.Asks D (· ∈ F) μ ω R w →
      N.Moves D (N.outside F) T μ ω R w) μ) (hom : ∀ μ, N.omitted D (· ≠ N.coord) q μ ≤ η) :
    ∃ F ∈ (univ.erase N.coord).powersetCard f,
      m * (f * (σ - η) / (n - 1)) ≤ ∑ i, N.hashes D (· ∈ F) (N.Moves D (N.outside F) T (μ i)) (μ i) := by
  let sets := (univ.erase N.coord).powersetCard f
  let G : Finset (Fin n) := univ.erase N.coord
  have hGn : G.card = n - 1 := by simp only [G, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hG : (G.card : ℝ) = n - 1 := by rw [hGn, Nat.cast_sub (by omega), Nat.cast_one]
  have hn' : (0 : ℝ) < n - 1 := by rw [← hG]; exact_mod_cast (by omega : 0 < G.card)
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  obtain ⟨F₀, hF₀⟩ : sets.Nonempty := powersetCard_nonempty.2 (by change f ≤ G.card; omega)
  let a : Finset (Fin n) → M → ℝ := fun F ν => N.hashes D (· ∈ F) (N.Moves D (N.outside F) T ν) ν
  have hsum : ∀ ν, sets.card * (f * (σ - η) / (n - 1)) ≤ ∑ F ∈ sets, a F ν := fun ν => by
    have h1 := (sub_le_sub (hσ ν) (hom ν)).trans (someone_hashes_proof n Ω Key St Msg M W Y C Z N D q _ _ _
      fun ω R => hq ω _ R)
    calc sets.card * (f * (σ - η) / (n - 1)) = sets.card * f / (n - 1) * (σ - η) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    simp only [a, Network.hashes, pr_eq]
    rw [← avg_mul_left, ← avg_sum]
    refine avg_mono fun x => ?_
    by_cases hx : ∃ w, (N.fmt (N.key x.1)).Lands x.2 (N.sig D ν x.1 x.2) w ∧
        (∀ F ∈ sets, N.Asks D (· ∈ F) ν x.1 x.2 w → N.Moves D (N.outside F) T ν x.1 x.2 w) ∧
        N.Asks D (· ≠ N.coord) ν x.1 x.2 w
    swap
    · rw [ind_neg hx, mul_zero]; exact sum_nonneg fun _ _ => ind_nonneg
    rw [ind_pos hx, mul_one]
    obtain ⟨w, hl, h2, g, hg, hm⟩ := hx
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
    have hc : (G.card : ℝ) * (sets.filter (g ∈ ·)).card = sets.card * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast card_holding G (mem_erase.2 ⟨hg, mem_univ _⟩) k
    calc (sets.card : ℝ) * ((k + 1 : ℕ) : ℝ) / (n - 1) = (sets.filter (g ∈ ·)).card := by
          rw [← hc, hG]; field_simp
      _ = ∑ F ∈ sets, ind (g ∈ F) := by
          rw [card_filter]; push_cast
          exact sum_congr rfl fun F _ => by unfold ind; split_ifs <;> rfl
      _ ≤ _ := sum_le_sum fun F hF => ind_mono fun h => ⟨w, hl, h2 F hF ⟨g, h, hm⟩, g, h, hm⟩
  change ∃ F ∈ sets, m * (f * (σ - η) / (n - 1)) ≤ ∑ i, a F (μ i)
  refine exists_le_of_sum_le ⟨F₀, hF₀⟩ ?_
  rw [sum_const, nsmul_eq_mul, sum_comm]
  calc (sets.card : ℝ) * (m * (f * (σ - η) / (n - 1))) = ∑ _i : Fin m, sets.card * (f * (σ - η) / (n - 1)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum fun i _ => hsum _

theorem few_points65_proof : FewPoints65 := by
  intro n Ω Key St Msg M W Y C Z Cl _ _ _ _ _ _ _ _ _ N f D K L q Q T σ η P B m m' sets μ μ' hinj hD hq hb hB hf hfn hK0
    hKL hQ hη hσ hom hbits
  obtain ⟨F, hF, hbest⟩ := best_set N T μ hq hf hfn hσ hom
  obtain ⟨Λ, hΛ, hp⟩ := listing_once N T
    (fun j g hj hg => hD j g hj.1 (mem_erase.1 ((mem_powersetCard.1 hF).1 hg)).1 fun e => hj.2 (e ▸ hg)) (hb F hF)
  have hn : (0 : ℝ) < n - 1 := by
    have : ((1 : ℕ) : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    simpa using this
  exact ⟨F, hF, Λ, hΛ, levels_proof.1 Ω _ M W Y C Z Cl _ K L Q Λ T _ μ μ' hinj (fun v => hB v.1) hK0 hKL hQ
    (div_pos (mul_pos (by exact_mod_cast hf) (sub_pos.2 hη)) hn) (hbest.trans (sum_le_sum fun i _ => hp _)) hbits⟩

theorem share_of {f T : ℕ} {b : ℝ} (a : ℕ) (hf : 0 < f) (hT : 0 < T) (hb : (154.6 - b) * 10 = a)
    (h : T ^ 20 ≤ 2 ^ a * f ^ 20) : Share f T b := fun x s hs hx => by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have root : ((T : ℝ) / f) ^ 2 ≤ 2 ^ (154.6 - b) := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast (2 ^ (154.6 - b)), ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, hb, Real.rpow_natCast,
      ← pow_mul, div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast h
  calc x / (f * s / T) ^ 2 = x / s ^ 2 * ((T : ℝ) / f) ^ 2 := by field_simp
    _ ≤ 2 ^ b * ((T : ℝ) / f) ^ 2 := by gcongr
    _ ≤ 2 ^ b * 2 ^ (154.6 - b) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

theorem share_figures_proof : ShareFigures :=
  ⟨share_of 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    share_of 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    share_of 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    share_of 82 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end LowerBounds.Rounds
