import LowerBounds.Rounds.Statement.WholeNetwork
import LowerBounds.Rounds.Proof.Network
import LowerBounds.Rounds.Proof.Fresh
import LowerBounds.Rounds.Proof.Few
/-! The theorems on networks on the whole oracle: the causal facts carry over as they stand, and the omitted query and the
birthday search come from `Statement/Fresh`. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle
namespace WholeNetwork
variable {n : ℕ} {Ω Key St Msg M W Y C Z Cl : Type} (N : WholeNetwork n Ω Key St Msg M W Y C Z) [Inhabited St]

/-- Useful steps query a part of what the whole session queries. -/
theorem useful_sublist (D : ℕ) (μ : M) (st : Fin n → St) (R : M × W → Y) :
    ((N.net.session μ (N.net.Useful D) st D).tr R).Sublist ((N.net.session μ (fun _ _ => True) st D).tr R) := by
  simp only [Network.session, Tree.tr_map]
  exact N.net.tr_sublist μ R (J := fun _ => False) (N.net.closed_useful D) (fun _ _ _ => trivial) (fun _ _ => rfl)
    (fun _ _ h => h.elim) _

/-- Useful and clean steps from the coalition's view query a part of what the useful steps query. -/
theorem clean_sublist (D : ℕ) (J : Fin n → Prop) (μ : M) (s : Key × (Fin n → St)) (R : M × W → Y) :
    ((N.net.session μ (fun r h => N.net.Useful D r h ∧ N.net.Clean J r h) (view J s).2 D).tr R).Sublist
      ((N.net.session μ (N.net.Useful D) s.2 D).tr R) := by
  simp only [Network.session, Tree.tr_map]
  exact N.net.tr_sublist μ R (J := J) (N.net.closed_both D J) (fun _ _ h => h.1) (Network.blank_eq _ J)
    (N.net.blank_asleep D J) _

theorem useful_run (D : ℕ) (μ : M) (st : Fin n → St) (R : M × W → Y) :
    (N.net.session μ (N.net.Useful D) st D).run R = (N.net.session μ (fun _ _ => True) st D).run R :=
  (light_cone_proof n Unit Unit St Msg M (M × W) Y Unit Z N.net D (fun _ => False) N.coord μ st R).1

theorem prog_run (D : ℕ) (ω : Ω) (μ : M) (H : M × W → Y) : (N.prog D ω μ).run H =
    (((N.setup ω).run H).1, (N.net.session μ (N.net.Useful D) ((N.setup ω).run H).2 D).run H,
      ((N.setup ω).tr H).map (·.1.1)) := by
  simp [prog, Tree.run_bind, Tree.run_logged, Tree.run_relabel, Tree.run_map, Tree.tr_relabel]

theorem prog_tr (D : ℕ) (ω : Ω) (μ : M) (H : M × W → Y) : (N.prog D ω μ).tr H =
    ((N.setup ω).tr H).map (fun e => (e.1, (none : Option (Fin n)))) ++
      ((N.net.session μ (N.net.Useful D) ((N.setup ω).run H).2 D).tr H).map (fun e => (e.1, some e.2)) := by
  simp [prog, Tree.tr_bind, Tree.tr_logged, Tree.run_logged, Tree.tr_relabel, Tree.run_relabel, Tree.tr_map]

theorem mem_lister (D : ℕ) (J F : Fin n → Prop) (cls : Key × (Fin n → St) → W → Option Cl) (v : Key × (Fin n → St))
    (μ : M) (H : M × W → Y) (e : W × Y) : e ∈ (N.lister D J F cls v μ).run H ↔
      (∃ g, F g ∧ ((μ, e.1), g) ∈ (N.net.session μ (fun r h => N.net.Useful D r h ∧ N.net.Clean J r h) v.2 D).tr H) ∧
        cls v e.1 ≠ none ∧ e.2 = H (μ, e.1) := by
  simp only [lister, Tree.run_relabel, Tree.run_map, Tree.run_logged, comp_id, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, h0, h1, h2⟩, rfl⟩
    refine ⟨⟨x.2, h1, ?_⟩, h2, ?_⟩
    · have : x.1 = (μ, x.1.2) := Prod.ext h0 rfl
      rw [← this]; exact hx
    · simp only; rw [show x.1 = (μ, x.1.2) from Prod.ext h0 rfl]
  · rintro ⟨⟨g, h0, h1⟩, h2, h3⟩
    exact ⟨_, ⟨⟨_, h1, rfl⟩, rfl, h0, h2⟩, Prod.ext rfl h3.symm⟩

theorem lister_tr (D : ℕ) (J F : Fin n → Prop) (cls : Key × (Fin n → St) → W → Option Cl) (v : Key × (Fin n → St))
    (μ : M) (H : M × W → Y) : (N.lister D J F cls v μ).tr H =
      ((N.net.session μ (fun r h => N.net.Useful D r h ∧ N.net.Clean J r h) v.2 D).tr H).map fun q => (q.1, ()) := by
  simp [lister, Tree.tr_relabel, Tree.tr_map, Tree.tr_logged]

theorem lister_length (D : ℕ) (J F : Fin n → Prop) (cls : Key × (Fin n → St) → W → Option Cl) (v : Key × (Fin n → St))
    (μ : M) (H : M × W → Y) : ((N.lister D J F cls v μ).run H).length =
      ((N.net.session μ (fun r h => N.net.Useful D r h ∧ N.net.Clean J r h) v.2 D).tr H).countP
        (fun e => e.1.1 = μ ∧ F e.2 ∧ cls v e.1.2 ≠ none) := by
  simp [lister, Tree.run_relabel, Tree.run_map, Tree.run_logged, List.countP_eq_length_filter, List.filter_map]
  rfl
end WholeNetwork

theorem fresh_someone_hashes_proof : FreshSomeoneHashes := by
  intro n Ω Key St Msg M W Y C Z _ _ _ _ _ _ _ _ N D q Q F E hQ hq
  have len : ∀ ω μ H, ((N.prog D ω μ).tr H).length ≤ Q + q := fun ω μ H => by
    rw [N.prog_tr, List.length_append, List.length_map, List.length_map]
    exact add_le_add (hQ ω H) (hq _ μ H)
  have om := fresh_omitted_proof Ω (Option (Fin n)) M W Y C Z (Key × Option (Y × Z) × List M)
    (fun o => N.fmt o.1) (fun o => o.2.1) (fun o => o.2.2) (fun l => ∃ h, l = some h ∧ F h) (N.prog D) (Q + q) (Q + q)
    (fun ω μ H => List.countP_le_length.trans (len ω μ H))
    (fun ω μ H => ⟨len ω μ H, by rw [N.prog_run, List.length_map]; exact (hQ ω H).trans (Nat.le_add_right _ _)⟩)
  rw [Nat.cast_add] at om
  rw [sub_sub, sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl om)
  have e1 : ∀ G : M × Ω × (M → W → Y) → ℝ, avg G = avg fun μ => avg fun ω => avg fun H => G (μ, ω, H) := fun G => by
    rw [avg_prod]; congr 1; funext μ; exact avg_prod _
  have e2 : ∀ G : Ω × M × (M → W → Y) → ℝ, avg G = avg fun μ => avg fun ω => avg fun H => G (ω, μ, H) := fun G => by
    rw [avg_prod]
    have : ∀ ω, avg (fun p : M × (M → W → Y) => G (ω, p)) = avg fun μ => avg fun H => G (ω, μ, H) :=
      fun ω => avg_prod _
    simp only [this]
    exact avg_comm fun ω μ => avg fun H => G (ω, μ, H)
  rw [WholeNetwork.signs, WholeNetwork.hashes, pr_eq, pr_eq, pr_eq, e1, e1, e2, ← avg_add]
  refine avg_mono fun μ => ?_
  rw [← avg_add]; refine avg_mono fun ω => ?_
  rw [← avg_add]; refine avg_mono fun H => ?_
  dsimp only
  rw [add_comm]
  refine ind_le_add fun hs hn => ?_
  obtain ⟨w, h1, h2⟩ := hs
  refine ⟨w, ?_, fun l hl hm => ?_⟩
  · rw [N.prog_run, N.useful_run]; exact h1
  · obtain ⟨g, rfl, hg⟩ := hl
    rw [N.prog_tr] at hm
    simp only [List.mem_append, List.mem_map] at hm
    rcases hm with ⟨e, _, he⟩ | ⟨e, he1, he2⟩
    · simp at he
    · obtain ⟨h3, h4⟩ := Prod.mk.inj he2
      refine hn ⟨w, h1, h2, g, hg, ?_⟩
      have : e = ((μ, w), g) := Prod.ext h3 (Option.some.inj h4)
      rw [this] at he1; exact he1

theorem fresh_listing_proof : FreshListing := by
  intro n Ω Key St Msg M W Y C Z Cl _ _ _ _ _ N D K q Q J F h T hD hb
  refine ⟨⟨N.lister D J F T.cls, fun s μ H => ?_, fun s μ H => ?_, fun s μ H e he => ?_⟩, rfl, ?_⟩
  · rw [N.lister_tr, List.length_map]
    exact (N.clean_sublist D J μ s H).length_le.trans (hb s μ H).1
  · rw [N.lister_length]
    exact (N.clean_sublist D J μ s H).countP_le.trans (hb s μ H).2
  · obtain ⟨⟨g, -, h1⟩, -, h3⟩ := (N.mem_lister D J F T.cls _ μ H e).1 he
    refine ⟨?_, h3⟩
    rw [N.lister_tr]
    exact List.mem_map.2 ⟨_, h1, rfl⟩
  · refine pr_mono ?_
    rintro ⟨μ, ω, H⟩ hx
    dsimp only at hx ⊢
    obtain ⟨w, h1, h2, g, hg, hm⟩ := hx
    refine ⟨w, ?_, ?_, (N.mem_lister D J F T.cls _ μ (uncurry H) (w, H μ w)).2
      ⟨⟨g, hg, ?_⟩, Convert.Moves.cls_ne h2, rfl⟩⟩
    · simp only [WholeNetwork.against, Tree.run_relabel, comp_id]; exact h1
    · simp only [WholeNetwork.against, Tree.run_relabel, comp_id]; exact h2
    · exact (light_cone_proof n Unit Unit St Msg M (M × W) Y Unit Z N.net D J g μ _ (uncurry H)).2
        (fun j hj => hD j g hj hg) (μ, w) hm

theorem mul_ind_le {P : Prop} {c S : ℝ} (hS : 0 ≤ S) (h : P → c ≤ S) : c * ind P ≤ S := by
  by_cases hP : P
  · rw [ind_pos hP, mul_one]; exact h hP
  · rw [ind_neg hP, mul_zero]; exact hS

theorem fresh_delays65_proof : FreshDelays65 := by
  intro n Ω Key St Msg M W Y C Z Cl _ _ _ _ _ _ _ _ _ _ N D K q Q h j g T σ η P B m m' p hM hD hb hB hK0 hKq hQ hp
    hσ hom hbits
  obtain ⟨k₀⟩ : Nonempty Key := ⟨((N.setup (Classical.arbitrary Ω)).run fun _ => Classical.arbitrary Y).1⟩
  obtain ⟨Λ, hΛ, hends⟩ := fresh_listing_proof n Ω Key St Msg M W Y C Z Cl N D K q Q (· = j) (· = g) h T
    (by rintro _ _ rfl rfl; exact hD) hb
  refine ⟨Λ, hΛ, fresh_level65_proof Ω _ _ M W Y C Z Cl Q K q _ Λ T p hM (fun v => hB v.1) hK0 hKq hQ hp ?_ hbits⟩
  exact ((sub_le_sub_right (sub_le_sub hσ hom) _).trans (fresh_someone_hashes_proof n Ω Key St Msg M W Y C Z N D q Q
    (· = g) _ h.1 fun st μ H => (hb (k₀, st) μ H).1)).trans hends

theorem fresh_one_corrupt65_proof : FreshOneCorrupt65 := by
  intro n Ω Key St Msg M W Y C Z Cl _ _ _ _ _ _ _ _ _ _ N D K q Q h T σ η P B m m' p hM hD hb hB hn hK0 hKq hQ hp
    hσ hom hbits
  let G : Finset (Fin n) := univ.erase N.coord
  have hG : (G.card : ℝ) = n - 1 := by
    simp only [G, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn' : (0 : ℝ) < n - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨g₀, hg₀⟩ : G.Nonempty := card_pos.1 (by exact_mod_cast hG ▸ hn')
  obtain ⟨k₀⟩ : Nonempty Key := ⟨((N.setup (Classical.arbitrary Ω)).run fun _ => Classical.arbitrary Y).1⟩
  let a : Fin n → ℝ := fun g => N.hashes D (· = g) (N.Moves D (N.others g) T)
  have hsum : σ - η - (2 * (Q + q) + 1) / Fintype.card M ≤ ∑ g ∈ G, a g := by
    refine ((sub_le_sub_right (sub_le_sub hσ hom) _).trans (fresh_someone_hashes_proof n Ω Key St Msg M W Y C Z N D
      q Q (· ≠ N.coord) _ h.1 fun st μ H => (hb g₀ (mem_erase.1 hg₀).1 (k₀, st) μ H).1)).trans
      (le_trans (pr_mono ?_) (pr_exists_le G _))
    rintro ⟨μ, ω, H⟩ hx
    dsimp only at hx ⊢
    obtain ⟨w, h1, h2, g, hg, hm⟩ := hx
    exact ⟨g, mem_erase.2 ⟨hg, mem_univ _⟩, w, h1, h2 g hg ⟨g, rfl, hm⟩, g, rfl, hm⟩
  obtain ⟨g, hg, hbest⟩ : ∃ g ∈ G, p ≤ a g := by
    refine exists_le_of_sum_le ⟨g₀, hg₀⟩ ?_
    rw [sum_const, nsmul_eq_mul, hG]
    refine le_trans (le_of_eq ?_) hsum
    simp only [p]; field_simp
  have hgc := (mem_erase.1 hg).1
  obtain ⟨Λ, hΛ, hends⟩ := fresh_listing_proof n Ω Key St Msg M W Y C Z Cl N D K q Q (N.others g) (· = g) h T
    (by rintro j _ hj rfl; exact hD j _ hgc hj) (hb g hgc)
  exact ⟨g, hgc, Λ, hΛ, fresh_level65_proof Ω _ _ M W Y C Z Cl Q K q _ Λ T p hM (fun v => hB v.1) hK0 hKq hQ hp
    (hbest.trans hends) hbits⟩

theorem fresh_few_corrupt65_proof : FreshFewCorrupt65 := by
  intro n Ω Key St Msg M W Y C Z Cl _ _ _ _ _ _ _ _ _ _ N f D K q Q h T σ η P B m m' sets p hM hD hb hB hf hfn hK0
    hKq hQ hp hσ hom hbits
  let G : Finset (Fin n) := univ.erase N.coord
  have hGn : G.card = n - 1 := by simp only [G, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hG : (G.card : ℝ) = n - 1 := by rw [hGn, Nat.cast_sub (by omega), Nat.cast_one]
  have hn' : (0 : ℝ) < n - 1 := by rw [← hG]; exact_mod_cast (by omega : 0 < G.card)
  obtain ⟨F₀, hF₀⟩ : sets.Nonempty := powersetCard_nonempty.2 (by change f ≤ G.card; omega)
  obtain ⟨k₀⟩ : Nonempty Key := ⟨((N.setup (Classical.arbitrary Ω)).run fun _ => Classical.arbitrary Y).1⟩
  let a : Finset (Fin n) → ℝ := fun F => N.hashes D (· ∈ F) (N.Moves D (N.outside F) T)
  have hsum : sets.card * p ≤ ∑ F ∈ sets, a F := by
    have h1 := (sub_le_sub_right (sub_le_sub hσ hom) _).trans (fresh_someone_hashes_proof n Ω Key St Msg M W Y C Z N
      D q Q (· ≠ N.coord) _ h.1 fun st μ H => (hb F₀ hF₀ (k₀, st) μ H).1)
    calc (sets.card : ℝ) * p = sets.card * f / (n - 1) * (σ - η - (2 * (Q + q) + 1) / Fintype.card M) := by
          simp only [p]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h1
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hn'.le)).trans ?_
    simp only [a, WholeNetwork.hashes, pr_eq]
    rw [← avg_mul_left, ← avg_sum]
    refine avg_mono fun x => ?_
    obtain ⟨μ, ω, H⟩ := x
    dsimp only
    refine mul_ind_le (sum_nonneg fun _ _ => ind_nonneg) fun hx => ?_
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
  obtain ⟨F, hF, hbest⟩ : ∃ F ∈ sets, p ≤ a F := by
    refine exists_le_of_sum_le ⟨F₀, hF₀⟩ ?_
    rw [sum_const, nsmul_eq_mul]
    exact hsum
  obtain ⟨Λ, hΛ, hends⟩ := fresh_listing_proof n Ω Key St Msg M W Y C Z Cl N D K q Q (N.outside F) (· ∈ F) h T
    (fun j g hj hg => hD j g hj.1 (mem_erase.1 ((mem_powersetCard.1 hF).1 hg)).1 fun e => hj.2 (e ▸ hg)) (hb F hF)
  exact ⟨F, hF, Λ, hΛ, fresh_level65_proof Ω _ _ M W Y C Z Cl Q K q _ Λ T p hM (fun v => hB v.1) hK0 hKq hQ hp
    (hbest.trans hends) hbits⟩

end LowerBounds.Rounds
