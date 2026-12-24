import Ml87.Glaze.Centred.Proof.Plants.WritesAgree
-- A copy of `Glaze.Centred.Proof.Plants.WritesFill` at the constants of ML-DSA-87.
/-! # Writing a deal into the oracles: the law of the cells of one name -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β ι σ : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {n : Numbers} {Qr Q q : ℕ} {μ : Deals' Γ R} {ν : Noises Γ R} {xs : Fin R → Drawn Γ.ρ} {m m₁ m' : Mach π D R} {b b₁ : Notes π Γ.ρ} {T T₁ T' T₁' : Cells π Γ R₀}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X X₀ : Fin R → Full Γ} {i : Party Γ.ρ} {r : Run π Γ.ρ}

def noiseLaw (G : Finset (Party Γ.ρ)) : PMF Pair := (Γ.ρ.noise G).elim (pure 0) fun _ => wide Γ.ρ (Γ.ρ.var G)
theorem indep_pi [Fintype ι] (p : ι → PMF β) : indep p = pi p := by
  ext y; rw [indep, show (· ∘ Fintype.equivFin ι) = (Equiv.arrowCongr (Fintype.equivFin ι).symm (Equiv.refl β) : _ → _) from rfl, map_equiv_apply, each_apply, pi_apply]
  exact Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ fun _ => rfl
/-- A deal from its pieces and its noises. -/
theorem mean_deal (g : Deal Γ.ρ → ℝ≥0∞) : mean (deal Γ.ρ) g = mean (indep fun _ => wide Γ.ρ Γ.ρ.piece) fun p => mean (indep noiseLaw) fun e =>
    g ⟨p, fun G => if Γ.ρ.noise G = none then 0 else ∑ U with Disjoint U.1 G, p U + e G⟩ := by
  simp only [deal, mean_bind', mean_pure']
  refine congrArg _ (funext fun p => ?_)
  have e (G : Finset (Party Γ.ρ)) : ((Γ.ρ.noise G).elim (pure 0) fun _ => (∑ U with Disjoint U.1 G, p U + ·) <$> wide Γ.ρ (Γ.ρ.var G)) =
      (noiseLaw G).map fun y => if Γ.ρ.noise G = none then 0 else ∑ U with Disjoint U.1 G, p U + y := by
    rw [noiseLaw]
    rcases Γ.ρ.noise G with _ | a
    · exact ext_mean fun φ => by simp
    · rfl
  simp only [e, indep_pi, pi_map, mean_map]
theorem deal_zero {d : Deal Γ.ρ} (h : d ∈ (deal Γ.ρ).support) (G) (e : Γ.ρ.noise G = none) : d.estimate G = 0 :=
  not_not.1 ((mean_ind_eq_zero (deal Γ.ρ) fun d => ¬ d.estimate G = 0).1 (by simp [mean_deal, e, ind_neg]) d h)
theorem mean_drawing (g : Drawn Γ.ρ → ℝ≥0∞) : mean (drawing (deal Γ.ρ)) g = mean (Common.unif Rho) fun rho => mean (Common.unif Mat) fun A =>
    mean (deal Γ.ρ) fun d => mean (Common.unif (PairKeys Γ.ρ)) fun K => g ((rho, A), d, K) := by
  simp only [drawing, mean_bind', mean_pure']
  exact mean_unif_prod _
variable (sid : Dig) (coins : Party Γ.ρ → Dig) (salt : Dig) (root : Finset (Party Γ.ρ) → Option Dig)
/-- The public entries of a deal. -/
def entries (a : Rho × Mat) (d : Deal Γ.ρ) : Tab (Ora₅.Ans (π := π) (ρ := Γ.ρ))
  | .toss sid' c => if sid' = sid ∧ c = coins then some (a.1, salt) else none
  | .matrix rho => if rho = a.1 then some a.2 else none
  | .piece salt' V x => if salt' = salt ∧ root V.1ᶜ = some x then some (d.piece V) else none
  | .noise salt' G x => if salt' = salt ∧ root G = some x ∧ Γ.ρ.noise G ≠ none then some (noiseOf d G) else none
  | _ => none
theorem planted_eq (sub : C ⊆ U.1) (mixed : ∀ G x, root G = some x → ¬ Disjoint G C) (x ψ k) :
    planted (π := π) U sid coins salt (shows (R := R) C U (build C x ψ) k) root = entries sid coins salt root (x k).1 (x k).2.1 := funext fun y => by
  cases y with
  | piece _ V x =>
    refine ite_congr rfl (fun h => ?_) fun _ => rfl
    obtain ⟨l, a, c⟩ := not_disjoint_iff.1 (mixed _ _ h.2)
    exact congrArg some (known_piece sub _ c (mem_compl.1 a))
  | noise _ G x =>
    refine ite_congr rfl (fun h => ?_) fun _ => rfl
    obtain ⟨l, a, c⟩ := not_disjoint_iff.1 (mixed _ _ h.2.1)
    exact congrArg some (congrArg₂ _ ((known_estimate sub _ c a).trans (update_of_ne (ne_empty_of_mem a) ..))
      (sum_congr rfl fun V v => known_piece sub _ c fun w => disjoint_left.1 (mem_filter.1 v).2 w a))
  | _ => rfl
theorem entries_open (a d) : b.Open C R₀ (.put (2 ^ (Γ.ρ.N + 1) + 2) (entries sid coins salt root a d)) := by
  refine ⟨?_, fun y h => by cases y <;> first | rfl | exact (h rfl).elim⟩
  have cond {α : Type} {P : Prop} [Decidable P] {x : α} (h : (if P then some x else none) ≠ none) : P := by_contra fun c => h (if_neg c)
  have sub : Tab.dom (entries (π := π) sid coins salt root a d) ⊆ ({.toss sid coins, .matrix a.1} ∪ Set.range fun V : PieceSet Γ.ρ => .piece salt V ((root V.1ᶜ).getD 0)) ∪
      Set.range fun G => .noise salt G ((root G).getD 0) := fun y h => by
    cases y with
    | toss => simp [cond h]
    | matrix => simp [cond h]
    | piece _ V => exact .inl (.inr ⟨V, by simp [cond h]⟩)
    | noise _ G => exact .inr ⟨G, by simp [(cond h).1, (cond h).2.1]⟩
    | _ => exact (h rfl).elim
  have range {κ : Type} [Fintype κ] (f : κ → Ora₅ π Γ.ρ) (le : Fintype.card κ ≤ 2 ^ Γ.ρ.N) : (Set.range f).encard ≤ (2 ^ Γ.ρ.N : ℕ) := by
    rw [← Set.image_univ]; refine (Set.encard_image_le ..).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]; exact_mod_cast le
  refine (Set.encard_le_encard sub).trans ((Set.encard_union_le ..).trans ((add_le_add ((Set.encard_union_le ..).trans (add_le_add
    ((Set.encard_insert_le ..).trans (add_le_add_left (Set.encard_singleton _).le _)) (range _ ((Fintype.card_subtype_le _).trans (by simp))))) (range _ (by simp))).trans ?_))
  norm_cast; omega
variable (C)
def layPieces (p : PieceSet Γ.ρ → Pair) (T : Cells π Γ R₀) : Cells π Γ R₀
  | .pub (.piece salt' V x) => if salt' = salt ∧ root V.1ᶜ = some x then some (p V) else T (.pub (.piece salt' V x))
  | .cell sid' (.piece salt' V) => if sid' = sid ∧ salt' = salt ∧ Disjoint V.1ᶜ C then some (p V) else T (.cell sid' (.piece salt' V))
  | y => T y
def layNoises (e : Finset (Party Γ.ρ) → Pair) (T : Cells π Γ R₀) : Cells π Γ R₀
  | .pub (.noise salt' G x) => if salt' = salt ∧ root G = some x ∧ Γ.ρ.noise G ≠ none then some (e G) else T (.pub (.noise salt' G x))
  | .cell sid' (.noise salt' G) => if sid' = sid ∧ salt' = salt ∧ G ≠ ∅ ∧ Γ.ρ.noise G ≠ none ∧ Disjoint G C then some (e G) else T (.cell sid' (.noise salt' G))
  | y => T y
/-- The table of level 2 once all points of the deal are filled. -/
def laid (a : Rho × Mat) (d : Deal Γ.ρ) (T : Cells π Γ R₀) : Cells π Γ R₀ := layNoises C sid salt root (noiseOf d) (layPieces C sid salt root d.piece
  (update (update T (.pub (.toss sid coins)) (some (a.1, salt))) (.pub (.matrix a.1)) (some a.2)))
variable {C sid coins salt root} {W : Cells π Γ R₀ → ℝ≥0∞} (hW : Fills W) (mixed : ∀ G x, root G = some x → ¬ Disjoint G C)
include hW mixed
theorem fill_pieces (free : ∀ V x, T (.pub (.piece salt V x)) = none) (free' : ∀ V, T (.cell sid (.piece salt V)) = none) :
    W T = mean (indep fun _ => wide Γ.ρ Γ.ρ.piece) fun p => W (layPieces C sid salt root p T) := by
  refine fill_family hW _ (fun | .pub (.piece _ V _) | .cell _ (.piece _ V) => some V | _ => none) T _ (fun _ c h => ?_) fun V => ?_
  · rcases c with y | _ | _ | ⟨_, y⟩ <;> (try cases y) <;> first | rfl | cases h
  by_cases h : Disjoint V.1ᶜ C
  · refine .inr ⟨.cell sid (.piece salt V), id, nofun, free' V, rfl, (PMF.map_id _).symm, fun _ => if_pos ⟨rfl, rfl, h⟩, fun _ c e ne => ?_⟩
    rcases c with y | _ | _ | ⟨_, y⟩ <;> (try cases y) <;> cases e
    · exact if_neg fun a => mixed _ _ a.2 h
    · exact if_neg fun a => ne (by rw [a.1, a.2.1])
  rcases g : root V.1ᶜ with _ | x
  · refine .inl fun _ c e => ?_
    rcases c with y | _ | _ | ⟨_, y⟩ <;> (try cases y) <;> cases e
    · exact if_neg fun a => by cases g.symm.trans a.2
    · exact if_neg fun a => h a.2.2
  · refine .inr ⟨.pub (.piece salt V x), id, nofun, free V x, rfl, (PMF.map_id _).symm, fun _ => if_pos ⟨rfl, g⟩, fun _ c e ne => ?_⟩
    rcases c with y | _ | _ | ⟨_, y⟩ <;> (try cases y) <;> cases e
    · exact if_neg fun a => ne (by rw [a.1, Option.some.inj (g.symm.trans a.2)])
    · exact if_neg fun a => h a.2.2
theorem fill_noises (free : ∀ G x, T (.pub (.noise salt G x)) = none) (free' : ∀ G, T (.cell sid (.noise salt G)) = none) :
    W T = mean (indep noiseLaw) fun e => W (layNoises C sid salt root e T) := by
  refine fill_family hW _ (fun | .pub (.noise _ G _) | .cell _ (.noise _ G) => some G | _ => none) T _ (fun _ c h => ?_) fun G => ?_
  · rcases c with y | _ | _ | ⟨_, y⟩ <;> (try cases y) <;> first | rfl | cases h
  have law (o : Γ.ρ.noise G ≠ none) : wide Γ.ρ (Γ.ρ.var G) = (noiseLaw G).map id := by
    obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 o; rw [PMF.map_id, noiseLaw, e]; rfl
  by_cases h : G ≠ ∅ ∧ Γ.ρ.noise G ≠ none ∧ Disjoint G C
  · refine .inr ⟨.cell sid (.noise salt G), id, nofun, free' G, rfl, law h.2.1, fun _ => if_pos ⟨rfl, rfl, h⟩, fun _ c e ne => ?_⟩
    rcases c with y | _ | _ | ⟨_, y⟩ <;> (try cases y) <;> cases e
    · exact if_neg fun a => mixed _ _ a.2.1 h.2.2
    · exact if_neg fun a => ne (by rw [a.1, a.2.1])
  by_cases g : ∃ x, root G = some x ∧ Γ.ρ.noise G ≠ none
  · obtain ⟨x, g, o⟩ := g
    refine .inr ⟨.pub (.noise salt G x), id, nofun, free G x, rfl, law o, fun _ => if_pos ⟨rfl, g, o⟩, fun _ c e ne => ?_⟩
    rcases c with y | _ | _ | ⟨_, y⟩ <;> (try cases y) <;> cases e
    · exact if_neg fun a => ne (by rw [a.1, Option.some.inj (g.symm.trans a.2.1)])
    · exact if_neg fun a => h a.2.2
  · refine .inl fun _ c e => ?_
    rcases c with y | _ | _ | ⟨_, y⟩ <;> (try cases y) <;> cases e
    · exact if_neg fun a => g ⟨_, a.2⟩
    · exact if_neg fun a => h a.2.2
/-- **The points of one name** follow the draws of a deal, where they are free. -/
theorem fill_law {rho} (c₁ : .inr (.inl rho) ∉ names T) (c₂ : .inr (.inr salt) ∉ names T) (apart : ∀ y, drop y → T (.cell sid y) = none) :
    W (update T (.pub (.toss sid coins)) (some (rho, salt))) = mean (Common.unif Mat) fun A => mean (deal Γ.ρ) fun d => W (laid C sid coins salt root (rho, A) d T) := by
  rw [hW (.pub (.matrix rho)) _ nofun ((update_of_ne (by simp) ..).trans (by_contra fun k => c₁ ⟨_, k, rfl⟩))]
  refine congrArg _ (funext fun A => ?_)
  have same (c) (a : c ≠ .pub (.matrix rho)) (e : c ≠ .pub (.toss sid coins)) :
      update (update T (.pub (.toss sid coins)) (some (rho, salt))) (.pub (.matrix rho)) (some A) c = T c := (update_of_ne a ..).trans (update_of_ne e ..)
  rw [fill_pieces (sid := sid) hW mixed (fun V x => (same _ (by simp) (by simp)).trans (by_contra fun k => c₂ ⟨_, k, rfl⟩))
    fun V => (same _ (by simp) (by simp)).trans (apart _ rfl), mean_deal]
  refine congrArg _ (funext fun p => ?_)
  refine (fill_noises (sid := sid) (salt := salt) hW mixed (fun G x => ?_) fun G => ?_).trans (congrArg _ (funext fun e => congrArg W (funext fun c => ?_)))
  · exact (same _ (by simp) (by simp)).trans (by_contra fun k => c₂ ⟨_, k, rfl⟩)
  · exact (same _ (by simp) (by simp)).trans (apart _ rfl)
  rcases c with y | _ | _ | ⟨_, y⟩ <;> (try cases y) <;> first | rfl | skip
  · exact ite_congr rfl (fun h => by simp [noiseOf, h.2.2]) fun _ => rfl
  · exact ite_congr rfl (fun h => by simp [noiseOf, h.2.2.2.1]) fun _ => rfl

end Glaze.Game.Generated.Plants.Writing
