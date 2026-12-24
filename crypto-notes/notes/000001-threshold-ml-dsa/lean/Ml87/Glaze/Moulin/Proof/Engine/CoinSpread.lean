import Ml87.Glaze.Moulin.Engine.Party
import Ml87.Glaze.Moulin.Proof.First.Mean.Base
-- A copy of `Moulin.Proof.Engine.CoinSpread`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {ρ ι κ β : Type} [Fintype ρ] [Fintype ι] [Fintype κ] [Fintype β] [Nonempty β]

theorem mean_pull {i1 : Fintype (ι → β)} (i2 : Fintype (κ → β)) (e : κ → ι) (he : e.Injective) (g : (κ → β) → ℝ≥0∞) :
    mean (PMF.uniformOfFintype (ι → β)) (fun c => g (c ∘ e)) = mean (PMF.uniformOfFintype (κ → β)) g := by
  let E : (ι → β) ≃ (κ → β) × ({i // i ∉ Set.range e} → β) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) fun _ => β).trans
      (((Equiv.ofInjective e he).arrowCongr (.refl β)).symm.prodCongr (.refl _))
  have := mean_flat_equiv E fun y => g y.1
  rw [mean_flat_prod] at this
  simp only [mean_const] at this
  convert this
  rfl
theorem mean_pull_rows {_ : Fintype (ρ → ι → β)} {_ : Fintype (ρ → κ → β)} (e : κ → ι) (P : κ → Prop)
    (he : ∀ a b, P a → P b → e a = e b → a = b) (g : (ρ → κ → β) → ℝ≥0∞)
    (hg : ∀ u u', (∀ r k, P k → u r k = u' r k) → g u = g u') :
    mean (PMF.uniformOfFintype (ρ → ι → β)) (fun c => g fun r k => c r (e k)) = mean (PMF.uniformOfFintype (ρ → κ → β)) g := by
  let F (w : ρ × {k // P k} → β) : ℝ≥0∞ := g fun r k => if h : P k then w (r, ⟨k, h⟩) else Classical.arbitrary β
  let i : Fintype (ρ × {k // P k} → β) := inferInstance
  rw [← mean_flat_equiv (Equiv.curry ρ ι β), ← mean_flat_equiv (Equiv.curry ρ κ β)]
  refine Eq.trans (mean_congr _ fun c _ => ?_) ((mean_pull i (fun x : ρ × {k // P k} => (x.1, e x.2))
    (fun x y h => Prod.ext (Prod.mk.inj h).1 (Subtype.ext (he _ _ x.2.2 y.2.2 (Prod.mk.inj h).2))) F).trans
    ((mean_pull i (fun x : ρ × {k // P k} => (x.1, x.2.1))
    (fun x y h => Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)) F).symm.trans (mean_congr _ fun c _ => ?_)))
  · exact hg _ _ fun r k h => by rw [dif_pos h]; rfl
  · exact hg _ _ fun r k h => dif_pos h

def Among (T : Finset (Party G)) : Slot G → Prop | .rk j _ | .e2 j _ => j ∈ T | _ => True
theorem column_inj {S T : Finset (Party G)} (h : ∀ j ∈ T, ∀ j' ∈ T, rankIn S j = rankIn S j' → j = j') (a b : Slot G)
    (ha : Among T a) (hb : Among T b) (e : column S a = column S b) : a = b := by
  cases a <;> cases b <;> simp only [column, reduceCtorEq, Column.ph.injEq, Column.e0.injEq, Column.e1.injEq, Column.rk.injEq,
    Column.e2.injEq, Column.e3.injEq] at e
  case rk.rk => rw [h _ ha _ hb e.1, e.2]
  case e2.e2 => rw [h _ ha _ hb e.1, e.2]
  all_goals first | rfl | rw [e]
theorem rankIn_inj {S : Finset (Party G)} (hS : #S ≤ 128) : ∀ j ∈ S, ∀ j' ∈ S, rankIn S j = rankIn S j' → j = j' := by
  have lt (j) (hj : j ∈ S) : #{i ∈ S | i < j} < 128 :=
    (card_lt_card ((filter_ssubset (p := (· < j))).2 ⟨j, hj, lt_irrefl j⟩)).trans_le hS
  have up (j) (hj : j ∈ S) (j') (h : j < j') : #{i ∈ S | i < j} < #{i ∈ S | i < j'} :=
    card_lt_card ⟨fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).1, (mem_filter.1 hi).2.trans h⟩,
      fun c => lt_irrefl j (mem_filter.1 (c (mem_filter.2 ⟨hj, h⟩))).2⟩
  intro j hj j' hj' e
  have e' : #{i ∈ S | i < j} % 128 = #{i ∈ S | i < j'} % 128 := congrArg Fin.val e
  rw [Nat.mod_eq_of_lt (lt j hj), Nat.mod_eq_of_lt (lt j' hj')] at e'
  rcases lt_trichotomy j j' with h | h | h
  exacts [absurd e' (up j hj j' h).ne, h, absurd e' (up j' hj' j h).ne']
theorem Scene.Has.among {D : Scene G} {i : ℕ} {s : Slot G} (h : D.Has i s) : Among D.t.old s := by
  cases s <;> first | trivial | exact h.2
def spread (S : Finset (Party G)) (c : Coin1 G) : Fin 256 → Slot G → Fin 16384 → Fin 4 := fun r s => c r (column S s)
theorem mean_spread {S T : Finset (Party G)} (h : ∀ j ∈ T, ∀ j' ∈ T, rankIn S j = rankIn S j' → j = j')
    {_ : Fintype (Fin 256 → Slot G → Fin 16384 → Fin 4)} (g : (Fin 256 → Slot G → Fin 16384 → Fin 4) → ℝ≥0∞)
    (hg : ∀ u u', (∀ r s, Among T s → u r s = u' r s) → g u = g u') :
    mean (PMF.uniformOfFintype (Coins G)) (fun c => g (spread S c.1)) =
      mean (PMF.uniformOfFintype (Fin 256 → Slot G → Fin 16384 → Fin 4)) g := by
  let _ : Fintype (Fin 16384 → Fin 4) := .ofFinite _
  let i1 : Fintype (Coin1 G) := .ofFinite _
  let _ : Fintype (Coin2 × Coin3) := have : Finite Coin2 := inferInstance; .ofFinite _
  refine Eq.trans ?_ (@mean_pull_rows _ _ _ _ _ _ _ _ _ i1 _ (column S) (Among T) (column_inj h) g hg)
  have := mean_flat_prod (α := Coin1 G) (β := Coin2 × Coin3) fun c => g (spread S c.1)
  simp only [mean_const] at this
  convert this
  rfl
end Moulin.Engine
