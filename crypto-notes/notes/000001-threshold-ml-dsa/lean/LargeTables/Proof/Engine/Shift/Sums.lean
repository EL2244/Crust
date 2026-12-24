import LargeTables.Proof.Engine.Shift.Full
import LargeTables.Proof.Engine.Move.Slope

/-! Sums of the changes of terms over the honest parties. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} {C C' : Finset G.H} {z : Pub G} {rid : G.Dg} {Pr : G.Program} {y : G.H → G.Pts} {B : G.H → G.Drafts} {e : G.H → Givens G}
  {δ : G.H → G.Priv} {ρ : G.Rg}

theorem veiled_shift {d D : G.Drafts} {y y' : G.Pts} {r : ℕ} (h : Pr.veiled D y' r = Pr.veiled 0 y r) : Pr.veiled (d + D) y' r = Pr.veiled d y r := by
  funext ρ t
  have := congrFun (congrFun h ρ) t
  simp only [veiled] at this ⊢
  rcases c : Pr.cover ρ t with _ | u
  · rfl
  · simp only [c, Option.map_some, Option.getD_some] at this ⊢
    split_ifs at this ⊢
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply] at this ⊢
      linear_combination this
    · rfl
theorem lifted_shift {d D : G.Drafts} {y y' : G.Pts} {r : ℕ} (h : Pr.lifted D y' r = Pr.lifted 0 y r) : Pr.lifted (d + D) y' r = Pr.lifted d y r := by
  funext ρ l
  have := congrFun (congrFun h ρ) l
  simp only [lifted] at this ⊢
  rcases c : Pr.lift ρ l with _ | u
  · rfl
  · simp only [c, Option.map_some, Option.getD_some] at this ⊢
    split_ifs at this ⊢
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, Prod.mk.injEq] at this ⊢
      refine ⟨?_, ?_⟩
      · have a := this.1
        rcases f : u.form with _ | φ
        · rfl
        · simp only [f, Option.map_some, Option.getD_some] at a ⊢; linear_combination a
      · have a := this.2
        simp only [smul_sub, smul_add] at a ⊢
        rw [smul_zero] at a
        linear_combination a
    · rfl
theorem valued_shift (j : G.H) (d : G.Drafts) (D : G.H → G.Drafts) (r : ℕ) (v : G.Value ρ) :
    Pr.valued j (d + D j) (y j + Pr.moved (D j) (e j)) r ρ v = (Pr.valued j d (y j) r ρ v).map (· + valueGap Pr y e D j ρ v) := by
  simp only [valueGap, valued]
  rcases c : Pr.value ρ v with _ | u
  · rfl
  · simp only [Option.bind_some, Option.map_some, Option.getD_some]
    rcases u.how with l | l
    · simp only [if_true]; split_ifs
      · simp only [Option.map_some, Option.getD_some, Prod.fst_add, Pi.add_apply, Prod.fst_zero, Pi.zero_apply, mul_add, map_add, mul_zero, map_zero]
        congr 1; ring
      · rfl
    · rfl
theorem valueGap_full (h : Ground C C' Pr y B e δ) (j : G.H) : valueGap Pr y e (full C C' z rid Pr y B e) j = valueGap Pr y e B j := by
  funext ρ v
  simp only [valueGap, moved_full h.clean' j, ← add_assoc, (late_latePart _).valued]
  rfl

/-- The changes at a level that is complete cancel. -/
theorem levelGap_sum (ok : G.Ok) (sub : C ⊆ C') (card : #C' = G.f) (g : Pr.Good) (h : Ground C C' Pr y B e δ) {i : ℕ}
    (full' : z.Full C rid (Pr.depth + 1 + i) (i + 1)) (ρ : G.Rg) (m : Fin 14) :
    ∑ l ∈ Cᶜ, levelGap Pr y e (full C C' z rid Pr y B e) (z.view rid (Pr.depth + 1 + i)).1 i l ρ m = 0 := by
  by_cases c : ρ ∈ Pr.rings ∧ m.val < 2 * (Pr.blocks ρ).getD i 0 - 2
  swap
  · exact sum_eq_zero fun l _ => by simp only [levelGap, levelTerm, if_neg c, sub_self]
  have hi : i < (Pr.blocks ρ).length := by
    by_contra n; have := c.2; rw [List.getD_eq_default _ _ (not_lt.1 n)] at this; omega
  have top : i < G.top := hi.trans_le (g.checks ρ c.1).2.1
  set v := (z.view rid (Pr.depth + 1 + i)).1 with hv
  let M (s : G.σ) : G.Λ ρ := ∑ m' with G.nodeAt m' = ((G.nodeAt m).1, s), ∑ l ∈ Cᶜ, levelGap Pr y e B v i l ρ m'
  let μ (l : G.H) : G.Λ ρ := (G.kind ρ).glue fun t => (G.kind ρ).fill univ C' (fun s => (G.kind ρ).whole.repr (M s) t) 0 l
  have e₁ (l) : levelGap Pr y e (full C C' z rid Pr y B e) v i l ρ m = levelGap Pr y e B v i l ρ m - weight ρ l (G.nodeAt m).2 • μ l := by
    have : mask ρ (latePart (full C C' z rid Pr y B e l).1) i m = μ l := by
      simp only [LargeTables.Setting.Program.mask, dif_pos top, latePart, full, masked, if_pos full', μ, M, hv]
    simp only [levelGap, moved_full h.clean' l, ← add_assoc, (late_latePart _).levelTerm, if_pos c, this]; abel
  have has : (G.kind ρ).Has (G.kind ρ).up univ G.f' μ M := by
    have one (t) : (G.kind ρ).Has (.id _) univ G.f' ((G.kind ρ).fill univ C' (fun s => (G.kind ρ).whole.repr (M s) t) 0) fun s => (G.kind ρ).whole.repr (M s) t := by
      obtain ⟨m', a, b⟩ := Ring.has_fill (k := (G.kind ρ).toRing) univ C' (fun s => (G.kind ρ).whole.repr (M s) t) 0 univ
      rw [card, card_univ] at b
      exact b.congr (fun _ _ => rfl) fun s => a s (mem_univ _)
    exact (Kind.has_glue one).congr (fun _ _ => rfl) fun s => (G.kind ρ).glue_repr _
  have zero (l) (hl : l ∈ C) : μ l = 0 := by
    simp only [μ, Ring.fill_mem _ _ _ (sub hl), Pi.zero_apply, Kind.glue_zero]
  have s₁ : ∑ l ∈ Cᶜ, weight ρ l (G.nodeAt m).2 • μ l = M (G.nodeAt m).2 := by
    rw [← sum_whole has (by have := ok.two_lt; omega), ← sum_compl_add_sum C, sum_eq_zero (s := C) fun l hl => by rw [zero l hl, smul_zero], add_zero]
  have s₂ : M (G.nodeAt m).2 = ∑ l ∈ Cᶜ, levelGap Pr y e B v i l ρ m :=
    sum_eq_single_of_mem m (by simp) fun m' h' ne => absurd (ok.nodes (mem_filter.1 h').2) ne
  rw [sum_congr rfl fun l _ => e₁ l, sum_sub_distrib, s₁, s₂, sub_self]

/-- The points of the honest parties, with those of C that they fix. -/
def spread (C : Finset G.H) (y : G.H → G.Pts) (l : G.H) : G.Pts := if l ∈ C then fun ρ x => (G.kind ρ).extend Cᶜ (y · ρ x) ((G.kind ρ).pts.x l) else y l
theorem Fit.spread {U : G.Among} {w : G.Slotted} (h : Fit U Cᶜ y w) (lt : G.f' < #Cᶜ) : Fit U univ (spread C y) w := fun ρ x hx =>
  ((h ρ x hx).extended lt univ).congr (fun l _ => by
    unfold Engine.spread; split_ifs with c
    exacts [rfl, (h ρ x hx).point subset_rfl lt (mem_compl.2 c)]) fun _ => rfl
theorem Fit.plus {U : G.Among} {S} {y y' : G.H → G.Pts} {w w' : G.Slotted} (h : Fit U S y w) (h' : Fit U S y' w') : Fit U S (fun l => y l + y' l) (w + w') :=
  fun ρ x hx => (h ρ x hx).add (h' ρ x hx)
theorem sum_spread {β : Type} [AddCommGroup β] (f : G.H → G.Pts → β) {d : G.H → G.Pts} (hd : ∀ l ∈ C, d l = 0) :
    ∑ l ∈ Cᶜ, (f l (y l + d l) - f l (y l)) = ∑ l, f l (spread C y l + d l) - ∑ l, f l (spread C y l) := by
  rw [← sum_sub_distrib, ← sum_compl_add_sum C, sum_eq_zero (s := C) fun l hl => by rw [hd l hl, add_zero, sub_self], add_zero]
  exact sum_congr rfl fun l hl => by rw [spread, if_neg (mem_compl.1 hl)]

end LargeTables.Engine
