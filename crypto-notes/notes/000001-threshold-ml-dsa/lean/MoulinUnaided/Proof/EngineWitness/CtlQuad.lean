import MoulinUnaided.Proof.EngineWitness.CtlCoreKo
import MoulinUnaided.Proof.EngineWitness.CtlSet
import MoulinUnaided.Proof.EngineWitness.SmallLong
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup}
attribute [local irreducible] Z co poly strand

structure Special (s : Crs four) : Prop where
  rings : s.Rings
  binding : s.Binding
  long : long false s ≤ 1 / 2 ^ 40
  a : ∀ k, s.a k = if k = 0 then 2 else 0
  ka : ∀ r, s.ka r = 0
theorem exists_special : ∃ s, Special s := by
  obtain ⟨s, hr, hb, -⟩ := exists_string
  refine ⟨{ s with a := fun k => if k = 0 then 2 else 0, ka := 0 }, hr, hb, ?_, fun _ => rfl, fun _ => rfl⟩
  refine long_small _ (fun k => if k = 0 then 2 else 0) (fun k => by split_ifs <;> norm_num) fun k => ?_
  show (if k = 0 then (2 : O) else 0) = _
  split_ifs <;> simp
theorem Special.eighth {s : Crs four} (h : Special s) : Moulin.Engine.long false s ≤ 1 / 8 :=
  h.long.trans (ENNReal.div_le_div_left (by norm_num) 1)
def comb : O := poly 128 fun _ => 1
theorem co_comb (n : ℕ) : co comb n = if 128 ∣ n ∧ n < 16384 then 1 else 0 := by
  rw [comb, co_poly]
  exact if_congr (and_congr_right fun _ => by omega) rfl rfl
theorem size_comb : size comb ≤ 1 := size_le_iff.2 fun i => by rw [co_comb]; split_ifs <;> simp
theorem cell_one (c : Cell) : cell 1 c = 1 := by
  show ∑ e ∈ range 16384, (co 1 e : Fq) * 15719429494184 ^ ((2 * c.val + 1) * e) = 1
  rw [Finset.sum_eq_single 0 (fun e _ he => by rw [co_one, if_neg he, Int.cast_zero, zero_mul])
    (fun h => absurd (Finset.mem_range.2 (by norm_num)) h), co_one, if_pos rfl, mul_zero, pow_zero, Int.cast_one, one_mul]
variable {D : Scene G} {p : Fin 192} {w : Fin 1 → O}
theorem quad_four (hL : D.L = lay) (ha : ∀ k, D.s.a k = if k = 0 then 2 else 0) (p : Fin 192) (w : Fin 1 → O) :
    D.quad p w = (4 : ℤ) • w 0 := by
  have e : D.pair p = (0, 0) := by
    rw [Scene.pair, hL]
    rcases p with ⟨_ | n, h⟩ <;> rfl
  rw [Scene.quad, e, ha, if_pos rfl, zsmul_eq_mul]; norm_num
def onLk (d : Fin 1 → O) : Moulin.Engine.Part G → O | .lk r => d r | _ => 0
theorem lift_nil (φ : ℕ → ℤ) : lift φ 0 = 0 := map_zero (AddMonoidHom.mk' (lift φ) (lift_add φ))
theorem low_nil (g : Fin 42) : low 0 g = 0 := map_zero (AddMonoidHom.mk' (low · g) (low_add · · g))
theorem strand_nil (d j : ℕ) : strand d j 0 = 0 := map_zero (AddMonoidHom.mk' (strand d j) (strand_add d j))
theorem J_nil (D : Scene G) (μ : Fin 1 → O) : D.J 0 μ = fun p => -D.quad p μ := by
  funext p
  simp only [Scene.J, Scene.dot, mul_zero, zero_mul, neg_zero, sub_zero, zero_sub]
theorem Ξ_bridge (D : Scene G) {e : Fin 36} (he : e.val < 12) (μ : Fin 1 → O) : D.Ξ e 0 0 0 μ = 0 := by
  simp only [Scene.Ξ, if_pos he, Pi.zero_apply, lift_nil, Finset.sum_const_zero, add_zero]
theorem Ξ_onLk (D : Scene G) {e : Fin 36} (he : ¬ e.val < 12) (μ : Fin 1 → O) :
    D.Ξ e 0 0 0 μ = D.weigh ((e - 12) / 8) ((e - 12) % 8) (fun p => -D.quad p μ) 0 := by
  simp only [Scene.Ξ, if_neg he, J_nil, mul_zero, neg_zero]; rfl
theorem Ξ_lk_congr {D D' : Scene G} (hs : D.s = D'.s) (hL : D.L = D'.L) (hl : D.lane = D'.lane) (e : Fin 36)
    (μ : Fin 1 → O) : D.Ξ e 0 0 0 μ = D'.Ξ e 0 0 0 μ := by
  by_cases he : e.val < 12
  · rw [Ξ_bridge D he, Ξ_bridge D' he]
  · rw [Ξ_onLk D he, Ξ_onLk D' he]
    obtain ⟨s, t, L, V, c1, c2, lane⟩ := D
    obtain ⟨s', t', L', V', c1', c2', lane'⟩ := D'
    obtain rfl : s = s' := hs
    obtain rfl : L = L' := hL
    obtain rfl : lane = lane' := hl
    rfl
theorem weigh_cong {N : ℕ} (D : Scene G) (l d : ℕ) {J J' : Fin 192 → O} (h : ∀ p, Cong N (J p) (J' p)) (ph : Fin 176 → O) :
    Cong N (D.weigh l d J ph) (D.weigh l d J' ph) :=
  Cong.map Moulin.Engine.fold fold_add ((Cong.sum _ fun p _ => (Cong.refl _ _).mul (h p)).add (Cong.refl _ _))
theorem hide_onLk (d : Fin 1 → O) (g : Fin 42) : D.hide (onLk d) g = 0 := by
  simp only [Scene.hide, onLk, mul_zero, low_nil, add_zero]
theorem plain_onLk (d : Fin 1 → O) {l : Relation G} (hl : ∀ r, l ≠ .ko r) : D.plain (onLk d) l = 0 := by
  cases l with
  | ko r => exact absurd rfl (hl r)
  | _ => simp only [Scene.plain, onLk, mul_zero, Finset.sum_const_zero, ite_self, strand_nil, low_nil, smul_zero, add_zero]
theorem secret_onLk (d : Fin 1 → O) : D.secret (onLk d) = 0 := by
  funext s
  cases s with
  | e2 j i => exact (congrArg Neg.neg (plain_onLk d (l := .ua j i) nofun)).trans neg_zero
  | e3 g => exact (congrArg Neg.neg (plain_onLk d (l := .ub g) nofun)).trans neg_zero
  | _ => simp only [Scene.secret, onLk, mul_zero, neg_zero, smul_zero, sub_zero, Pi.zero_apply]
theorem slip_cl {γ : O} (hγ : In 128 γ) {Δ : Moulin.Engine.Field G → O} {μ d : Fin 1 → O} (e : Fin 36) (hτ : Δ (.tau (.cl e)) = 0)
    (hcm : ∀ g, Δ (.cm g) = 0) (hs : shownSide Δ = 0) (hcl : Δ (.line (.cl e)) = D.Ξ e 0 0 0 μ)
    (hq : ∀ p, Cong Q (D.quad p d) (γ * D.quad p μ)) :
    Cong (Relation.cl (G := G) e).mod (slip D γ Δ (onLk d) (.cl e)) 0 := by
  have e1 : slip D γ Δ (onLk d) (.cl e) =
      γ * (D.Ξ e 0 0 0 μ - if e.val < 12 then D.Ξ e 0 0 0 0 else 0) - D.Ξ e 0 0 0 d := by
    simp only [slip, Scene.b, Scene.map, hτ, hcm, hs, hcl, hide_onLk, secret_onLk, neg_zero, sub_zero, zero_add]; rfl
  rw [e1]
  by_cases he : e.val < 12
  · rw [if_pos he, Ξ_bridge D he, Ξ_bridge D he, Ξ_bridge D he, sub_zero, sub_zero, mul_zero]; exact Cong.refl _ _
  · have hm : (Relation.cl (G := G) e).mod = Q := by
      rw [Relation.mod, if_neg (by omega), if_neg (by omega), if_neg he]
    rw [if_neg he, sub_zero, hm, Ξ_onLk D he, Ξ_onLk D he, ← weigh_mul D hγ, smul_zero,
      ← sub_self (D.weigh _ _ (fun p => -D.quad p d) 0)]
    refine (weigh_cong D _ _ (fun p => ?_) 0).sub (Cong.refl _ _)
    rw [Pi.smul_apply, smul_eq_mul, mul_neg]
    exact (hq p).symm.neg
theorem slip_plain {γ : O} {Δ : Moulin.Engine.Field G → O} (d : Fin 1 → O) {l : Relation G} (hl : (∀ r, l ≠ .ko r) ∧ ∀ e, l ≠ .cl e)
    (h : Δ (.tau l) = 0 ∧ Δ (.line l) = 0) : slip D γ Δ (onLk d) l = 0 := by
  have hb : D.b Δ l = Δ (.line l) := by cases l <;> first | rfl | exact absurd rfl (hl.2 _)
  have hm : D.map (onLk d) l = D.plain (onLk d) l := by cases l <;> first | rfl | exact absurd rfl (hl.2 _)
  rw [slip, hb, hm, h.1, h.2, plain_onLk d hl.1, mul_zero, add_zero, sub_zero]
end MoulinUnaided.Engine.Witness.Ctl
