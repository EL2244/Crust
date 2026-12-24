import Quant.Q.Bridge
import Orc.Octets
import Orc.PointTools
/-! Laws of product tables, on any types. -/
namespace MlDsa.Target.Pl
open Skel Skel.Q Skel.Dist Classical
open Problems (unifT)
open FinSum (FinT univ card)

theorem map_all {J α β : Type} [DecidableEq J] (d : Dist α) (f : J → α → β) (a : J → α) (b : J → β) (u : List J) (G : (J → β) → Rat) :
    (prodF (fun j => d.map (f j)) b u).E G = (prodF (fun _ => d) a u).E fun v => G fun j => if j ∈ u then f j (v j) else b j := by
  induction u generalizing G with
  | nil => simp [prodF]
  | cons i u ih =>
    simp only [prodF, E_bind, E_map]
    refine E_congr _ fun x => (ih _).trans (E_congr _ fun e => congrArg G (funext fun j => ?_))
    unfold setAt
    by_cases h : j = i
    · subst h; simp
    · simp [h]
/-- A table of values r s v is uniform if each value is. -/
theorem mix_law {J S V : Type} [FinT J] [FinT S] [FinT V] [Nonempty S] [Nonempty V] (r : S → V → S)
    (hr : ∀ g : S → Rat, ((unifT S).E fun s => (unifT V).E fun v => g (r s v)) = (unifT S).E g) (φ : (J → S) → Rat) :
    (unifT (J → S)).E φ = (unifT (J → S)).E fun s => (unifT (J → V)).E fun ι => φ fun j => r (s j) (ι j) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rw [Orc.unifT_fun s₀, Orc.unifT_fun s₀, prodF_congr (k' := fun _ => (unifT S).bind fun s => (unifT V).map (r s)) _
    (fun _ _ g => by simp only [E_bind, E_map]; exact (hr g).symm) φ,
    prodF_bind (fun _ => unifT S) (fun _ s => (unifT V).map (r s)) (fun _ => s₀) _ FinSum.nodup_univ φ, E_bind]
  refine E_congr _ fun s => ?_
  rw [Orc.unifT_fun v₀, map_all (unifT V) (fun j => r (s j)) (fun _ => v₀)]
  simp only [FinSum.mem_univ, if_true]

/-- The sum over the filled slots of an injection is the sum over the keys. -/
theorem sum_back {K V : Type} [FinT K] [FinT V] {ι : K → V} (hι : ∀ k k', ι k = ι k' → k = k') {b : V → Option K}
    (h1 : ∀ v k, b v = some k → ι k = v) (h0 : ∀ v k, b v = none → ι k ≠ v) (Φ : K → Rat) :
    lsum (univ V) (fun v => (b v).elim 0 Φ) = lsum (univ K) Φ := by
  have a : ∀ v, (b v).elim 0 Φ = lsum (univ K) fun k => if ι k = v then Φ k else 0 := fun v => by
    cases e : b v with
    | none => exact ((lsum_congr fun k _ => if_neg (h0 v k e)).trans (lsum_zero _)).symm
    | some k =>
      refine (lsum_ite_eq FinSum.nodup_univ (FinSum.mem_univ k) Φ).symm.trans (lsum_congr fun k' _ => ?_)
      by_cases z : k = k'
      · rw [if_pos z, if_pos (z ▸ h1 v k e)]
      · rw [if_neg z, if_neg fun w => z (hι _ _ ((h1 v k e).trans w.symm))]
  simp only [a]
  rw [lsum_comm]
  exact lsum_congr fun k _ => lsum_ite_eq FinSum.nodup_univ (FinSum.mem_univ (ι k)) fun _ => Φ k
theorem mean_back {K V : Type} [FinT K] [FinT V] {ι : K → V} (hι : ∀ k k', ι k = ι k' → k = k') {b : V → Option K}
    (h1 : ∀ v k, b v = some k → ι k = v) (h0 : ∀ v k, b v = none → ι k ≠ v) (Φ : K → Rat) (c : Rat) :
    (unifT V).E (fun v => (b v).elim c Φ) = (unifT V).E fun v => if (b v).isSome then (unifT K).E Φ else c := by
  have a : ∀ v, (b v).elim c Φ = (b v).elim 0 Φ + if (b v).isSome then 0 else c := fun v => by cases b v <;> simp
  have a' : ∀ v, (if (b v).isSome then (unifT K).E Φ else c) =
      (b v).elim 0 (fun _ => (unifT K).E Φ) + if (b v).isSome then 0 else c := fun v => by cases b v <;> simp
  simp only [a, a', E_add]
  congr 1
  unfold unifT
  rw [E_unif (univ V), E_unif (univ V), sum_back hι h1 h0, sum_back hι h1 h0, lsum_const, ← lsum_eq_length_mul_unif]
theorem pr_back {K V : Type} [FinT K] [FinT V] {ι : K → V} (hι : ∀ k k', ι k = ι k' → k = k') {b : V → Option K}
    (h1 : ∀ v k, b v = some k → ι k = v) (h0 : ∀ v k, b v = none → ι k ≠ v) :
    (unifT V).E (fun v => ind (b v).isSome) = (card V : Rat)⁻¹ * card K := by
  have a : ∀ v, ind (b v).isSome = (b v).elim 0 fun _ => 1 := fun v => by cases b v <;> rfl
  simp only [a]
  unfold unifT
  rw [E_unif, sum_back hι h1 h0, lsum_const, Rat.mul_one]
  rfl
theorem warm_law {K C J Y : Type} [FinT K] [FinT C] [FinT J] [FinT Y] {ι : K → C × J} (hι : ∀ k k', ι k = ι k' → k = k')
    {b : C × J → Option K} (h1 : ∀ v k, b v = some k → ι k = v) (h0 : ∀ v k, b v = none → ι k ≠ v) (join : K → Y → Y)
    (hj : ∀ g : Y → Rat, ((unifT K).E fun k => (unifT Y).E fun y => g (join k y)) = (unifT Y).E g) (φ : Y → Bool → Rat) :
    ((unifT C).E fun c => (unifT (J × Y)).E fun a => φ ((b (c, a.1)).elim a.2 (join · a.2)) (b (c, a.1)).isSome) =
      (unifT Y).E fun y => ((unifT (C × J)).map fun v => (b v).isSome).E fun f => φ y f := by
  have e : ((unifT C).E fun c => (unifT (J × Y)).E fun a => φ ((b (c, a.1)).elim a.2 (join · a.2)) (b (c, a.1)).isSome) =
      (unifT (C × J)).E fun v => (b v).elim ((unifT Y).E fun y => φ y false) fun k => (unifT Y).E fun y => φ (join k y) true := by
    rw [Cover.unifT_prod]
    refine E_congr _ fun c => ?_
    rw [Cover.unifT_prod]
    refine E_congr _ fun j => ?_
    dsimp only
    cases b (c, j) <;> rfl
  rw [e, mean_back hι h1 h0, hj fun y => φ y true, E_comm, E_map]
  refine E_congr _ fun v => ?_
  cases b v <;> rfl

section plant
variable {K G C A Y : Type} [DecidableEq K] [DecidableEq G] {uC : List C} (hC : Full uC) (c₀ : C) (dA : Dist A) (a₀ : A) (dY : Dist Y)
  (y₀ : Y) {dF : Dist Bool} (hF : dF.mass = 1) {hot : K → Option G} (hh : ∀ κ κ' g, hot κ = some g → hot κ' = some g → κ = κ') (g₀ : G)
  (val : K → C → A → Y) (fl : C → A → Bool)
  (warm : ∀ κ, (hot κ).isSome → ∀ φ : Y → Bool → Rat,
    ((unif uC).E fun c => dA.E fun a => φ (val κ c a) (fl c a)) = dY.E fun y => dF.E fun f => φ y f)
  (cold : ∀ κ, hot κ = none → (∀ c a, val κ c a = val κ c₀ a) ∧ ∀ φ : Y → Rat, (dA.E fun a => φ (val κ c₀ a)) = dY.E φ)
  {gs : List G} (hg : gs.Nodup)
include hC hF hh warm cold hg
theorem plant {zs : List K} (hz : zs.Nodup) (hc : ∀ κ ∈ zs, ∀ g, hot κ = some g → g ∈ gs) (Ψ : (K → Y) → (K → Bool) → Rat)
    (loc : ∀ h h' f f', (∀ κ ∈ zs, h κ = h' κ ∧ ((hot κ).isSome → f κ = f' κ)) → Ψ h f = Ψ h' f') :
    ((tabs uC c₀ gs).E fun γ => (prodF (fun _ => dA) (fun _ => a₀) zs).E fun a =>
      Ψ (fun κ => val κ (γ ((hot κ).getD g₀)) (a κ)) fun κ => fl (γ ((hot κ).getD g₀)) (a κ)) =
      (prodF (fun _ => dY) (fun _ => y₀) zs).E fun h => (prodF (fun _ => dF) (fun _ => false) zs).E fun f => Ψ h f := by
  induction zs generalizing Ψ with
  | nil =>
    simp only [prodF, E_pure]
    rw [E_congr _ fun _ => loc _ (fun _ => y₀) _ (fun _ => false) (fun _ m => nomatch m), E_const, tabs_mass hC, Rat.one_mul]
  | cons κ l ih =>
    have hn := List.nodup_cons.1 hz
    have lc : ∀ y f h h' e e', (∀ κ' ∈ l, h κ' = h' κ' ∧ ((hot κ').isSome → e κ' = e' κ')) →
        Ψ (setAt h κ y) (setAt e κ f) = Ψ (setAt h' κ y) (setAt e' κ f) := fun y f h h' e e' x => loc _ _ _ _ fun κ' m => by
      by_cases z : κ' = κ
      · subst z; simp only [setAt_self, implies_true, and_self]
      · simp only [setAt_ne _ _ z]; exact x κ' ((List.mem_cons.1 m).resolve_left z)
    have ih' := fun y f => ih hn.2 (fun κ' m => hc κ' (List.mem_cons_of_mem _ m)) (fun h e => Ψ (setAt h κ y) (setAt e κ f)) (lc y f)
    have s1 : ∀ (γ : G → C) (a : K → A) x, Ψ (fun κ' => val κ' (γ ((hot κ').getD g₀)) (setAt a κ x κ'))
        (fun κ' => fl (γ ((hot κ').getD g₀)) (setAt a κ x κ')) =
        Ψ (setAt (fun κ' => val κ' (γ ((hot κ').getD g₀)) (a κ')) κ (val κ (γ ((hot κ).getD g₀)) x))
          (setAt (fun κ' => fl (γ ((hot κ').getD g₀)) (a κ')) κ (fl (γ ((hot κ).getD g₀)) x)) := fun γ a x => by
      congr 1 <;> funext κ' <;> by_cases z : κ' = κ
      · subst z; simp only [setAt_self]
      · simp only [setAt_ne _ _ z]
      · subst z; simp only [setAt_self]
      · simp only [setAt_ne _ _ z]
    simp only [prodF, E_bind, E_map, s1]
    refine Eq.trans ?_ (E_congr _ fun y => E_comm dF _ _)
    simp only [← ih']
    cases e : hot κ with
    | some g =>
      rw [tabs_resample hC c₀ hg (hc κ List.mem_cons_self g e), E_comm,
        ← warm κ (by rw [e]; rfl)]
      refine E_congr _ fun c => (E_comm _ _ _).trans (E_congr _ fun x => E_congr _ fun γ => E_congr _ fun a => ?_)
      simp only [Option.getD_some, setAt_self]
      refine lc _ _ _ _ _ _ fun κ' m => ?_
      cases e' : hot κ' with
      | none => exact ⟨((cold κ' e').1 _ _).trans ((cold κ' e').1 _ _).symm, fun z => nomatch z⟩
      | some g' =>
        have : g' ≠ g := fun z => hn.1 (hh κ κ' g e (z ▸ e') ▸ m)
        simp only [Option.getD_some, setAt_ne _ _ this, implies_true, and_self]
    | none =>
      have fz : ∀ y f h h', Ψ (setAt h κ y) (setAt h' κ f) = Ψ (setAt h κ y) (setAt h' κ false) := fun y f h h' =>
        loc _ _ _ _ fun κ' _ => ⟨rfl, fun z => by
          have : κ' ≠ κ := fun w => by rw [w, e] at z; cases z
          simp only [setAt_ne _ _ this]⟩
      simp only [fz _ _ _ _, (cold κ e).1, E_const dF, hF, Rat.one_mul]
      rw [E_comm]
      exact (cold κ e).2 fun y => (tabs uC c₀ gs).E fun γ => (prodF (fun _ => dA) (fun _ => a₀) l).E fun a =>
        Ψ (setAt (fun κ' => val κ' (γ ((hot κ').getD g₀)) (a κ')) κ y) (setAt (fun κ' => fl (γ ((hot κ').getD g₀)) (a κ')) κ false)
end plant
end MlDsa.Target.Pl
