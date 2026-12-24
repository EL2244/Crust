import SelfTarget.Mass
import SelfTarget.Replant
import SelfTarget.Numbers
import SelfTarget.PlantA
import SelfTarget.Seek
/-! The tables that the reduction shows are uniform. -/
namespace Threshold.Target
open Skel Skel.Q Classical Quant
open Cnt (Key Str)
open E2E (Y Env Mat Sb Sol unifT matLaw flatT)
open MM (univ card)
open Fields (Fq)
open Skel.Dist
attribute [local irreducible] MM.card unifT
variable {J : Type} [MM.FinT J] [Nonempty J]

variable (J) in
theorem table_law (φ : Sb → Rat) :
    (unifT Sb).E φ = (unifT Sb).E fun s => (unifT (Key → Slot J)).E fun ι => φ fun k => replant (s k) (ι k).1 :=
  Pl.mix_law (fun s (v : (Slot J)) => replant s v.1) (fun g => Eq.trans (E_congr _ fun s => by
    rw [LazyTools.unifT_prod]
    exact E_congr _ fun c => by
      show (unifT J).E (fun _ => g (replant s c)) = _
      rw [E_const, mass_one, Rat.one_mul]) (replant_law g)) φ
def Pl.join (k : Key) (y : Y) : Y := fun i => if h : i.val < 64 then k ⟨i, h⟩ else y i
theorem Pl.cut_join (k : Key) (y : Y) : cut (Pl.join k y) = k := funext fun i => dif_pos i.isLt
theorem Pl.join_join (k : Key) (y : Y) : Pl.join (cut y) (Pl.join k y) = y := funext fun i => by
  unfold Pl.join
  split <;> rfl
theorem Pl.join_law (g : Y → Rat) : ((unifT Key).E fun k => (unifT Y).E fun y => g (Pl.join k y)) = (unifT Y).E g := by
  have h := E2E.PF.unifT_inj (α := Key × Y) (fun p => (cut p.2, Pl.join p.1 p.2)) (fun p p' e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine Prod.ext ((Pl.cut_join p.1 p.2).symm.trans (e2 ▸ Pl.cut_join p'.1 p'.2)) ?_
    rw [← Pl.join_join p.1 p.2, e1, e2, Pl.join_join]) fun p => g p.2
  rw [LazyTools.unifT_prod, LazyTools.unifT_prod] at h
  refine h.trans ?_
  show (unifT Key).E (fun _ => (unifT Y).E g) = _
  rw [E_const, mass_one, Rat.one_mul]
theorem Pl.back_eq (P : Plan J) (c : Ball) (a : Aux J) : P.back c.1 a = P.inv (c, a.1) := dif_pos c.2
theorem Pl.back_some {P : Plan J} (hι : Inverse P.ι P.inv) {c : Ball} {a : Aux J} {k : Key} (h : P.back c.1 a = some k) :
    P.ι k = (c, a.1) := (hι k _).1 ((Pl.back_eq P c a).symm.trans h)
theorem Pl.back_none {P : Plan J} (hι : Inverse P.ι P.inv) {c : Ball} {a : Aux J} (k : Key) (h : P.back c.1 a = none) :
    P.ι k ≠ (c, a.1) := fun e => nomatch (h.symm.trans (Pl.back_eq P c a)).trans ((hι k _).2 e)
theorem Pl.back_fst (P : Plan J) (c : Ball) (j : J) (y : Y) : P.back c.1 (j, y) = P.back c.1 (j, fun _ => 0) :=
  (Pl.back_eq P c _).trans (Pl.back_eq P c _).symm
theorem Pl.answer_eq (P : Plan J) (c : Tern) (a : Aux J) : P.answer c a = (P.back c a).elim a.2 (Pl.join · a.2) :=
  congrArg ((P.back c a).elim a.2) rfl
attribute [local irreducible] Plan.back Plan.answer
theorem back_spec {P : Plan J} (hι : Inverse P.ι P.inv) {c : Ball} {a : Aux J} (h : (P.back c.1 a).isSome) : (P.ι (cut (P.answer c.1 a))).1 = c := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 h
  have : P.answer c.1 a = Pl.join k a.2 := by rw [Pl.answer_eq, e]; rfl
  rw [this, Pl.cut_join, Pl.back_some hι e]
variable {P : Plan J} (hι : Inverse P.ι P.inv)
include hι
theorem flag_mean {F : Rat} (hF : (card (Slot J) : Rat) ≤ F * card Key) : 1 ≤ F * (flagLaw P).Pr id := by
  have a : (flagLaw P).Pr id = (card (Slot J) : Rat)⁻¹ * card Key := by
    unfold flagLaw Pr
    rw [E_map]
    exact Pl.pr_back hι.one (b := fun v : Slot J => P.back v.1.1 (v.2, fun _ => 0)) (fun v k h => Pl.back_some hι h) fun v k h => Pl.back_none hι k h
  have p : (0 : Rat) < card (Slot J) := Rat.natCast_pos.2 MM.card_pos
  have b := Rat.mul_le_mul_of_nonneg_left hF (inv_nonneg' (Rat.le_of_lt p))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt p)] at b
  rw [a]
  generalize (card (Slot J) : Rat)⁻¹ = x at *
  generalize (card Key : Rat) = y at *
  grind
theorem Pl.warm (φ : Y → Bool → Rat) :
    ((unifT Ball).E fun c => (unifT (Aux J)).E fun a => φ (P.answer c.1 a) (P.back c.1 a).isSome) =
      (unifT Y).E fun y => (flagLaw P).E fun f => φ y f := by
  have e : ∀ (c : Ball) (a : Aux J), P.back c.1 a = P.back c.1 (a.1, fun _ => 0) := fun c a => Pl.back_fst P c a.1 a.2
  have w := Pl.warm_law hι.one (b := fun v : Slot J => P.back v.1.1 (v.2, fun _ => 0)) (fun v k h => Pl.back_some hι h)
    (fun v k h => Pl.back_none hι k h) Pl.join Pl.join_law φ
  unfold flagLaw
  refine Eq.trans (E_congr _ fun c => E_congr _ fun a => ?_) w
  rw [Pl.answer_eq, e c a]
theorem plant_law {K : Type} {hot : K → Option Pt} (hh : ∀ κ κ' g, hot κ = some g → hot κ' = some g → κ = κ')
    {zs : List K} (hz : zs.Nodup) {gs : List Pt} (hg : gs.Nodup) (hc : ∀ κ ∈ zs, ∀ g, hot κ = some g → g ∈ gs)
    (Ψ : (K → Y) → (K → Bool) → Rat)
    (loc : ∀ h h' f f', (∀ κ ∈ zs, h κ = h' κ ∧ ((hot κ).isSome → f κ = f' κ)) → Ψ h f = Ψ h' f') :
    ((tabs (univ Ball) first gs).E fun γ => (tabs (univ (Aux J)) (aux₀ J) zs).E fun a => Ψ (tableOf hot P γ a) (flagOf hot P γ a)) =
      (tabs (univ Y) (fun _ => 0) zs).E fun h => (prodF (fun _ => flagLaw P) (fun _ => false) zs).E fun f => Ψ h f := by
  have m : (flagLaw P).mass = 1 := by
    unfold flagLaw mass
    rw [E_map]
    exact mass_one
  have w := Pl.warm hι
  have z : ∀ φ : Y → Rat, ((unifT (Aux J)).E fun a => φ a.2) = (unifT Y).E φ := fun φ => by
    rw [LazyTools.unifT_prod]
    show (unifT J).E (fun _ => (unifT Y).E φ) = _
    rw [E_const, mass_one, Rat.one_mul]
  unfold unifT at w z
  exact Pl.plant ⟨MM.nodup_univ, MM.mem_univ⟩ first (unif (univ (Aux J))) (aux₀ J) (unif (univ Y)) (fun _ => 0) m hh (fun _ _ => 0, [])
    (fun κ c a => value hot P κ c.1 a) (fun c a => (P.back c.1 a).isSome)
    (fun κ h φ => by simp only [value, h, if_true]; exact w φ)
    (fun κ h => by simp only [value, h, Option.isSome_none, Bool.false_eq_true, if_false, implies_true, true_and]; exact z)
    hg hz hc Ψ loc
end Threshold.Target
