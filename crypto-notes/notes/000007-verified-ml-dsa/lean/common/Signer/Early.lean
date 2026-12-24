import Quant.Seeds
import Quant.Born
/-! Values that are drawn before the game, or at their first use. -/
namespace MlDsa.Signer.Sd
open Skel Skel.Q Skel.Dist
open Cover (Rets)
variable {X Y Q A α β Γ I τ : Type} [DecidableEq X] {R : Reg X Y}

/-- A store of values with the law μ, in which each place of ok has the law D and is independent of the others. -/
structure Places (μ : Dist Γ) (D : Dist β) (ok : I → Prop) (get : Γ → I → β) (set : Γ → I → β → Γ) : Prop where
  mass : μ.mass = 1
  same : ∀ Φ j y, get (set Φ j y) j = y
  other : ∀ Φ j j' y, j' ≠ j → get (set Φ j y) j' = get Φ j'
  again : ∀ j, ok j → ∀ F, μ.E F = D.E fun y => μ.E fun Φ => F (set Φ j y)
theorem places_unit {D : Dist β} (hD : D.mass = 1) : Places D D (fun _ : Unit => True) (fun b _ => b) fun _ _ b => b :=
  ⟨hD, fun _ _ _ => rfl, fun _ _ _ _ h => absurd rfl h, fun _ _ _ => E_congr _ fun _ => (Problems.PF.E_one hD _).symm⟩
theorem places_prod [DecidableEq I] {D : Dist β} (hD : D.mass = 1) (e₀ : I → β) {u : List I} (hn : u.Nodup) :
    Places (prodF (fun _ => D) e₀ u) D (· ∈ u) (fun Φ j => Φ j) setAt :=
  ⟨prodF_mass _ (fun _ => hD) _, fun _ _ _ => setAt_self .., fun _ _ _ _ h => setAt_ne _ _ h,
    fun _ hj F => Cover.Hid.resample hD e₀ hn hj F⟩

namespace Hd
theorem pv_eq_rets {p : β → Prop} {P : Prog X Y β} (hP : Rets p P) (h : X → Y) {g g' : β → Rat} (hg : ∀ b, p b → g b = g' b) :
    pv h g P = pv h g' P := by
  induction P with
  | ret x => exact hg x hP
  | ask x k ih => exact ih _ (hP _)
  | coin d k ih => exact E_congr_supp fun b hb => ih b (hP b hb)

section
variable {D : Dist β} {ok : I → Prop} {get : Γ → I → β} (h : X → Y)
  (F : Γ → τ → Q → Prog X Y (A × τ)) (Fc : τ → Q → Prog X Y (A × τ)) (used : τ → I → Prop) (Inv : τ → Nat → Prop) (cost : Q → Nat)
/-- A step reads no place of the store, or one that is not used yet and is used afterwards. -/
abbrev Reads : Prop := ∀ t q m, Inv t (cost q + m) → let keep := fun r : A × τ => Inv r.2 m ∧ ∀ j, used t j → used r.2 j
  (∃ P, Rets keep P ∧ (∀ Φ g, pv h g (F Φ t q) = pv h g P) ∧ ∀ g, pv h g (Fc t q) = pv h g P) ∨
  ∃ j, ∃ P : β → Prog X Y (A × τ), ok j ∧ ¬ used t j ∧ (∀ y, Rets (fun r => keep r ∧ used r.2 j) (P y)) ∧
    (∀ Φ g, pv h g (F Φ t q) = pv h g (P (get Φ j))) ∧ ∀ g, pv h g (Fc t q) = D.E fun y => pv h g (P y)
variable {h F Fc used Inv cost}
/-- The rest of the game does not read places that are used. -/
theorem unread (step : Reads (D := D) (ok := ok) (get := get) h F Fc used Inv cost) (g : α × τ → Rat) (T : QP R Q A α) {m : Nat}
    (hT : T.Budget cost 0 m) {t : τ} (ht : Inv t m) (v : R.V) {Φ Φ' : Γ} (e : ∀ j, ¬ used t j → get Φ j = get Φ' j) :
    ev h g (T.via (F Φ) (fun _ => []) t) v = ev h g (T.via (F Φ') (fun _ => []) t) v := by
  induction T generalizing m t v with
  | ret x => rfl
  | ask q k ih =>
    have h1 := hT.1
    simp only [QP.via, ev_ofProg_bind]
    have k1 : ∀ r : A × τ, (Inv r.2 (m - cost q) ∧ ∀ j, used t j → used r.2 j) →
        ev h g ((k r.1).via (F Φ) (fun _ => []) r.2) v = ev h g ((k r.1).via (F Φ') (fun _ => []) r.2) v := fun r hr =>
      ih r.1 (hT.2 r.1) hr.1 v fun j hj => e j fun u => hj (hr.2 j u)
    rcases step t q (m - cost q) (by rw [show cost q + (m - cost q) = m by omega]; exact ht) with ⟨P, hP, a, -⟩ | ⟨j, P, -, nu, hP, a, -⟩
    · rw [a, a]; exact pv_eq_rets hP h k1
    · rw [a, a, e j nu]; exact pv_eq_rets (hP _) h fun r hr => k1 r hr.1
  | coin d k ih => exact E_congr_supp fun b hb => ih b (hT b hb) ht v e
  | meas J k ih => exact lsum_congr fun o _ => ih o (hT o) ht _ e
  | qry u k ih => exact ih hT.2 ht _ e
end
end Hd
open Sd.Hd

/-- On the table h, a step reads no place of the store, or one that is not used yet and is used afterwards. Inv t m: at most m units
of cost are left. -/
theorem early {μ : Dist Γ} {D : Dist β} {ok : I → Prop} {get : Γ → I → β} {set : Γ → I → β → Γ} (H : Places μ D ok get set) (h : X → Y)
    (F : Γ → τ → Q → Prog X Y (A × τ)) (Fc : τ → Q → Prog X Y (A × τ)) (used : τ → I → Prop) (Inv : τ → Nat → Prop) (cost : Q → Nat)
    (mono : ∀ t m m', m' ≤ m → Inv t m → Inv t m')
    (step : ∀ t q m, Inv t (cost q + m) → let keep := fun r : A × τ => Inv r.2 m ∧ ∀ j, used t j → used r.2 j
      (∃ P, Rets keep P ∧ (∀ Φ g, pv h g (F Φ t q) = pv h g P) ∧ ∀ g, pv h g (Fc t q) = pv h g P) ∨
      ∃ j, ∃ P : β → Prog X Y (A × τ), ok j ∧ ¬ used t j ∧ (∀ y, Rets (fun r => keep r ∧ used r.2 j) (P y)) ∧
        (∀ Φ g, pv h g (F Φ t q) = pv h g (P (get Φ j))) ∧ ∀ g, pv h g (Fc t q) = D.E fun y => pv h g (P y))
    (g : α × τ → Rat) (T : QP R Q A α) {m : Nat} (hT : T.Budget cost 0 m) {t : τ} (ht : Inv t m) (v : R.V) :
    μ.E (fun Φ => ev h g (T.via (F Φ) (fun _ => []) t) v) = ev h g (T.via Fc (fun _ => []) t) v := by
  have _ := mono
  induction T generalizing m t v with
  | ret x => exact Problems.PF.E_one H.mass _
  | ask q k ih =>
    have h1 := hT.1
    simp only [QP.via, ev_ofProg_bind]
    have k1 : ∀ P : Prog X Y (A × τ), Rets (fun r => Inv r.2 (m - cost q)) P →
        μ.E (fun Φ => pv h (fun r => ev h g ((k r.1).via (F Φ) (fun _ => []) r.2) v) P) =
          pv h (fun r => ev h g ((k r.1).via Fc (fun _ => []) r.2) v) P := fun P hP => by
      rw [← Quant.Sd.pv_E h μ fun (r : A × τ) Φ => ev h g ((k r.1).via (F Φ) (fun _ => []) r.2) v]
      exact pv_eq_rets hP h fun r hr => ih r.1 (hT.2 r.1) hr v
    rcases step t q (m - cost q) (by rw [show cost q + (m - cost q) = m by omega]; exact ht) with ⟨P, hP, a, b⟩ | ⟨j, P, oj, -, hP, a, b⟩
    · rw [E_congr μ fun Φ => a Φ _, b]
      exact k1 P (hP.mono fun _ z => z.1)
    · rw [E_congr μ fun Φ => a Φ _, b, H.again j oj]
      refine E_congr _ fun y => Eq.trans (E_congr _ fun Φ => ?_) (k1 (P y) ((hP y).mono fun _ z => z.1.1))
      rw [H.same]
      exact pv_eq_rets (hP y) h fun r hr => unread step g (k r.1) (hT.2 r.1) hr.1.1 v fun j' hj' =>
        H.other Φ j j' y fun e => hj' (e ▸ hr.2)
  | coin d k ih =>
    show μ.E (fun Φ => d.E fun b => ev h g ((k b).via (F Φ) (fun _ => []) t) v) = d.E _
    rw [E_comm]
    exact E_congr_supp fun b hb => ih b (hT b hb) ht v
  | meas J k ih =>
    show μ.E (fun Φ => lsum J.l fun o => ev h g ((k o).via (F Φ) (fun _ => []) t) (R.app (J.M o) v)) = lsum J.l _
    rw [E_lsum]
    exact lsum_congr fun o _ => ih o (hT o) ht _
  | qry u k ih => exact ih hT.2 ht _
end MlDsa.Signer.Sd
