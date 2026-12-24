import Model.S2.Cells
namespace Skel.Q.ES
open Skel Skel.Dist Skel.Prog Skel.Q Classical
set_option linter.unusedSectionVars false
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {uY : List Y} {zs : List X} {y0 : Y}

def Q1 (uY : List Y) (x : X) (f : (X → Y) → Rat) (g : X → Y) : Rat := (unif uY).E fun y => f (setAt g x y)
def PS (uY : List Y) : List X → ((X → Y) → Rat) → (X → Y) → Rat
  | [], f => f
  | x :: S, f => Q1 uY x (PS uY S f)

theorem mass1 (hY : Full uY) (y0 : Y) : (unif uY).mass = 1 :=
  mass_unif fun c => by have := hY.all y0; rw [c] at this; cases this
theorem Q1_comm (x z : X) (f : (X → Y) → Rat) : Q1 uY x (Q1 uY z f) = Q1 uY z (Q1 uY x f) := funext fun g => by
  by_cases e : x = z
  · rw [e]
  · unfold Q1
    rw [E_comm]
    exact E_congr _ fun a => E_congr _ fun b => by rw [setAt_comm g e]
theorem Q1_idem (hY : Full uY) (y0 : Y) (x : X) (f : (X → Y) → Rat) : Q1 uY x (Q1 uY x f) = Q1 uY x f := funext fun g => by
  unfold Q1
  simp only [setAt_setAt]
  rw [E_const, mass1 hY y0, Rat.one_mul]
theorem PS_comm (S : List X) (x : X) (f : (X → Y) → Rat) : PS uY S (Q1 uY x f) = Q1 uY x (PS uY S f) := by
  induction S with
  | nil => rfl
  | cons z S ih => show Q1 uY z (PS uY S (Q1 uY x f)) = Q1 uY x (Q1 uY z (PS uY S f)); rw [ih, Q1_comm]
theorem PS_E {ι : Type} (S : List X) (d : Dist ι) (f : ι → (X → Y) → Rat) (g : X → Y) :
    PS uY S (fun g' => d.E fun i => f i g') g = d.E fun i => PS uY S (f i) g := by
  induction S generalizing g with
  | nil => rfl
  | cons z S ih => exact (E_congr _ fun y => ih _).trans (E_comm _ _ _)
theorem PS_lsum {ι : Type} (S : List X) (l : List ι) (f : ι → (X → Y) → Rat) (g : X → Y) :
    PS uY S (fun g' => lsum l fun i => f i g') g = lsum l fun i => PS uY S (f i) g := by
  induction S generalizing g with
  | nil => rfl
  | cons z S ih => exact (E_congr _ fun y => ih _).trans (E_lsum _ _ _)
theorem PS_lin (hY : Full uY) (y0 : Y) (S : List X) (a b c : Rat) (f h : (X → Y) → Rat) (g : X → Y) :
    PS uY S (fun g' => a + (b * f g' + c * h g')) g = a + (b * PS uY S f g + c * PS uY S h g) := by
  induction S generalizing g with
  | nil => rfl
  | cons z S ih =>
    refine (E_congr _ fun y => ih _).trans ?_
    rw [E_add, E_add, E_const, mass1 hY y0, Rat.one_mul, E_mul_left, E_mul_left]; rfl
theorem PS_mono (S : List X) {f h : (X → Y) → Rat} (H : ∀ g, f g ≤ h g) (g : X → Y) : PS uY S f g ≤ PS uY S h g := by
  induction S generalizing g with
  | nil => exact H g
  | cons z S ih => exact E_mono _ fun y => ih _
theorem PS_nn (S : List X) {f : (X → Y) → Rat} (H : ∀ g, 0 ≤ f g) (g : X → Y) : 0 ≤ PS uY S f g := by
  induction S generalizing g with
  | nil => exact H g
  | cons z S ih => exact E_nonneg _ fun y => ih _

section
variable (hY : Full uY) (hn : zs.Nodup)
include hY hn
theorem mean_PS {S : List X} (hS : ∀ x ∈ S, x ∈ zs) (f : (X → Y) → Rat) : (tabs uY y0 zs).E (PS uY S f) = (tabs uY y0 zs).E f := by
  induction S with
  | nil => rfl
  | cons z S ih =>
    exact (tabs_resample hY y0 hn (hS z List.mem_cons_self) (PS uY S f)).symm.trans (ih fun x hx => hS x (List.mem_cons_of_mem _ hx))
theorem swap_PS {S : List X} (hS : ∀ x ∈ S, x ∈ zs) (F : (X → Y) → (X → Y) → Rat) :
    ((tabs uY y0 zs).E fun g => PS uY S (F g) g) = (tabs uY y0 zs).E fun g => PS uY S (fun g' => F g' g) g := by
  induction S generalizing F with
  | nil => rfl
  | cons z S ih =>
    have a := tabs_swap hY y0 hn (hS z List.mem_cons_self) fun u v => PS uY S (F u) v
    refine Eq.trans a ?_
    rw [E_comm]
    refine Eq.trans (E_congr _ fun y => ih (fun x hx => hS x (List.mem_cons_of_mem _ hx)) fun u v => F (setAt u z y) v) ?_
    rw [E_comm]
    refine E_congr _ fun g => ?_
    refine (PS_E S (unif uY) (fun y g' => F (setAt g' z y) g) g).symm.trans ?_
    exact congrFun (PS_comm S z fun g' => F g' g) g
theorem adj (x : X) (hx : x ∈ zs) (f h : (X → Y) → Rat) :
    ((tabs uY y0 zs).E fun g => Q1 uY x f g * h g) = (tabs uY y0 zs).E fun g => f g * Q1 uY x h g := by
  have a := tabs_swap hY y0 hn hx fun u v => f u * h v
  refine Eq.trans (E_congr _ fun g => ?_) (a.symm.trans (E_congr _ fun g => ?_))
  · exact (E_mul_right _ _ _).symm
  · exact E_mul_left _ _ _
theorem change {S : List X} (hS : ∀ x ∈ S, x ∈ zs) (f : (X → Y) → Rat) :
    ((tabs uY y0 zs).E fun g => PS uY S (fun g' => (f g - f g') * (f g - f g')) g) =
      2 * (tabs uY y0 zs).E (fun g => f g * f g) - 2 * (tabs uY y0 zs).E fun g => f g * PS uY S f g := by
  have a : ∀ g, PS uY S (fun g' => (f g - f g') * (f g - f g')) g =
      f g * f g + (-2 * (f g * PS uY S f g) + PS uY S (fun g' => f g' * f g') g) := fun g => by
    have e : (fun g' => (f g - f g') * (f g - f g')) = fun g' => f g * f g + ((-2 * f g) * f g' + 1 * (f g' * f g')) :=
      funext fun g' => by grind
    rw [e, PS_lin hY y0]; grind
  rw [E_congr _ a, E_add, E_add, E_mul_left, mean_PS hY hn hS]
  grind
theorem step {S : List X} (hS : ∀ x ∈ S, x ∈ zs) {x : X} (hx : x ∈ zs) (f : (X → Y) → Rat) :
    (tabs uY y0 zs).E (fun g => f g * Q1 uY x f g) + (tabs uY y0 zs).E (fun g => f g * PS uY S f g) ≤
      (tabs uY y0 zs).E (fun g => f g * f g) + (tabs uY y0 zs).E fun g => f g * Q1 uY x (PS uY S f) g := by
  have c := change (y0 := y0) hY hn hS fun g => f g - Q1 uY x f g
  have n : 0 ≤ (tabs uY y0 zs).E fun g => PS uY S (fun g' => ((f g - Q1 uY x f g) - (f g' - Q1 uY x f g')) *
      ((f g - Q1 uY x f g) - (f g' - Q1 uY x f g'))) g := E_nonneg _ fun g => PS_nn S (fun _ => fam_sq _) g
  rw [c] at n
  have p : ∀ g, PS uY S (fun g => f g - Q1 uY x f g) g = PS uY S f g - Q1 uY x (PS uY S f) g := fun g => by
    have e : (fun g => f g - Q1 uY x f g) = fun g' => 0 + (1 * f g' + (-1) * Q1 uY x f g') := funext fun g' => by grind
    rw [e, PS_lin hY y0, PS_comm]; grind
  have u1 : (tabs uY y0 zs).E (fun g => (f g - Q1 uY x f g) * (f g - Q1 uY x f g)) = (tabs uY y0 zs).E (fun g => f g * f g) +
      (-2 * (tabs uY y0 zs).E (fun g => f g * Q1 uY x f g) + (tabs uY y0 zs).E fun g => Q1 uY x f g * Q1 uY x f g) := by
    rw [← E_mul_left, ← E_add, ← E_add]; exact E_congr _ fun g => by grind
  have u2 : (tabs uY y0 zs).E (fun g => (f g - Q1 uY x f g) * PS uY S (fun g => f g - Q1 uY x f g) g) =
      (tabs uY y0 zs).E (fun g => f g * PS uY S f g) + (-1 * (tabs uY y0 zs).E (fun g => f g * Q1 uY x (PS uY S f) g) +
        (-1 * (tabs uY y0 zs).E (fun g => Q1 uY x f g * PS uY S f g) +
          (tabs uY y0 zs).E fun g => Q1 uY x f g * Q1 uY x (PS uY S f) g)) := by
    rw [← E_mul_left, ← E_mul_left, ← E_add, ← E_add, ← E_add]; exact E_congr _ fun g => by rw [p]; grind
  rw [u1, u2, adj hY hn x hx f (Q1 uY x f), adj hY hn x hx f (PS uY S f), adj hY hn x hx f (Q1 uY x (PS uY S f)),
    Q1_idem hY y0, Q1_idem hY y0] at n
  grind
theorem es {S : List X} (hS : ∀ x ∈ S, x ∈ zs) (f : (X → Y) → Rat) :
    ((tabs uY y0 zs).E fun g => PS uY S (fun g' => (f g - f g') * (f g - f g')) g) ≤
      lsum S fun x => (tabs uY y0 zs).E fun g => (unif uY).E fun y => (f g - f (setAt g x y)) * (f g - f (setAt g x y)) := by
  induction S with
  | nil =>
    rw [lsum_nil]
    exact le_of_eq' ((E_congr _ (g := fun _ => 0) fun g => by show (f g - f g) * (f g - f g) = 0; grind).trans (E_zero _))
  | cons x S ih =>
    have hS' := fun z hz => hS z (List.mem_cons_of_mem _ hz)
    have hx := hS x List.mem_cons_self
    have i := ih hS'
    have one := change (y0 := y0) hY hn (S := [x]) (fun z hz => by rw [List.mem_singleton.1 hz]; exact hx) f
    have st := step (y0 := y0) hY hn hS' hx f
    rw [change hY hn hS'] at i
    rw [lsum_cons, change hY hn hS]
    have e1 : ((tabs uY y0 zs).E fun g => (unif uY).E fun y => (f g - f (setAt g x y)) * (f g - f (setAt g x y))) =
      2 * (tabs uY y0 zs).E (fun g => f g * f g) - 2 * (tabs uY y0 zs).E fun g => f g * Q1 uY x f g := one
    have e2 : ((tabs uY y0 zs).E fun g => f g * PS uY (x :: S) f g) = (tabs uY y0 zs).E fun g => f g * Q1 uY x (PS uY S f) g := rfl
    rw [e1, e2]
    grind
theorem es_fam {R : Reg X Y} {S : List X} (hS : ∀ x ∈ S, x ∈ zs) (Ψ : Fam R) :
    ((tabs uY R.y0 zs).E fun g => PS uY S (fun g' => R.nrm fun b => Ψ g b - Ψ g' b) g) ≤ lsum S fun x => Dx uY zs x Ψ := by
  have l : ((tabs uY R.y0 zs).E fun g => PS uY S (fun g' => R.nrm fun b => Ψ g b - Ψ g' b) g) =
      lsum R.uB fun b => (tabs uY R.y0 zs).E fun g => PS uY S (fun g' => (Ψ g b - Ψ g' b) * (Ψ g b - Ψ g' b)) g :=
    (E_congr _ fun g => PS_lsum S R.uB (fun b g' => (Ψ g b - Ψ g' b) * (Ψ g b - Ψ g' b)) g).trans (E_lsum _ _ _)
  have r : ∀ x, Dx uY zs x Ψ = lsum R.uB fun b => (tabs uY R.y0 zs).E fun g => (unif uY).E fun y =>
      (Ψ g b - Ψ (setAt g x y) b) * (Ψ g b - Ψ (setAt g x y) b) := fun x =>
    (E_congr _ fun g => E_lsum _ R.uB fun b y => (Ψ g b - Ψ (setAt g x y) b) * (Ψ g b - Ψ (setAt g x y) b)).trans (E_lsum _ _ _)
  rw [l, lsum_congr fun x _ => r x, lsum_comm]
  exact lsum_le fun b _ => es hY hn hS fun g => Ψ g b
end

noncomputable def news : List X → (X → Prop) → List X
  | [], _ => []
  | x :: l, p => if p x then x :: news l fun z => p z ∧ z ≠ x else news l p
theorem news_mem {l : List X} {p : X → Prop} {x : X} (h : x ∈ news l p) : x ∈ l ∧ p x := by
  induction l generalizing p with
  | nil => cases h
  | cons z l ih =>
    unfold news at h
    split at h
    · rcases List.mem_cons.1 h with e | e
      · subst e; exact ⟨List.mem_cons_self, ‹_›⟩
      · exact ⟨List.mem_cons_of_mem _ (ih e).1, (ih e).2.1⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem news_sum (hn : zs.Nodup) {φ : X → Rat} (h0 : ∀ x, 0 ≤ φ x) (l : List X) (p : X → Prop) (hz : ∀ x ∈ l, p x → x ∈ zs) :
    lsum (news l p) φ ≤ lsum zs fun x => if x ∈ l ∧ p x then φ x else 0 := by
  induction l generalizing p with
  | nil => rw [news, lsum_nil]; exact lsum_nonneg fun x _ => by split <;> first | exact h0 x | exact Rat.le_refl
  | cons z l ih =>
    unfold news
    split
    · rename_i c
      rw [lsum_cons, ← lsum_ite_eq hn (hz z List.mem_cons_self c) φ]
      refine Rat.le_trans (Rat.add_le_add_left.2 (ih _ fun x hx a => hz x (List.mem_cons_of_mem _ hx) a.1)) ?_
      rw [← lsum_add]
      refine lsum_le fun x _ => ?_
      by_cases e : z = x
      · subst e
        rw [if_pos rfl, if_neg fun a => a.2.2 rfl, if_pos ⟨List.mem_cons_self, c⟩, Rat.add_zero]; exact Rat.le_refl
      · rw [if_neg e, Rat.zero_add]
        by_cases a : x ∈ l ∧ p x ∧ x ≠ z
        · rw [if_pos a, if_pos ⟨List.mem_cons_of_mem _ a.1, a.2.1⟩]; exact Rat.le_refl
        · rw [if_neg a]; split <;> first | exact h0 x | exact Rat.le_refl
    · refine Rat.le_trans (ih p fun x hx a => hz x (List.mem_cons_of_mem _ hx) a) (lsum_le fun x _ => ?_)
      by_cases a : x ∈ l ∧ p x
      · rw [if_pos a, if_pos ⟨List.mem_cons_of_mem _ a.1, a.2⟩]; exact Rat.le_refl
      · rw [if_neg a]; split <;> first | exact h0 x | exact Rat.le_refl

end Skel.Q.ES
