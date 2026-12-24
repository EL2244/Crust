import Faest.QProof.IcmO2H
/-! Two runs of one program, side by side. -/
namespace Faest.QI.Avg
open Prog hiding pure bind
open H3
variable {κ n d : Nat} {σ Ω : Type}

def ip (ψ φ : QState d) : Rat := lsum (List.finRange d) fun w => ψ w * φ w
def comb (a : Rat) (ψ : QState d) (b : Rat) (φ : QState d) : QState d := fun w => a * ψ w + b * φ w
def Lin (g : QState d → QState d) : Prop := ∀ a ψ b φ, g (comb a ψ b φ) = comb a (g ψ) b (g φ)

structure Sp (g g' : QState d → QState d) : Prop where
  l : Lin g
  r : Lin g'
  short : ∀ ψ, qnorm (g ψ) + qnorm (g' ψ) ≤ qnorm ψ

/-- Programs whose classical calls have been answered. -/
inductive Tr (σ : Type) (κ n d : Nat) : Type where
  | leaf (a : Bool)
  | unif (j : Nat) (k : Fin (j + 1) → Tr σ κ n d)
  | split (g g' : QState d → QState d) (h : Sp g g') (k k' : Tr σ κ n d)
  | sup (s : σ) (u : SuperQ κ n d) (k : Tr σ κ n d)
  | mark (s : σ) (c : CipherQ κ n) (k : Tr σ κ n d)

abbrev Stop (σ : Type) (κ n : Nat) := σ → CipherQ κ n → Prop
abbrev End (d : Nat) := Option Bool → QState d → QState d → Rat

open Classical in
noncomputable def run2 (A B : Orc σ κ n) (St : Stop σ κ n) (T : End d) : Tr σ κ n d → QState d → QState d → Rat
  | .leaf a, ψ, φ => T (some a) ψ φ
  | .unif _ k, ψ, φ => avg fun i => run2 A B St T (k i) ψ φ
  | .split g g' _ k k', ψ, φ => run2 A B St T k (g ψ) (g φ) + run2 A B St T k' (g' ψ) (g' φ)
  | .sup s u k, ψ, φ => run2 A B St T k (sup u (A s) ψ) (sup u (B s) φ)
  | .mark s c k, ψ, φ => if St s c then T none ψ φ else run2 A B St T k ψ φ

def QB : Tr σ κ n d → Nat → Prop
  | .leaf _, _ => True
  | .unif _ k, q => ∀ i, QB (k i) q
  | .split _ _ _ k k', q => QB k q ∧ QB k' q
  | .sup _ _ k, q => ∃ q', q = q' + 1 ∧ QB k q'
  | .mark _ _ k, q => QB k q

def CB : Tr σ κ n d → Nat → Prop
  | .leaf _, _ => True
  | .unif _ k, q => ∀ i, CB (k i) q
  | .split _ _ _ k k', q => CB k q ∧ CB k' q
  | .sup _ _ k, q => CB k q
  | .mark _ _ k, q => ∃ q', q = q' + 1 ∧ CB k q'

variable {A B : Orc σ κ n} {St : Stop σ κ n}

theorem add2 {a b c e : Rat} (h : a ≤ b) (k : c ≤ e) : a + c ≤ b + e := by grind

theorem run2_mono {T T' : End d} (h : ∀ a ψ φ, T a ψ φ ≤ T' a ψ φ) (t : Tr σ κ n d) (ψ φ) :
    run2 A B St T t ψ φ ≤ run2 A B St T' t ψ φ := by
  induction t generalizing ψ φ with
  | leaf a => exact h ..
  | unif j k ih => exact avg_mono fun i => ih i ..
  | split g g' _ k k' ih ih' => exact add2 (ih ..) (ih' ..)
  | sup s u k ih => exact ih ..
  | mark s c k ih => simp only [run2]; split; exact h ..; exact ih ..

theorem run2_lin (x y : Rat) (T T' : End d) (t : Tr σ κ n d) (ψ φ) :
    run2 A B St (fun a ψ φ => x * T a ψ φ + y * T' a ψ φ) t ψ φ = x * run2 A B St T t ψ φ + y * run2 A B St T' t ψ φ := by
  induction t generalizing ψ φ with
  | leaf a => rfl
  | unif j k ih => simp only [run2, ih, avg_add, avg_mul_left]
  | split g g' _ k k' ih ih' => simp only [run2, ih, ih']; grind
  | sup s u k ih => exact ih ..
  | mark s c k ih => simp only [run2]; split; rfl; exact ih ..

theorem run2_nonneg {T : End d} (h : ∀ a ψ φ, 0 ≤ T a ψ φ) (t : Tr σ κ n d) (ψ φ) : 0 ≤ run2 A B St T t ψ φ := by
  have h1 := run2_mono (A := A) (B := B) (St := St) (T := fun a ψ φ => 0 * T a ψ φ + 0 * T a ψ φ) (T' := T)
    (fun a ψ φ => by have := h a ψ φ; grind) t ψ φ
  rw [run2_lin] at h1; grind

noncomputable def run1 (A : Orc σ κ n) (St : Stop σ κ n) (T : Option Bool → QState d → Rat) (t : Tr σ κ n d)
    (ψ : QState d) : Rat := run2 A A St (fun a ψ _ => T a ψ) t ψ ψ

theorem run2_fst' {B'} (T : Option Bool → QState d → Rat) (t : Tr σ κ n d) (ψ φ φ') :
    run2 A B St (fun a ψ _ => T a ψ) t ψ φ = run2 A B' St (fun a ψ _ => T a ψ) t ψ φ' := by
  induction t generalizing ψ φ φ' with
  | leaf a => rfl
  | unif j k ih => exact avg_congr fun i => ih i ..
  | split g g' _ k k' ih ih' => simp only [run2]; rw [ih, ih']
  | sup s u k ih => exact ih ..
  | mark s c k ih => simp only [run2]; split; rfl; exact ih ..
theorem run2_fst (T : Option Bool → QState d → Rat) (t : Tr σ κ n d) (ψ φ) :
    run2 A B St (fun a ψ _ => T a ψ) t ψ φ = run1 A St T t ψ := run2_fst' ..

theorem run2_snd (T : Option Bool → QState d → Rat) (t : Tr σ κ n d) (ψ φ) :
    run2 A B St (fun a _ φ => T a φ) t ψ φ = run1 B St T t φ := by
  unfold run1
  induction t generalizing ψ φ with
  | leaf a => rfl
  | unif j k ih => exact avg_congr fun i => ih i ..
  | split g g' _ k k' ih ih' => simp only [run2]; rw [ih, ih']
  | sup s u k ih => exact ih ..
  | mark s c k ih => simp only [run2]; split; rfl; exact ih ..

theorem run2_diag (T : End d) (t : Tr σ κ n d) (ψ) : run2 A A St T t ψ ψ = run1 A St (fun a ψ => T a ψ ψ) t ψ := by
  unfold run1
  induction t generalizing ψ with
  | leaf a => rfl
  | unif j k ih => exact avg_congr fun i => ih i ..
  | split g g' _ k k' ih ih' => simp only [run2]; rw [ih, ih']
  | sup s u k ih => exact ih ..
  | mark s c k ih => simp only [run2]; split; rfl; exact ih ..

theorem run1_norm (t : Tr σ κ n d) (ψ) : run1 A St (fun _ ψ => qnorm ψ) t ψ ≤ qnorm ψ := by
  unfold run1
  induction t generalizing ψ with
  | leaf a => exact Rat.le_refl
  | unif j k ih => exact avg_le fun i => ih i ..
  | split g g' h k k' ih ih' => exact Rat.le_trans (add2 (ih ..) (ih' ..)) (h.short ψ)
  | sup s u k ih => have := ih (sup u (A s) ψ); rwa [qn_sup] at this
  | mark s c k ih => simp only [run2]; split; exact Rat.le_refl; exact ih ..

/-! ### The bilinear form -/

theorem qn_ip (ψ : QState d) : qnorm ψ = ip ψ ψ := qn_eq ψ
theorem ip_comb (χ a ψ b φ) : ip (d := d) χ (comb a ψ b φ) = a * ip χ ψ + b * ip χ φ := by
  simp only [ip, comb, ← lsum_mul_left, ← lsum_add]; exact lsum_congr fun w _ => by grind
theorem qn_comb (a ψ b φ) : qnorm (d := d) (comb a ψ b φ) = a * a * qnorm ψ + 2 * a * b * ip ψ φ + b * b * qnorm φ := by
  simp only [qn_eq, ip, comb, ← lsum_mul_left, ← lsum_add]; exact lsum_congr fun w _ => by grind
theorem lin_sup (u : SuperQ κ n d) (g) : Lin (sup u g) := fun _ _ _ _ => rfl

def Sgn (f : Option Bool → Rat) : Prop := ∀ a, -1 ≤ f a ∧ f a ≤ 1
abbrev never : Stop σ κ n := fun _ _ => False

noncomputable def form (f : Option Bool → Rat) (A B : Orc σ κ n) (t : Tr σ κ n d) (ψ φ : QState d) : Rat :=
  run2 A B never (fun a ψ φ => f a * ip ψ φ) t ψ φ

variable {f : Option Bool → Rat}
theorem form_comb (t : Tr σ κ n d) (χ a ψ b φ) :
    form f A B t χ (comb a ψ b φ) = a * form f A B t χ ψ + b * form f A B t χ φ := by
  unfold form
  induction t generalizing χ ψ φ with
  | leaf a => simp only [run2, ip_comb]; grind
  | unif j k ih => simp only [run2, ih, avg_add, avg_mul_left]
  | split g g' h k k' ih ih' => simp only [run2, h.l _ _ _ _, h.r _ _ _ _, ih, ih']; grind
  | sup s u k ih => simp only [run2, lin_sup u _ _ _ _ _, ih]
  | mark s c k ih => simp only [run2, never, ite_false, ih]

theorem form_le (hf : Sgn f) (t : Tr σ κ n d) (ψ φ) : 2 * form f A B t ψ φ ≤ qnorm ψ + qnorm φ := by
  have h := run2_mono (A := A) (B := B) (St := never) (T := fun a ψ φ => f a * ip ψ φ)
    (T' := fun _ ψ φ => (1 / 2) * qnorm ψ + (1 / 2) * qnorm φ) (fun a ψ φ => by
      have h1 := qn_nonneg (comb 1 ψ 1 φ)
      have h2 := qn_nonneg (comb 1 ψ (-1) φ)
      rw [qn_comb] at h1 h2
      have h3 := Rat.mul_nonneg h1 (show 0 ≤ 1 - f a by have := (hf a).2; grind)
      have h4 := Rat.mul_nonneg h2 (show 0 ≤ 1 + f a by have := (hf a).1; grind)
      grind) t ψ φ
  rw [run2_lin (1 / 2) (1 / 2) (fun _ ψ _ => qnorm ψ) (fun _ _ φ => qnorm φ), run2_fst, run2_snd] at h
  have h1 := run1_norm (A := A) (St := never) t ψ
  have h2 := run1_norm (A := B) (St := never) t φ
  unfold form; grind

def unit (i : Fin d) : QState d := fun w => if w = i then 1 else 0

theorem riesz {Λ : QState d → Rat} (h : ∀ a ψ b φ, Λ (comb a ψ b φ) = a * Λ ψ + b * Λ φ) (φ : QState d) :
    Λ φ = ip (fun i => Λ (unit i)) φ := by
  have k (l : List (Fin d)) : Λ (fun w => lsum l fun i => φ i * unit i w) = lsum l fun i => Λ (unit i) * φ i := by
    induction l with
    | nil =>
      have := h 0 φ 0 φ
      have e : comb 0 φ 0 φ = fun _ => 0 := by funext w; simp only [comb]; grind
      rw [e] at this
      show Λ (fun _ => 0) = 0
      grind
    | cons i l ih =>
      have := h (φ i) (unit i) 1 fun w => lsum l fun i => φ i * unit i w
      rw [ih] at this
      simp only [lsum_cons]
      have e : (fun w => φ i * unit i w + lsum l fun i => φ i * unit i w) =
          comb (φ i) (unit i) 1 fun w => lsum l fun i => φ i * unit i w := by funext w; simp only [comb]; grind
      rw [e, this]; grind
  rw [ip, ← k]
  congr 1; funext w
  have := lsum_ite_eq (List.nodup_finRange d) w φ
  rw [ite_eq_left (List.mem_finRange w)] at this
  rw [← this]
  exact lsum_congr fun i _ => by simp only [unit]; split <;> grind

/-- The vector that represents `form f A A t χ`. -/
noncomputable def rho (f : Option Bool → Rat) (A : Orc σ κ n) (t : Tr σ κ n d) (χ : QState d) : QState d :=
  fun i => form f A A t χ (unit i)
theorem form_rho (t : Tr σ κ n d) (χ φ) : form f A A t χ φ = ip (rho f A t χ) φ := riesz (form_comb t χ) φ
theorem rho_short (hf : Sgn f) (t : Tr σ κ n d) (χ) : qnorm (rho f A t χ) ≤ qnorm χ := by
  have := form_le (A := A) (B := A) hf t χ (rho f A t χ)
  rw [form_rho, ← qn_ip] at this; grind

end Faest.QI.Avg
