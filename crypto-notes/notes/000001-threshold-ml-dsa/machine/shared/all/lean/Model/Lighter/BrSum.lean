import Model.Lighter.Model
import Model.Reject.Bridge1
/-! Sums over the outputs of a block. -/
namespace Lighter.Br
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo Sm.prodTo expPow vecE sumVec sumSub
open Sig.Noise (avg)

instance : OfNat Row.Out 0 := ⟨((0, 0), none)⟩
abbrev Ans := Option (Bool × (Nat → Int))
def okA (B : Nat) (o : Ans) : Prop := ∀ j Z, o = some (j, Z) → Supp B Z
def okO (B : Nat) (a : Row.Out) : Prop := In2 a.1 ∧ okA B a.2
def Valid (B m : Nat) (z : Nat → Row.Out) : Prop := Supp m z ∧ ∀ a, a < m → okO B (z a)
def vOf (z : Nat → Row.Out) : Vs := fun a => (z a).1
def bOf (z : Nat → Row.Out) : Pat := fun a => (z a).2.map Prod.fst
abbrev Den := Nat → Bool → Nat → Int → ℝ
noncomputable def Dz (B : Nat) (D : Den) (a : Nat) : Ans → ℝ
  | some (j, Z) => prodTo B fun t => D a j t (Z t)
  | none => 1
noncomputable def iq : ℝ := ((𝐩ₙ : Nat) : ℝ)⁻¹ * ((𝐩ₙ : Nat) : ℝ)⁻¹
noncomputable def AV (m : Nat) (F : Vs → Pat → ℝ) : ℝ := vecE avg2 (0, 0) m fun v => vecE sum3 none m (F v)

theorem ip_pos : (0 : ℝ) < ((𝐩ₙ : Nat) : ℝ)⁻¹ := Noise.inv_pos' (Noise.cast_pos (by decide))
theorem iq_pos : 0 < iq := mul_pos' ip_pos ip_pos
theorem Dz_pos {B : Nat} {D : Den} (h : ∀ a j t z, 0 < D a j t z) (a : Nat) (o : Ans) : 0 < Dz B D a o := by
  match o with
  | none => show (0 : ℝ) < 1; grind
  | some (j, Z) => exact prodTo_pos (fun t _ => h _ _ _ _)

theorem comm_avg (N : Nat) : Comm (fun F : Nat → ℝ => avg N F) := fun β E' h F => by
  simp only [Noise.avg_eq]
  rw [lin_mul_right h, lin_sumTo h]
theorem comm_avg2 : Comm avg2 := BasicAux.comm_bind (comm_avg 𝐩ₙ) (comm_avg 𝐩ₙ) (fun a b => (a, b))
theorem avg2_mono (F G : Nat × Nat → ℝ) (h : ∀ v, In2 v → F v ≤ G v) : avg2 F ≤ avg2 G :=
  Noise.avg_le (fun v hv => Noise.avg_le (fun v' hv' => h (v, v') ⟨hv, hv'⟩))
theorem pos_avg2 : Pos avg2 where
  add F G := by unfold avg2; rw [← Noise.avg_add]; congr 1; funext v; exact Noise.avg_add _ _ _
  smul c F := by unfold avg2; rw [← Noise.avg_mul_left]; congr 1; funext v; exact Noise.avg_mul_left _ _ _
  mono F G h := avg2_mono F G (fun v _ => h v)
theorem avg2_one : avg2 (fun _ => 1) = 1 := by
  unfold avg2; rw [Noise.avg_const (by decide), Noise.avg_const (by decide)]
theorem avg2_eq (g : Nat × Nat → ℝ) : avg2 g = iq * sumTo 𝐩ₙ fun v => sumTo 𝐩ₙ fun v' => g (v, v') := by
  unfold avg2 iq
  simp only [Noise.avg_eq]
  rw [sumTo_mul_right]; grind
theorem pos_sum3 : Pos sum3 where
  add F G := by unfold sum3; grind
  smul c F := by unfold sum3; grind
  mono F G h := by have := h none; have := h (some false); have := h (some true); unfold sum3; grind

theorem lin_AV (m : Nat) : LinExp (fun F : Vs × Pat → ℝ => AV m fun v b => F (v, b)) :=
  ((pos_vecE pos_avg2 (0, 0) m).bind (fun _ => pos_vecE pos_sum3 none m)).toLinExp
theorem AV_mono {m : Nat} {F G : Vs → Pat → ℝ} (h : ∀ v b, (∀ a, a < m → In2 (v a)) → F v b ≤ G v b) : AV m F ≤ AV m G :=
  vecE_mono_supp In2 avg2_mono (0, 0) m (fun v hv _ => (pos_vecE pos_sum3 none m).mono _ _ (fun b => h v b hv))
theorem AV_comm {β : Type} {E : (β → ℝ) → ℝ} (hE : Comm E) (m : Nat) (F : β → Vs → Pat → ℝ) :
    E (fun x => AV m (F x)) = AV m fun v b => E fun x => F x v b := hE _ _ (lin_AV m) (fun x p => F x p.1 p.2)
theorem AV_smul (m : Nat) (c : ℝ) (F : Vs → Pat → ℝ) : AV m (fun v b => c * F v b) = c * AV m F :=
  (lin_AV m).smul c (fun p => F p.1 p.2)
theorem AV_add (m : Nat) (F G : Vs → Pat → ℝ) : AV m (fun v b => F v b + G v b) = AV m F + AV m G :=
  (lin_AV m).add (fun p => F p.1 p.2) (fun p => G p.1 p.2)
theorem AV_one (m : Nat) (w : Nat → Nat × Nat → Option Bool → ℝ) (h : ∀ a v, sum3 (w a v) = 1) :
    AV m (fun v b => prodTo m fun a => w a (v a) (b a)) = 1 := by
  unfold AV
  rw [show (fun v : Vs => vecE sum3 none m fun b => prodTo m fun a => w a (v a) (b a))
    = fun v => prodTo m (fun a => (fun _ _ => (1 : ℝ)) a (v a)) from funext (fun v => by
      rw [vecE_prod pos_sum3.toLinExp none m (fun a => w a (v a))]; exact prodTo_congr (fun a _ => h a _)),
    vecE_prod pos_avg2.toLinExp (0, 0) m (fun _ _ => (1 : ℝ)), avg2_one, prodTo_one]

variable {B : Nat} {D : Den}
theorem jsum (hD : ∀ a j t, HasSum All (D a j t) 1) (a : Nat) (φ : Option Bool → ℝ) (h0 : ∀ β, 0 ≤ φ β) (j : Bool) :
    HasSum (fun o : Ans => ∃ Z, o = some (j, Z) ∧ Supp B Z) (fun o => φ (o.map Prod.fst) * Dz B D a o) (φ (some j)) := by
  have p := (hasSum_prodTo B (S := fun _ => All) (f := fun t => D a j t) (s := fun _ => 1)
    (fun t _ => hD _ _ _)).mul_left (h0 (some j))
  rw [prodTo_one, Semiring.mul_one] at p
  exact (hasSum_bij (T := fun y : Nat → Int => Supp B y ∧ ∀ i, i < B → All (y i)) (fun Z => some (j, Z))
    (fun Z hZ => ⟨Z, rfl, hZ.1⟩) (fun _ _ _ _ e => (Prod.mk.inj (Option.some.inj e)).2)
    (fun o ⟨Z, e, hZ⟩ => ⟨Z, ⟨hZ, fun _ _ => trivial⟩, e.symm⟩)).1 p
theorem osum (hD : ∀ a j t, HasSum All (D a j t) 1) (a : Nat) (φ : Option Bool → ℝ) (h0 : ∀ β, 0 ≤ φ β) :
    HasSum (okA B) (fun o => φ (o.map Prod.fst) * Dz B D a o) (sum3 φ) := by
  have n : HasSum (fun o : Ans => o = none) (fun o => φ (o.map Prod.fst) * Dz B D a o) (φ none) := by
    have := hasSum_single (f := fun o : Ans => φ (o.map Prod.fst) * Dz B D a o) none
      (by show 0 ≤ φ none * 1; have := h0 none; grind)
    rwa [show φ ((none : Ans).map Prod.fst) * Dz B D a none = φ none from Semiring.mul_one _] at this
  have u := n.union (T := fun o => o = none ∨ ∃ Z, o = some (false, Z) ∧ Supp B Z) (jsum hD a φ h0 false)
    (fun o e ⟨Z, e', _⟩ => by rw [e] at e'; cases e') (fun _ => Iff.rfl)
  refine u.union (jsum hD a φ h0 true) (fun o e ⟨Z, e', _⟩ => ?_) (fun o => ⟨fun h => ?_, fun h j Z e => ?_⟩)
  · rcases e with e | ⟨Z', e, _⟩ <;> rw [e] at e' <;> cases e'
  · match o with
    | none => exact Or.inl (Or.inl rfl)
    | some (false, Z) => exact Or.inl (Or.inr ⟨Z, rfl, h _ Z rfl⟩)
    | some (true, Z) => exact Or.inr ⟨Z, rfl, h _ Z rfl⟩
  · rcases h with (h | ⟨Z', h, s⟩) | ⟨Z', h, s⟩ <;> rw [h] at e <;> cases e <;> exact s
theorem sum3_nonneg {φ : Option Bool → ℝ} (h0 : ∀ β, 0 ≤ φ β) : 0 ≤ sum3 φ := pos_sum3.nonneg h0
theorem asum (hD : ∀ a j t, HasSum All (D a j t) 1) (a : Nat) (φ : Nat × Nat → Option Bool → ℝ)
    (h0 : ∀ u β, In2 u → 0 ≤ φ u β) :
    HasSum (okO B) (fun o => iq * (φ o.1 (o.2.map Prod.fst) * Dz B D a o.2)) (avg2 fun u => sum3 (φ u)) := by
  have g : HasSum In2 (fun u => sum3 (φ u)) (sumTo 𝐩ₙ fun v => sumTo 𝐩ₙ fun v' => sum3 (φ (v, v'))) :=
    (hasSum_sigma (S := fun u => u < 𝐩ₙ) (T := fun _ u => u < 𝐩ₙ) (F := fun v v' => sum3 (φ (v, v')))
      (g := fun v => sumTo 𝐩ₙ fun v' => sum3 (φ (v, v')))
      (fun v hv => hasSum_range _ (fun v' hv' => sum3_nonneg (fun β => h0 _ β ⟨hv, hv'⟩)))).2
      (hasSum_range _ (fun v hv => sumTo_nonneg (fun v' hv' => sum3_nonneg (fun β => h0 _ β ⟨hv, hv'⟩))))
  have h := (hasSum_sigma (S := In2) (T := fun _ => okA B)
    (F := fun u o => φ u (o.map Prod.fst) * Dz B D a o) (g := fun u => sum3 (φ u))
    (fun u hu => osum hD a (φ u) (fun β => h0 u β hu))).2 g
  rw [avg2_eq]
  exact h.mul_left (Std.le_of_lt iq_pos)

theorem AV_snoc (m : Nat) (Ψ : Vs → Pat → ℝ) :
    AV (m + 1) Ψ = AV m fun v b => avg2 fun u => sum3 fun β => Ψ (upd v m u) (upd b m β) := by
  unfold AV
  rw [vecE_snoc]
  congr 1; funext v
  rw [← comm_avg2 _ _ (pos_vecE pos_sum3 none m).toLinExp]
  congr 1; funext u
  exact vecE_snoc _ _ _

theorem zsum (hD : ∀ a j t, HasSum All (D a j t) 1) (m : Nat) :
    ∀ Ψ : Vs → Pat → ℝ, (∀ v b, (∀ a, a < m → In2 (v a)) → 0 ≤ Ψ v b) →
      HasSum (Valid B m) (fun z => iq ^ m * (Ψ (vOf z) (bOf z) * prodTo m fun a => Dz B D a (z a).2)) (AV m Ψ) := by
  have i0 := Std.le_of_lt iq_pos
  have D0 : ∀ a o, 0 ≤ Dz B D a o := fun a o => by
    match o with
    | none => show (0 : ℝ) ≤ 1; grind
    | some (j, Z) => exact prodTo_nonneg (fun t _ => (hD _ _ _).nn _ trivial)
  induction m with
  | zero =>
    intro Ψ h
    have e : iq ^ 0 * (Ψ (vOf (fun _ => 0)) (bOf (fun _ => 0)) * prodTo 0 (fun j => Dz B D j ((fun _ => (0 : Row.Out)) j).2))
        = AV 0 Ψ := by
      rw [Semiring.pow_zero, prodTo_zero, Semiring.one_mul, Semiring.mul_one]
      unfold AV; rw [BasicAux.vecE_zero, BasicAux.vecE_zero]; rfl
    rw [← e]
    refine hasSum_supp_zero (P := fun z => ∀ j, j < 0 → okO B (z j)) (fun j hj => by omega) ?_
    rw [Semiring.pow_zero, prodTo_zero, Semiring.one_mul, Semiring.mul_one]
    exact h _ _ (fun i hi => by omega)
  | succ m ih =>
    intro Ψ h
    have hr : ∀ (v : Vs) u, (∀ a, a < m → In2 (v a)) → In2 u → ∀ a, a < m + 1 → In2 (upd v m u a) := fun v u hv hu i hi => by
      by_cases c : i = m
      · rw [c, upd_self]; exact hu
      · rw [upd_ne _ _ c]; exact hv i (by omega)
    let Ψ' : Vs → Pat → ℝ := fun v b => avg2 fun u => sum3 fun β => Ψ (upd v m u) (upd b m β)
    have h' : ∀ v b, (∀ a, a < m → In2 (v a)) → 0 ≤ Ψ' v b := fun v b hv => by
      have := avg2_mono (fun _ => 0) (fun u => sum3 fun β => Ψ (upd v m u) (upd b m β))
        (fun u hu => sum3_nonneg (fun β => h _ _ (hr v u hv hu)))
      rwa [lin_zero pos_avg2.toLinExp] at this
    rw [AV_snoc]
    refine (hasSum_snoc m (P := fun z => ∀ j, j < m + 1 → okO B (z j))).1 ?_
    have key := (hasSum_sigma (S := Valid B m) (T := fun _ => okO B)
      (F := fun z a => (iq ^ m * prodTo m (fun j => Dz B D j (z j).2)) *
        (iq * (Ψ (upd (vOf z) m a.1) (upd (bOf z) m (a.2.map Prod.fst)) * Dz B D m a.2)))
      (g := fun z => iq ^ m * (Ψ' (vOf z) (bOf z) * prodTo m (fun j => Dz B D j (z j).2)))
      (fun z hz => by
        have c0 : 0 ≤ iq ^ m * prodTo m (fun j => Dz B D j (z j).2) :=
          mul_nonneg' (pow_nonneg' i0 m) (prodTo_nonneg (fun j _ => D0 _ _))
        have := (asum (B := B) hD m (fun u β => Ψ (upd (vOf z) m u) (upd (bOf z) m β))
          (fun u β hu => h _ _ (hr _ u (fun i hi => (hz.2 i hi).1) hu))).mul_left c0
        rwa [show iq ^ m * prodTo m (fun j => Dz B D j (z j).2) *
            avg2 (fun u => sum3 fun β => Ψ (upd (vOf z) m u) (upd (bOf z) m β))
          = iq ^ m * (Ψ' (vOf z) (bOf z) * prodTo m (fun j => Dz B D j (z j).2)) from by
            show _ * Ψ' (vOf z) (bOf z) = _; grind] at this)).2 (ih Ψ' h')
    refine key.congr (fun p => ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, fun j hj => ?_⟩, fun ⟨a, b⟩ => ⟨⟨a, fun j hj => ?_⟩, ?_⟩⟩) (fun p _ => ?_)
    · by_cases e : j = m
      · rw [e, upd_self]; exact c
      · rw [upd_ne _ _ e]; exact b j (by omega)
    · have := b j (by omega); rwa [upd_ne _ _ (show j ≠ m by omega)] at this
    · have := b m (by omega); rwa [upd_self] at this
    · have e1 : vOf (upd p.1 m p.2) = upd (vOf p.1) m p.2.1 := funext (fun j => by unfold vOf upd; split <;> rfl)
      have e2 : bOf (upd p.1 m p.2) = upd (bOf p.1) m (p.2.2.map Prod.fst) := funext (fun j => by unfold bOf upd; split <;> rfl)
      show _ = iq ^ (m + 1) * (Ψ (vOf (upd p.1 m p.2)) (bOf (upd p.1 m p.2)) *
        prodTo (m + 1) (fun j => Dz B D j (upd p.1 m p.2 j).2))
      rw [e1, e2, prodTo_succ, upd_self, Semiring.pow_succ,
        prodTo_congr (n := m) (f := fun j => Dz B D j (upd p.1 m p.2 j).2) (g := fun j => Dz B D j (p.1 j).2)
          (fun j hj => by rw [upd_ne _ _ (show j ≠ m by omega)])]
      grind
end Lighter.Br
