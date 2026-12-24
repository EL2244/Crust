import Model.Reject.Assemble0
import Model.Smooth.Pmf
import Model.Sign.CircBridge
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

namespace Br
open Sig.Noise (avg avgVec)

abbrev Out := Nat × Option (Nat → Int)
instance : OfNat Out 0 := ⟨(0, none)⟩

def okO (N B : Nat) (a : Out) : Prop := a.1 < N ∧ ∀ Z, a.2 = some Z → Supp B Z
def Valid (N B m : Nat) (z : Nat → Out) : Prop := Supp m z ∧ ∀ j, j < m → okO N B (z j)
def vOf (z : Nat → Out) : Nat → Nat := fun j => (z j).1
def bOf (z : Nat → Out) : Nat → Bool := fun j => (z j).2.isSome
noncomputable def Dz (B : Nat) (D : Nat → Int → ℝ) (j : Nat) : Option (Nat → Int) → ℝ
  | some Z => prodTo B (fun t => D (B * j + t) (Z t))
  | none => 1

theorem Dz_pos {B : Nat} {D : Nat → Int → ℝ} (h : ∀ i a, 0 < D i a) (j : Nat) (o : Option (Nat → Int)) : 0 < Dz B D j o := by
  cases o with
  | none => show (0 : ℝ) < 1; grind
  | some Z => exact prodTo_pos (fun t _ => h _ _)

theorem lin_sumB (m : Nat) : LinExp (sumB m) := by
  induction m with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ m ih =>
    refine ⟨fun F G => ?_, fun c F => ?_⟩
    · show sumB m _ = sumB m _ + sumB m _
      rw [← ih.add]; congr 1; funext b; grind
    · show sumB m _ = c * sumB m _
      rw [← ih.smul]; congr 1; funext b; grind

theorem sumB_mono (m : Nat) : ∀ F G : (Nat → Bool) → ℝ, (∀ b, F b ≤ G b) → sumB m F ≤ sumB m G := by
  induction m with
  | zero => exact fun F G h => h _
  | succ m ih =>
    intro F G h
    exact ih _ _ (fun b => by have := h (upd b m false); have := h (upd b m true); grind)

theorem sumB_prod (m : Nat) (a r : Nat → ℝ) :
    sumB m (fun b => prodTo m (fun j => if b j then a j else r j)) = prodTo m (fun j => a j + r j) := by
  induction m with
  | zero => show prodTo 0 _ = _; rw [prodTo_zero, prodTo_zero]
  | succ m ih =>
    show sumB m _ = _
    have e : ∀ (b : Nat → Bool) (β : Bool), prodTo (m + 1) (fun j => if upd b m β j then a j else r j)
        = prodTo m (fun j => if b j then a j else r j) * (if β then a m else r m) := fun b β => by
      rw [prodTo_succ]
      congr 1
      · exact prodTo_congr (fun j hj => by unfold upd; rw [if_neg (show j ≠ m by omega)])
      · unfold upd; rw [if_pos rfl]
    rw [show (fun b => prodTo (m + 1) (fun j => if upd b m false j then a j else r j)
        + prodTo (m + 1) (fun j => if upd b m true j then a j else r j))
      = fun b => (a m + r m) * prodTo m (fun j => if b j then a j else r j) from funext (fun b => by
        rw [e, e]; simp only [Bool.false_eq_true, if_false, if_true]; grind), (lin_sumB m).smul, ih, prodTo_succ]
    grind

theorem lin_avgVec (N m : Nat) : LinExp (avgVec (K := ℝ) N m) :=
  ⟨fun F G => Circ.avgVec_add' m F G, fun c F => Noise.avgVec_mul_left c m F⟩

theorem avg_sumB (N m : Nat) (F : Nat → (Nat → Bool) → ℝ) :
    avg N (fun u => sumB m (F u)) = sumB m (fun b => avg N (fun u => F u b)) := by
  simp only [Noise.avg_eq]
  rw [lin_mul_right (lin_sumB m), lin_sumTo (lin_sumB m)]

noncomputable def AV (N m : Nat) (F : (Nat → Nat) → (Nat → Bool) → ℝ) : ℝ := avgVec N m (fun v => sumB m (F v))

theorem lin_AV (N m : Nat) : LinExp (fun F : (Nat → Nat) × (Nat → Bool) → ℝ => AV N m (fun v b => F (v, b))) := by
  refine ⟨fun F G => ?_, fun c F => ?_⟩
  · show AV N m _ = AV N m _ + AV N m _
    unfold AV
    rw [← (lin_avgVec N m).add]; congr 1; funext v; exact (lin_sumB m).add _ _
  · show AV N m _ = c * AV N m _
    unfold AV
    rw [← (lin_avgVec N m).smul]; congr 1; funext v; exact (lin_sumB m).smul _ _

theorem AV_mono {N m : Nat} {F G : (Nat → Nat) → (Nat → Bool) → ℝ} (h : ∀ v b, Noise.InRange N m v → F v b ≤ G v b) :
    AV N m F ≤ AV N m G := Noise.avgVec_le m (fun v hv => sumB_mono m _ _ (fun b => h v b hv))

theorem AV_comm {β : Type} {E : (β → ℝ) → ℝ} (hE : Comm E) (N m : Nat) (F : β → (Nat → Nat) → (Nat → Bool) → ℝ) :
    E (fun x => AV N m (F x)) = AV N m (fun v b => E (fun x => F x v b)) :=
  hE _ _ (lin_AV N m) (fun x p => F x p.1 p.2)

theorem AV_one {N : Nat} (hN : 0 < N) (m : Nat) (a : Nat → Nat → ℝ) :
    AV N m (fun v b => prodTo m (fun j => if b j then a j (v j) else 1 - a j (v j))) = 1 := by
  unfold AV
  rw [show (fun v : Nat → Nat => sumB m (fun b => prodTo m (fun j => if b j then a j (v j) else 1 - a j (v j))))
    = fun _ => 1 from funext (fun v => by
      rw [sumB_prod, prodTo_congr (g := fun _ => 1) (fun j _ => by grind), prodTo_one])]
  exact Noise.avgVec_const hN 1 m

theorem osum {B : Nat} {D : Nat → Int → ℝ} (hD : ∀ i, HasSum All (D i) 1) (j : Nat) (φ : Bool → ℝ) (h0 : ∀ β, 0 ≤ φ β) :
    HasSum (fun o : Option (Nat → Int) => ∀ Z, o = some Z → Supp B Z) (fun o => φ o.isSome * Dz B D j o)
      (φ false + φ true) := by
  have a : HasSum (fun o : Option (Nat → Int) => o = none) (fun o => φ o.isSome * Dz B D j o) (φ false) := by
    have := hasSum_single (f := fun o : Option (Nat → Int) => φ o.isSome * Dz B D j o) none
      (by show 0 ≤ φ false * 1; have := h0 false; grind)
    rwa [show φ (none : Option (Nat → Int)).isSome * Dz B D j none = φ false from Semiring.mul_one _] at this
  have p := (hasSum_prodTo B (S := fun _ => All) (f := fun t => D (B * j + t)) (s := fun _ => 1)
    (fun t _ => hD _)).mul_left (h0 true)
  rw [prodTo_one, Semiring.mul_one] at p
  have b : HasSum (fun o : Option (Nat → Int) => ∃ Z, o = some Z ∧ Supp B Z) (fun o => φ o.isSome * Dz B D j o) (φ true) :=
    (hasSum_bij (T := fun y : Nat → Int => Supp B y ∧ ∀ i, i < B → All (y i)) some
      (fun Z hZ => ⟨Z, rfl, hZ.1⟩) (fun _ _ _ _ e => Option.some.inj e)
      (fun o ⟨Z, e, hZ⟩ => ⟨Z, ⟨hZ, fun _ _ => trivial⟩, e.symm⟩)).1 p
  refine a.union b (fun o e ⟨Z, e', _⟩ => by rw [e] at e'; cases e') (fun o => ?_)
  cases o with
  | none => exact ⟨fun _ => Or.inl rfl, fun _ Z e => by cases e⟩
  | some Z =>
    refine ⟨fun h => Or.inr ⟨Z, rfl, h Z rfl⟩, fun h Z' e => ?_⟩
    rcases h with h | ⟨Z'', e', h⟩
    · cases h
    · cases e; cases e'; exact h

theorem asum {N B : Nat} {D : Nat → Int → ℝ} (hD : ∀ i, HasSum All (D i) 1) (j : Nat) (φ : Nat → Bool → ℝ)
    (h0 : ∀ u β, u < N → 0 ≤ φ u β) :
    HasSum (okO N B) (fun a => (N : ℝ)⁻¹ * (φ a.1 a.2.isSome * Dz B D j a.2)) (avg N (fun u => φ u false + φ u true)) := by
  have i0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := Noise.inv_nonneg' (Noise.cast_nonneg N)
  have h := (hasSum_sigma (S := fun u => u < N) (T := fun _ (o : Option (Nat → Int)) => ∀ Z, o = some Z → Supp B Z)
    (F := fun u o => φ u o.isSome * Dz B D j o) (g := fun u => φ u false + φ u true)
    (fun u hu => osum hD j (φ u) (fun β => h0 u β hu))).2
    (hasSum_range N (fun u hu => by have := h0 u false hu; have := h0 u true hu; grind))
  rw [Noise.avg_eq, CommSemiring.mul_comm]
  exact h.mul_left i0

theorem upd_self {γ : Type} (z : Nat → γ) (m : Nat) (a : γ) : upd z m a m = a := if_pos rfl
theorem upd_ne {γ : Type} (z : Nat → γ) {m j : Nat} (a : γ) (h : j ≠ m) : upd z m a j = z j := if_neg h

theorem zsum {N B : Nat} {D : Nat → Int → ℝ} (hD : ∀ i, HasSum All (D i) 1) (m : Nat) :
    ∀ Ψ : (Nat → Nat) → (Nat → Bool) → ℝ, (∀ v b, Noise.InRange N m v → 0 ≤ Ψ v b) →
      HasSum (Valid N B m) (fun z => (N : ℝ)⁻¹ ^ m * (Ψ (vOf z) (bOf z) * prodTo m (fun j => Dz B D j (z j).2)))
        (AV N m Ψ) := by
  have i0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := Noise.inv_nonneg' (Noise.cast_nonneg N)
  have D0 : ∀ j o, 0 ≤ Dz B D j o := fun j o => by
    cases o with
    | none => show (0 : ℝ) ≤ 1; grind
    | some Z => exact prodTo_nonneg (fun t _ => (hD _).nn _ trivial)
  induction m with
  | zero =>
    intro Ψ h
    have e : (N : ℝ)⁻¹ ^ 0 * (Ψ (vOf (fun _ => 0)) (bOf (fun _ => 0)) * prodTo 0 (fun j => Dz B D j ((fun _ => (0 : Out)) j).2))
        = AV N 0 Ψ := by
      rw [Semiring.pow_zero, prodTo_zero, Semiring.one_mul, Semiring.mul_one]; rfl
    rw [← e]
    refine hasSum_supp_zero (P := fun z => ∀ j, j < 0 → okO N B (z j)) (fun j hj => by omega) ?_
    rw [e]; exact h _ _ (fun i hi => by omega)
  | succ m ih =>
    intro Ψ h
    have hr : ∀ v u, Noise.InRange N m v → u < N → Noise.InRange N (m + 1) (upd v m u) := fun v u hv hu i hi => by
      by_cases c : i = m
      · rw [c, upd_self]; exact hu
      · rw [upd_ne _ _ c]; exact hv i (by omega)
    let Ψ' : (Nat → Nat) → (Nat → Bool) → ℝ := fun v b =>
      avg N (fun u => Ψ (upd v m u) (upd b m false) + Ψ (upd v m u) (upd b m true))
    have h' : ∀ v b, Noise.InRange N m v → 0 ≤ Ψ' v b := fun v b hv => by
      have := Noise.avg_le (N := N) (f := fun _ => (0 : ℝ))
        (g := fun u => Ψ (upd v m u) (upd b m false) + Ψ (upd v m u) (upd b m true)) (fun u hu => by
          have := h _ (upd b m false) (hr v u hv hu); have := h _ (upd b m true) (hr v u hv hu); grind)
      rw [Noise.avg_eq N (fun _ => (0 : ℝ)), sumTo_zero_fun, Semiring.zero_mul] at this
      exact this
    have val : AV N (m + 1) Ψ = AV N m Ψ' := by
      unfold AV
      rw [avgVec_snoc]
      congr 1; funext v
      exact avg_sumB N m (fun u b => Ψ (upd v m u) (upd b m false) + Ψ (upd v m u) (upd b m true))
    rw [val]
    refine (hasSum_snoc m (P := fun z => ∀ j, j < m + 1 → okO N B (z j))).1 ?_
    have key := (hasSum_sigma (S := Valid N B m) (T := fun _ => okO N B)
      (F := fun z a => ((N : ℝ)⁻¹ ^ m * prodTo m (fun j => Dz B D j (z j).2)) *
        ((N : ℝ)⁻¹ * (Ψ (upd (vOf z) m a.1) (upd (bOf z) m a.2.isSome) * Dz B D m a.2)))
      (g := fun z => (N : ℝ)⁻¹ ^ m * (Ψ' (vOf z) (bOf z) * prodTo m (fun j => Dz B D j (z j).2)))
      (fun z hz => by
        have c0 : 0 ≤ (N : ℝ)⁻¹ ^ m * prodTo m (fun j => Dz B D j (z j).2) :=
          mul_nonneg' (pow_nonneg' i0 m) (prodTo_nonneg (fun j _ => D0 _ _))
        have := (asum (B := B) hD m (fun u β => Ψ (upd (vOf z) m u) (upd (bOf z) m β))
          (fun u β hu => h _ _ (hr _ u (fun i hi => (hz.2 i hi).1) hu))).mul_left c0
        rwa [show (N : ℝ)⁻¹ ^ m * prodTo m (fun j => Dz B D j (z j).2) *
            avg N (fun u => Ψ (upd (vOf z) m u) (upd (bOf z) m false) + Ψ (upd (vOf z) m u) (upd (bOf z) m true))
          = (N : ℝ)⁻¹ ^ m * (Ψ' (vOf z) (bOf z) * prodTo m (fun j => Dz B D j (z j).2)) from by
            show _ * Ψ' (vOf z) (bOf z) = _; grind] at this)).2 (ih Ψ' h')
    refine key.congr (fun p => ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, fun j hj => ?_⟩, fun ⟨a, b⟩ => ⟨⟨a, fun j hj => ?_⟩, ?_⟩⟩) (fun p _ => ?_)
    · by_cases e : j = m
      · rw [e, upd_self]; exact c
      · rw [upd_ne _ _ e]; exact b j (by omega)
    · have := b j (by omega); rwa [upd_ne _ _ (show j ≠ m by omega)] at this
    · have := b m (by omega); rwa [upd_self] at this
    · have e1 : vOf (upd p.1 m p.2) = upd (vOf p.1) m p.2.1 := funext (fun j => by unfold vOf upd; split <;> rfl)
      have e2 : bOf (upd p.1 m p.2) = upd (bOf p.1) m p.2.2.isSome := funext (fun j => by unfold bOf upd; split <;> rfl)
      show _ = (N : ℝ)⁻¹ ^ (m + 1) * (Ψ (vOf (upd p.1 m p.2)) (bOf (upd p.1 m p.2)) *
        prodTo (m + 1) (fun j => Dz B D j (upd p.1 m p.2 j).2))
      rw [e1, e2, prodTo_succ, upd_self, Semiring.pow_succ,
        prodTo_congr (n := m) (f := fun j => Dz B D j (upd p.1 m p.2 j).2) (g := fun j => Dz B D j (p.1 j).2)
          (fun j hj => by rw [upd_ne _ _ (show j ≠ m by omega)])]
      grind

def Swap {α : Type} (E : (α → ℝ) → ℝ) : Prop :=
  ∀ (γ : Type) (S : γ → Prop) (F : α → γ → ℝ) (g : α → ℝ), (∀ a, HasSum S (F a) (g a)) →
    HasSum S (fun z => E (fun a => F a z)) (E g)

theorem swap_E1 (h : ℝ) (K : Nat) : Swap (E1 h K) := fun γ S F g hF => by
  have z0 := Noise.inv_pos' (Zg_pos h K)
  have a := (hasSum_sumTo (S := S) (2 * K + 1)
    (F := fun i z => rho 1 (h * (((i : Int) - K : Int) : ℝ)) * F ((i : Int) - K) z)
    (v := fun i => rho 1 (h * (((i : Int) - K : Int) : ℝ)) * g ((i : Int) - K))
    (fun i _ => (hF _).mul_left (Std.le_of_lt (rho_pos _ _)))).mul_right (Std.le_of_lt z0)
  unfold E1 symSum
  simp only [Field.div_eq_mul_inv]
  exact a

theorem Swap.pow {α : Type} {E : (α → ℝ) → ℝ} (h : Swap E) (n : Nat) : Swap (expPow E n) := by
  induction n with
  | zero => intro γ S F g hF; unfold expPow; exact hF []
  | succ n ih =>
    intro γ S F g hF
    unfold expPow
    exact h γ S (fun x z => expPow E n (fun l => F (x :: l) z)) _ (fun x => ih γ S _ _ (fun l => hF _))

theorem swap_EA (h : ℝ) (K n : Nat) : Swap (EA h K n) := fun γ S F g hF => by
  unfold EA vecE
  exact (swap_E1 h K).pow n γ S _ _ (fun l => hF _)

theorem lin_lsum {α γ : Type} {E : (α → ℝ) → ℝ} (h : LinExp E) (l : List γ) (F : α → γ → ℝ) :
    lsum l (fun z => E (fun a => F a z)) = E (fun a => lsum l (F a)) := by
  induction l with
  | nil => exact (lin_zero h).symm
  | cons z l ih => rw [lsum_cons, ih, ← h.add]; rfl

theorem sumLe_mean {α γ : Type} {E : (α → ℝ) → ℝ} (h : Mean E) {S : γ → Prop} {F : α → γ → ℝ} {B : ℝ}
    (hF : ∀ a, SumLe S (F a) B) : SumLe S (fun z => E (fun a => F a z)) B := fun l hl hm => by
  rw [lin_lsum h.toLinExp, ← h.const B]
  exact h.mono _ _ (fun a => hF a l hl hm)

theorem EA_pos (h : ℝ) (K n : Nat) {F : (Nat → Int) → ℝ} (hF : ∀ k, 0 < F k) : 0 < EA h K n F := by
  have a := (EA_hasSum h K n (F := F) (fun k _ => Std.le_of_lt (hF k))).term_le (a := fun _ => 0)
    ⟨fun _ _ => rfl, fun _ => Nat.zero_le _⟩
  have b := mul_pos' (prodTo_pos (n := n) (f := fun i => rho 1 (h * (((fun _ => 0 : Nat → Int) i : Int) : ℝ)) / Zg h K)
    (fun i _ => kn_div_pos (rho_pos _ _) (Zg_pos h K))) (hF (fun _ => 0))
  exact Std.lt_of_lt_of_le b a

theorem Dz_flat {B : Nat} (hB : 0 < B) (m : Nat) (D : Nat → Int → ℝ) (z : Nat → Out) :
    prodTo m (fun j => Dz B D j (z j).2) = prodTo (m * B) (fun i =>
      match (z (i / B)).2 with
      | some Z => D i (Z (i % B))
      | none => 1) := by
  rw [prodTo_mul_index]
  refine prodTo_congr (fun j _ => ?_)
  have e : ∀ t, t < B → (B * j + t) / B = j ∧ (B * j + t) % B = t := fun t ht =>
    ⟨by rw [Nat.mul_add_div hB, Nat.div_eq_of_lt ht]; rfl, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]⟩
  cases ho : (z j).2 with
  | none => rw [prodTo_congr (g := fun _ => 1) (fun t ht => by rw [(e t ht).1, ho]), prodTo_one]; rfl
  | some Z => exact prodTo_congr (fun t ht => by rw [(e t ht).1, ho, (e t ht).2])

end Br
end Rej
