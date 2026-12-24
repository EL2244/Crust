-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.AlgLin`.
import MoulinMajority.Proof.AlgVals
import MoulinHelped.Model.MacField
import MoulinHelped.Adaptive.Static.Model.Online
open Common Moulin Moulin.Engine MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {S : Type} [CommRing S] {π : Twin → S} {φ ψ : OutputShares → S}

def Half (π : Twin → S) (φ : OutputShares → S) : Prop := (∀ x y, φ (x + y) = φ x + φ y) ∧ ∀ (c : Twin) x, φ (c • x) = π c * φ x
theorem Half.zero : Half π fun _ => 0 := ⟨fun _ _ => (add_zero _).symm, fun _ _ => (mul_zero _).symm⟩
theorem Half.add (h : Half π φ) (h' : Half π ψ) : Half π fun o => φ o + ψ o :=
  ⟨fun x y => by simp only [h.1, h'.1]; ring, fun c x => by simp only [h.2, h'.2]; ring⟩
theorem Half.mul (a : S) (h : Half π φ) : Half π fun o => a * φ o :=
  ⟨fun x y => by simp only [h.1]; ring, fun c x => by simp only [h.2]; ring⟩
theorem Half.sum {ι : Type} (s : Finset ι) {f : ι → OutputShares → S} (h : ∀ i, Half π (f i)) : Half π fun o => ∑ i ∈ s, f i o :=
  ⟨fun x y => by simp only [(h _).1, sum_add_distrib], fun c x => by simp only [(h _).2, mul_sum]⟩
theorem Half.ite (p : Prop) {_ : Decidable p} (h : Half π φ) (h' : Half π ψ) : Half π fun o => if p then φ o else ψ o := by
  split_ifs <;> assumption
theorem Half.nth {n : ℕ} {f : OutputShares → Fin n → S} (h : ∀ c, Half π (f · c)) (k : ℕ) : Half π fun o => Engine.nth (f o) k := by
  unfold Engine.nth; split_ifs
  exacts [h _, .zero]
theorem Half.byTry (l : List ℕ) (n : ℕ) {f : OutputShares → ℕ → ℕ → S} (h : ∀ τ k, Half π (f · τ k)) (k : ℕ) :
    Half π fun o => byAttempt l n (f o) k := by
  unfold byAttempt; cases l[k / n]?
  exacts [.zero, h _ _]
theorem Half.ringMul {n : ℕ} (a : Fin 256 → S) {f : OutputShares → Vec n S} (h : ∀ c, Half π (f · c)) (j : Fin n) (k : Fin 256) :
    Half π fun o => Common.ringMul a (f o) j k := .sum _ fun _ => .mul _ (h _)
theorem Half.fst (x : Output) (k : ℕ) : Half Prod.fst fun o => (o x k).1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem Half.snd (x : Output) (k : ℕ) : Half Prod.snd fun o => (o x k).2 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem Half.slot {f : OutputShares → ℕ → Fp} (h : ∀ c, Half Prod.fst (f · c)) (b k : ℕ) : Half Prod.fst fun o => MoulinHelped.Adaptive.slot (f o) b k := by
  simp only [MoulinHelped.Adaptive.slot, ntt, smul_eq_mul]
  exact .sum _ fun _ => .mul _ (h _)

abbrev Lin (L : OutputShares → Vals) : Prop := IsLinearMap Twin L
variable {L L' : OutputShares → Vals}
theorem Lin.of (h : ∀ k, Half Prod.fst (fun o => (L o k).1) ∧ Half Prod.snd fun o => (L o k).2) : Lin L :=
  ⟨fun x y => funext fun k => Prod.ext ((h k).1.1 x y) ((h k).2.1 x y),
    fun c x => funext fun k => Prod.ext ((h k).1.2 c x) ((h k).2.2 c x)⟩
theorem Lin.fst (h : Lin L) (k : ℕ) : Half Prod.fst fun o => (L o k).1 :=
  ⟨fun x y => by simp only [h.1]; rfl, fun c x => by simp only [h.2]; rfl⟩
theorem Lin.snd (h : Lin L) (k : ℕ) : Half Prod.snd fun o => (L o k).2 :=
  ⟨fun x y => by simp only [h.1]; rfl, fun c x => by simp only [h.2]; rfl⟩
theorem Lin.ofP {f : OutputShares → ℕ → Fp} (h : ∀ k, Half Prod.fst (f · k)) : Lin fun o => MoulinMajority.ofP (f o) := .of fun k => ⟨h k, .zero⟩
theorem Lin.ofQ {f : OutputShares → ℕ → Fq} (h : ∀ k, Half Prod.snd (f · k)) : Lin fun o => MoulinMajority.ofQ (f o) := .of fun k => ⟨.zero, h k⟩
theorem Lin.zero : Lin 0 := ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩
theorem Lin.name (x : Output) : Lin (· x) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem Lin.comp (M : Vals →ₗ[Twin] Vals) (h : Lin L) : Lin fun o => M (L o) :=
  ⟨fun x y => by rw [h.1, map_add], fun c x => by rw [h.2, map_smul]⟩
theorem Lin.sub (h : Lin L) (h' : Lin L') : Lin fun o => L o - L' o :=
  ⟨fun x y => by rw [h.1, h'.1]; abel, fun c x => by rw [h.2, h'.2, smul_sub]⟩
theorem Lin.cut (n : ℕ × ℕ) (h : Lin L) : Lin fun o => MoulinMajority.cut n (L o) := h.comp (cutL n)
theorem Lin.cat (n : ℕ × ℕ) (h : Lin L) (h' : Lin L') : Lin fun o => MoulinMajority.cat n (L o) (L' o) :=
  ⟨fun x y => by rw [h.1, h'.1, cat_add], fun c x => by rw [h.2, h'.2, cat_smul]⟩
theorem Lin.fitSum (n : ℕ × ℕ) (r : Kp × Kq) (h : Lin L) : Lin fun o => MoulinMajority.fitSum n r (L o) := h.comp (fitSumL n r)

theorem lin_moved : Lin movedValues := .of fun k => ⟨(Lin.cat (1280, 0) (.name .key) (.name .tieMask)).fst k, .snd _ _⟩
theorem half_imageOf (A : Mat) {f : OutputShares → ℕ → Fq} (h : ∀ k, Half Prod.snd (f · k)) (c : Fin (6 * 256)) :
    Half Prod.snd fun o => imageOf A (f o) c := (Half.sum _ fun _ => .ringMul _ (fun _ => h _) _ _).add (h _)
theorem half_gvPoint (t : Task G) (d : ℕ → Fp) (c : Shared.Gauss.Chal) (τ : ℕ) : Half Prod.fst (testShare t d c τ) :=
  ((Half.sum _ fun _ => .mul _ ((Half.fst _ _).add (.sum _ fun _ => .mul _ (.slot (fun _ => .fst _ _) _ _)))).add
    (.sum _ fun _ => .mul _ (.fst _ _))).add (.fst _ _)

theorem Half.minus (h : Half π φ) (h' : Half π ψ) : Half π fun o => φ o - ψ o :=
  ⟨fun x y => by simp only [h.1, h'.1]; ring, fun c x => by simp only [h.2, h'.2]; ring⟩
theorem Half.times (h : Half π φ) (a : S) : Half π fun o => φ o * a :=
  ⟨fun x y => by simp only [h.1]; ring, fun c x => by simp only [h.2]; ring⟩
theorem Half.at_zero (h : Half π φ) : φ 0 = 0 := by have := h.1 0 0; rw [add_zero] at this; exact left_eq_add.1 this
theorem Lin.plus (h : Lin L) (h' : Lin L') : Lin fun o => L o + L' o :=
  ⟨fun x y => by rw [h.1, h'.1]; abel, fun c x => by rw [h.2, h'.2, smul_add]⟩
theorem Lin.times (c : Twin) (h : Lin L) : Lin fun o => c • L o :=
  ⟨fun a b => by rw [h.map_add, smul_add], fun z a => by rw [h.map_smul, smul_comm]⟩
theorem Lin.skip (n : ℕ × ℕ) (h : Lin L) : Lin fun o => MoulinMajority.skip n (L o) := h.comp (skipL n)
theorem Lin.zero' : Lin fun _ => 0 := Lin.zero

def up : Twin →+* Kp × Kq := (algebraMap Fp Kp).prodMap (algebraMap Fq Kq)
theorem up_mul (c : Twin) (x : Kp × Kq) : up c * x = (c.1 • x.1, c.2 • x.2) :=
  Prod.ext (Algebra.smul_def c.1 x.1).symm (Algebra.smul_def c.2 x.2).symm
theorem wide_smul' (c : Twin) (v : Vals) : wide (c • v) = up c * wide v := by rw [wide_smul, up_mul]
theorem narrow_up (c : Twin) (x : Kp × Kq) : narrow (up c * x) = c • narrow x := by rw [up_mul, narrow_smul]
theorem narrow_sub (x y : Kp × Kq) : narrow (x - y) = narrow x - narrow y := narrowAdd.map_sub x y
theorem Lin.wide (h : Lin L) : Half up fun o => MoulinMajority.wide (L o) :=
  ⟨fun x y => by simp only [h.1, wide_add], fun c x => by simp only [h.2, wide_smul']⟩
theorem Lin.element (h : Lin L) (k : ℕ) : Half up fun o => MoulinHelped.Adaptive.element (L o) k := (h.skip _).wide
theorem Lin.narrow {φ : OutputShares → Kp × Kq} (h : Half up φ) : Lin fun o => MoulinMajority.narrow (φ o) :=
  ⟨fun x y => by simp only [h.1, narrow_add], fun c x => by simp only [h.2, narrow_up]⟩
theorem byCoef_add (n : ℕ × ℕ) (x y : ℕ → Kp × Kq) : byCoef n (fun e => x e + y e) = byCoef n x + byCoef n y := by
  unfold byCoef; rw [← cutL_apply, ← cutL_apply, ← cutL_apply, ← map_add]
  refine congrArg _ (funext fun k => ?_)
  simp only [Prod.fst_add, Prod.snd_add, map_add, nth_eq, Pi.add_apply]; ext <;> split_ifs <;> simp
theorem byCoef_up (n : ℕ × ℕ) (c : Twin) (x : ℕ → Kp × Kq) : byCoef n (fun e => up c * x e) = c • byCoef n x := by
  unfold byCoef; rw [← cutL_apply, ← cutL_apply, ← map_smul]
  refine congrArg _ (funext fun k => ?_)
  simp only [up_mul, map_smul, nth_eq, Pi.smul_apply]; ext <;> split_ifs <;> simp
theorem byCoef_zero (n : ℕ × ℕ) : byCoef n (fun _ => 0) = 0 := by
  have := byCoef_add n (fun _ => 0) fun _ => 0
  simp only [add_zero] at this; exact left_eq_add.1 this
theorem byCoef_sub (n : ℕ × ℕ) (x y : ℕ → Kp × Kq) : byCoef n (fun e => x e - y e) = byCoef n x - byCoef n y :=
  eq_sub_of_add_eq (by rw [← byCoef_add]; simp only [sub_add_cancel])
theorem Lin.byCoef (n : ℕ × ℕ) {x : OutputShares → ℕ → Kp × Kq} (h : ∀ e, Half up (x · e)) : Lin fun o => MoulinHelped.Adaptive.byCoef n (x o) :=
  ⟨fun a b => by rw [← byCoef_add]; exact congrArg _ (funext fun e => (h e).1 a b),
    fun c a => by rw [← byCoef_up]; exact congrArg _ (funext fun e => (h e).2 c a)⟩
end MoulinHelped.Adaptive
