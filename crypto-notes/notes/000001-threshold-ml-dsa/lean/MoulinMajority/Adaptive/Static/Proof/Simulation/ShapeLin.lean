-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.ShapeLin`.
import MoulinMajority.Adaptive.Static.Proof.AlgSpread
import MoulinMajority.Adaptive.Static.Proof.ResharingField
import MoulinMajority.Adaptive.Static.Proof.Simulation.ShapeDigest
open Common Shared.Gauss Moulin Moulin.Engine MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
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
theorem Half.slot {f : OutputShares → ℕ → Fp} (h : ∀ c, Half Prod.fst (f · c)) (b k : ℕ) : Half Prod.fst fun o => MoulinMajority.Adaptive.slot (f o) b k := by
  simp only [MoulinMajority.Adaptive.slot, ntt, smul_eq_mul]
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
theorem Lin.symbols (f e : ℕ) (h : Lin L) : Lin fun o => codeword f (L o) e := h.comp (symbolsL f e)
theorem Lin.fitSum (n : ℕ × ℕ) (r : KP × ResharingField.Kq) (h : Lin L) : Lin fun o => ResharingField.fitSum n r (L o) := h.comp (ResharingField.fitSumL n r)

theorem lin_moved : Lin movedValues := .of fun k => ⟨(Lin.cat (1280, 0) (.name .key) (.name .tieMask)).fst k, .snd _ _⟩
theorem lin_rowsOn (W : Weights) (h : Lin L) : Lin fun o => rowsOn W (L o) :=
  Lin.cut (21, 21) (L := fun o l => ∑ k, (((W (.ofNat 21 l) k).val : ℤ) - 128) • L o k + L o (1280 + l))
    ⟨fun x y => funext fun l => by simp only [h.1, Pi.add_apply, smul_add, sum_add_distrib]; abel,
      fun c x => funext fun l => by simp only [h.2, Pi.smul_apply, smul_add, smul_sum, smul_comm c]⟩
theorem lin_keyMore (W : Weights) : Lin (keyMore W) := .cat _ (.name _) (lin_rowsOn W lin_moved)
theorem lin_tzPoints (A : Mat) : Lin (publicVectorShares A) := .ofP fun k => .nth (fun _ =>
  ((Half.sum _ fun _ => .ringMul _ (fun _ => .fst _ _) _ _).add (.fst _ _)).add (.mul _ (.fst _ _))) k
theorem half_imageOf (A : Mat) {f : OutputShares → ℕ → Fq} (h : ∀ k, Half Prod.snd (f · k)) (c : Fin (6 * 256)) :
    Half Prod.snd fun o => imageOf A (f o) c := (Half.sum _ fun _ => .ringMul _ (fun _ => h _) _ _).add (h _)
theorem lin_signW (A : Mat) (ts : List ℕ) : Lin (signW A ts) :=
  .ofQ fun k => .byTry _ _ (fun _ k => .nth (half_imageOf A fun _ => .snd _ _) k) k
theorem half_gvPoint (t : Task G) (d : ℕ → Fp) (c : Chal) (τ : ℕ) : Half Prod.fst (testShare t d c τ) :=
  ((Half.sum _ fun _ => .mul _ ((Half.fst _ _).add (.sum _ fun _ => .mul _ (.slot (fun _ => .fst _ _) _ _)))).add
    (.sum _ fun _ => .mul _ (.fst _ _))).add (.fst _ _)
theorem lin_gvPoints (t : Task G) (d : ℕ → Fp) (c : ℕ → Option Chal) (live : List ℕ) : Lin (gvPoints t d c live) :=
  .ofP fun k => .byTry _ _ (fun _ _ => half_gvPoint ..) k
theorem lin_accPoints (t : Task G) (live : List ℕ) (gv : ℕ → Option Fp) : Lin (accPoints t live gv) :=
  .ofP fun k => .byTry _ _ (fun _ _ => .sum _ fun _ => .fst _ _) k
theorem half_signZ (c : ℕ → Option Chal) (τ : ℕ) (k : Fin (5 * 256)) : Half Prod.snd fun o => signZ c o τ k :=
  (Half.snd _ _).add (.ringMul _ (fun _ => .snd _ _) _ _)
theorem lin_handHeld (t : Task G) (i : Party G) : Lin (handHeld t i) := by
  unfold handHeld; split_ifs
  exacts [.cat _ (.name _) (.name _), .name _]
end MoulinMajority.Adaptive
