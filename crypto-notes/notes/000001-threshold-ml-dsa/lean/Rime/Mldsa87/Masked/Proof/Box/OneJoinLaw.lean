import Rime.Mldsa87.Masked.Proof.Box.OneJoinPlain
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Join
open Classical Function Shared.Games Common
open Rime.Mldsa87.MaskedForm.Constants (Table)
open Rime.Mldsa87.Constants (onCoset wide centre)
open Rime.Constants (coin)
open scoped ENNReal
variable {α β γ : Type}
theorem mean_each_succ {n : ℕ} (p : Fin (n + 1) → PMF α) (h : (Fin (n + 1) → α) → ℝ≥0∞) : mean (each (n + 1) p) h =
    mean (p 0) fun a => mean (each n fun j => p j.succ) fun w => h (Fin.cons a w) := by
  show mean ((p 0).bind fun a => (each n fun j => p j.succ).bind fun w => PMF.pure (Fin.cons a w)) h = _
  simp
theorem mean_each_pair {n : ℕ} (p : Fin n → PMF α) (q : Fin n → α → PMF β) (f : Fin n → α → β → γ) (h : (Fin n → γ) → ℝ≥0∞) :
    mean (each n fun m => (p m).bind fun a => (q m a).map (f m a)) h =
    mean (each n p) fun a => mean (each n fun m => q m (a m)) fun b => h fun m => f m (a m) (b m) := by
  induction n with
  | zero =>
    show mean (PMF.pure _) h = mean (PMF.pure _) fun a => mean (PMF.pure _) _
    simp only [mean_pure]; exact congrArg h (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [mean_each_succ, mean_bind, mean_map, ih, Fin.cons_zero, Fin.cons_succ]
    refine congrArg _ (funext fun a => (mean_comm ..).trans ?_)
    refine congrArg _ (funext fun v => congrArg _ (funext fun b => congrArg _ (funext fun u => congrArg h ?_)))
    funext m; refine Fin.cases rfl (fun j => rfl) m
theorem each_support {n : ℕ} {p : Fin n → PMF α} {v : Fin n → α} (h : v ∈ (each n p).support) (i : Fin n) : v i ∈ (p i).support := by
  rw [PMF.mem_support_iff, each_apply] at h
  exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
variable {F : Frame} {A : Mat} {g : Table} {star key : Vec 8 Fq}
theorem drawLaw_support {a : Try F.t} {r : Drawn} (h : r ∈ (drawLaw F A g star key a).support) :
    r.coins.length = a.h ∧ (r.Z.isSome ↔ r.pick.isSome ∧ r.coins.all id) := by
  simp only [drawLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨c, -, w, -, o, -, Z, hZ, rfl⟩ := h
  refine ⟨List.length_ofFn, ?_⟩
  revert hZ
  generalize pickOn _ _ _ _ _ _ = p
  generalize (List.ofFn c).all id = ok
  rcases p with _ | p <;> cases ok <;> simp only [sumOf] <;> intro hZ
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hZ; simp
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hZ; simp
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hZ; simp
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hZ; simp
theorem scale_zero {S : Type} [CommRing S] {n : ℕ} (c : Fin 256 → ℤ) : scale c (0 : Vec n S) = 0 := by
  funext i; simp [scale, ringMul]
end Rime.Mldsa87.MaskedForm.Core.Join
