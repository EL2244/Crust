import Sylvanite.Spec.Math.Quantum.PrfVal
import Sylvanite.Proof.Math.Quantum.PrfDefs
/-! The values of R1' and R2 on a random function, and tables drawn first. -/
open ENNReal Filter
set_option linter.unusedSectionVars false
namespace Sylvanite
section
variable {Q I : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [Fintype I] [DecidableEq I]

/-- `J η H` is `η` on the inputs `e i` and `H` elsewhere. -/
structure Patch (e : I → Q) (J : (∀ i, R (e i)) → (∀ q, R q) → ∀ q, R q) : Prop where
  on : ∀ η H i, J η H (e i) = η i
  off : ∀ η H q, (∀ i, e i ≠ q) → J η H q = H q

variable {e : I → Q} {J : (∀ i, R (e i)) → (∀ q, R q) → ∀ q, R q}

theorem Patch.ex_window (h : Patch e J) {D : Finset Q} (hD : ∀ i, e i ∈ D) (f : (∀ q, R q) → ℝ≥0∞) :
    Ex (window R D) f =
      Ex (PMF.uniformOfFintype (∀ i, R (e i))) fun η => Ex (window R D) fun H => f (J η H) := by
  have ext : ∀ η (t : ∀ x : D, R x), extendOn D (fun x : D => J η (extendOn D t) x) =
      J η (extendOn D t) := fun η t => by
    funext q
    by_cases hq : q ∈ D
    · simp [extendOn, hq]
    · rw [h.off _ _ _ fun i hi => hq (by rw [← hi]; exact hD i)]; simp [extendOn, hq]
  have inv : Function.Involutive fun p : (∀ x : D, R x) × (∀ i, R (e i)) =>
      ((fun x : D => J p.2 (extendOn D p.1) x, fun i => extendOn D p.1 (e i)) :
        (∀ x : D, R x) × (∀ i, R (e i))) := by
    rintro ⟨t, η⟩
    simp only [ext, h.on, Prod.mk.injEq, and_true]
    funext x
    by_cases hx : ∃ i, e i = x
    · obtain ⟨x, m⟩ := x
      obtain ⟨i, rfl⟩ := hx
      simp [h.on, extendOn, m]
    · push Not at hx
      rw [h.off _ _ _ hx, h.off _ _ _ hx]; simp [extendOn]
  have := Hidden.ex_unif_pair inv.toPerm fun t => f (extendOn D t)
  simp only [window, ex_map]
  rw [← this, Hidden.ex_comm]
  simp only [Function.Involutive.coe_toPerm, ext]

/-- Drawing finitely many values first. -/
theorem Patch.mean (h : Patch e J) {f : (∀ q, R q) → ℝ≥0∞} (hf : ∀ H, f H ≤ 1)
    {v : (∀ i, R (e i)) → ℝ≥0∞} (hv : ∀ η, Mean (fun H => f (J η H)) (v η)) :
    Mean f (Ex (PMF.uniformOfFintype _) v) := by
  refine (tendsto_ex _ (fun D η => ex_le_of_le _ fun _ _ => hf _) hv).congr' ?_
  filter_upwards [eventually_ge_atTop (Finset.univ.image e)] with D hD
  exact (h.ex_window (fun i => hD (Finset.mem_image_of_mem _ (Finset.mem_univ i))) f).symm

theorem Patch.mean_iff (h : Patch e J) {f : (∀ q, R q) → ℝ≥0∞} {v : ℝ≥0∞} :
    Mean (fun H => Ex (PMF.uniformOfFintype _) fun η => f (J η H)) v ↔ Mean f v := by
  refine tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop (Finset.univ.image e)] with D hD
  rw [h.ex_window (fun i => hD (Finset.mem_image_of_mem _ (Finset.mem_univ i))) f, Hidden.ex_comm]

/-- A patch commutes with a table that has none of its inputs. -/
theorem Patch.overlay (h : Patch e J) {L : Log Q R} (hL : ∀ i, L.get (e i) = none) (η H) :
    J η (L.overlay H) = L.overlay (J η H) := by
  funext q
  by_cases hq : ∃ i, e i = q
  · obtain ⟨i, rfl⟩ := hq; simp [Log.overlay, hL, h.on]
  · push Not at hq; simp only [Log.overlay, h.off _ _ _ hq]
end

namespace Suite.QPrf
open Quantum
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} (K : Keys S u)

theorem Keys.idx_kid (hK : K.kid.Injective) (i : Fin u) : K.idx (K.kid i) = some i := by
  cases h : K.idx (K.kid i) with
  | none => simpa using List.find?_eq_none.1 h i (List.mem_finRange i)
  | some j => rw [hK (by simpa using List.find?_some h : K.kid j = K.kid i)]

/-- The tag hashes of the keys come from `η`. -/
def joinT (η : Grp S u → S.H.RT) (H : ∀ q, R S RR q) : ∀ q, R S RR q
  | .inl (.ht kid t) => (K.idx kid).elim (H (.inl (.ht kid t))) fun i => η (i, t)
  | q => H q

/-- The input hashes of the keys come from `η`. -/
def join1 (η : Tri S u → S.H.R1) (H : ∀ q, R S RR q) : ∀ q, R S RR q
  | .inl (.h1 kid t x) => (K.idx kid).elim (H (.inl (.h1 kid t x))) fun i => η (i, t, x)
  | q => H q

theorem patchT (hK : K.kid.Injective) : Patch (R := R S RR) (inT K) (joinT K) where
  on η H g := by simp only [inT, joinT, K.idx_kid hK]; rfl
  off η H q h := by
    rcases q with (_ | _ | _ | ⟨kid, t⟩ | _ | _) | _ <;> try rfl
    cases e : K.idx kid with
    | none => simp only [joinT, e]; rfl
    | some i => exact absurd (by rw [inT, K.kid_idx e]) (h (i, t))

theorem patch1 (hK : K.kid.Injective) : Patch (R := R S RR) (in1 K) (join1 K) where
  on η H g := by simp only [in1, join1, K.idx_kid hK]; rfl
  off η H q h := by
    rcases q with (_ | _ | ⟨kid, t, x⟩ | _ | _ | _) | _ <;> try rfl
    cases e : K.idx kid with
    | none => simp only [join1, e]; rfl
    | some i => exact absurd (by rw [in1, K.kid_idx e]) (h (i, t, x))

/-- The table has no entry of H1, the tag hash, H2 or the check hash under the keys' ids. -/
def Clear (L : Log (Q S QR) (R S RR)) : Prop :=
  ∀ e ∈ L, ∀ i, match e.1 with
    | .inl (.h1 kid ..) | .inl (.ht kid _) | .inl (.h2 kid ..) | .inl (.hc kid ..) => kid ≠ K.kid i
    | _ => True

variable [DecidableEq QR] [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] (G : Syms S u) (Z : Outs S u)
  {M : Reg (Q S QR)} {α : Type}

/-- The expectation of `g` in R1' or R2, on a random function that extends `L`. -/
noncomputable def val (veil : Bool) (B : Adv S u RR M α) (g : α → ℝ≥0∞)
    (L : Log (Q S QR) (R S RR)) : ℝ≥0∞ :=
  limsup (fun D => Ex (window (R S RR) D) fun H => Ex (gameAt K G Z veil B (L.overlay H)) g) atTop

theorem val_eq {veil} {B : Adv S u RR M α} {g L v}
    (h : Mean (fun H => Ex (gameAt K G Z veil B (L.overlay H)) g) v) : val K G Z veil B g L = v :=
  Tendsto.limsup_eq h

end Suite.QPrf
end Sylvanite
