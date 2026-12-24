import Ogive.Proof.Circuit.Sums
import Ogive.Proof.Circuit.Laws
/-! # What a cheater sees -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common
variable {J : ℕ} {C : Circuit} {c : Fin 3} {lie : C.View J → C.View J}

/-- The store on the streams s with the strings z. -/
abbrev store (s : C.Streams J) (z : C.Strings J) : Store J := ⟨ext s.1, ext s.2, ext z⟩
theorem ext_inj {n : ℕ} {x y : Fin n → Bits J} (h : ext x = ext y) : x = y := funext fun i => by rw [← ext_val x, h, ext_val]
theorem Circuit.Honest.meets {s : Fin 3 → C.Streams J} {x : Places J} {i : Fin 3} (h : C.Honest s x i) : C.Meets i (x i).1 (x i).2 :=
  fun t ht => (h.2.2.2.2 t).trans (if_pos ht)
theorem Circuit.Honest.led {s : Fin 3 → C.Streams J} {x : Places J} {i : Fin 3} (h : C.Honest s x i) : (x i).1.z = ext fun t : Fin C.size => (x i).1.z t :=
  funext fun t => by unfold ext; split_ifs with ht; exacts [rfl, (h.2.2.2.2 t).trans (if_neg ht)]
theorem Circuit.Settled.honest {net : Net J} {s : Fin 3 → C.Streams J} {x : Places J} (h : C.Settled net s x) (i : Fin 3) : C.Honest s x i :=
  ⟨h.ledBit i, h.ledBlind i, h.heldBit i, h.heldBlind i, h.sent i⟩
/-- A padded link changes a string by the sum of the delivered and the sent bytes. -/
theorem Circuit.Honest.changed {s : Fin 3 → C.Streams J} {x : Places J} {i : Fin 3} (h : C.Honest s x i) (y pad : C.Strings J) :
    ext (y + pad) = (x i).1.z + ext (y + fun t : Fin C.size => (x i).1.z t + pad t) := by
  rw [h.led, ← ext_add]
  exact congrArg _ (funext fun t => by simp only [Pi.add_apply, ext_val]; rw [add_left_comm, ← add_assoc (Store.z _ _), twice, zero_add])
theorem ext_sum_zero {n : ℕ} {x y : Fin n → Bits J} : ext (x + y) = 0 ↔ x = y :=
  ⟨fun h => funext fun i => by have := congrFun h i; rw [ext_val, Pi.add_apply] at this; rw [← add_zero (x i), ← twice (y i), ← add_assoc, this]; exact zero_add _,
    fun h => funext fun i => by simp [h, ext, twice]⟩

namespace Circuit.Solves
variable {s : Fin 3 → C.Streams J} {pad : C.Strings J} {x : Places J} (h : C.Solves c lie s pad x)
include h
theorem meets {i : Fin 3} (hi : i ≠ c) : C.Meets i (x i).1 (x i).2 := (h.1 i hi).meets
theorem heard_eq : (x (c + 2)).1 = store (s (c + 2)) (C.seen c pad x).1 := let e := h.1 _ (three c).2.1; Store.ext' e.1 e.2.1 e.led
theorem told_eq : (x (c + 1)).2 = store (s c) (lie (C.seen c pad x)).1 := by
  have e := h.1 _ (three c).1
  exact Store.ext' (by rw [e.2.2.1, (three c).2.2.2.1]) (by rw [e.2.2.2.1, (three c).2.2.2.1]) h.2.1
theorem changed : (x (c + 2)).2.z = (x (c + 1)).1.z + ext ((lie (C.seen c pad x)).2 + (C.seen c pad x).2) := h.2.2.trans ((h.1 _ (three c).1).changed _ _)
theorem tested_iff : C.Tested c x ↔ (lie (C.seen c pad x)).2 = (C.seen c pad x).2 ∧
    C.Meets c (store (s c) (lie (C.seen c pad x)).1) (store (s (c + 2)) (C.seen c pad x).1) := by
  rw [Circuit.Tested, h.told_eq, h.heard_eq, h.changed, add_eq_left, ext_sum_zero]
theorem bits (g : Fin 3) : (beside c x g).bit = ext (s g).1 := by
  unfold beside; split_ifs with e
  · rw [h.told_eq, e]
  · exact (h.1 g e).1
theorem others (k : (x (c + 2)).2.z = (x (c + 1)).1.z) {i : Fin 3} (hi : i ≠ c) : C.Meets i (beside c x i) (beside c x (i + 2)) := by
  obtain ⟨a, b, -, d, e, -, -⟩ := three c
  have one : (x (c + 2)).2 = (x (c + 1)).1 := Store.ext' (by rw [(h.1 _ b).2.2.1, e, (h.1 _ a).1]) (by rw [(h.1 _ b).2.2.2.1, e, (h.1 _ a).2.1]) k
  rcases (cases₃ c i).resolve_left hi with rfl | rfl
  · simpa only [beside, if_neg a, d, if_true] using h.meets a
  · simpa only [beside, if_neg a, if_neg b, e, one] using h.meets b
theorem tested (k : C.Tested c x) (i : Fin 3) : C.Meets i (beside c x i) (beside c x (i + 2)) := by
  by_cases hi : i = c
  · simpa only [hi, beside, if_true, if_neg (three c).2.1] using k.2
  · exact h.others k.1 hi
/-- The view and the hidden random wires fix the values η and the pad. -/
theorem fixes (ord : C.Ordered) {s' pad' x'} (h' : C.Solves c lie s' pad' x') (e : C.seen c pad x = C.seen c pad' x') (e₀ : s c = s' c) (e₂ : s (c + 2) = s' (c + 2))
    (e₁ : (s (c + 1)).1 = (s' (c + 1)).1) : (s (c + 1)).2 = (s' (c + 1)).2 ∧ pad = pad' := by
  obtain ⟨n₁, n₂, -, -, r, -, -⟩ := three c
  have one : (x (c + 2)).1 = (x' (c + 2)).1 := by rw [h.heard_eq, h'.heard_eq, e, e₂]
  have two : (x (c + 1)).2 = (x' (c + 1)).2 := by rw [h.told_eq, h'.told_eq, e, e₀]
  have key : ∀ t < C.size, ext (s (c + 1)).2 t = ext (s' (c + 1)).2 t ∧ (x (c + 1)).1.z t = (x' (c + 1)).1.z t := fun t => by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      have a := (h.meets n₂ t ht).symm.trans ((congrFun (congrArg Store.z one) t).trans (h'.meets n₂ t ht))
      rw [Circuit.term_eq, Circuit.term_eq, (h.1 _ n₂).2.2.2.1, (h'.1 _ n₂).2.2.2.1, r, one,
        Circuit.cross_congr (held' := (x' (c + 2)).2) rfl (by rw [(h.1 _ n₂).2.2.1, (h'.1 _ n₂).2.2.1, r, e₁])
          (ord.reads ht fun u hu => ⟨rfl, by rw [h.changed, h'.changed, e, Pi.add_apply, Pi.add_apply, (ih u hu (hu.trans ht)).2]⟩), add_left_inj, add_right_inj] at a
      refine ⟨a, ?_⟩
      rw [h.meets n₁ t ht, h'.meets n₁ t ht, Circuit.term_eq, Circuit.term_eq, (h.1 _ n₁).2.1, (h'.1 _ n₁).2.1, two, a,
        Circuit.cross_congr (led' := (x' (c + 1)).1) (by rw [(h.1 _ n₁).1, (h'.1 _ n₁).1, e₁]) rfl
          (ord.reads ht fun u hu => ⟨(ih u hu (hu.trans ht)).2, rfl⟩)]
  refine ⟨funext fun t => by rw [← ext_val (s _).2, ← ext_val (s' _).2, (key t t.2).1], funext fun t => ?_⟩
  have := congrFun (congrArg Prod.snd e) t
  simpa only [Circuit.seen, (key t t.2).2, add_right_inj] using this
end Circuit.Solves
attribute [local irreducible] made
theorem hides : Hides := fun ρ h J c s lie x hx => ext_mean fun φ => by
  have fst (b η) : (fun g => ext (update s (c + 1) (b, η) g).1) = fun g => ext (update (fun g => (s g).1) (c + 1) b g) :=
    funext fun g => by rw [apply_update (fun _ => Prod.fst)]
  have d := fun y => congrArg (mean · fun p => φ (y, p)) (draws ρ h J (fun g => (s g).1) (c + 1))
  have bij (b) : Bijective fun p : (circuit ρ).Strings J × (circuit ρ).Strings J => (circuit ρ).seen c p.2 (x ((b, p.1), p.2)) :=
    Finite.injective_iff_bijective.1 fun p p' e => by
      have := (hx ((b, p.1), p.2)).fixes (counts ρ h).1 (hx ((b, p'.1), p'.2)) e (by simp [update_of_ne (three c).1.symm]) (by simp [update_of_ne (three c).2.2.1]) (by simp)
      exact Prod.ext (by simpa using this.1) this.2
  simp only [mean_map', mean_bind', mean_pure'] at d ⊢
  simp only [← d]
  rw [mean_comm (unif (_ × _)), mean_unif_prod, mean_unif_prod]
  refine congrArg _ (funext fun b => ?_)
  simpa only [mean_unif_prod, fst] using mean_bij (bij b) fun y => φ (y, drawn ρ fun g => ext (update (fun g => (s g).1) (c + 1) b g), mask ρ (ext b))
end Ogive.Wires
