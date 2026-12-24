import Quantum.Proof.UnrollLift
import Quantum.Proof.UnrollWalk
import Common.Prog
/-! # Unroll, part three: the new registers and the steps on them

A new input holds the old input and j work values, which keep the codes of the answers so far. So a call needs no step
that loads its input. The old answers move into the memory. -/
noncomputable section
namespace Quantum.Unrolled
open Classical Common Function
variable {Q α σ : Type} {R : Q → Type} {S : Regs} {V : Type} [Fintype V] [AddCommGroup V] {j : ℕ}

/-- The old vector, beside work values and answers that the old inputs fix. -/
def holds (c : (Fin S.K → S.X) → Work S V j) (ψ : S.Basis → ℂ) : (wide S V j).Basis → ℂ :=
  fun z => if (split z).2 = c (split z).1.1 then ψ (split z).1 else 0
theorem swap_injective {s : V → V} (hs : Injective s) (m : Fin j) : Injective (swap (S := S) s m) := by
  rintro ⟨x, y, w⟩ ⟨x', y', w'⟩ h
  simp only [swap, Prod.mk.injEq, funext_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine Prod.ext (funext fun i => Prod.ext (h1 i).1 (funext fun n => ?_)) (Prod.ext (funext fun i => hs ?_) h3)
  · by_cases e : n = m
    · subst e; exact h2 i
    · simpa [update_of_ne e] using (h1 i).2 n
  · simpa using (h1 i).2 m

variable (o : Q → Bool) (enc : (x : Q) → R x → V) (x₀ : Q) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V)
theorem adds_injective : Injective (adds (j := j) enc l f) := by
  rintro ⟨x, y, a, w⟩ ⟨x', y', a', w'⟩ h
  simp only [adds, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h3, rfl⟩ := h
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
  have := congrFun h3 i
  by_cases hi : i ∈ l
  · simpa [hi] using this
  · simpa [hi] using this

variable (u : Q → V)
/-- The code of the true answer number m in each slot. -/
def code (m : ℕ) (xs : Fin S.K → S.X) (i : Fin S.K) : V :=
  if i ∈ l then u (point o x₀ (along enc o x₀ u (f (xs i)) m)) else 0
/-- The work values after m true answers. -/
def filled (m : ℕ) (xs : Fin S.K → S.X) (i : Fin S.K) (n : Fin j) : V :=
  if (n : ℕ) < m then code o enc x₀ l f u n xs i else 0
theorem walk_filled {m : ℕ} (hm : m ≤ j) (xs : Fin S.K → S.X) {i : Fin S.K} (hi : i ∈ l) :
    walk enc (f (xs i)) (get (filled (j := j) o enc x₀ l f u m xs i)) m = along enc o x₀ u (f (xs i)) m :=
  walk_along enc _ fun n hn => by simp [get, filled, code, hi, hn, hn.trans_le hm]
theorem shift_holds {m : ℕ} (hm : m ≤ j) (Y : (Fin S.K → S.X) → Fin S.K → V) (ψ : S.Basis → ℂ) :
    shift (S := wide S V j) l (fun x => u (point o x₀ (walk enc (f x.1) (get x.2) m)))
      (holds (fun xs => (filled o enc x₀ l f u m xs, Y xs)) ψ) =
    holds (fun xs => (filled o enc x₀ l f u m xs, Y xs + code o enc x₀ l f u m xs)) ψ := by
  funext z
  obtain ⟨⟨y, w, a⟩, rfl⟩ := (split (S := S) (V := V) (j := j)).symm.surjective z
  refine if_congr ?_ rfl rfl
  show (w, fun i => if i ∈ l then a i - u (point o x₀ (walk enc (f (y.1 i)) (get (w i)) m)) else a i) =
    (filled o enc x₀ l f u m y.1, Y y.1) ↔ (w, a) = (filled o enc x₀ l f u m y.1, Y y.1 + code o enc x₀ l f u m y.1)
  simp only [Prod.mk.injEq]
  refine and_congr_right fun hw => ?_
  subst hw
  simp only [funext_iff, Pi.add_apply]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ l
  · simp only [hi, if_true, code, walk_filled o enc x₀ l f u hm y.1 hi, sub_eq_iff_eq_add]
  · simp [hi, code]
theorem filled_step (m : Fin j) (xs : Fin S.K → S.X) (i : Fin S.K) {n : Fin j} (hn : n ≠ m) :
    filled o enc x₀ l f u (m + 1) xs i n = filled o enc x₀ l f u m xs i n := by
  have : (n : ℕ) ≠ m := fun e => hn (Fin.ext e)
  exact if_congr (by omega) rfl rfl
/-- The answer goes into the work value number m, which was zero. -/
theorem swap_in (m : Fin j) (ψ : S.Basis → ℂ) :
    (fun z => holds (fun xs => (filled o enc x₀ l f u m xs, 0 + code o enc x₀ l f u m xs)) ψ (swap id m z)) =
    holds (fun xs => (filled o enc x₀ l f u (m + 1) xs, 0)) ψ := by
  funext z
  obtain ⟨⟨y, w, a⟩, rfl⟩ := (split (S := S) (V := V) (j := j)).symm.surjective z
  refine if_congr ?_ rfl rfl
  show (fun i => update (w i) m (a i), fun i => w i m) =
    (filled o enc x₀ l f u m y.1, 0 + code o enc x₀ l f u m y.1) ↔ (w, a) = (filled o enc x₀ l f u (m + 1) y.1, 0)
  simp only [Prod.mk.injEq, zero_add]
  constructor
  · rintro ⟨h1, h2⟩
    have h := fun i => update_eq_iff.1 (congrFun h1 i)
    refine ⟨funext fun i => funext fun n => ?_, funext fun i => by simpa [filled] using (h i).1⟩
    by_cases e : n = m
    · subst e; simpa [filled] using congrFun h2 i
    · rw [filled_step o enc x₀ l f u m _ _ e]; exact (h i).2 n e
  · rintro ⟨rfl, rfl⟩
    exact ⟨funext fun i => update_eq_iff.2 ⟨by simp [filled], fun n e => filled_step o enc x₀ l f u m _ _ e⟩,
      funext fun i => by simp [filled]⟩
/-- The work value number m goes back with its sign changed, so that the same call erases it. -/
theorem swap_out (m : Fin j) (ψ : S.Basis → ℂ) :
    (fun z => holds (fun xs => (filled o enc x₀ l f u (m + 1) xs, 0)) ψ (swap Neg.neg m z)) =
    holds (fun xs => (filled o enc x₀ l f u m xs, -code o enc x₀ l f u m xs)) ψ := by
  funext z
  obtain ⟨⟨y, w, a⟩, rfl⟩ := (split (S := S) (V := V) (j := j)).symm.surjective z
  refine if_congr ?_ rfl rfl
  show (fun i => update (w i) m (-a i), fun i => w i m) =
    (filled o enc x₀ l f u (m + 1) y.1, 0) ↔ (w, a) = (filled o enc x₀ l f u m y.1, -code o enc x₀ l f u m y.1)
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have h := fun i => update_eq_iff.1 (congrFun h1 i)
    refine ⟨funext fun i => funext fun n => ?_, funext fun i => ?_⟩
    · by_cases e : n = m
      · subst e; simpa [filled] using congrFun h2 i
      · rw [← filled_step o enc x₀ l f u m _ _ e]; exact (h i).2 n e
    · simpa [filled, neg_eq_iff_eq_neg] using (h i).1
  · rintro ⟨rfl, rfl⟩
    exact ⟨funext fun i => update_eq_iff.2 ⟨by simp [filled], fun n e => (filled_step o enc x₀ l f u m _ _ e).symm⟩,
      funext fun i => by simp [filled]⟩
/-- The step that adds acts as the old layer, if the work values give the routines' values v. -/
theorem adds_holds (c : (Fin S.K → S.X) → Work S V j) (v : S.X → S.V) (ψ : S.Basis → ℂ)
    (hv : ∀ xs, ∀ i ∈ l, out (walk enc (f (xs i)) (get ((c xs).1 i)) j) = v (xs i)) :
    (fun z => holds c ψ (adds enc l f z)) = holds c (shift l v ψ) := by
  funext z
  obtain ⟨⟨y, w, a⟩, rfl⟩ := (split (S := S) (V := V) (j := j)).symm.surjective z
  show (if (w, a) = c y.1 then ψ (y.1, fun i => if i ∈ l then y.2.1 i - out (walk enc (f (y.1 i)) (get (w i)) j)
    else y.2.1 i, y.2.2) else 0) = if (w, a) = c y.1 then shift l v ψ y else 0
  refine ite_congr rfl (fun h => ?_) fun _ => rfl
  have hw : w = (c y.1).1 := congrArg Prod.fst h
  refine congrArg ψ (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
  exact ite_congr rfl (fun hi => by rw [hw, hv _ i hi]) fun _ => rfl
end Quantum.Unrolled
