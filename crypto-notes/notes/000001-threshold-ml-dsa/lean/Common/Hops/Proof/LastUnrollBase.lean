import Common.Hops.Statement.Circuits
import Quantum.Proof.UnrollSkel
/-! # Unroll at 2 j - 1, part one: the last call, and the steps around it -/
noncomputable section
namespace Common.Hop.Last
open Classical Function Quantum Quantum.Unrolled
variable {Q α σ : Type} {R : Q → Type} {S : Regs} {J : ℕ}
variable (o : Q → Bool) (enc : (x : Q) → R x → S.V) (x₀ : Q) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V)

theorem trade_injective : Injective (trade (S := S) (J := J)) := LeftInverse.injective (g := trade) fun _ => rfl
theorem offset_injective : Injective (offset (J := J) o enc x₀ l f) := by
  rintro ⟨x, y, a, w⟩ ⟨x', y', a', w'⟩ h
  simp only [offset, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h3, rfl⟩ := h
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
  have := congrFun h3 i
  by_cases hi : i ∈ l
  · simpa [hi] using this
  · simpa [hi] using this
variable {o x₀} in
theorem final_marked (h₀ : o x₀) (x : (wide S S.V J).X) : o (final o enc x₀ f x).1 := by
  unfold final
  generalize walk enc (f x.1) (get x.2) J = p
  cases p with
  | ret b => exact point_marked h₀ _
  | draw p k => exact h₀
  | ask y k => by_cases h : o y <;> simp [finalOf, h, h₀]

/-! ## The steps on vectors -/
variable (W : (Fin S.K → S.X) → Fin S.K → Fin J → S.V) (w : S.X → Fin J → S.V) (hw : ∀ xs, ∀ i ∈ l, W xs i = w (xs i))
  (ψ : S.Basis → ℂ)
include hw in
theorem offset_holds : (fun z => holds (fun xs => (W xs, 0)) ψ (offset o enc x₀ l f z)) =
    holds (fun xs => (W xs, 0)) (shift l (fun x => (final o enc x₀ f (x, w x)).2) ψ) := by
  funext z
  obtain ⟨⟨y, v, a⟩, rfl⟩ := (split (S := S) (V := S.V) (j := J)).symm.surjective z
  show (if (v, a) = (W y.1, 0) then ψ (y.1, fun i => if i ∈ l then y.2.1 i - (final o enc x₀ f (y.1 i, v i)).2
    else y.2.1 i, y.2.2) else 0) = if (v, a) = (W y.1, 0) then shift l _ ψ y else 0
  refine ite_congr rfl (fun h => ?_) fun _ => rfl
  have hv : v = W y.1 := congrArg Prod.fst h
  refine congrArg ψ (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
  exact ite_congr rfl (fun hi => by rw [hv, hw _ i hi]) fun _ => rfl
include hw in
/-- A layer between two exchanges adds to the old answers. -/
theorem shift_trade (v : (wide S S.V J).X → S.V) :
    (fun z => shift (S := wide S S.V J) l v (fun z => holds (fun xs => (W xs, 0)) ψ (trade z)) (trade z)) =
    holds (fun xs => (W xs, 0)) (shift l (fun x => v (x, w x)) ψ) := by
  funext z
  obtain ⟨⟨y, c, a⟩, rfl⟩ := (split (S := S) (V := S.V) (j := J)).symm.surjective z
  show (if (c, a) = (W y.1, 0) then ψ (y.1, fun i => if i ∈ l then y.2.1 i - v (y.1 i, c i)
    else y.2.1 i, y.2.2) else 0) = if (c, a) = (W y.1, 0) then shift l _ ψ y else 0
  refine ite_congr rfl (fun h => ?_) fun _ => rfl
  have hv : c = W y.1 := congrArg Prod.fst h
  refine congrArg ψ (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
  exact ite_congr rfl (fun hi => by rw [hv, hw _ i hi]) fun _ => rfl
theorem shift_shift (a b : S.X → S.V) : shift l a (shift l b ψ) = shift l (fun x => b x + a x) ψ := by
  funext z
  refine congrArg ψ (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
  by_cases hi : i ∈ l
  · simp only [hi, if_true]; abel
  · simp only [hi, if_false]

/-! ## The value of a routine -/
variable {o enc x₀} {h : (x : Q) → σ → PMF (R x × σ)} {t : σ} {u : Q → S.V}
theorem ends_plain {p : Prog Q R S.V} {n : ℕ} (e : Ends o enc p n) : Law.Plain o p n := by
  induction p generalizing n with
  | ret b => trivial
  | draw p k ih => exact e
  | ask x k ih =>
    obtain ⟨hx, e⟩ := e
    split_ifs at e with h1
    · obtain ⟨b, hb⟩ := e
      exact ⟨hx, by omega, fun r => by rw [hb r]; trivial⟩
    · exact ⟨hx, by omega, fun r => ih r (e.2 r)⟩
theorem onward_ask (hu : Codes enc o h t u) {x : Q} (hx : o x) (k : R x → Prog Q R S.V) :
    ∃ r, enc x r = u x ∧ onward enc (.ask x k) (u (point o x₀ (.ask x k))) = k r := by
  obtain ⟨r, -, e⟩ := hu x hx
  have ex : ∃ r, enc x r = u x := ⟨r, e⟩
  exact ⟨ex.choose, ex.choose_spec, by simp only [point, hx, if_true, onward, ex, dite_true]⟩
theorem ends_along (hu : Codes enc o h t u) {p : Prog Q R S.V} : ∀ (m : ℕ) {n : ℕ}, Ends o enc p (m + n + 1) →
    Ends o enc (along enc o x₀ u p m) (n + 1)
  | 0, _, e => by simpa [along] using e
  | m + 1, n, e => by
    have := ends_along hu m (n := n + 1) (by rwa [show m + (n + 1) + 1 = m + 1 + n + 1 by omega])
    rw [along]
    generalize along enc o x₀ u p m = p' at this
    cases p' with
    | ret b => trivial
    | draw p k => exact this.elim
    | ask x k =>
      obtain ⟨r, -, e'⟩ := onward_ask (x₀ := x₀) hu this.1 k
      have h2 := this.2
      rw [if_neg (by omega)] at h2
      rw [e']; exact h2.2 r
/-- The offset and the code of the last call add up to the routine's value. -/
theorem final_value (hu : Codes enc o h t u) {p : Prog Q R S.V} (e : Ends o enc p 1) (y : Q) :
    (finalOf o enc x₀ y (u y) p).2 + u (finalOf o enc x₀ y (u y) p).1 = out (onward enc p (u (point o x₀ p))) := by
  cases p with
  | ret b => exact sub_add_cancel ..
  | draw p k => exact e.elim
  | ask x k =>
    obtain ⟨r, er, e'⟩ := onward_ask (x₀ := x₀) hu e.1 k
    have ex : ∃ b, ∀ r, k r = .ret (b + enc x r) := by simpa using e.2
    rw [e', ex.choose_spec r, er]
    simp only [finalOf, e.1, if_true, ex, dite_true, out]
end Common.Hop.Last
