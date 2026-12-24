import Quantum.Lift.Proof.Mixture
import Quantum.Proof.UnrollLift
import Quantum.Proof.BaseTop
/-! # Slots whose value is known need no query -/
noncomputable section
namespace Quantum.Skip
open Classical Common Matrix Function Unrolled
variable {Q α σ : Type} {R : Q → Type} {S : Regs}

theorem Known.plain {β : Type} {o : Q → Bool} {enc : (x : Q) → R x → β} {f : Prog Q R β} (u : Known o enc f) :
    Law.Plain o f 1 := by
  rcases u with u | ⟨v, rfl⟩
  · exact u.plain
  · trivial
theorem mass_spread (ψ : S.Basis → ℂ) : mass (spread ψ) = mass ψ := by
  unfold mass spread
  rw [sum_split split fun y _ => ‖ψ y * amp S‖ ^ 2]
  refine Finset.sum_congr rfl fun y _ => ?_
  have pos : (0 : ℝ) < Fintype.card (Fin S.K → S.V) := by exact_mod_cast Fintype.card_pos
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, amp,
    inv_pow, Real.sq_sqrt pos.le]
  field_simp
theorem widen_spread (M : Matrix S.Basis S.Basis ℂ) (ψ : S.Basis → ℂ) : widen split M *ᵥ spread ψ = spread (M *ᵥ ψ) := by
  funext z
  simp only [Matrix.mulVec, dotProduct, widen, spread, Matrix.of_apply]
  refine (sum_split split fun y c => @ite ℂ ((split z).2 = c) (propDecidable _) (M (split z).1 y) 0 * (ψ y * amp S)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (split z).2 (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp [mul_assoc]

variable (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V)
theorem swap_injective : Injective (swap l f) := Involutive.injective fun z => by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)) <;>
    by_cases e : fixedAt l f i (z.1 i) <;> simp [swap, e]
theorem adds_injective : Injective (adds l f) := by
  rintro ⟨x, y, w⟩ ⟨x', y', w'⟩ h
  simp only [adds, Prod.mk.injEq] at h
  obtain ⟨rfl, h2, rfl⟩ := h
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  have := congrFun h2 i
  by_cases e : fixedAt l f i (x i) <;> simpa [e] using this

variable {o : Q → Bool} {enc : (x : Q) → R x → S.V} {l f}
theorem once_filled {x₀ : Q} (h₀ : o x₀) (hf : ∀ x, Known o enc (f x)) (x : S.X) : Once o enc (filled f enc x₀ x) := by
  unfold filled
  split
  · exact ⟨x₀, h₀, rfl⟩
  · rename_i e; exact (hf x).resolve_right e
theorem caps_skip {o' : Q → Bool} {t : Tree S Q R α} {q d n : ℕ} (h : t.Caps o' (Known o enc) q d n) :
    Tree.Caps (S := spare S) o' (Once o enc) (skip o enc t) q d n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  | act m op k ih => exact ⟨widen_keeps split h.1, fun i => ih i (h.2 i)⟩
  | layer l f k ih =>
    obtain ⟨hf, hq, hd, hk⟩ := h
    rw [skip]
    split
    · rename_i hx
      exact caps_step (swap_injective l f) ⟨once_filled hx.choose_spec hf, hq, hd,
        caps_step (swap_injective l f) (caps_step (adds_injective l f) (ih hk))⟩
    · exact caps_step (adds_injective l f) ((ih hk).mono (fun _ u => u) (Nat.sub_le ..) (Nat.sub_le ..) le_rfl)
theorem law_skip {h : (x : Q) → σ → PMF (R x × σ)} (hs : Still o h) {o' : Q → Bool} {t : Tree S Q R α} {q d n : ℕ}
    (hc : t.Caps o' (Known o enc) q d n) (ψ : S.Basis → ℂ) (s : σ) :
    lawWith h ((skip o enc t).shadow (spread ψ)) s = lawWith h (t.shadow ψ) s := by
  induction t generalizing q d n ψ s with
  | ret a => rfl
  | draw p k ih => exact bind_congr_on fun b hb => ih b (hc b hb) ψ s
  | ask x k ih => exact congrArg (h x s).bind (funext fun r => ih r.1 (hc.2 r.1) ψ r.2)
  | act m op k ih =>
    have b : born (fun i => widen split (op i)) (spread ψ) = born op ψ := by simp only [born, widen_spread, mass_spread]
    simp only [skip, Tree.shadow, lawWith, b, widen_spread]
    exact congrArg (born op ψ).bind (funext fun i => ih i (hc.2 i) _ s)
  | layer l f k ih =>
    obtain ⟨hf, _, _, hk⟩ := hc
    rw [skip, lawWith_layer fun x => Lifting.law_value hs (hf x).plain s, ← ih hk]
    split
    · rename_i hx
      rw [law_step]
      refine (lawWith_layer (S := spare S) (fun x => Lifting.law_value hs (once_filled hx.choose_spec hf x).plain s) _).trans ?_
      rw [law_step, law_step]
      refine congrArg (fun φ => lawWith h ((skip o enc k).shadow φ) s) (funext fun z => ?_)
      refine congrArg (fun y => ψ y * amp S) (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
      by_cases e : fixedAt l f i (z.1 i)
      · obtain ⟨v, hv⟩ := e.2
        simp [split, swap, adds, e, e.1, hv, out, value]
      · by_cases hi : i ∈ l
        · have : ¬ ∃ v, f (z.1 i) = .ret v := fun u => e ⟨hi, u⟩
          simp only [split, swap, adds, e, hi, filled, this, if_true, if_false, Equiv.coe_fn_mk]
        · simp [split, swap, adds, e, hi]
    · rename_i hx
      rw [law_step]
      refine congrArg (fun φ => lawWith h ((skip o enc k).shadow φ) s) (funext fun z => ?_)
      refine congrArg (fun y => ψ y * amp S) (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
      obtain ⟨v, hv⟩ := (hf (z.1 i)).resolve_left fun ⟨x, u, _⟩ => hx ⟨x, u⟩
      by_cases hi : i ∈ l
      · have e : fixedAt l f i (z.1 i) := ⟨hi, v, hv⟩
        simp [split, adds, e, hi, hv, out, value]
      · have e : ¬ fixedAt l f i (z.1 i) := fun u => hi u.1
        simp [split, adds, e, hi]
theorem isQuantum {I : Type} (A : Attacker I Q R α) {o : Q → Bool} {enc : (x : Q) → R x → A.S.V} {q d h : ℕ}
    (c : A.Meets o (Known o enc) q d h) : IsQuantum o enc q d h A.shadow :=
  ⟨A.padded o enc, AddEquiv.refl _, ⟨(mass_spread _).trans c.1, fun i => caps_skip (c.2 i)⟩,
    fun i _ _ s hs => (law_skip hs (c.2 i) _ s).symm⟩
end Quantum.Skip
