import Quantum.Proof.UnrollSteps
import Common.OracleGames.Proof.Law
import Common.Prog
import Common.Oracle
/-! # Unroll: routines of j calls become 2 j layers of the usual model -/
noncomputable section
namespace Quantum
namespace Unrolled
open Classical Common Function
variable {Q α σ : Type} {R : Q → Type} {S : Regs} {V : Type} [Fintype V] [AddCommGroup V] {j : ℕ}

theorem caps_more {o : Q → Bool} {ok : Prog Q R S.V → Prop} {t : Tree S Q R α} {q d n q' d' : ℕ}
    (h : t.Caps o ok q d n) (hq : q ≤ q') (hd : d ≤ d') : t.Caps o ok q' d' n := by
  induction t generalizing q d n q' d' with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) hq hd
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) hq hd⟩
  | act m op k ih => exact ⟨h.1, fun i => ih i (h.2 i) hq hd⟩
  | layer l f k ih =>
    exact ⟨h.1, h.2.1.trans hq, h.2.2.1.trans hd, ih h.2.2.2 (Nat.sub_le_sub_right hq _) (Nat.sub_le_sub_right hd _)⟩

variable (o : Q → Bool) (enc : (x : Q) → R x → V)
variable {o enc} {x₀ : Q} {l : Finset (Fin S.K)} {f : S.X → Prog Q R S.V}

theorem caps_nest {o' : Q → Bool} (h₀ : o x₀) {c : ℕ} : ∀ (n m : ℕ) {k : Tree (wide S V j) Q R α} {q d : ℕ}, m + n = j →
    k.Caps o' (Once o enc) q d c → (nest o enc x₀ l f m n k).Caps o' (Once o enc) (q + 2 * n * l.card) (d + 2 * n) c
  | 0, _, _, _, _, _, hk => caps_step (adds_injective enc l f) (by simpa using hk)
  | n + 1, m, k, q, d, e, hk => by
    have hm : m < j := by omega
    have once (x) : Once o enc (routine (j := j) o enc x₀ f m x) := ⟨_, point_marked h₀ _, rfl⟩
    have inner := caps_nest (o' := o') h₀ n (m + 1) (q := q + l.card) (d := d + 1) (by omega)
      (caps_step (swap_injective neg_injective ⟨m, hm⟩) (k := .layer l (routine o enc x₀ f m) k)
        ⟨once, Nat.le_add_left _ _, Nat.le_add_left _ _, by simpa using hk⟩)
    have e1 : q + 2 * (n + 1) * l.card = q + l.card + 2 * n * l.card + l.card := by ring
    rw [nest, dif_pos hm, e1]
    exact ⟨once, Nat.le_add_left _ _, by omega, caps_step (swap_injective injective_id _)
      (caps_more inner (by omega) (by omega))⟩
theorem caps_unroll {o' : Q → Bool} {ok : Prog Q R S.V → Prop} {t : Tree S Q R α} {q d c : ℕ} (h : t.Caps o' ok q d c) :
    (unroll o enc j t).Caps o' (Once o enc) (2 * j * q) (2 * j * d) c := by
  induction t generalizing q d c with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  | act m op k ih => exact ⟨widen_keeps split h.1, fun i => ih i (h.2 i)⟩
  | layer l f k ih =>
    obtain ⟨_, hq, hd, hk⟩ := h
    rw [unroll]
    split
    · rename_i hx
      refine caps_more (caps_nest hx.choose_spec j 0 (Nat.zero_add j) (ih hk)) (le_of_eq ?_) (le_of_eq ?_)
      · rw [← Nat.mul_add, Nat.sub_add_cancel hq]
      · rw [← Nat.mul_add_one, Nat.sub_add_cancel hd]
    · exact caps_step (adds_injective enc l f) (caps_more (ih hk) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

variable {h : (x : Q) → σ → PMF (R x × σ)}
theorem law_nest {t : σ} {u : Q → V} (h₀ : o x₀) (hu : Codes enc o h t u) (ψ : S.Basis → ℂ) :
    ∀ (n m : ℕ) (k : Tree (wide S V j) Q R α), m + n = j →
    lawWith h ((nest o enc x₀ l f m n k).shadow (holds (fun xs => (filled o enc x₀ l f u m xs, 0)) ψ)) t =
    lawWith h (k.shadow (holds (fun xs => (filled o enc x₀ l f u m xs, 0))
      (shift l (fun x => out (along enc o x₀ u (f x) j)) ψ))) t
  | 0, m, k, e => by
    obtain rfl : m = j := e
    rw [nest, law_step, adds_holds enc l f _ (fun x => out (along enc o x₀ u (f x) m)) ψ fun xs i hi =>
      congrArg out (walk_filled o enc x₀ l f u le_rfl xs hi)]
  | n + 1, m, k, e => by
    have hm : m < j := by omega
    have call (k' : Tree (wide S V j) Q R α) (Y : (Fin S.K → S.X) → Fin S.K → V) (φ) :
        lawWith h ((Tree.layer (S := wide S V j) l (routine o enc x₀ f m) k').shadow
        (holds (fun xs => (filled o enc x₀ l f u m xs, Y xs)) φ)) t = lawWith h (k'.shadow
        (holds (fun xs => (filled o enc x₀ l f u m xs, Y xs + code o enc x₀ l f u m xs)) φ)) t := by
      rw [law_layer (S := wide S V j) h t l (routine o enc x₀ f m) k' _
        (fun x => u (point o x₀ (walk enc (f x.1) (get x.2) m))) fun x => law_once hu (point_marked h₀ _),
        shift_holds o enc x₀ l f u hm.le]
    rw [nest, dif_pos hm, call _ fun _ => 0, law_step, swap_in o enc x₀ l f u ⟨m, hm⟩,
      law_nest h₀ hu ψ n (m + 1) _ (by omega), law_step, swap_out o enc x₀ l f u ⟨m, hm⟩,
      call _ fun xs => -code o enc x₀ l f u m xs]
    simp only [neg_add_cancel]
theorem law_unroll (hi : ∀ x, o x → Injective (enc x)) (hs : Still o h) {o' : Q → Bool} {τ : Tree S Q R α} {q d c : ℕ}
    (hc : τ.Caps o' (Law.Plain o · j) q d c) (ψ : S.Basis → ℂ) (t : σ) :
    lawWith h ((unroll o enc j τ).shadow (beside split 0 ψ)) t = lawWith h (τ.shadow ψ) t := by
  induction τ generalizing q d c ψ t with
  | ret a => rfl
  | draw p k ih => exact bind_congr_on fun b hb => ih b (hc b hb) ψ t
  | ask x k ih => exact congrArg (h x t).bind (funext fun r => ih r.1 (hc.2 r.1) ψ r.2)
  | act m op k ih =>
    simp only [unroll, Tree.shadow, lawWith, born_widen, widen_mulVec]
    exact congrArg (born op ψ).bind (funext fun i => ih i (hc.2 i) _ t)
  | layer l f k ih =>
    obtain ⟨hf, _, _, hk⟩ := hc
    obtain ⟨u, hu⟩ := exists_codes enc hs t
    rw [unroll]
    split
    · rename_i hx
      have z (φ) : beside split 0 φ = holds (fun xs => (filled (j := j) o enc hx.choose l f u 0 xs, 0)) φ :=
        funext fun _ => by unfold beside holds; congr
      rw [z, law_nest hx.choose_spec hu ψ j 0 _ (Nat.zero_add j), ← z, ih hk,
        law_layer h t l f k ψ _ fun x => law_routine (x₀ := hx.choose) hi hu (hf x)]
    · rename_i hx
      have e (x) : f x = .ret (out (f x)) := by
        have := hf x
        generalize f x = p at this
        cases p with
        | ret b => rfl
        | draw p k => exact this.elim
        | ask y k => exact absurd ⟨y, this.1⟩ hx
      have z (φ) : beside split 0 φ = holds (S := S) (V := V) (j := j) (fun _ => 0) φ :=
        funext fun _ => by unfold beside holds; congr
      rw [law_step, z, adds_holds enc l f _ (fun x => out (f x)) ψ fun xs i _ => by rw [e (xs i), walk_ret], ← z, ih hk,
        law_layer h t l f k ψ (fun x => out (f x)) fun x => by rw [e x]; rfl]
end Unrolled

end Quantum
