import Common.Hops.Proof.LastUnrollBase
/-! # Unroll at 2 j - 1, part two: the trees and the theorem -/
noncomputable section
namespace Common.Hop.Last
open Classical Function Quantum Quantum.Unrolled
variable {Q α σ : Type} {R : Q → Type} {S : Regs} {J : ℕ}
variable (o : Q → Bool) (enc : (x : Q) → R x → S.V)

variable {o enc} {x₀ : Q} {l : Finset (Fin S.K)} {f : S.X → Prog Q R S.V}

theorem caps_around {o' : Q → Bool} (h₀ : o x₀) {c : ℕ} : ∀ (n m : ℕ) {k : Tree (wide S S.V J) Q R α} {q d : ℕ}, m + n = J →
    Tree.Caps (S := wide S S.V J) o' (Once o enc) k q d c →
    Tree.Caps (S := wide S S.V J) o' (Once o enc) (around o enc x₀ l f m n k) (q + (2 * n + 1) * l.card) (d + (2 * n + 1)) c
  | 0, _, _, _, _, _, hk => caps_step (offset_injective o enc x₀ l f) (caps_step trade_injective
      ⟨fun x => ⟨_, final_marked enc f h₀ x, rfl⟩, by omega, by omega, caps_step trade_injective (caps_more hk (by omega) (by omega))⟩)
  | n + 1, m, k, q, d, e, hk => by
    have hm : m < J := by omega
    have once (x) : Once o enc (routine (j := J) o enc x₀ f m x) := ⟨_, point_marked h₀ _, rfl⟩
    have inner := caps_around (o' := o') h₀ n (m + 1) (q := q + l.card) (d := d + 1) (by omega)
      (caps_step (swap_injective neg_injective ⟨m, hm⟩) (k := .layer l (routine o enc x₀ f m) k)
        ⟨once, Nat.le_add_left _ _, Nat.le_add_left _ _, by simpa using hk⟩)
    have e1 : q + (2 * (n + 1) + 1) * l.card = q + l.card + (2 * n + 1) * l.card + l.card := by ring
    rw [around, dif_pos hm, e1]
    exact ⟨once, Nat.le_add_left _ _, by omega, caps_step (swap_injective injective_id _)
      (caps_more inner (by omega) (by omega))⟩
theorem caps_unrolled {o' : Q → Bool} {ok : Prog Q R S.V → Prop} {t : Tree S Q R α} {q d c : ℕ} (h : t.Caps o' ok q d c) :
    Tree.Caps (S := wide S S.V J) o' (Once o enc) (unrolled o enc J t) ((2 * J + 1) * q) ((2 * J + 1) * d) c := by
  induction t generalizing q d c with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  | act m op k ih => exact ⟨widen_keeps split h.1, fun i => ih i (h.2 i)⟩
  | layer l f k ih =>
    obtain ⟨_, hq, hd, hk⟩ := h
    rw [unrolled]
    split
    · rename_i hx
      refine caps_more (caps_around hx.choose_spec J 0 (Nat.zero_add J) (ih hk)) (le_of_eq ?_) (le_of_eq ?_)
      · rw [← Nat.mul_add, Nat.sub_add_cancel hq]
      · rw [← Nat.mul_add_one, Nat.sub_add_cancel hd]
    · exact caps_step (adds_injective enc l f) (caps_more (ih hk) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
theorem skel_around : ∀ (n m : ℕ) (k : Tree (wide S S.V J) Q R α), Alike (around o enc x₀ l f m n k).skel k.skel
  | 0, _, k => (skel_step _ _).trans ((skel_step trade (.layer l (lastCall o enc x₀ f) (step trade k))).trans (skel_step trade k))
  | n + 1, m, k => by
    rw [around]
    split
    · rename_i h
      exact (skel_step (Unrolled.swap id ⟨m, h⟩) _).trans ((skel_around n (m + 1) _).trans (skel_step (Unrolled.swap Neg.neg ⟨m, h⟩) _))
    · exact .refl _
theorem skel_unrolled (t : Tree S Q R α) : Alike (unrolled o enc J t).skel t.skel := by
  induction t with
  | ret a => exact .refl _
  | draw p k ih => exact Alike.draw p fun b _ => ih b
  | ask x k ih => exact .ask x ih
  | act m op k ih => exact Alike.draw _ fun i _ => ih i
  | layer l f k ih =>
    rw [unrolled]
    split
    · exact (skel_around J 0 _).trans ih
    · exact (skel_step _ _).trans ih

variable {h : (x : Q) → σ → PMF (R x × σ)} {t : σ} {u : Q → S.V}
theorem final_true (hu : Codes enc o h t u) (hJ : 0 < J) {x : S.X} (e : Ends o enc (f x) (J + 1)) :
    let y := final o enc x₀ f (x, fun n : Fin J => u (point o x₀ (along enc o x₀ u (f x) n)))
    y.2 + u y.1 = out (along enc o x₀ u (f x) (J + 1)) := by
  have w {m} (hm : m ≤ J) : walk enc (f x) (get fun n : Fin J => u (point o x₀ (along enc o x₀ u (f x) n))) m =
      along enc o x₀ u (f x) m := walk_along enc _ fun n hn => by simp [Unrolled.get, hn.trans_le hm]
  have g : Unrolled.get (fun n : Fin J => u (point o x₀ (along enc o x₀ u (f x) n))) (J - 1) =
      u (point o x₀ (along enc o x₀ u (f x) (J - 1))) := by simp [Unrolled.get, show J - 1 < J by omega]
  simp only [final, w le_rfl, w (Nat.sub_le J 1), g]
  exact final_value hu (ends_along hu J (n := 0) e) _
theorem law_around (h₀ : o x₀) (hu : Codes enc o h t u) (hJ : 0 < J) (hf : ∀ x, Ends o enc (f x) (J + 1)) (ψ : S.Basis → ℂ) :
    ∀ (n m : ℕ) (k : Tree (wide S S.V J) Q R α), m + n = J →
    lawWith h ((around o enc x₀ l f m n k).shadow (holds (fun xs => (filled o enc x₀ l f u m xs, 0)) ψ)) t =
    lawWith h (k.shadow (holds (fun xs => (filled o enc x₀ l f u m xs, 0))
      (shift l (fun x => out (along enc o x₀ u (f x) (J + 1))) ψ))) t
  | 0, m, k, e => by
    obtain rfl : m = J := e
    let w (x : S.X) (n : Fin m) := u (point o x₀ (along enc o x₀ u (f x) n))
    have hw (xs : Fin S.K → S.X) (i) (hi : i ∈ l) : filled (j := m) o enc x₀ l f u m xs i = w (xs i) :=
      funext fun n => by simp [filled, code, hi, w]
    rw [around, law_step, offset_holds o enc x₀ l f _ w hw, law_step,
      law_layer (S := wide S S.V m) h t l (lastCall o enc x₀ f) _ _ (fun x => u (final o enc x₀ f x).1)
        fun x => law_once hu (final_marked enc f h₀ x), law_step, shift_trade l _ w hw, shift_shift]
    exact congrArg (fun v => lawWith h (k.shadow (holds _ (shift l v ψ))) t) (funext fun x => final_true hu hJ (hf x))
  | n + 1, m, k, e => by
    have hm : m < J := by omega
    have call (k' : Tree (wide S S.V J) Q R α) (Y : (Fin S.K → S.X) → Fin S.K → S.V) (φ) :
        lawWith h ((Tree.layer (S := wide S S.V J) l (routine o enc x₀ f m) k').shadow
        (holds (fun xs => (filled o enc x₀ l f u m xs, Y xs)) φ)) t = lawWith h (k'.shadow
        (holds (fun xs => (filled o enc x₀ l f u m xs, Y xs + code o enc x₀ l f u m xs)) φ)) t := by
      rw [law_layer (S := wide S S.V J) h t l (routine o enc x₀ f m) k' _
        (fun x => u (point o x₀ (walk enc (f x.1) (get x.2) m))) fun x => law_once hu (point_marked h₀ _),
        shift_holds o enc x₀ l f u hm.le]
    rw [around, dif_pos hm, call _ fun _ => 0, law_step, swap_in o enc x₀ l f u ⟨m, hm⟩,
      law_around h₀ hu hJ hf ψ n (m + 1) _ (by omega), law_step, swap_out o enc x₀ l f u ⟨m, hm⟩,
      call _ fun xs => -code o enc x₀ l f u m xs]
    simp only [neg_add_cancel]
theorem law_unrolled (hi : ∀ x, o x → Injective (enc x)) (hs : Still o h) (hJ : 0 < J) {o' : Q → Bool} {τ : Tree S Q R α}
    {q d c : ℕ} (hc : τ.Caps o' (Ends o enc · (J + 1)) q d c) (ψ : S.Basis → ℂ) (t : σ) :
    lawWith h ((unrolled o enc J τ).shadow (Unrolled.beside split 0 ψ)) t = lawWith h (τ.shadow ψ) t := by
  induction τ generalizing q d c ψ t with
  | ret a => rfl
  | draw p k ih => exact bind_congr_on fun b hb => ih b (hc b hb) ψ t
  | ask x k ih => exact congrArg (h x t).bind (funext fun r => ih r.1 (hc.2 r.1) ψ r.2)
  | act m op k ih =>
    simp only [unrolled, Tree.shadow, lawWith, born_widen, widen_mulVec]
    exact congrArg (born op ψ).bind (funext fun i => ih i (hc.2 i) _ t)
  | layer l f k ih =>
    obtain ⟨hf, _, _, hk⟩ := hc
    obtain ⟨u, hu⟩ := exists_codes enc hs t
    rw [unrolled]
    split
    · rename_i hx
      have z (φ) : Unrolled.beside split 0 φ = holds (fun xs => (filled (j := J) o enc hx.choose l f u 0 xs, 0)) φ :=
        funext fun _ => by unfold Unrolled.beside holds; congr
      rw [z, law_around hx.choose_spec hu hJ hf ψ J 0 _ (Nat.zero_add J), ← z, ih hk,
        law_layer h t l f k ψ _ fun x => law_routine (x₀ := hx.choose) hi hu (ends_plain (hf x))]
    · rename_i hx
      have e (x) : f x = .ret (out (f x)) := by
        have := hf x
        generalize f x = p at this
        cases p with
        | ret b => rfl
        | draw p k => exact this.elim
        | ask y k => exact absurd ⟨y, this.1⟩ hx
      have z (φ) : Unrolled.beside split 0 φ = holds (S := S) (V := S.V) (j := J) (fun _ => 0) φ :=
        funext fun _ => by unfold Unrolled.beside holds; congr
      rw [law_step, z, adds_holds enc l f _ (fun x => out (f x)) ψ fun xs i _ => by rw [e (xs i), walk_ret], ← z, ih hk,
        law_layer h t l f k ψ (fun x => out (f x)) fun x => by rw [e x]; rfl]
theorem unrollLast : UnrollLast := fun _ _ _ _ A o _ j _ _ _ enc hj hi hm hc => by
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
  rw [show 2 * (J + 1) - 1 = 2 * J + 1 by omega]
  exact ⟨⟨wide A.S A.S.V J, Unrolled.beside split 0 A.start, fun i => unrolled o enc J (A.tree i)⟩, AddEquiv.refl _,
    (mass_beside split 0 A.start).trans hm, fun i => caps_unrolled (hc i), fun i => skel_unrolled (A.tree i),
    fun i _ _ t hs => law_unrolled hi hs (by omega) (hc i) A.start t⟩
/-- The same for the named circuit. -/
theorem unrollsLast {I : Type} (B : Quantum.Attacker I Q R α) {o c : Q → Bool} {enc : (x : Q) → R x → B.S.V} {j q d h : ℕ}
    (hj : 2 ≤ j) (hi : ∀ x, o x → Injective (enc x)) (u : B.Meets c (Ends o enc · j) q d h) :
    (unrolledLast B o enc j).Meets c (Once o enc) ((2 * j - 1) * q) ((2 * j - 1) * d) h ∧
      ∀ i (σ : Type) (g : (x : Q) → σ → PMF (R x × σ)) t, Still o g →
        lawWith g (B.shadow i) t = lawWith g ((unrolledLast B o enc j).shadow i) t := by
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
  rw [show 2 * (J + 1) - 1 = 2 * J + 1 by omega]
  exact ⟨⟨(mass_beside split 0 B.start).trans u.1, fun i => caps_unrolled (u.2 i)⟩,
    fun i _ _ t hs => (law_unrolled hi hs (by omega) (u.2 i) B.start t).symm⟩
end Common.Hop.Last
