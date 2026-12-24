import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Proof.Side
/-! # The own calls of two layers, of which the first has private oracles -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
open Classical Common Function Common.Hop Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.OnBytes (RingCall)
open MoulinMajority.Adaptive.OnBytes.Superposed.Beside (tally codeOf drawing own_of_flat right_bind reads_right)
open Common (Layer)
variable {G : Setup} {I Q J Q' Z α β γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {o : Q → Bool} {o' : Q' → Bool}

theorem flat_of_own {L : Layer I R α J R' β} {c : Q' ⊕ L.Z → Bool} {ν : (x : Q) → o x → PMF (R x)} {A : I → Prog Q R α} {n} (u : L.Own o c A n) (j) :
    Law.Calls c ((codeOf L).run (fun i => drawing o ν (A i)) j) n := by
  have all (p : Prog Q R α) : ∀ s n, L.Mine o c p s n → Law.Calls c (((drawing o ν p).serve L.host s).bind fun r => L.last r.1 r.2) n := by
    induction p with
    | ret a => exact fun _ _ u => u
    | draw d k ih => exact fun s n u b m => ih b s n (u b m)
    | ask x k ih =>
      intro s n u
      unfold drawing; unfold Layer.Mine at u; split_ifs at u ⊢ with h
      · exact fun r _ => ih r s n (u r)
      · rw [show (Prog.ask x fun r => drawing o ν (k r)).serve L.host s = (L.host x s).bind fun r => (drawing o ν (k r.1)).serve L.host r.2 from rfl,
          Law.bind_assoc, Law.calls_bind]
        exact u.imp fun r m e => ih _ _ _ e
  exact Law.calls_bind.2 ((u j).imp fun y m e => all _ _ _ e)
theorem calls_of_mine {L : Layer I R α J R' β} {c : Q' ⊕ L.Z → Bool} {w : ℕ} (pw : ∀ x s, o x → ∃ f, Law.Calls c f w ∧ L.host x s = (·, s) <$> f) {p : Prog Q R α} {s n k}
    (u : L.Mine o c p s n) (h : Law.Calls o p k) : Law.Calls c ((p.serve L.host s).bind fun r => L.last r.1 r.2) (n + w * k) := by
  induction p generalizing s n k with
  | ret a => exact Law.calls_mono u (Nat.le_add_right ..)
  | draw d f ih => exact fun b m => ih b (u b m) (h b m)
  | ask x f ih =>
    rw [show (Prog.ask x f).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl, Law.bind_assoc, Law.calls_bind]
    by_cases hx : o x
    · obtain ⟨g, hg, e⟩ := pw x s hx
      have h1 : 1 ≤ k := by simpa [hx] using h.1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [e]
      refine Law.spends_map.2 (Law.spends_of_calls hg (by rw [Nat.mul_succ]; omega) fun r m l => Law.calls_mono (ih r ((if_pos hx).mp u r) (h.2 r)) ?_)
      simp only [hx, Bool.toNat_true, Nat.add_sub_cancel, Nat.mul_succ] at l ⊢; omega
    · refine (Law.Spends.add ((if_neg hx).mp u) (w * k)).imp ?_
      rintro r _ ⟨j, v, rfl⟩
      simpa [hx] using ih r.1 v (h.2 r.1)
/-- The program with a fresh draw in place of each private call. -/
def loosen (μ : (z : Z) → PMF (V z)) (p : Prog (Q' ⊕ Z) (Two R' V) β) : Prog Q' R' β := p.via fun | .inl x => .ask x .ret | .inr z => .draw (μ z) .ret
theorem loosen_calls {μ : (z : Z) → PMF (V z)} {c : Q' → Bool} {p : Prog (Q' ⊕ Z) (Two R' V) β} {n} (h : Law.Calls (onBelow c) p n) : Law.Calls c (loosen μ p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d f ih => exact fun b m => ih b (h b m)
  | ask y f ih => rcases y with x | z; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, fun r _ => ih r (h.2 r)]
theorem spends_right {Z₀ : Type} {V₀ : Z₀ → Type} {p : Prog (RingCall G ⊕ Z) (Two RingCall.Reply V) β} {all n P} (h : Law.Spends (tally all) p n P) :
    Law.Spends (tally all) (right (V₀ := V₀) p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw d k ih => exact fun b m => ih b (h b m)
  | ask y k ih => rcases y with (_ | _ | _ | _ | _) | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable {L : Layer I R α J R' β} {U : Layer J R' β (Party G → Bytes) (RingCall.Reply (G := G)) Bool}
theorem inner_calls {μ : (z : Z) → PMF (V z)} (full : ∀ z v, v ∈ (μ z).support) {all} {p : Prog (Q' ⊕ Z) (Two R' V) β} {t n}
    (h : Law.Calls (tally all) (((loosen μ p).serve U.host t).bind fun r => U.last r.1 r.2) n) :
    Law.Calls (tally all) ((p.serve (U.inner V) t).bind fun r => right (U.last r.1 r.2)) n := by
  induction p generalizing t n with
  | ret a => exact reads_right h
  | draw d f ih => exact fun b m => ih b (h b m)
  | ask y f ih =>
    rcases y with x | z
    · replace h : Law.Calls (tally all) (((U.host x t).bind fun r => (loosen μ (f r.1)).serve U.host r.2).bind _) n := h
      show Law.Calls _ (((right (U.host x t)).bind fun r => (f r.1).serve (U.inner V) r.2).bind _) n
      rw [Law.bind_assoc, Law.calls_bind] at h ⊢
      exact (spends_right h).imp fun r _ v => ih r.1 v
    · exact ⟨Nat.zero_le _, fun v => ih v (h v (full z v))⟩
theorem code_two (A : I → Prog Q R α) (i) : (codeOf (L.comp U)).run A i =
    (right (U.first i)).bind fun y => (((codeOf L).run A y.1).serve (U.inner L.V) y.2).bind fun r => right (U.last r.1 r.2) := by
  refine (Law.bind_assoc ..).trans (congrArg _ (funext fun y : J × U.σ => ?_))
  refine (Law.map_bind ..).trans (Eq.trans ?_ (congrArg (Prog.bind · _) (Law.serve_bind ..)).symm)
  refine Eq.trans (congrArg _ (funext fun y => ?_)) (Law.bind_assoc ..).symm
  refine (congrArg (Prog.bind · _) (Law.serve_serve ..)).trans ((Law.map_bind ..).trans ?_)
  exact Eq.trans (Law.bind_assoc ..).symm (congrArg (Prog.bind · fun r => right (U.last r.1 r.2))
    (Law.serve_bind ((A y.1.1).serve L.host y.1.2) (fun r => L.last r.1 r.2) y.2)).symm
theorem own_comp {ν : (x : Q) → o x → PMF (R x)} (full : ∀ x h r, r ∈ (ν x h).support) {μ : (z : L.Z) → PMF (L.V z)} (full' : ∀ z v, v ∈ (μ z).support) {A : I → Prog Q R α} {all k m n w}
    (h₁ : L.Own o (onBelow o') A k) (h₂ : L.Own o (onBelow (!o' ·)) A m) (hU : ∀ B, Common.Sends o' B m → U.Own o' (tally all) B n)
    (pw : ∀ x s, o' x → ∃ f, Law.Calls (tally all) f w ∧ U.host x s = (·, s) <$> f) : (L.comp U).Own o (tally all) A (n + w * k) := by
  refine own_of_flat full fun i => ?_
  rw [code_two]
  refine Law.calls_bind.2 (Law.Spends.imp (spends_right ((hU (fun j => loosen μ ((codeOf L).run (fun i => drawing o ν (A i)) j)) (fun j => loosen_calls (flat_of_own h₂ j)) i).add (w * k))) ?_)
  rintro y _ ⟨j, v, rfl⟩
  exact inner_calls full' (calls_of_mine pw v (loosen_calls (flat_of_own h₁ _)))
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed
