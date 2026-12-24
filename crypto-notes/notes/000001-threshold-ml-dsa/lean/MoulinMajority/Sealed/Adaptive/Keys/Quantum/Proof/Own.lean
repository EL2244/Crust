import MoulinMajority.Sealed.Adaptive.Keys.Quantum.Proof.Lifted
/-! # A layer's own calls, read on a run with no call of an oracle -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Superposed.Beside
open Classical Common Function Common.Hop Shared.Games Moulin.Proof
open Common (Layer)
variable {G : Setup} {I Q J Q' K Q'' Z Z₀ α β γ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V₀ : Z₀ → Type} {o : Q → Bool}

/-- The program with a draw in place of each call of an oracle. -/
def drawing (o : Q → Bool) (ν : (x : Q) → o x → PMF (R x)) : Prog Q R α → Prog Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => drawing o ν (k b)
  | .ask x k => if h : o x then .draw (ν x h) fun r => drawing o ν (k r) else .ask x fun r => drawing o ν (k r)
variable {ν : (x : Q) → o x → PMF (R x)}
theorem flat_none (p : Prog Q R α) : Law.Calls o (drawing o ν p) 0 := by
  induction p with
  | ret a => trivial
  | draw d k ih => exact fun b _ => ih b
  | ask x k ih =>
    unfold drawing; split_ifs with h
    exacts [fun r _ => ih r, ⟨by simp [h], fun r => by rw [Nat.zero_sub]; exact ih r⟩]
theorem flat_sends {p : Prog Q R α} {n} (u : Law.Calls (!o ·) p n) : Law.Calls (!o ·) (drawing o ν p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun b m => ih b (u b m)
  | ask x k ih =>
    unfold drawing; split_ifs with h
    exacts [fun r _ => Law.calls_mono (ih r (u.2 r)) (Nat.sub_le ..), ⟨u.1, fun r => ih r (u.2 r)⟩]
theorem own_of_flat {L : Layer I R α J R' β} {c : Q' ⊕ L.Z → Bool} (full : ∀ x h r, r ∈ (ν x h).support) {A : I → Prog Q R α} {n}
    (u : ∀ j, Law.Calls c ((codeOf L).run (fun i => drawing o ν (A i)) j) n) : L.Own o c A n := by
  have all (p : Prog Q R α) : ∀ s n, Law.Calls c (((drawing o ν p).serve L.host s).bind fun r => L.last r.1 r.2) n → L.Mine o c p s n := by
    induction p with
    | ret a => exact fun _ _ u => u
    | draw d k ih => exact fun s n u b m => ih b s n (u b m)
    | ask x k ih =>
      intro s n u
      unfold drawing at u; unfold Layer.Mine; split_ifs at u ⊢ with h
      · exact fun r => ih r s n (u r (full x h r))
      · rw [show (Prog.ask x fun r => drawing o ν (k r)).serve L.host s = (L.host x s).bind fun r => (drawing o ν (k r.1)).serve L.host r.2 from rfl,
          Law.bind_assoc, Law.calls_bind] at u
        exact u.imp fun r m e => ih _ _ _ e
  exact fun j => (Law.calls_bind.1 (u j)).imp fun y m e => all _ _ _ e

theorem right_bind (p : Prog (Q ⊕ Z) (Two R V) β) (f : β → Prog (Q ⊕ Z) (Two R V) γ) : right (V₀ := V₀) (p.bind f) = (right p).bind fun b => right (f b) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask y k ih => rcases y with g | z <;> exact congrArg _ (funext ih)
variable {L : Layer I R α J R' β} {L' : Layer J R' β K R'' γ}
theorem serve_inner {δ : Type} [IsEmpty L.Z] (p : Prog (Q' ⊕ L.Z) (Two R' L.V) δ) (T t) :
    p.serve (L'.inner L.V) t = right ((Prod.fst <$> p.serve (Common.keeps L.ν) T).serve L'.host t) := by
  induction p generalizing T t with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext fun b => ih b T t)
  | ask y k ih =>
    rcases y with x | z
    · exact (congrArg _ (funext fun r => ih r.1 T r.2)).trans (right_bind (L'.host x t) _).symm
    · exact (IsEmpty.false z).elim
theorem code_comp [IsEmpty L.Z] (A : I → Prog Q R α) (i : K) : (codeOf (L.comp L')).run A i = right ((codeOf L').run (L.run A) i) := by
  have body (j : J) (t : L'.σ) : ((fun r => (r.1.1, r.1.2, r.2)) <$> (L.first j).serve (L'.inner L.V) t >>= fun y =>
      (A y.1).serve (L.comp L').host y.2 >>= fun r => (L.comp L').last r.1 r.2) =
      (L.first j >>= fun y => (A y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2).serve (L'.inner L.V) t >>=
        fun r => right (L'.last r.1 r.2) := by
    refine (Law.map_bind ..).trans (Eq.trans ?_ (congrArg (Prog.bind · _) (Law.serve_bind ..)).symm)
    refine Eq.trans (congrArg _ (funext fun y => ?_)) (Law.bind_assoc ..).symm
    refine (congrArg (Prog.bind · _) (Law.serve_serve ..)).trans ((Law.map_bind ..).trans ?_)
    exact Eq.trans (Law.bind_assoc ..).symm (congrArg (Prog.bind · fun r => right (L'.last r.1 r.2))
      (Law.serve_bind ((A y.1.1).serve L.host y.1.2) (fun r => L.last r.1 r.2) y.2)).symm
  refine Eq.trans ?_ (right_bind (L'.first i) _).symm
  refine (Law.bind_assoc ..).trans (congrArg _ (funext fun y : J × L'.σ => (body y.1 y.2).trans ?_))
  rw [serve_inner _ fun _ => none]
  exact (right_bind ..).symm
theorem reads_right {p : Prog (RingCall G ⊕ Z) (Two RingCall.Reply V) β} {all n} (h : Law.Calls (tally all) p n) : Law.Calls (tally all) (right (V₀ := V₀) p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun b m => ih b (h b m)
  | ask y k ih => rcases y with (_ | _ | _ | _ | _) | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem queried_right {p : Prog (RingCall G ⊕ Z) (Two RingCall.Reply V) β} {n} (h : Law.Plain queried p n) : Law.Plain queried (right (V₀ := V₀) p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact h
  | ask y k ih => rcases y with (_ | _ | _ | _ | _) | z <;> exact ⟨h.1, h.2.1, fun r => ih r (h.2.2 r)⟩
theorem pointwise_comp {o' : Q' → Bool} {U : Layer J R' β K (RingCall.Reply (G := G)) γ} (h : Law.Pointwise o (onBelow o') 1 L.host)
    (h' : Law.Pointwise o' queried 1 U.host) : Law.Pointwise o queried 1 (L.comp U).host := by
  refine h.nest (k' := 1) ?_
  rintro (x | z) s hx
  · obtain ⟨f, pl, e⟩ := h' x s hx
    exact ⟨right f, queried_right pl, (congrArg right e).trans (right_map ..)⟩
  · cases hx
end MoulinMajority.Adaptive.OnBytes.Superposed.Beside
