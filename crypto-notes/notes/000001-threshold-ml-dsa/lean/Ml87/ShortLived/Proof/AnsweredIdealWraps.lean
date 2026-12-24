import Ml87.ShortLived.Proof.AnsweredPlan
import Ml87.ShortLived.Proof.QuantumLayer
import Ml87.Common.Hops.Main
-- A copy of `ShortLived.Proof.AnsweredIdealWraps` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The two wrappers as layers

`skip` and `noting` forward each call of `H` and make none of their own, so the rules on oracles pass through them unchanged. -/
noncomputable section
namespace ShortLived.Answered
open Common Common.Hop ShortLived Classical Function

/-! ## Layers with no private oracle -/
section Bare
variable {I Q Q' α α' β σ C : Type} {R : Q → Type} {R' : Q' → Type}
/-- A program on the calls below, as the code of a layer with no private oracle. -/
def below (p : Prog Q' R' β) : Prog (Q' ⊕ Empty) (Two R' Nothing) β := p.via fun z => call (R := Two R' Nothing) (.inl z)
theorem aside_below (p : Prog Q' R' β) : aside (V' := Nothing) (fun e : Empty => e.elim) (below p) = p := by
  have e (T) : (below p).serve (keeps (V' := Nothing) fun e : Empty => e.elim) T = (·, T) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
  rw [aside, e, Functor.map_map, id_map']
/-- The layer that keeps its input, serves moves by `h` from the state `s₀` and ends with `f`. -/
def bare (h : I → (x : Q) → σ → Prog Q' R' (R x × σ)) (s₀ : σ) (f : I → α → σ → α') : Layer I R α I R' α' where
  σ := I × σ
  Z := Empty
  V := Nothing
  ν := fun e => e.elim
  first i := pure (i, i, s₀)
  host x s := below ((fun r => (r.1, s.1, r.2)) <$> h s.1 x s.2)
  last out s := pure (f s.1 out s.2)
theorem serve_input (h : I → (x : Q) → σ → Prog Q' R' (R x × σ)) (i : I) (p : Prog Q R α) (s : σ) :
    p.serve (fun x (t : I × σ) => (fun r => (r.1, t.1, r.2)) <$> h t.1 x t.2) (i, s) =
      (fun r => (r.1, i, r.2)) <$> p.serve (h i) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    show ((fun r => (r.1, i, r.2)) <$> h i x s) >>= _ = _ <$> (h i x s >>= _)
    rw [bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem bare_run (h : I → (x : Q) → σ → Prog Q' R' (R x × σ)) (s₀ : σ) (f : I → α → σ → α') (A : I → Prog Q R α) (i : I) :
    (bare h s₀ f).run A i = (fun r => f i r.1 r.2) <$> (A i).serve (h i) s₀ := by
  rw [← aside_below ((fun r => f i r.1 r.2) <$> (A i).serve (h i) s₀)]
  have e : (fun r : α × σ => f i r.1 r.2) <$> (A i).serve (h i) s₀ = (fun r : α × I × σ => f r.2.1 r.1 r.2.2) <$>
      (A i).serve (fun x (t : I × σ) => (fun r => (r.1, t.1, r.2)) <$> h t.1 x t.2) (i, s₀) := by
    rw [serve_input, Functor.map_map]
  rw [e]
  unfold Layer.run bare below
  refine congrArg _ ?_
  rw [Common.via_map, Common.via_serve, pure_bind, bind_pure_comp]
theorem spends_below {o' : Q' → Bool} {p : Prog Q' R' β} (hp : p.Calls o' 0) {X : β → ℕ → Prop} (hX : ∀ b, X b 0) :
    Law.Spends (onBelow o') (below p) 0 X := by
  induction p with
  | ret b => exact hX b
  | draw q k ih => exact fun b _ => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => by rw [Nat.zero_sub]; exact ih r (Nat.zero_sub _ ▸ hp.2 r)⟩
theorem under_id_zero (v : Rules) : v.under id 0 = v := by
  obtain ⟨⟨a, b, c, d, e, f, g⟩, s⟩ := v
  simp only [Rules.under, Gains.under, id, mul_zero, add_zero]
theorem bare_rules {h : I → (x : Q) → σ → Prog Q' R' (R x × σ)} {s₀ : σ} {f : I → α → σ → α'} {o : Q → Bool} {o' : Q' → Bool}
    [Nonempty I] (prof : (bare h s₀ f).Profile o o' id) (quiet : ∀ i x s, ¬ o x → (h i x s).Calls o' 0) {A : I → Prog Q R α}
    {v : Rules} (hv : v.Bounds o A) : v.Bounds o' ((bare h s₀ f).run A) := by
  have mine (p : Prog Q R α) : ∀ s, (bare h s₀ f).Mine o (onBelow o') p s 0 := by
    induction p with
    | ret a => intro s; exact trivial
    | draw q k ih => intro s; exact fun b _ => ih b s
    | ask x k ih =>
      intro s
      simp only [Common.Layer.Mine]
      split_ifs with hx
      · exact fun r => ih r s
      · exact spends_below (quiet s.1 x s.2 hx).map fun b => ih b.1 b.2
  have k := rulesPass _ _ _ _ _ _ _ _ (bare h s₀ f) _ _ _ prof ⟨(Classical.arbitrary I, s₀)⟩ A v 0 (fun i => mine (A i) (i, s₀)) hv
  rwa [under_id_zero] at k
theorem leaves_served {X : α → Prop} {p : Prog Q R α} (hp : Leaves X p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => X r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw q k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true (h x s)) fun r _ => ih r.1 (hp r.1) r.2
end Bare

/-! ## The wrappers -/
variable {S : Signer}
variable (S) in
/-- `skip i` as a layer. -/
def skipLayer (i : ℕ) : Layer (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) (Bytes × List Sig) (Rho × Mat)
    (Move.Reply (X := S.X) (Off := S.Off)) (Bytes × List Sig) := bare (skipStep i) (false, false) fun _ out _ => out
theorem skip_eq_run (i : ℕ) (𝒜 : Adversary S) : skip i 𝒜 = (skipLayer S i).run 𝒜 :=
  funext fun a => (bare_run (skipStep i) (false, false) (fun _ out _ => out) 𝒜 a).symm
theorem profile_skip (i : ℕ) : (skipLayer S i).Profile Move.isHash Move.isHash id := fun x s hx => by
  cases x with
  | hash y => exact ⟨call (R := Two Move.Reply Nothing) (.inl (.hash y)), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  | _ => cases hx
/-- One move of `skip` makes at most the same move below. -/
theorem calls_skipStep {o : Move S.X S.Off → Bool} (i : ℕ) (a : Rho × Mat) (x : Move S.X S.Off) (t : Bool × Bool) :
    (skipStep i a x t).Calls o (o x).toNat := by
  cases x with
  | hash y => exact ⟨le_rfl, fun _ => trivial⟩
  | key r k => exact ⟨le_rfl, fun _ => trivial⟩
  | answer k =>
    rw [skipStep]; split_ifs
    · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
  | «open» k m r f =>
    rw [skipStep]; split_ifs
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact fun _ => trivial
    · trivial
theorem rules_skip (i : ℕ) {𝒜 : Adversary S} {v : Rules} (hv : v.Bounds Move.isHash 𝒜) : v.Bounds Move.isHash (skip i 𝒜) := by
  rw [skip_eq_run]
  exact bare_rules (profile_skip i) (fun a x s hx => (calls_skipStep i a x s).mono (by simp [hx])) hv
theorem leaves_skip (i : ℕ) {𝒜 : Adversary S} {X : Bytes × List Sig → Prop} (h : ∀ a, Leaves X (𝒜 a)) (a) :
    Leaves X (skip i 𝒜 a) := Hop.leaves_bind (leaves_served (h a) _ _) fun _ k => k
variable (S) in
/-- `noting` as a layer. -/
def notingLayer : Layer (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) (Bytes × List Sig) (Rho × Mat)
    (Env.Move.Reply (X := S.X) (Off := S.Off)) Noted := bare (fun _ => notingStep) (fun _ => none) fun a out N => (a, out, N)
theorem noting_eq_run (𝒜 : Adversary S) : noting 𝒜 = (notingLayer S).run 𝒜 :=
  funext fun a => (bare_run (fun _ => notingStep) (fun _ => none) (fun a out N => ((a, out, N) : Noted)) 𝒜 a).symm
theorem calls_notingStep {o : Env.Move S.X S.Off → Bool} (x : Move S.X S.Off) (N : Notes) :
    (notingStep x N).Calls o (o (.core x)).toNat := by
  cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem rules_noting {𝒜 : Adversary S} {v : Rules} (hv : v.Bounds Move.isHash 𝒜) : v.Bounds Env.Move.isHash (noting 𝒜) := by
  rw [noting_eq_run]
  refine bare_rules (fun x s hx => ?_) (fun a x s hx => (calls_notingStep x s).mono ?_) hv
  · cases x with
    | hash y =>
      exact ⟨call (R := Two Env.Move.Reply Nothing) (.inl (.core (.hash y))), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    | _ => cases hx
  · cases x with
    | hash y => exact absurd rfl hx
    | _ => exact le_rfl
theorem no_write {α : Type} (p : Prog (Move S.X S.Off) Move.Reply α) (N : Notes) :
    Law.Calls Env.Move.isWrite (p.serve notingStep N) 0 := by
  induction p generalizing N with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b N
  | ask x k ih => cases x <;> exact ⟨le_rfl, fun r => ih r _⟩
theorem law_calls_map {Q α β : Type} {R : Q → Type} {o : Q → Bool} (f : α → β) {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) :
    Law.Calls o (f <$> p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_apartTest (x : Noted) (t ss) {w : ℕ} (hw : x.2.1.2.length ≤ w) :
    (apartTest x t ss).Calls (fun _ => true) (8 * w + 2) := by
  have one : ∀ x : Bytes, (call x : Prg Out).Calls (fun _ => true) 1 := fun x => Prog.Calls.call_one x
  unfold apartTest
  cases t with
  | none => trivial
  | some t =>
    exact Prog.Calls.bind_le (Layers.calls_list fun s => Prog.Calls.accepts one _ _ _ s) (fun _ =>
      Prog.Calls.bind (Layers.calls_list fun s => (Prog.Calls.recompute one _ _ s).map) fun _ =>
        Prog.Calls.bind (b := 0) (Prog.Calls.digest one _ _) fun _ => trivial) (by omega)

theorem wraps : Wraps := fun _ i _ _ _ =>
  ⟨fun _ => law_calls_map _ (no_write _ _), fun hw a => Hop.leaves_bind (leaves_served (leaves_skip i hw a) _ _)
    fun _ k t ss => calls_apartTest _ t ss k, fun hv => rules_noting (rules_skip i hv)⟩
end ShortLived.Answered
