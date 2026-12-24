import Sylvanite.Spec.Math.Uc.QRel
import Sylvanite.Proof.Math.Uc.MeaningBase
import Sylvanite.Proof.Math.Oracle.Sim
/-! Two simulators, possibly in different worlds, whose steps are related give related ideal runs. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

/-- From states in `P`, the two programs give results and states in `Ψ`. -/
def Joint {X X' τ τ' α β : Type} {RX : X → Type} {RX' : X' → Type} (h : ∀ x, τ → PMF (RX x × τ))
    (h' : ∀ x, τ' → PMF (RX' x × τ')) (P : τ → τ' → Prop) (c : Comp X RX α) (c' : Comp X' RX' β)
    (Ψ : α → β → τ → τ' → Prop) : Prop :=
  ∀ u u', P u u' → Lift (fun o o' => Ψ o.1 o'.1 o.2 o'.2) 0 (c.run h u) (c'.run h' u')

namespace Joint
variable {X X' τ τ' α β γ δ : Type} {RX : X → Type} {RX' : X' → Type} {h : ∀ x, τ → PMF (RX x × τ)}
  {h' : ∀ x, τ' → PMF (RX' x × τ')} {P : τ → τ' → Prop} {c : Comp X RX α} {c' : Comp X' RX' β}
  {Ψ : α → β → τ → τ' → Prop} {Θ : γ → δ → τ → τ' → Prop}

theorem pure {a : α} {b : β} (e : ∀ u u', P u u' → Ψ a b u u') :
    Joint h h' P (Pure.pure a) (Pure.pure b) Ψ := fun u u' p => Lift.pure (by exact e u u' p)

theorem bind {k : α → Comp X RX γ} {k' : β → Comp X' RX' δ} (e : Joint h h' P c c' Ψ)
    (e' : ∀ a b, Joint h h' (Ψ a b) (k a) (k' b) Θ) : Joint h h' P (c >>= k) (c' >>= k') Θ :=
  fun u u' p => by
    rw [run_bind, run_bind]
    simpa using (e u u' p).bind fun a _ b _ q => e' _ _ _ _ q

theorem map {k : α → γ} {k' : β → δ} (e : Joint h h' P c c' Ψ)
    (e' : ∀ a b u u', Ψ a b u u' → Θ (k a) (k' b) u u') : Joint h h' P (k <$> c) (k' <$> c') Θ :=
  e.bind fun a b => pure (e' a b)

theorem mono {P' : τ → τ' → Prop} {Ψ' : α → β → τ → τ' → Prop} (e : Joint h h' P c c' Ψ)
    (p : ∀ u u', P' u u' → P u u') (q : ∀ a b u u', Ψ a b u u' → Ψ' a b u u') :
    Joint h h' P' c c' Ψ' := fun u u' r => (e u u' (p _ _ r)).mono (fun _ _ => q _ _ _ _) le_rfl

theorem of_pre {p : Prop} (e : p → Joint h h' P c c' Ψ) :
    Joint h h' (fun u u' => p ∧ P u u') c c' Ψ := fun u u' r => e r.1 u u' r.2

/-- Related handlers for one program. -/
theorem sim {Y σ σ' : Type} {RY : Y → Type} {k : ∀ y, σ → Comp X RX (RY y × σ)}
    {k' : ∀ y, σ' → Comp X' RX' (RY y × σ')} {Φ : σ → σ' → τ → τ' → Prop}
    (e : ∀ y s s', Joint h h' (Φ s s') (k y s) (k' y s') fun o o' u u' => o.1 = o'.1 ∧ Φ o.2 o'.2 u u')
    (c : Comp Y RY α) (s s') : Joint h h' (Φ s s') (c.sim k s) (c.sim k' s')
      fun o o' u u' => o.1 = o'.1 ∧ Φ o.2 o'.2 u u' := by
  induction c generalizing s s' with
  | pure a => exact pure fun _ _ p => ⟨rfl, p⟩
  | query y c ih =>
    refine (e y s s').bind ?_
    rintro ⟨a, s⟩ ⟨b, s'⟩
    exact of_pre fun (e : a = b) => e ▸ ih a s s'
  | sample p c ih => exact fun u u' r => Lift.bind_same _ fun b _ => ih b s s' u u' r

end Joint

namespace Final.Uc
open Model
variable {Q Q' O Leak α : Type} {R : Q → Type} {R' : Q' → Type} (S : Scheme Q R Leak) {M : Model Q R}
  {M' : Model Q' R'} {W : World Q R O} {W' : World Q' R' O} {X : Simulator M W Leak} {X' : Simulator M' W' Leak} {free : Q → Prop}
  {τ τ' : Type} {h : ∀ x, τ → PMF (SumR W.M.RE (SumR R fun _ => O) x × τ)}
  {h' : ∀ x, τ' → PMF (SumR W'.M.RE (SumR R' fun _ => O) x × τ')}

theorem spend_corrupt {f g : Fn} {i t n} (e : f.spend i t n = some g) : g.corrupt = f.corrupt := by
  unfold Fn.spend at e; split_ifs at e <;> cases e <;> rfl

theorem settle_corrupt {f : Fn} {pre v s resp l is g} (e : f.settle pre v s resp l = some (is, g)) :
    g.corrupt = f.corrupt := by
  unfold Fn.settle at e
  dsimp only at e
  split_ifs at e
  all_goals
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, _, _, _, e⟩ := e
    split at e
    · split_ifs at e <;> simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at e <;> obtain ⟨_, e, _, rfl⟩ := e
      exacts [e ▸ rfl, spend_corrupt e]
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨_, rfl, _, rfl⟩ := e; rfl

/-- Equal answers and books, related simulators. -/
abbrev Post {β σ σ' : Type} (Φ : List ℕ → σ → σ' → τ → τ' → Prop) (o : β × σ × Fn) (o' : β × σ' × Fn)
    (u : τ) (u' : τ') : Prop := o.1 = o'.1 ∧ o.2.2 = o'.2.2 ∧ Φ o.2.2.corrupt o.2.1 o'.2.1 u u'

/-- `Φ` relates the states, given the corrupt keys. -/
structure Twin (X : Simulator M W Leak) (X' : Simulator M' W' Leak)
    (h : ∀ x, τ → PMF (SumR W.M.RE (SumR R fun _ => O) x × τ))
    (h' : ∀ x, τ' → PMF (SumR W'.M.RE (SumR R' fun _ => O) x × τ'))
    (Φ : List ℕ → X.σ → X'.σ → τ → τ' → Prop) : Prop where
  bytes : W.bytes = W'.bytes
  mono : ∀ cor i t t' u u', Φ cor t t' u u' → Φ (i :: cor) t t' u u'
  call : ∀ q t t' f, Joint h h' (Φ f.corrupt t t') (sim X (.inr q) (t, f)) (sim X' (.inr q) (t', f)) (Post Φ)
  read : ∀ p cor t t', Joint h h' (Φ cor t t') (read (W := W) p) (read (W := W') p)
    fun a b u u' => a = b ∧ Φ cor t t' u u'

variable {Φ : List ℕ → X.σ → X'.σ → τ → τ' → Prop}

theorem Twin.reads (T : Twin X X' h h' Φ) (tag cor t t') (l : List (Index × Bytes)) :
    Joint h h' (Φ cor t t') (l.mapM fun p => W.bytes <$> Uc.read (W := W) (p.1, tag, p.2))
      (l.mapM fun p => W'.bytes <$> Uc.read (W := W') (p.1, tag, p.2))
      fun a b u u' => a = b ∧ Φ cor t t' u u' := by
  induction l with
  | nil => exact .pure fun _ _ p => ⟨rfl, p⟩
  | cons a l ih =>
    simp only [List.mapM_cons]
    refine .bind (Ψ := fun a b u u' => a = b ∧ Φ cor t t' u u')
      ((T.read _ cor t t').map fun _ _ _ _ p => ⟨by rw [p.1, T.bytes], p.2⟩) fun a b => .of_pre ?_
    rintro rfl
    exact ih.bind fun _ _ => .pure fun _ _ p => ⟨by rw [p.1], p.2⟩

theorem Twin.next (T : Twin X X' h h' Φ) {β β' : Type} {Θ : β → β' → τ → τ' → Prop} (q t t' f)
    {k : _ → W.M.Prog β} {k' : _ → W'.M.Prog β'}
    (e : ∀ a t t' (g : Fn), Joint h h' (Φ g.corrupt t t') (k (a, t, g)) (k' (a, t', g)) Θ) :
    Joint h h' (Φ f.corrupt t t') (sim X (.inr q) (t, f) >>= k) (sim X' (.inr q) (t', f) >>= k') Θ := by
  refine (T.call q t t' f).bind ?_
  rintro ⟨a, t, g⟩ ⟨b, t', g'⟩
  refine .of_pre ?_
  rintro (rfl : a = b)
  refine .of_pre ?_
  rintro (rfl : g = g')
  exact e a t t' g

theorem Twin.moved (T : Twin X X' h h' Φ) {S' : Scheme Q' R' Leak} (e₁ : S'.reqId = S.reqId)
    (e₂ : S'.nOut = S.nOut) {free' : Q' → Prop} (v lim) (q : Call fun _ : Q => False) (t t' f) :
    Joint h h' (Φ f.corrupt t t') (functionality S X v lim q (t, f))
      ((moveCall (R := R) (free' := free') q).sim (idealStep S' X' v lim) (t', f)) (Post Φ) := by
  have done : ∀ {β} (a : β) t t' (g : Fn), Joint h h' (Φ g.corrupt t t') (Pure.pure (a, t, g))
      (Pure.pure (a, t', g)) (Post Φ) := fun _ _ _ _ => .pure fun _ _ p => ⟨rfl, rfl, p⟩
  cases q <;> simp only [moveCall, Model.call, sim_ask, idealStep]
  case hash x e => exact e.elim
  case key src => exact T.next _ _ _ _ fun _ _ _ _ => .pure fun _ _ p => ⟨rfl, rfl, p⟩
  case corrupt i =>
    dsimp only [Uc.functionality]; (try rw [e₁]); (try rw [e₂]); split
    · exact done _ _ _ _
    · exact (T.call _ t t' { f with corrupt := i :: f.corrupt }).mono (fun _ _ => T.mono _ _ _ _ _ _)
        fun _ _ _ _ p => p
  case upkeep i =>
    dsimp only [Uc.functionality]; (try rw [e₁]); (try rw [e₂]); split
    exacts [done _ _ _ _, T.call _ _ _ _]
  case eval i tag req =>
    dsimp only [Uc.functionality]; (try rw [e₁]); (try rw [e₂]); split
    · exact done _ _ _ _
    refine T.next _ _ _ _ fun a t t' g => ?_
    dsimp only; split
    · exact done _ _ _ _
    have : (g.grant S.reqId S.nOut i tag req).corrupt = g.corrupt := by unfold Fn.grant; split <;> rfl
    rw [← this]
    exact T.next _ _ _ _ fun _ _ _ _ => .pure fun _ _ p => ⟨rfl, rfl, p⟩
  case value i tag x =>
    dsimp only [Uc.functionality]; (try rw [e₁]); (try rw [e₂]); split
    · exact done _ _ _ _
    refine T.next _ _ _ _ fun a t t' g => ?_
    dsimp only; split
    · exact done _ _ _ _
    exact (T.read _ _ t t').map fun _ _ _ _ p => ⟨by rw [p.1, T.bytes], rfl, p.2⟩
  case check i tag x y =>
    dsimp only [Uc.functionality]; (try rw [e₁]); (try rw [e₂]); split
    · exact done _ _ _ _
    refine T.next _ _ _ _ fun a t t' g => ?_
    have last : ∀ b : Bool, Joint h h' (Φ g.corrupt t t')
        ((fun o => ((o.1, b), o.2)) <$> sim X (.inr (.verdict i tag x.length y.length b)) (t, g))
        ((fun o => ((o.1, b), o.2)) <$> sim X' (.inr (.verdict i tag x.length y.length b)) (t', g))
        (Post Φ) := fun b => (T.call _ t t' g).map fun _ _ _ _ p => ⟨by rw [p.1], p.2⟩
    dsimp only; split
    · refine .bind (Ψ := fun a b u u' => a = b ∧ Φ g.corrupt t t' u u')
        ((T.read _ _ t t').map fun _ _ _ _ p => ⟨by rw [p.1, T.bytes], p.2⟩) fun a b => .of_pre ?_
      rintro rfl; exact last a
    · exact last false
  case cli q =>
    cases q with
    | load ld => exact T.next _ _ _ _ fun _ _ _ _ => .pure fun _ _ p => ⟨rfl, rfl, p⟩
    | start k tag xs =>
      dsimp only [Uc.functionality]; (try rw [e₁]); (try rw [e₂]); split
      · exact .pure fun _ _ p => ⟨rfl, rfl, p⟩
      · exact T.next _ _ _ _ fun _ _ _ _ => .pure fun _ _ p => ⟨rfl, rfl, p⟩
    | finish j resp =>
      dsimp only [Uc.functionality]; (try rw [e₁]); (try rw [e₂]); split
      · exact done _ _ _ _
      split
      · exact done _ _ _ _
      refine T.next _ _ _ _ fun a t t' g => ?_
      dsimp only; split
      · exact .pure fun _ _ p => ⟨rfl, rfl, p⟩
      · rename_i s _ _ _ is g' e
        have : g'.corrupt = g.corrupt := by
          split at e
          · exact (settle_corrupt e :)
          · cases e
        exact (T.reads _ _ t t' _).map fun _ _ _ _ p => ⟨by rw [p.1], rfl, this ▸ p.2⟩

section
variable {M' : Model Q R} {W' : World Q R O} {h' : ∀ x, τ' → PMF (SumR W'.M.RE (SumR R fun _ => O) x × τ')}

theorem Twin.functionality {X' : Simulator M' W' Leak} {Φ : List ℕ → X.σ → X'.σ → τ → τ' → Prop}
    (T : Twin X X' h h' Φ) (v lim) (q : Call free) (hq : ∀ x e, q ≠ .hash x e)
    (t t' f) : Joint h h' (Φ f.corrupt t t') (functionality S X v lim q (t, f))
      (functionality S X' v lim q (t', f)) (Post Φ) := by
  have := fun q => T.moved S (S' := S) rfl rfl (free' := free) v lim q t t' f
  cases q with
  | hash => exact absurd rfl (hq _ _)
  | key a =>
    have := this (.key a)
    simp only [moveCall, Model.call, sim_ask, idealStep] at this
    exact this
  | corrupt a =>
    have := this (.corrupt a)
    simp only [moveCall, Model.call, sim_ask, idealStep] at this
    exact this
  | upkeep a =>
    have := this (.upkeep a)
    simp only [moveCall, Model.call, sim_ask, idealStep] at this
    exact this
  | eval a b c =>
    have := this (.eval a b c)
    simp only [moveCall, Model.call, sim_ask, idealStep] at this
    exact this
  | value a b c =>
    have := this (.value a b c)
    simp only [moveCall, Model.call, sim_ask, idealStep] at this
    exact this
  | check a b c d =>
    have := this (.check a b c d)
    simp only [moveCall, Model.call, sim_ask, idealStep] at this
    exact this
  | cli a =>
    have := this (.cli a)
    simp only [moveCall, Model.call, sim_ask, idealStep] at this
    cases a <;> dsimp only [Uc.functionality] at this ⊢ <;> exact this

/-- The same environment against both simulators. -/
theorem Twin.run {X' : Simulator M W' Leak} {Φ : List ℕ → X.σ → X'.σ → τ → τ' → Prop}
    (T : Twin X X' h h' Φ)
    (adv : ∀ q t t' f, Joint h h' (Φ f.corrupt t t') (sim X (.inl q) (t, f)) (sim X' (.inl q) (t', f)) (Post Φ))
    (hash : ∀ q, free q → ∀ cor t t', Joint h h' (Φ cor t t') (hash (W := W) q) (hash (W := W') q)
      fun a b u u' => a = b ∧ Φ cor t t' u u') (v lim) (Z : Env M free Leak α) {u u'}
    (h0 : Φ [] X.init X'.init u u') :
    ((Prod.fst <$> Z.sim (idealStep S X v lim) (X.init, {})).run h u).map Prod.fst =
      ((Prod.fst <$> Z.sim (idealStep S X' v lim) (X'.init, {})).run h' u').map Prod.fst := by
  have := Joint.sim (h := h) (h' := h') (k := idealStep S X v lim) (k' := idealStep S X' v lim)
    (Φ := fun s s' u u' => s.2 = s'.2 ∧ Φ s.2.corrupt s.1 s'.1 u u') (by
      rintro q ⟨t, f⟩ ⟨t', _⟩
      refine .of_pre ?_
      rintro (rfl : f = _)
      rcases q with q | q
      · exact adv q t t' f
      by_cases e : ∃ x e, q = .hash x e
      · obtain ⟨x, e, rfl⟩ := e
        exact (hash x e _ t t').map fun _ _ _ _ p => ⟨p.1, rfl, p.2⟩
      · exact T.functionality S v lim q (fun x e' h => e ⟨x, e', h⟩) t t' f) Z (X.init, {}) (X'.init, {})
  exact close_zero (((this.map (k := Prod.fst) (k' := Prod.fst) (Θ := fun a b _ _ => a = b)
    fun _ _ _ _ p => p.1) u u' ⟨rfl, h0⟩).close fun _ _ e => e)

end

end Final.Uc
end Sylvanite
