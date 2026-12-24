import MoulinCores.Statement.Engine.Early
import MoulinCores.Proof.Engine.Heard

/-! # Early calls for weights: the hosts with three more calls, the client, and the steps -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Core
open scoped ENNReal
namespace Soon
variable [D : Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')
/-- A look at the weights with no test, the question whether the record fixes `J`, and the question for facts on the right side. -/
inductive More | peek (a : Name) (v : View) | fixed (a : Name) | fact
abbrev More.Reply (F : Frame p) : More → Type | peek .. => F.rings.Weights | fixed _ => Prop | fact => Prop
variable (F C C') in
abbrev Q := Core.Q F C C' ⊕ More
variable (F C C') in
abbrev QV : Q F C C' → Type := Two (Core.QV F C C') (More.Reply F)
def moreL : (x : More) → Left F C C' → O F C C' (x.Reply F × Left F C C')
  | .peek a v, u => (·, u) <$> look (.hash (.weights a v))
  | .fixed a, u => pure (u.1.Fixed u.2 a, u)
  | .fact, u => pure (True, u)
def moreR (Φ : F.Copy C C' → Desk F.rings → Prop) : (x : More) → Core.Right F C C' → O F C C' (x.Reply F × Core.Right F C C')
  | .peek a v, u => (·, u) <$> look (.hash (.weights a v))
  | .fixed a, u => pure (u.1.1.Fixed u.1.1.func a, u)
  | .fact, u => pure (Φ u.1.1 u.1.2.1, u)
/-- A host with these calls. -/
def widest {σ : Type} (h : (x : Core.Q F C C') → σ × Tab (ZV F C C') → PMF (Core.QV F C C' x × σ × Tab (ZV F C C')))
    (e : (x : More) → σ → O F C C' (x.Reply F × σ)) : (x : Q F C C') → σ × Tab (ZV F C C') → PMF (QV F C C' x × σ × Tab (ZV F C C'))
  | .inl x, u => h x u
  | .inr x, u => under (ro ν) e x u
abbrev soonL (key : Key) := widest (coreL N X key) moreL
abbrev soonT (key : Key) (Φ : F.Copy C C' → Desk F.rings → Prop) := widest (coreT N X key) (moreR Φ)
/-- The chance of a true result. -/
def odds {σ : Type} (A : Prog (Q F C C') (QV F C C') Prop) (h : (x : Q F C C') → σ → PMF (QV F C C' x × σ)) (s : σ) : ℝ≥0∞ :=
  mean (lawWith h A s) fun r => ind r.1

/-! ## The client -/
def core {γ : Type} (x : Prog (Core.Q F C C') (Core.QV F C C') γ) : Prog (Q F C C') (QV F C C') γ := x.via fun c => call (R := QV F C C') (.inl c)
def more (x : More) : Prog (Q F C C') (QV F C C') (x.Reply F) := call (R := QV F C C') (.inr x)
def front : Prog (Q F C C') (QV F C C') F.Front := call (R := QV F C C') (.inl (.inr .front))
/-- One call. If `strict` holds, weights also wait until the record fixes `J`. -/
def act (strict : Prop) : (c : F.RunCall C C') → Steps p → Prog (Q F C C') (QV F C C') (c.Reply × Steps p)
  | .inl (.inl c), k => (·, k) <$> core (Heard.lower c)
  | .inl (.inr (.ready a)), k => (fun s => (s.Ready C k a, k)) <$> front
  | .inl (.inr (.weights a v)), k => do
    let s ← front; let ok : Prop ← more (.fixed a)
    if s.Ready C k a ∧ (strict → ok) then (fun y => (some y, k)) <$> more (.peek a v) else pure (none, k)
  | .inr y, k => (fun s => ((), s.took k y.1 y.2)) <$> front
/-- The client asks for the facts first, and is lost once they fail. -/
def step (strict : Prop) (c : F.RunCall C C') (s : Steps p × Prop) : Prog (Q F C C') (QV F C C') (c.Reply × Steps p × Prop) := do
  let ok : Prop ← more .fact
  (fun r => (r.1, r.2, s.2 ∨ ¬ ok)) <$> act strict c s.1
/-- The adversary with the last test. -/
def client (strict : Prop) (P : F.RunEager C C' (Bytes × Sig)) (pk : PK) : Prog (Q F C C') (QV F C C') Prop := do
  let r ← P.serve (step strict) (0, False)
  let ok : Prop ← more .fact
  let y : Option Public × List Bytes ← call (R := QV F C C') (.inl (.inl (.inr ())))
  pure ((← accepts (fun z => call (R := QV F C C') (.inl (.inl (.inl (.inl z))))) 55 pk r.1.1 r.1.2) ∧ y.1 ≠ none ∧ r.1.1 ∉ y.2 ∧ ¬ r.2.2 ∧ ok)
/-- The facts read no hidden stream, and follow from the relation of the two sides. -/
structure Facts (key : Key) (Φ : F.Copy C C' → Desk F.rings → Prop) : Prop where
  hid : ∀ c t W, Φ { c with func := { c.func with hid := t } } W ↔ Φ c W
  rel : ∀ τ l r, @Over.Rel (D.withTau F τ) p F C C' N X key l r → Φ r.1.1 r.1.2.1
end Soon
open Soon

/-- **Beside the simulator, rounds that were sent show in the record.** -/
def InStep : Prop := ∀ (D : Draws) (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (key : Key)
  (P : F.MailEager C C' (Bytes × Sig)) (pk : PK) (t : F.Dg → F.Sources × F.Values), Given X →
  Soon.odds (client False (throughEarly X P) pk) (soonL N X key) (({}, first t), fun _ => none) ≤
    Soon.odds (client True (throughEarly X P) pk) (soonL N X key) (({}, first t), fun _ => none)
/-- **From the functionality to the translator's copy, for all callers.** -/
def Across : Prop := ∀ (D : Draws) (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (key : Key)
  (Φ : F.Copy C C' → Desk F.rings → Prop) (A : Prog (Soon.Q F C C') (Soon.QV F C C') Prop), Given X → Facts N X key Φ →
  (mean (unif _) fun τ => mean (unif _) fun t => Soon.odds A (@soonL (D.withTau F τ) p F C C' N X key) (({}, first t), fun _ => none)) ≤
    Soon.odds A (soonT N X key Φ) startR
/-- **The translator keeps its pledges.** -/
def Keeps : Prop := ∀ (ν : Vec 5 Short → PMF Pair) (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts),
  Given X → ∃ Φ, (∀ key, @Facts (drawsBy ν) p F C C' N X key Φ) ∧ ∀ P : Opened → F.RunEager C C' (Bytes × Sig),
    (mean ((ideal Stock.key).bind fun key => (opened key.2.1).map (key, ·)) fun kw =>
      Soon.odds (client True (P kw.2) kw.1.pub.pk) (@soonT (drawsBy ν) p F C C' N X kw.1 Φ) startR).toReal ≤
      Pr (gamePledged ν C C'.1 N fun w => translateEarly N X (P w))
/-- **A call under a digest costs the chance of a guess.** -/
def Guesses : Prop := ∀ (ν : Vec 5 Short → PMF Pair) (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (P : Opened → F.MailCaller C C' (Bytes × Sig)) (e : ℕ), (∀ w, (P w).Calls (fun | .inr (.weights ..) => true | _ => false) e) →
  onMessagesAnytime ν N X P ≤ e / Fintype.card F.Dg + onMessagesEarly ν N X fun w => labelled (P w)

end MoulinCores.Run
