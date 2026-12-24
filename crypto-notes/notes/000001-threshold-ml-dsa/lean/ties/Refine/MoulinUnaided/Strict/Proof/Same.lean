import Refine.Feed.Proof.Reading
/-! # Two programs that are equal on all paths that can occur -/
noncomputable section
namespace Refine.MoulinUnaided.Strict
open Common Refine.Feed Function
variable {γ γ' Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- What a call asks of the state g of the world, and what its answer and the next state meet. -/
structure Rule (γ Q : Type) (R : Q → Type) where (pre : γ → Q → Prop) (post : γ → (x : Q) → R x → γ → Prop)
/-- No call asks anything or changes the state. -/
def Rule.free : Rule γ Q R := ⟨fun _ _ => True, fun g _ _ g' => g' = g⟩
/-- The programs agree on each path whose draws can occur and whose answers keep the rule, and end in P. -/
inductive Same (S : Rule γ Q R) (P : α → γ → Prop) : Prog Q R α → Prog Q R α → γ → Prop
  | ret {a g} : P a g → Same S P (.ret a) (.ret a) g
  | draw {β : Type} {d : PMF β} {k k' g} : (∀ b ∈ d.support, Same S P (k b) (k' b) g) → Same S P (.draw d k) (.draw d k') g
  | ask {x k k' g} : S.pre g x → (∀ r g', S.post g x r g' → Same S P (k r) (k' r) g') → Same S P (.ask x k) (.ask x k') g
abbrev Sure (S : Rule γ Q R) (P : α → γ → Prop) (p : Prog Q R α) (g : γ) : Prop := Same S P p p g
namespace Same
variable {S : Rule γ Q R} {S' : Rule γ' Q' R'} {P : α → γ → Prop} {P' : β → γ → Prop} {p p' : Prog Q R α} {g : γ}
theorem pure {a} (h : P a g) : Same S P (pure a) (pure a) g := .ret h
theorem bind {f f' : α → Prog Q R β} (e : Same S P p p' g) (e' : ∀ a g, P a g → Same S P' (f a) (f' a) g) :
    Same S P' (p >>= f) (p' >>= f') g := by
  induction e with
  | ret h => exact e' _ _ h
  | draw _ ih => exact .draw ih
  | ask h _ ih => exact .ask h ih
theorem mono {P₂ : α → γ → Prop} (e : Same S P p p' g) (m : ∀ a g, P a g → P₂ a g) : Same S P₂ p p' g := by
  induction e with
  | ret h => exact .ret (m _ _ h)
  | draw _ ih => exact .draw ih
  | ask h _ ih => exact .ask h ih
theorem map {f : α → β} (e : Same S P p p' g) (m : ∀ a g, P a g → P' (f a) g) : Same S P' (f <$> p) (f <$> p') g :=
  e.bind fun a g h => .ret (m a g h)
theorem of_eq (e : p' = p) (h : Sure S P p' g) : Same S P p p' g := e ▸ h
theorem ite {c : Prop} [Decidable c] {q q' : Prog Q R α} (e : c → Same S P p p' g) (e' : ¬ c → Same S P q q' g) :
    Same S P (if c then p else q) (if c then p' else q') g := by
  split_ifs with h; exacts [e h, e' h]
theorem sample {d : PMF α} (h : ∀ a ∈ d.support, P a g) : Sure S P (sample d) g := .draw fun a ha => .ret (h a ha)
/-- A host whose state t is linked to the state of the rule. -/
theorem serve {L : γ → σ → γ' → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : Same S P p p' g)
    (hh : ∀ x g t g', L g t g' → S.pre g x → Sure S' (fun r g' => ∃ g₂, S.post g x r.1 g₂ ∧ L g₂ r.2 g') (h x t) g') {t g'} (l : L g t g') :
    Same S' (fun r g' => ∃ g₂, P r.1 g₂ ∧ L g₂ r.2 g') (p.serve h t) (p'.serve h t) g' := by
  induction e generalizing t g' with
  | ret h => exact .ret ⟨_, h, l⟩
  | draw _ ih => exact .draw fun b hb => ih b hb l
  | ask pre _ ih => exact bind (hh _ _ _ _ l pre) fun r _ ⟨_, a, b⟩ => ih _ _ a b
theorem via {S' : Rule γ Q' R'} {h : (x : Q) → Prog Q' R' (R x)} (e : Same S P p p' g)
    (hh : ∀ x g, S.pre g x → Sure S' (S.post g x) (h x) g) : Same S' P (p.via h) (p'.via h) g := by
  induction e with
  | ret h => exact .ret h
  | draw _ ih => exact .draw ih
  | ask pre _ ih => exact bind (hh _ _ pre) fun r _ a => ih _ _ a
/-- A program of calls that keep I keeps I. -/
theorem keeps {I : γ → Prop} (hS : ∀ g x, I g → S.pre g x ∧ ∀ r g', S.post g x r g' → I g') (p : Prog Q R α) (i : I g) :
    Sure S (fun _ => I) p g := by
  induction p generalizing g with
  | ret => exact .ret i
  | draw _ _ ih => exact .draw fun b _ => ih b i
  | ask x _ ih => exact .ask (hS _ x i).1 fun r _ a => ih r ((hS _ x i).2 _ _ a)
theorem free (p : Prog Q R α) : Sure .free (fun _ g' => g' = g) p g :=
  keeps (S := .free) (I := (· = g)) (fun _ _ i => ⟨trivial, fun _ _ e => Eq.trans e i⟩) p rfl
theorem keeps_via {S' : Rule γ Q' R'} {I : γ → Prop} {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x g, I g → Sure S' (fun _ => I) (h x) g)
    (p : Prog Q R α) (i : I g) : Sure S' (fun _ => I) (p.via h) g := by
  induction p generalizing g with
  | ret => exact .ret i
  | draw _ _ ih => exact .draw fun b _ => ih b i
  | ask x _ ih => exact bind (hh x _ i) fun r _ a => ih r a
theorem keeps_serve {J : σ → γ' → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x t g, J t g → Sure S' (fun r => J r.2) (h x t) g)
    (p : Prog Q R α) {t g'} (j : J t g') : Sure S' (fun r => J r.2) (p.serve h t) g' := by
  induction p generalizing t g' with
  | ret => exact .ret j
  | draw _ _ ih => exact .draw fun b _ => ih b j
  | ask x _ ih => exact bind (hh x _ _ j) fun r _ a => ih r.1 a
end Same
end Refine.MoulinUnaided.Strict
