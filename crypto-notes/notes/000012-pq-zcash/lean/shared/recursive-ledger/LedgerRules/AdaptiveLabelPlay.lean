import LedgerRules.CountPerCoalition
import LedgerRules.PrivacyRunDetermined
import LedgerRules.StaticEquivalenceLemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! Adaptive play on labelled words. A labelling l gives each term a byte word; words are ordered by their labels.
    The adversary sees labels only; it asks for the label of a recipe (a hash call) or names a request and writes a document. -/
namespace LedgerRules.Law
open LedgerRules.Criterion
def cst : Term → Bool | .num _ | .adv _ => true | _ => false
variable {W A : Type} [DecidableEq W]
/-- byte order, ties by structure -/
def ord (lw : W → W → Bool) (l : Term → W) (a b : Term) : Bool := lw (l a) (l b) || (l a == l b && Term.lt a b)
/-- requests (oldest first), documents written (oldest first), answers in wire order (newest first), words asked -/
structure Tape (A : Type) where
  rq : List A
  inp : List (Doc Term)
  out : List (Doc Term)
  asks : List Term
def frame (I V : List (Doc Term)) : Doc Term := .cons (.list I) (.list V)
def Tape.doc (t : Tape A) : Doc Term := .cons (frame t.inp t.out) (.ws t.asks)
/-- the words whose labels the adversary holds -/
def Tape.vis (t : Tape A) : List Term := t.doc.words
/-- all that it has seen -/
def Tape.obs (l : Term → W) (t : Tape A) : List A × Doc W := (t.rq, dmap l t.doc)
abbrev Strat (W A : Type) := List A × Doc W → Term ⊕ (A × Doc Term)
/-- The tape follows s for n steps. Rd d: words beside those of d whose order the next move may read; they were asked before.
    Words written are held words or constants. -/
inductive Fol (Rd : Doc Term → Term → Prop) (s : Strat W A) (l : Term → W) : Nat → Tape A → Prop
  | nil : Fol Rd s l 0 ⟨[], [], [], []⟩
  | ask {n t r} : Fol Rd s l n t → s (t.obs l) = .inl r → r.wf = true → Fol Rd s l (n + 1) { t with asks := r.run t.vis :: t.asks }
  | mv {n t a i} (v) : Fol Rd s l n t → s (t.obs l) = .inr (a, i) → (∀ r ∈ i.words, cst r = true ∨ ∃ k < t.vis.length, r = .seed k) →
      (∀ x, Rd (frame (t.inp ++ [dmap (·.run t.vis) i]) t.out) x → x ∈ t.vis) →
      Fol Rd s l (n + 1) ⟨t.rq ++ [a], t.inp ++ [dmap (·.run t.vis) i], v :: t.out, t.asks⟩
variable {D : Design} {accts : List Acct} {roles : List Role}
/-- the play p is on the tape; w reads a request in this world (left or right) -/
def On (w : A → Ev × Nat) (t : Tape A) (p : Play D accts roles) : Prop :=
  p.act = (t.rq.map (w · |>.1), t.rq.map (w · |>.2)) ∧ p.ms.map Move.input = t.inp ∧ p.w.view.map (·.wire p.lt) = t.out
/-- the experiment: n steps of s against the machine, words in the order of their labels -/
def Run (Rd : Doc Term → Term → Prop) (lw : W → W → Bool) (s : Strat W A) (w : A → Ev × Nat) (l : Term → W) (n : Nat) (t : Tape A) (p : Play D accts roles) : Prop :=
  p.lt = ord lw l ∧ Fol Rd s l n t ∧ On w t p
variable (D) (mde : Mode) (P : List Ev → Bool) (L : Leak) (accts roles)
/-- Local, strong form: only the order of words seen or written before the last answer, and of Rd, decides more than the order in sets. -/
def Loc (Rd : Doc Term → Term → Prop) : Prop := ∀ (p : Play D accts roles) (lt : Term → Term → Bool), p.good mde P = true → StrictTotal lt →
  (∀ a b, (a ∈ (p.seen 1).words ∨ Rd (p.seen 1) a) → (b ∈ (p.seen 1).words ∨ Rd (p.seen 1) b) → lt a b = p.lt a b) →
  ∃ q : Play D accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ q.good mde P = true ∧ q.seen 1 = p.seen 1 ∧
    ∀ o, StrictTotal o → q.w.view.map (·.wire o) = p.w.view.map (·.wire o)
/-- Rd is computed from the frame -/
def RdOk (Rd : Doc Term → Term → Prop) : Prop := (∀ x, ¬ Rd (frame [] []) x) ∧
  ∀ S d d' y, BiU S → PR (C2 S) d d' → Rd d' y → ∃ x, Rd d x ∧ C2 S x y
variable {D accts roles}
/-- a premise of the privacy clauses: the other world's requests have a play in the class, alike before the last answer, with the same leak -/
def Matched (w' : A → Ev × Nat) (t : Tape A) (p : Play D accts roles) : Prop := ∃ q : Play D accts roles,
  q.act = (t.rq.map (w' · |>.1), t.rq.map (w' · |>.2)) ∧ q.good mde P = true ∧ LeakEq (L roles p.x) (L roles q.x) ∧ OEq p.lt q.lt (p.seen 1) (q.seen 1)
/-- frames counted at a leak up to renaming; a count at one naming of the leak gives it -/
def FrBox (p q : Play D accts roles) (d : Doc Term) : Prop := ∃ r : Play D accts roles, r.act = q.act ∧ r.good mde P = true ∧ LeakEq (L roles p.x) (L roles r.x) ∧
  OEq p.lt r.lt (p.seen 0) (r.seen 0) ∧ r.seen 0 = d
def CountBox (D : Design) (mde : Mode) (P : List Ev → Bool) (L : Leak) (accts : List Acct) (roles : List Role) : Prop := ∀ (p q : Play D accts roles),
  p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ f : Doc Term → Doc Term, (∀ d, FrBox mde P L p p d → FrBox mde P L p q (f d)) ∧ ∀ d e, FrBox mde P L p p d → FrBox mde P L p p e → f d = f e → d = e
def Inj (l : Term → W) (xs : List Term) : Prop := ∀ x ∈ xs, ∀ y ∈ xs, l x = l y → x = y
/-- constants carry their code -/
def Coded (c l : Term → W) : Prop := ∀ x, cst x = true → l x = c x
open Classical in
/-- Fresh labels: lists of words (in U) with one pattern of equalities and constants take a value equally often. -/
def Cyl {O : Type} [Fintype O] (U : Term → Prop) (lab : O → Term → W) : Prop := ∀ (z : List (Term × Term)) (v : List W), (∀ y ∈ z, U y.1 ∧ U y.2) →
  (∀ x ∈ z, ∀ y ∈ z, (x.1 = y.1 ↔ x.2 = y.2)) → (∀ y ∈ z, cst y.1 = true ∨ cst y.2 = true → y.1 = y.2) →
  (Finset.univ.filter fun o => z.map (lab o ·.1) = v).card ≤ (Finset.univ.filter fun o => z.map (lab o ·.2) = v).card
end LedgerRules.Law
