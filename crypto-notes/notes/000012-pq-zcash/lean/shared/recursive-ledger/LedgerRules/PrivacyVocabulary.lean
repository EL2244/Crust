import LedgerRules.GameMeaning
/-! Vocabulary for the privacy clauses: pairs of words that one recipe yields in two plays, documents up to order in sets,
    and the two halves (Rerun, Static) into which the first clause of PrivOn splits. -/
namespace LedgerRules.Criterion

/-- Pairs that one recipe computes from the pairs S. The flag says that the terms are read as lists. -/
inductive Cl (S : Term → Term → Prop) : Bool → Term → Term → Prop
  | base {a b} : S a b → Cl S false a b
  | num (k) : Cl S false (.num k) (.num k)
  | adv (i) : Cl S false (.adv i) (.adv i)
  | nil : Cl S true .nil .nil
  | cons {a b r s} : Cl S false a b → Cl S true r s → Cl S true (.cons a r) (.cons b s)
  | h (g) {a b} : Cl S true a b → Cl S false (.h g a) (.h g b)
abbrev C2 (S : Term → Term → Prop) := Cl S false
/-- no test of equality tells the two sides apart -/
def BiU (S : Term → Term → Prop) : Prop := ∀ a b a' b', C2 S a b → C2 S a' b' → (a = a' ↔ b = b')
/-- one side: what a holder of the words S can compute -/
def Der (S : Term → Prop) (a : Term) : Prop := C2 (fun x y => S x ∧ x = y) a a
/-- not the result of a hash on derivable words, nor a constant -/
def Opaque (S : Term → Prop) : Term → Prop
  | .seed _ | .coin .. => True
  | .h _ a => ∃ x ∈ a.args, ¬ Der S x
  | _ => False

/-- same shape and numbers, words related, members of sets up to order -/
inductive DP (R : α → β → Prop) : Doc α → Doc β → Prop
  | w {x y} : R x y → DP R (.w x) (.w y)
  | n (k) : DP R (.n k) (.n k)
  | nil : DP R .nil .nil
  | cons {a a' b b'} : DP R a a' → DP R b b' → DP R (.cons a b) (.cons a' b')
  | set {xs ys zs} : DP R (.list xs) (.list ys) → ys.Perm zs → DP R (.set (.list xs)) (.set (.list zs))

variable (D : Design)
/-- Under any order that agrees on what was derivable before the last answer, the same moves run,
    with the same events and, up to order in sets, the same views. -/
def Rerun : Prop := ∀ accts roles (p : Play D accts roles) (lt : Term → Term → Bool), noDisk p.x = true → StrictTotal lt →
  (∀ a b, Term.known (p.seen 1).words a = true → Term.known (p.seen 1).words b = true → lt a b = p.lt a b) →
  ∃ q : Play D accts roles, q.lt = lt ∧ q.act = p.act ∧ q.x = p.x ∧ q.ms.map Move.input = p.ms.map Move.input ∧
    (∀ mde, fair mde q.w = fair mde p.w) ∧ q.w.view.tail = p.w.view.tail ∧
    ∀ l, StrictTotal l → q.w.view.map (·.wire l) = p.w.view.map (·.wire l)
/-- The static half: the words seen so far, place by place, and the last answers extend to one matching. -/
def Static (mde : Mode) (P : List Ev → Bool) (L : Leak) : Prop := ∀ accts roles (p q : Play D accts roles),
  p.good mde P = true → q.good mde P = true → LeakEq (L roles p.x) (L roles q.x) → OEq p.lt q.lt (p.seen 1) (q.seen 1) →
  ∃ S, BiU S ∧ (∀ y ∈ (p.seen 1).words.zip (q.seen 1).words, C2 S y.1 y.2) ∧
    DP (C2 S) (.list (p.w.view.take 1)) (.list (q.w.view.take 1))
/-- the second clause of PrivOn, for all runs without a stolen disk and whatever the leak -/
def Admit : Prop := ∀ accts roles (p q : Play D accts roles), noDisk p.x = true → noDisk q.x = true →
  ∀ m0 m1, (m0.input.words ++ m1.input.words).all Term.wf = true → m0.formed (symEnv accts roles p.lt) p.w = true →
    m1.formed (symEnv accts roles q.lt) q.w = true → OEq p.lt q.lt (p.seen 0 [m0.input]) (q.seen 0 [m1.input]) →
    (step (symEnv accts roles p.lt) p.w m0).isSome = (step (symEnv accts roles q.lt) q.w m1).isSome
end LedgerRules.Criterion
