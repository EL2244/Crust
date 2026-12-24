import LedgerRules.IsoToDocuments
import LedgerRules.StaticEquivalenceTransfer
/-! Name level: a partial bijection of names that keeps kinds, numbers and recipes makes the words of the allowed leakage equivalent.
    The order inside pairs is pm_eq. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
def PN (e : Nat) (a b : Nm) : Prop := (∃ k c, a = .nf k c 0 e ∧ b = .nf k c 0 (e + 1)) ∨ ∃ i, a = .cm i ∧ b = .pad i
def PM (π : Nm → Nm → Prop) (e : Nat) (a b a' b' : Nm) : Prop := PN e a b ∧ PN e a' b' ∧ (π a a' ∨ π a b') ∧ (π b a' ∨ π b b')
/-- pairs matched as sets repeat alike place by place. -/
theorem pm_eq {π} (B : Bij π) {e f a b a' b' c d c' d'} (p : PM π e a b a' b') (q : PM π f c d c' d') :
    (a = c → a' = c') ∧ (b = d → b' = d') ∧ (b = c → b' = c') := by
  obtain ⟨p1, p2, p3, p4⟩ := p; obtain ⟨q1, q2, q3, q4⟩ := q
  rcases p3 with p3 | p3 <;> rcases p4 with p4 | p4 <;> rcases q3 with q3 | q3 <;> rcases q4 with q4 | q4 <;>
    (have := B _ _ _ _ p3 p4; have := B _ _ _ _ q3 q4; have := B _ _ _ _ p3 q3; have := B _ _ _ _ p3 q4
     have := B _ _ _ _ p4 q3; have := B _ _ _ _ p4 q4; clear p3 p4 q3 q4 B
     rcases p1 with ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases p2 with ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
     rcases q1 with ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases q2 with ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> grind)
theorem pm_ls {π} (B : Bij π) {e f a b a' b' k c k' c'} (p : PM π e a b a' b') (q : π (.nf k c 0 f) (.nf k' c' 0 f)) :
    (a = .nf k c 0 f → a' = .nf k' c' 0 f) ∧ (b = .nf k c 0 f → b' = .nf k' c' 0 f) := by
  obtain ⟨p1, p2, p3, p4⟩ := p
  rcases p3 with p3 | p3 <;> rcases p4 with p4 | p4 <;>
    (have := B _ _ _ _ p3 q; have := B _ _ _ _ p4 q; clear p3 p4 q B
     rcases p1 with ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases p2 with ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> grind)

def nfn (m : Nt) (e : Nat) : Nm := .nf m.key (2 * m.cls) 0 e
def n0 (a : AllowedLeakage.Act) (e : Nat) : Nm := if a.spend then nfn a.n e else .cm a.n.id
def n1 (a : AllowedLeakage.Act) (e : Nat) : Nm := if a.spend then nfn a.n (e + 1) else .pad a.n.id
theorem pn (a : AllowedLeakage.Act) (e : Nat) : PN e (n0 a e) (n1 a e) := by
  unfold n0 n1; split
  · exact .inl ⟨_, _, rfl, rfl⟩
  · exact .inr ⟨_, rfl, rfl⟩
def kn (l : Nat) (a : Acct) : Nm := if l = 0 then .key a.1 a.2 else .ak a.1 a.2
variable (π : Nm → Nm → Prop) (X Y : LeakWd) (A : Al)
/-- names of notes are those of L0 -/
structure WN : Prop where
  id : ∀ m d, X.sc m → X.sc d → (m.id = d.id ↔ AllowedLeakage.SymbolicName.cm m = AllowedLeakage.SymbolicName.cm d)
  cap : ∀ r, X.run r → X.hf r = true → (X.pl r).chg.v = (X.pl r).cap ∧ ∀ f, (X.cf r f).v = (X.pl r).cap - f
def Vk (k : Option Acct) : Prop := ∀ a, k = some a → (∃ a', A.ky 0 a a') ∨ ∃ p', A.pa a.1 p'
def Open (m : Nt) : Prop := On A m.cls ∧ (∃ d d', A.nt d d' ∧ d.grp = m.grp) ∧ Vk A m.key
def KM (m m' : Nt) : Prop := match m.key, m'.key with
  | some a, some a' => π (.key a.1 a.2) (.key a'.1 a'.2) | none, none => m.hk = m'.hk | _, _ => False
def OM (m m' : Nt) : Prop := m.v = m'.v ∧ π (.clW m.cls) (.clW m'.cls) ∧ π (.rcm m.grp) (.rcm m'.grp) ∧ KM π m m'
/-- What equal leaks say, on names. -/
structure NF : Prop where
  am : ∀ r t r' t' s u, A.am r t r' t' → A.am r t s u → r' = s ∧ t' = u
  fe : ∀ r r', A.fe r r' → π (.feW r) (.feW r') ∧ (Open A (X.pl r).chg → OM π (X.pl r).chg (Y.pl r').chg)
  ff : ∀ r r' f, A.ff r r' f → f ≤ (X.pl r).cap ∧ (Open A (X.cf r f) → OM π (X.cf r f) (Y.cf r' f))
  pr : ∀ r t r' t' e, A.pr r t r' t' e → let a := X.at_ r t; let b := Y.at_ r' t'
    PM π e (n0 a e) (n1 a e) (n0 b e) (n1 b e) ∧ (a.spend = false → Open A a.n → b.spend = false ∧ OM π a.n b.n) ∧
    ∀ k, a.spend = true → a.n.key = some k → On A a.n.cls → Kn A k → b.spend = true ∧ π (.clW a.n.cls) (.clW b.n.cls) ∧ KM π a.n b.n
  ls : ∀ m m' e, A.ls m m' e → π (nfn m e) (nfn m' e) ∧
    ∀ k, m.key = some k → On A m.cls → Kn A k → π (.clW m.cls) (.clW m'.cls) ∧ KM π m m'
  nt : ∀ m m', A.nt m m' → π (.clW m.cls) (.clW m'.cls) ∧ π (.rcm m.grp) (.rcm m'.grp)
  ky : ∀ l a a', A.ky l a a' → π (kn l a) (kn l a')
  pa : ∀ p p', A.pa p p' → π (.party p) (.party p') ∧ ∀ l j a', π (kn l (p, j)) (kn l a') → a' = (p', j)
structure Hn (Rk Rk' : Term → Term → Prop) : Prop where
  wx : X.WF
  wy : Y.WF
  nx : WN X
  ny : WN Y
  g : GoodR X Y A Rk
  g' : GoodR Y X A.symm Rk'
  B : Bij π
  f : NF π X Y A
  f' : NF (flip π) Y X A.symm
variable {π X Y A}
theorem Hn.symm {Rk Rk'} (h : Hn π X Y A Rk Rk') : Hn (flip π) Y X A.symm Rk' Rk :=
  ⟨h.wy, h.wx, h.ny, h.nx, h.g', h.g, fun a b c d p q => (h.B _ _ _ _ p q).symm, h.f', h.f⟩
inductive Tw (X : LeakWd) : Nm → Term → Prop
  | cm {m} : X.sc m → Tw X (.cm m.id) (AllowedLeakage.SymbolicName.cm m)
  | pad {m} : X.sc m → Tw X (.pad m.id) (AllowedLeakage.SymbolicName.pad m)
  | nf {m e} : Tw X (nfn m e) (AllowedLeakage.SymbolicName.nf m e)
theorem Tw.iff (w : WN X) {x y u v} (a : Tw X x u) (b : Tw X y v) : x = y ↔ u = v := by
  cases a <;> cases b <;> try (simp [nfn, AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.pad, AllowedLeakage.SymbolicName.nf]; done)
  · rename_i s _ s'; rw [← w.id _ _ s s']; simp
  · rename_i s _ s'; have := w.id _ _ s s'; simp only [AllowedLeakage.SymbolicName.cm, AllowedLeakage.SymbolicName.pad, VH, H_inj, Nm.pad.injEq, true_and] at this ⊢; exact this
  · simp only [nfn, AllowedLeakage.SymbolicName.nf, AllowedLeakage.SymbolicName.clW, VH, H_inj, Nm.nf.injEq, List.cons.injEq, Term.coin.injEq, Term.num.injEq, Int.natCast_inj, true_and, and_true]
    exact ⟨fun ⟨a, b, c⟩ => ⟨by rw [a], by omega, c⟩, fun ⟨a, b, c⟩ => ⟨nk_inj a, by omega, c⟩⟩
theorem tw01 (w : X.WF) {r t} (u : X.run r ∧ t < X.n r) (e) : Tw X (n0 (X.at_ r t) e) (X.h0 r t e) ∧ Tw X (n1 (X.at_ r t) e) (X.h1 r t e) := by
  have s := (w.scA r t u.1 u.2).1
  unfold n0 n1 LeakWd.h0 LeakWd.h1; split
  · exact ⟨.nf, .nf⟩
  · exact ⟨.cm s, .pad s⟩
end LedgerRules.Priv.TallyMatch
