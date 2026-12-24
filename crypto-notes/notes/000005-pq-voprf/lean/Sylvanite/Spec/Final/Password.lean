import Sylvanite.Spec.Final.Client
/-!
Password guessing. The adversary chooses the law of the victim's password, steals its outputs,
talks to the servers, watches the victim's honest sessions and answers its other sessions itself.
-/
open ENNReal
namespace Sylvanite.Final
open Model

inductive Pw
  | srv (q : Srv)
  /-- Draws the password. Only the first call counts. -/
  | enrol (D : PMF Bytes)
  /-- The output of the password under a key and a tag. -/
  | steal (i : ℕ) (tag : Bytes)
  /-- A session on the password with the honest server, in view. -/
  | watch (i : ℕ) (tag : Bytes)
  /-- The start of such a session, whose messages the adversary carries. -/
  | start (i : ℕ) (tag : Bytes)
  /-- The victim's client, under any key. Sessions run on the password and show their verdict. -/
  | cli (q : Cli Unit)

abbrev Pw.Ans (Leak : Type) : Pw → Type
  | .srv q => q.Ans Leak
  | .enrol _ => Unit
  | .steal .. => List Leak × Option Bytes
  | .watch .. => List Leak × Option Bytes × Option Bytes × Option (List Bytes)
  | .start .. => List Leak × Option Bytes
  | .cli q => q.Ans Leak

/-- All passwords have one length, and no `n` of them have more than probability `p` together. -/
def Guessable (D : PMF Bytes) (n : ℕ) (p : ℝ≥0∞) : Prop :=
  (∃ len, ∀ x ∈ D.support, x.length = len) ∧ ∀ s : Finset Bytes, s.card ≤ n → Pr D (· ∈ s) ≤ p

structure Victim (CK St : Type) where
  /-- The password and its law. -/
  pw : Option (Bytes × PMF Bytes) := none
  book : Book := {}
  /-- The keys and tags of the stolen outputs. -/
  stolen : List (ℕ × Bytes) := []
  clients : Clients CK St := {}

namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

abbrev Victim := Final.Victim S.CK S.St

/-- The victim's client on the password `x`. -/
def pwClient (x : Bytes) : ∀ q : Cli Unit, S.Clients → Comp Q R (q.Ans Leak × S.Clients)
  | .load l, s => S.clients ⊤ (.load l) s
  | .start k t _, s => S.clients ⊤ (.start k t (List.replicate S.nOut x)) s
  | .finish j r, s => (fun o => ((o.1.1, o.1.2.map fun _ => []), o.2)) <$> S.clients ⊤ (.finish j r) s

noncomputable def victim : ∀ q : Pw, S.Victim →
    M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × S.Victim)
  | .srv q, s => (fun r => (r.1, { s with book := r.2 })) <$> S.noted q s.book
  | .enrol D, s => if s.pw.isSome then pure ((), s) else
      (fun x => ((), { s with pw := some (x, D) })) <$> Comp.coin D
  | .steal i t, s => s.pw.elim (pure (([], none), s)) fun x =>
      (·, { s with stolen := s.stolen.insert (i, t) }) <$> call (RG := Srv.Ans Leak) (.value i t x.1)
  | .watch i t, s => s.pw.elim (pure (([], none, none, none), s)) fun x =>
      (fun r => (r.1, { s with book := r.2 })) <$>
        S.noted (.session i t (List.replicate S.nOut x.1) false) s.book
  | .start i t, s => s.pw.elim (pure (([], none), s)) fun x =>
      (fun r => (r.1, { s with book := r.2 })) <$>
        S.noted (.start i t (List.replicate S.nOut x.1)) s.book
  | .cli q, s => (fun r => (r.1, { s with clients := r.2 })) <$>
      alone (hon (S.pwClient (s.pw.elim [] Prod.fst) q s.clients))

/-- The guesses that the servers let the adversary test against a stolen output. -/
def guesses (b : Book) (stolen : List (ℕ × Bytes)) : ℕ :=
  (stolen.map fun k => b.cnt k.1 k.2 * S.nOut +
    (b.given ++ b.tested).countP fun r => (r.1, r.2.1) = k).sum

open Classical in
/-- The adversary wins if it names the password after at most `g` guesses, without corrupting a key
whose output it stole, and if its law is `Guessable`: the passwords have one length, and any `g + 1` of them have
probability at most `p`. -/
noncomputable def pw (g : ℕ) (p : ℝ≥0∞) (A : M.Adv Pw (Pw.Ans Leak) Bytes) :
    M.Adv Srv (Srv.Ans Leak) Bool := do
  let (x, s) ← wrap S.victim A {}
  pure (decide ((∃ D, s.pw = some (x, D) ∧ Guessable D (g + 1) p) ∧
    S.guesses s.book s.stolen ≤ g ∧ ∀ k ∈ s.stolen, k.1 ∉ s.book.corrupt))

noncomputable def pwAdv (g : ℕ) (p : ℝ≥0∞) (A : M.Adv Pw (Pw.Ans Leak) Bytes) : ℝ≥0∞ :=
  S.real (S.pw g p A) true

end Scheme
end Sylvanite.Final
