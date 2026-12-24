import Sylvanite.Spec.Final.Password
/-! The two adversaries that the password theorem names. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {M : Model Q R}

/-- The scheme whose clients are simulated and compute no outputs. -/
def ClientSim.mute (X : S.ClientSim) : Scheme Q R Leak :=
  { S with
    St := X.St
    blind := fun ck t xs => X.start ck t (xs.map List.length)
    finalize := fun st r => (fun o => ((o.1.1, o.1.2.map fun _ => []), o.2)) <$> X.finish st r }

open Classical in
/-- The winning condition of `pw`. -/
noncomputable def named (S : Scheme Q R Leak) (g : ℕ) (p : ℝ≥0∞) (o : Bytes × S.Victim) : Bool :=
  decide ((∃ D, o.2.pw = some (o.1, D) ∧ Guessable D (g + 1) p) ∧
    S.guesses o.2.book o.2.stolen ≤ g ∧ ∀ k ∈ o.2.stolen, k.1 ∉ o.2.book.corrupt)

/-- The victim, with a simulated client that knows only the length of the password. -/
noncomputable def blankVictim (X : S.ClientSim) : ∀ q : Pw, X.mute.Victim →
    M.Adv Srv (Srv.Ans Leak) (q.Ans Leak × X.mute.Victim)
  | .cli q, s => (fun r => (r.1, { s with clients := r.2 })) <$> alone (hon
      (X.mute.pwClient (List.replicate (s.pw.elim 0 (·.1.length)) 0) q s.clients))
  | q, s => X.mute.victim q s

/-- The POPRF adversary. -/
noncomputable def pwPrf (X : S.ClientSim) (g : ℕ) (p : ℝ≥0∞) (A : M.Adv Pw (Pw.Ans Leak) Bytes) :
    M.Adv Srv (Srv.Ans Leak) Bool := X.mute.named g p <$> wrap (blankVictim X) A {}

/-- The victim's client calls, passed to the clients of the simulation game. -/
def toClients (n : ℕ) (x : Bytes) : ∀ q : Cli Unit, Env M Leak (q.Ans Leak)
  | .load l => call (RG := Cli.Ans Leak) (.load l)
  | .start k t _ => call (RG := Cli.Ans Leak) (.start k t (List.replicate n x))
  | .finish j r => (fun o => (o.1, o.2.map fun _ => [])) <$> call (RG := Cli.Ans Leak) (.finish j r)

variable (S) in
/-- Runs the servers and the victim, except for its client. -/
noncomputable def outerVictim : ∀ q : Pw, S.Victim × S.Servers →
    Env M Leak (q.Ans Leak × (S.Victim × S.Servers))
  | .cli q, s => (·, s) <$> toClients S.nOut (s.1.pw.elim [] Prod.fst) q
  | q, s => (fun o => (o.1.1, o.1.2, o.2)) <$> alone (serve S.servers (S.victim q s.1) s.2)

variable (S) in
/-- The adversary of the simulation game. -/
noncomputable def pwEnv (g : ℕ) (p : ℝ≥0∞) (A : M.Adv Pw (Pw.Ans Leak) Bytes) : Env M Leak Bool :=
  (fun o => S.named g p (o.1, o.2.1)) <$> wrap S.outerVictim A ({}, {})

end Sylvanite.Final.Scheme
