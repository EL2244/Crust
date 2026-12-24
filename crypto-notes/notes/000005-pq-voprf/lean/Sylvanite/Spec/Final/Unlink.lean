import Sylvanite.Spec.Final.Client
/-!
UNLINK after KLOR20 (eprint 2020/072, Fig. 4). The challenger draws the inputs. The adversary answers
the sessions, sees the tokens that it asks for, and then names a set of places in accepted sessions.
It is shown the token of a hidden one of them, then the others in a random order, and must name the
place. Unlike in Fig. 4, the inputs of a refused session are never shown; `privAdv` covers them.
-/
open ENNReal
namespace Sylvanite.Final
open Model

/-- Sessions are numbered by the calls of `start`. With `n` inputs per session, place `p` is input
`p % n` of session `p / n`. `ctx` is the adversary's say in the law of the inputs. -/
inductive Unlink
  | load (l : Load)
  | start (k : ℕ) (tag ctx : Bytes)
  | finish (j : ℕ) (resp : Bytes)
  | show (p : ℕ)
  | challenge (p : ℕ) (ps : List ℕ)

/-- An input and its output. -/
abbrev Token := Bytes × Bytes
/-- The reference, tag and context of a session. -/
abbrev Head := Option Bytes × Bytes × Bytes

/-- `finish` returns the leakage and the verdict. -/
abbrev Unlink.Ans (Leak : Type) : Unlink → Type
  | .load _ => List Leak × Option Bytes
  | .start .. => List Leak × Option Bytes
  | .finish .. => List Leak × Bool
  | .show _ => Option Token
  | .challenge .. => List Token

def Unlink.wLoad : Unlink → ℕ | .load _ => 1 | _ => 0
def Unlink.wStart : Unlink → ℕ | .start .. => 1 | _ => 0
def Unlink.wFinish : Unlink → ℕ | .finish .. => 1 | _ => 0

/-- The references of the keys; each session with its inputs; the outputs accepted; the places
whose tokens were shown; and the hidden place. -/
structure Issued where
  refs : Scheme.Refs := []
  sessions : List (Head × List Bytes) := []
  outs : ℕ → Option (List Bytes) := fun _ => none
  shown : List ℕ := []
  hidden : Option ℕ := none

namespace Issued
variable (s : Issued) (n : ℕ)

def head (p : ℕ) : Head := (s.sessions.getD (p / n) default).1
def token (p : ℕ) : Token :=
  ((s.sessions.getD (p / n) default).2.getD (p % n) [], ((s.outs (p / n)).getD []).getD (p % n) [])

/-- The session of place `p` has accepted and the token was not shown. -/
def Open (p : ℕ) : Prop := (s.outs (p / n)).isSome ∧ p ∉ s.shown
instance (p) : Decidable (s.Open n p) := inferInstanceAs (Decidable (_ ∧ _))

/-- The first challenge, on at least `m` distinct open places with the head of `p`. -/
def Ready (m p : ℕ) (ps : List ℕ) : Prop :=
  s.hidden.isNone ∧ m ≤ ps.length ∧ ps.Nodup ∧ ∀ i ∈ ps, s.Open n i ∧ s.head n i = s.head n p
instance (m p ps) : Decidable (s.Ready n m p ps) := inferInstanceAs (Decidable (_ ∧ _))

end Issued

/-- `n` independent values. -/
noncomputable def draws {β : Type} (D : PMF β) : ℕ → PMF (List β)
  | 0 => PMF.pure []
  | n + 1 => D.bind fun x => (draws D n).map (x :: ·)

/-- The list in a uniform order. -/
noncomputable def shuffled (l : List ℕ) : PMF (List ℕ) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin l.length))).map fun φ => List.ofFn fun i => l[φ i]

/-- A uniform element of `j :: js`, and the others in a uniform order. -/
noncomputable def pick (j : ℕ) (js : List ℕ) : PMF (ℕ × List ℕ) :=
  (PMF.uniformOfFintype (Fin (js.length + 1))).bind fun i =>
    (shuffled ((j :: js).eraseIdx i)).map ((j :: js)[i], ·)

namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- The challenger. Each input is drawn from the law that `D` gives for the head of its session;
the challenge is on `j :: js`. -/
noncomputable def unlink (D : Head → PMF Bytes) (n m : ℕ) :
    ∀ q : Unlink, Issued → Env M Leak (q.Ans Leak × Issued)
  | .load l, s => (fun o => (o.1, { s with refs := o.2 })) <$> loadRef l s.refs
  | .start k t c, s => do
    let xs ← Comp.coin (draws (D (s.refs.getD k none, t, c)) n)
    (·, { s with sessions := s.sessions ++ [((s.refs.getD k none, t, c), xs)] }) <$>
      call (RG := Cli.Ans Leak) (.start k t xs)
  | .finish j r, s => (fun o => ((o.1, o.2.isSome),
      if o.2.isSome then { s with outs := Function.update s.outs j o.2 } else s)) <$>
      call (RG := Cli.Ans Leak) (.finish j r)
  | .show j, s => pure <| if s.Open n j then (some (s.token n j), { s with shown := j :: s.shown })
      else (none, s)
  | .challenge j js, s => if ¬ s.Ready n m j (j :: js) then pure ([], s) else
      (fun p => ((p.1 :: p.2).map (s.token n),
        { s with shown := j :: js ++ s.shown, hidden := some p.1 })) <$> Comp.coin (pick j js)

/-- The probability of naming the hidden place among at least `m`. -/
noncomputable def unlinkProb (lim : ℕ∞) (D : Head → PMF Bytes) (m : ℕ)
    (A : M.Adv Unlink (Unlink.Ans Leak) ℕ) : ℝ≥0∞ :=
  S.withClients lim ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D S.nOut m) A {})
    true

end Scheme
end Sylvanite.Final
