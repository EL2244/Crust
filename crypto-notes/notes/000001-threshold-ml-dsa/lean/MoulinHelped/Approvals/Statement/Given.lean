import MoulinHelped.Approvals.Statement
/-! # Sessions counted against the approvals that operators gave

A layer in front of the layer of approvals notes each call that was taken. The event reads this list, so it counts what
operators gave and not what the layer logged. The match of sessions to approvals and starts is any one-to-one match: an
approval names the committees, the role and the share, and it names neither the set of old parties nor the session. All
limits in the header of `Approvals/Statement` hold here.

The adversary makes the operators' calls, hosts have no copies and disks are reliable. The wire refuses each resharing
toward a committee outside the game, whatever was approved, so the model and not the approvals cut a move to a committee
of cheaters. At T - f = 1 one honest party may be all that counts among the old ones. The event is read at the end, so it
does not show that an approval came before the commit. An approval still counts after the host has approved another
committee in its place, and no call withdraws it or lets it expire. An old party's approval is read by the name of its
file alone. No claim here reads that a restart ends live runs. The name of a share is read on the disk that the layer
writes, so the event also holds if the disks fail `TrueNames`. The solver decides the event in its last step. It tests the
names, which leaves one name for each session, and then runs a maximum flow for each party, a method that no claim proves: sessions, calls (at the capacity of
their runs) and starts are its three layers. A call fixes its name, so an edge from a session to a call and an edge from a call to a start read nothing else,
and an integral flow that fills all sessions is a match. This needs that no call serves two parties of one host, which the wire's tests on
committees give (read, not proved). `Approvals/Solver` names its circuit. -/
noncomputable section
namespace MoulinHelped.Approvals.Exact
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Nothing Gains Sends)
open Moulin.Proof.Box (X)
variable {G : Setup} (k : Kit G)

/-- The call was taken: a call of the operators, the bytes of a committee or a start that was not refused. -/
def taken : (x : Call G) → Reply x → Bool
  | .inl _, y => y.isSome | .inr (.committee ..), y => y.isSome | .inr (.start ..), y => y.isSome | _, _ => false
/-- The layer that passes each call on. Its output is the list of taken calls, the oldest first. -/
def noting : Layer (Party G → Bytes) (Reply (G := G)) Unit (Party G → Bytes) (Reply (G := G)) (List (Call G)) where
  σ := List (Call G)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, [])
  host x l := .ask (.inl x) fun y => .ret (y, if taken x y then l ++ [x] else l)
  last _ l := pure l
/-- The number of runs that a call approves. -/
def units : OperatorCall G → ℕ | .key .. => 1 | .reshare _ _ _ _ _ runs => runs | _ => 0
variable (L : List (Call G)) (d : Hosts G) (s : State G)
/-- The call approves the task at the host of party j: for the task's committees and, in a resharing, for the party's
role, with different labels for the two committees, under a name of the share that the run reads and, for a new party,
with the key that the run moves. -/
def Gives (j : Party G) (name : Bytes) : OperatorCall G → Task G → Prop
  | .key h data, .keygen ρ => h = k.host j ∧ .inr (.committee ρ data) ∈ L ∧ name = []
  | .reshare h joins f old new _, .reshare S key ρ => h = k.host j ∧ (joins ↔ j ∉ S) ∧ f.1.name = name ∧ NameOf d s name key ∧
      .inr (.committee key.committee old) ∈ L ∧ .inr (.committee ρ new) ∈ L ∧ labelOf old ≠ labelOf new ∧
      (joins → f.1.rho = key.rho ∧ f.1.t = key.t)
  | _, _ => False
/-- The bytes start a run that is no batch, under this name. -/
def KeyStart (data name : Bytes) : Prop := ∃ v kind K c s more, decodeParts data = some (v :: [kind] :: K :: c :: s :: name :: more) ∧ ¬ (kind = 2 ∨ kind = 4)
/-- The unit u, a call and a number below its runs, approves the task for party j before p, a start of j for a key generation or
resharing under the name, and the host does not restart between the two. That start need not be the session's own. -/
def Covers (j : Party G) (name : Bytes) (t : Task G) (u : ℕ × ℕ) (p : ℕ) : Prop :=
  (∃ w, L[u.1]? = some (.inl w) ∧ u.2 < units w ∧ Gives k L d s j name w t) ∧ u.1 < p ∧ (∃ data, L[p]? = some (.inr (.start j data)) ∧ KeyStart data name) ∧
    ∀ q, u.1 < q → q < p → L[q]? ≠ some (.inl (.restart (k.host j)))
/-- Each pair of a committed session and one of its honest parties has a unit and a start of its own, and the units of one
session name one share. -/
def OwnUnits : Prop := ∃ (unit : Task G × ℕ → Party G → ℕ × ℕ) (start : Task G × ℕ → Party G → ℕ) (name : Task G × ℕ → Bytes),
  ∀ a ∈ s.runs, let x := session a; ∀ j ∈ keying x.1, Covers k L d s j (name x) x.1 (unit x j) (start x j) ∧
    ∀ b ∈ s.runs, let y := session b; ∀ i ∈ keying y.1, unit y i = unit x j ∨ start y i = start x j → y = x ∧ i = j
/-- The layer of approvals, with no aim. -/
abbrev gate := approvalLayer k fun _ : List (Call G) => pure (true, .shareModQ 0 0)
/-- The names on the disks are false, or the match fails. -/
def unmatched : LayerOutput G (List (Call G)) → State G → X Bool := event fun o s => ¬ (TrueNames o.2.2 s ∧ OwnUnits k o.1 o.2.2 s)
/-- `Rare` with the term 0, for an event that also reads the list of taken calls. -/
def RareNoted (last : LayerOutput G (List (Call G)) → State G → X Bool) : Prop :=
  let claim (v : Gains) (M : ℕ) (A : (Party G → Bytes) → Prog (Call G) Reply Unit) :=
    let B := (gate k).run (noting.run A); let w := v.under id (2 ^ 5 * (M + 2))
    Close (k := k) last w (M + 2) B (w.collide 2 (calls (M + 2)) (1 / 2 ^ 512))
  (∀ A v M, v.Bounds isOra A → Sends isOra A M → claim v M A) ∧
  (∀ A n M, (∀ i, Law.Calls isOra (A i) n) → Sends isOra A M → claim (Gains.counted n) M A) ∧
  ∀ (A : Quantum.Attacker (Party G → Bytes) (Call G) Reply Unit) n d h M,
    A.Caps isOra 1 n d h → Sends isOra A.shadow M → claim (Gains.quantum n d h) M A.shadow

/-- Each committed key generation or resharing matches, at each honest party, an approval of its own that the operator of the
party's host gave, and the names on the disks are true. -/
def Given : Prop := ∀ (G : Setup) (k : Kit G), k.Ok → RareNoted k (unmatched k)
/-- The runs that the operator of host h approved, for any committee, also those replaced or dropped since. -/
def approvedAt (h : Party G) : ℕ := (L.map fun | .inl w@(.key h' _) | .inl w@(.reshare h' ..) => if h' = h then units w else 0 | _ => 0).sum
/-- What the event counts: the pairs of a committed session and an honest party on host h are no more than these runs. -/
def GivenCounts : Prop := ∀ (G : Setup) (k : Kit G) (L : List (Call G)) (d : Hosts G) (s : State G) (h : Party G), OwnUnits k L d s →
  #{x ∈ (s.runs.map session).toFinset ×ˢ univ | x.2 ∈ keying x.1.1 ∧ k.host x.2 = h} ≤
    approvedAt L h
/-- Controls. The event occurs if two sessions share an honest party whose host approved one run, and it occurs if a restart of the
host follows each call of the operators at once. No control plays a faulty layer in the game. -/
def Fires : Prop := ∀ (G : Setup) (k : Kit G) (L : List (Call G)) (d : Hosts G) (s : State G), ∀ a ∈ s.runs, ∀ j ∈ keying a.transcript.task,
  (∀ b ∈ s.runs, j ∈ keying b.transcript.task → session b ≠ session a →
    approvedAt L (k.host j) ≤ 1 → ¬ OwnUnits k L d s) ∧
  ((∀ q w, L[q]? = some (.inl w) → 0 < units w → L[q + 1]? = some (.inl (.restart (k.host j)))) → ¬ OwnUnits k L d s)
/-- Controls on the clauses: a new party's approval under another key serves no resharing, an approval in the other role, under
another name or under one label serves none, an approval of a key serves no key generation under a name, and a batch is no start. -/
def Reads : Prop := ∀ (G : Setup) (k : Kit G) (L : List (Call G)) (d : Hosts G) (s : State G),
  (∀ j h (joins : Bool) (f : File) old new runs name S (key : KeyInfo) ρ, (joins ∧ (f.1.rho ≠ key.rho ∨ f.1.t ≠ key.t)) ∨ (joins ↔ j ∈ S) ∨ f.1.name ≠ name ∨ labelOf old = labelOf new →
    ¬ Gives k L d s j name (.reshare h joins f old new runs) (.reshare S key ρ)) ∧
  (∀ j h data name ρ, name ≠ [] → ¬ Gives k L d s j name (.key h data) (.keygen ρ)) ∧
  ∀ data name v kind K c l n more, decodeParts data = some (v :: [kind] :: K :: c :: l :: n :: more) → kind = 2 ∨ kind = 4 → ¬ KeyStart data name
end MoulinHelped.Approvals.Exact
