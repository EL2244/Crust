import Potluck.Spec.TightTests
import Potluck.Quantum.Advance
import Potluck.Quantum.SimReal
import Potluck.Spec.Marked
/-! Shared definitions for the quantum bound for many presignatures. -/
namespace Faest.Tight
open Prog hiding pure bind
open Quantum
open Single (openingOf lastOf)
variable (C : Ctx) {m d : Nat} {α : Type}

/-- What the proof uses of a parameter set and its tables. -/
structure Good : Prop where
  ok : C.OK
  wtree : C.WtreeInjective
  irred : C.ModuliIrreducible
  padm : 1 / 2 ^ 20 ≤ avg fun y : C.Key => ind (C.admissible y = true)
  groups : C.P.tau + 3 * C.P.lam / 5 + 34 ≤ C.P.lam
  tau : 11 ≤ C.P.tau

/-- For all large `n`. -/
def Late (P : Nat → Prop) : Prop := ∃ n0, ∀ n, n0 ≤ n → P n

/-- The probability of acceptance over `H₂³`, with the other hashes fixed to `H0`. -/
def val23 (H0 : Fn C.P.M) (p : QProg C.O C.P.M d Bool) : Rat :=
  probQROM (overwrite C (fun q => if q.tag = .H23 then none else some (H0 q)) p)

def strings : Nat → List Bits
  | 0 => [[]]
  | n + 1 => [] :: ((strings n).map (false :: ·) ++ (strings n).map (true :: ·))

/-- The inputs of `H₂³` of at most `n` bits. -/
def pts23 (n : Nat) : List Query := (strings n).map (⟨.H23, ·⟩)

noncomputable def pnorm (n : Nat) (H0 : Fn m) (ψ : PState m d) : Rat := Es (pts23 n) (fun H => qnorm (ψ H)) H0

/-- The part of `ψ` with no hit in `B`. -/
noncomputable def miss (n : Nat) (B : Query → Bool) (ψ : PState m d) : PState m d := PiS ((pts23 n).filter B) ψ

def keep (q : Query) (y : BitVec m) (ψ : PState m d) : PState m d := fun H w => if H q = y then ψ H w else 0

/-- A classical program on a purified state. -/
noncomputable def pev : Prog (RO m) α → PState m d → (α → PState m d → Rat) → Rat
  | .pure a, ψ, K => K a ψ
  | .unif _ k, ψ, K => avg fun i => pev (k i) ψ K
  | .query q k, ψ, K => lsum (Enum.elems (α := BitVec m)) fun y => pev (k y) (keep q y ψ) K

def Card.both {C : Ctx} (c : Card C) (q : Query) : Bool := c.has false q || c.has true q

/-- The session that this call finishes. -/
def visit (s : Live C) : C.PreQ → Option Nat
  | .fin j _ => if j < s.count ∧ j ∉ s.used then some j else none
  | _ => none

section
variable (n : Nat) (H0 : Fn C.P.M) (cnt : Card C → Query → Bool)

/-- Count a hit in `cnt c`, and go on if neither block is hit. -/
noncomputable def inspect (c : Card C) (K : PState C.P.M d → Rat) (ψ : PState C.P.M d) : Rat :=
  pnorm n H0 ψ - pnorm n H0 (miss n (cnt c) ψ) + K (miss n c.both ψ)

/-- The probability that the first session with a hit has one in `cnt`. Unfinished sessions are inspected at the end. -/
noncomputable def firstHit (pk : PK C.P) (cs : List (Card C)) : QProg C.PreSig C.P.M d α → Live C → PState C.P.M d → Rat
  | .pure _, s, ψ => (pending C cs s.used).foldr (inspect C n H0 cnt) (fun _ => 0) ψ
  | .unif _ k, s, ψ => avg fun i => firstHit pk cs (k i) s ψ
  | .gate U _ k, s, ψ => firstHit pk cs k s fun H => applyGate U (ψ H)
  | .measure b k, s, ψ => firstHit pk cs (k true) s (fun H => cut b true (ψ H)) + firstHit pk cs (k false) s fun H => cut b false (ψ H)
  | .qquery x put _ k, s, ψ => firstHit pk cs k s fun H => answer (seen s H) x put (ψ H)
  | .query q k, s, ψ =>
    let go (ψ : PState C.P.M d) := pev (oracles C pk (cs.map (·.ses)) q s) ψ fun r χ => firstHit pk cs (k r.1) r.2 χ
    match (visit C s q).bind (cs[·]?) with
    | some c => inspect C n H0 cnt c go ψ
    | none => go ψ

noncomputable def hit (A : C.QPreForger) (pk : PK C.P) (cs : List (Card C)) : Rat :=
  if clash C (cs.map (·.ses.pub)) then 0
  else firstHit C n H0 cnt pk cs (A.run pk) { prog := cs.flatMap (·.first) } fun _ => qinit A.d
end

/-- The shape of the cards that the tests make. -/
structure Card.OK {C : Ctx} (c : Card C) : Prop where
  first : ∀ e ∈ c.first, e.1.tag = .H21
  ses : (c.decoy = none ∧ ∃ w p, c.ses = session C w p) ∨ ∃ t, c.ses = fixed C t

/-- A real presignature with its first challenge drawn in advance. -/
def earlyPresig (k : C.Key) (pk : PK C.P) : Prog C.O (C.Presig × Cache C.P.M) :=
  (bits C.P.M).bind fun ch1 => early C ch1 (C.freshPresig k pk)

def playEarly (fresh strong : Bool) (A : C.QPreForger) (pk : PK C.P) (xs : List (C.Presig × Cache C.P.M)) : QProg C.O C.P.M A.d Bool :=
  if clash C (xs.map (·.1.pub)) then .pure false
  else overwrite C ((xs.flatMap (·.2)).lookup ·) (play C strong A pk (xs.map (session C fresh ·.1)))

/-- A forger that may depend on the key. -/
abbrev Family (d : Nat) := C.Key → PK C.P → QProg C.PreSig C.P.M d (Bits × Bits)
abbrev Family.at {C : Ctx} (F : Family C d) (k : C.Key) : C.QPreForger := ⟨d, F k⟩

def gameLate (fresh strong : Bool) (F : Family C d) (qp : Nat) : QProg C.O C.P.M d Bool :=
  (QProg.ofProg C.keyGen).bind fun kp => advance C fresh strong (F.at kp.1) qp kp.1 kp.2

/-- Games 1 and 2, stopped on a clash. -/
def gameEarly (fresh strong : Bool) (F : Family C d) (qp : Nat) : QProg C.O C.P.M d Bool :=
  (QProg.ofProg C.keyGen).bind fun kp => (QProg.ofProg (vec (earlyPresig C kp.1 kp.2) qp)).bind fun xs =>
    playEarly C fresh strong (F.at kp.1) kp.2 xs.toList

def runAt (od : Bool) (F : Family C d) (k : C.Key) (pk : PK C.P) (cs : List (Card C)) : QProg C.O C.P.M (d + d) Bool :=
  runOn C od (F.at k) pk cs

def testing (F : Family C d) (qp : Nat) (fresh : Bool) (level : Nat) (decoys onDecoy : Bool) : QProg C.TreeSig C.P.M (d + d) Bool :=
  (QProg.ofProg C.keyGen).bind fun kp => (QProg.ofProg (vec (card C fresh level decoys kp.1 kp.2) qp)).bind fun cs =>
    (runAt C onDecoy F kp.1 kp.2 cs.toList).lift (treeRO C)

/-- The card of Test 1 for a real presignature. -/
def choose (fresh : Bool) (level : Nat) (x : C.Presig × Cache C.P.M) : Prog C.O (Card C) :=
  (bits level).bind fun coin =>
    if coin = 0 then (C.sampleUntil (2 ^ 32)).bind fun ans => .pure ⟨fixed C (tokenOf C x.1 ans), x.2, some x.1.a⟩
    else .pure ⟨session C fresh x.1, x.2, none⟩

/-- The cost of rate `2^-k` in the inspection lemma. They add up to at most `K/2 + 5/4`. -/
def cost (K k : Nat) : Rat := if k = K then 1 else 1 / 2 + 1 / 2 ^ k / 8

def real (A : Family C d) (qp : Nat) (fresh : Bool) (level : Nat) (decoys onDecoy : Bool) : Rat :=
  probQROM ((testing C A qp fresh level decoys onDecoy).lift C.treeReal)
def ideal (A : Family C d) (qp : Nat) (fresh : Bool) (level : Nat) (decoys onDecoy : Bool) : Rat :=
  probQROM ((testing C A qp fresh level decoys onDecoy).lift C.treeIdeal)

end Faest.Tight
