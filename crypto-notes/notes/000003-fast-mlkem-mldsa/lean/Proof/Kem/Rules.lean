import Proof.Kem.Table
import Proof.Top.Sponge
/-! # Rules for the calls of ML-KEM -/
namespace PQ.Kem
open Top Isa.Sym

inductive PT where
  | zero
  | cbd (η : Nat) (x : Str) | expand (d : Nat) (x : Str) | decode12 (x : Str)
  | entry (k : Nat)          -- SampleNTT on the stream of state k
  | ntt (t : PT) | inv (t : PT) | add (a b : PT) | sub (a b : PT) | mul (a b : PT)
  deriving DecidableEq, Inhabited

inductive KX where
  | holds (s : Shape) (t : PT) (n : Nat)
  | pack12 (t : PT) | squeeze (d : Nat) (t : PT)
  | select (key other c c' : Str)
  | small (x : Str)              -- all 12-bit numbers are below q
  | begun (k : Nat) (n : Num)    -- the coefficients accepted from n blocks
  | count (k : Nat) (n : Num)
  | ends (k : Nat)
  deriving DecidableEq

abbrev N := KN ⊕ KX
abbrev State := St N

def PT.dot (k : Nat) (f g : Nat → PT) : PT := (List.range k).foldl (fun s i => .add s (.mul (f i) (g i))) .zero

def solidAt (a : List Arg) (j : Nat) : Option Str :=
  match a[j]? with
  | some (.part l) => if l.solid then some l else none
  | _ => none

def PE.term (g : Nat → PT) (a : List Arg) : PE → Option PT
  | .held j => some (g j)
  | .cbd η j => (solidAt a j).map (.cbd η)
  | .expand d j => (solidAt a j).map (.expand d)
  | .decode12 j => (solidAt a j).map .decode12
  | .ntt e => (e.term g a).map .ntt
  | .inv e => (e.term g a).map .inv
  | .add x y => (x.term g a).bind fun s => (y.term g a).map (.add s)
  | .sub x y => (x.term g a).bind fun s => (y.term g a).map (.sub s)
  | .dot k x y => some (.dot k (fun t => g (x + t)) fun t => g (y + t))

def Shape.within : Shape → Shape → Bool
  | .plain lo hi, .plain lo' hi' => lo' ≤ lo && hi ≤ hi'
  | s, s' => s = s'

/-- The polynomial that a string holds in the given shape. -/
def heldIn (S : State) (s : Shape) : Str → Option PT
  | [.seg ⟨a, 0, n⟩] =>
    match S.ext a with
    | some (.inr (.holds s' t n')) => if n = n' ∧ s'.within s then some t else none
    | _ => none
  | _ => none

def given (S : State) : List In → List Arg → Option (List PT)
  | [], _ => some []
  | .form s :: r, .part l :: a => (heldIn S s l).bind fun t => (given S r a).map (t :: ·)
  | .form _ :: _, _ => none
  | _ :: r, a => (given S r a.tail).map (.zero :: ·)

def made (S : State) (x : KX) (n : Nat) : State × List Str := let y := S.intern ⟨.ext (.inr x), none⟩; (y.2, [atom y.1 n])
def fresh (S : State) (x : KX) (n : Nat) : State × List Str := (S.push ⟨.ext (.inr x), none⟩, [atom S.n n])

def jobRule (sizes : List Nat) (J : Job) (a : List Arg) (S : State) : Option (State × List Str) :=
  (given S J.ins a).bind fun g =>
    match J.out, sizes with
    | .form s e, [n] => (e.term (g.getD · .zero) a).map fun t => fresh S (.holds s t n) n
    | .pack12 e, [n] => (e.term (g.getD · .zero) a).map fun t => made S (.pack12 t) n
    | .squeeze d e, [n] => (e.term (g.getD · .zero) a).map fun t => made S (.squeeze d t) n
    | .unpack, [n, 8] => (solidAt a 0).map fun x =>
      ((S.push ⟨.ext (.inr (.holds (.plain 0 4095) (.decode12 x) n)), none⟩).push ⟨.free, some (.sat (.inr (.small x)), false)⟩,
        [atom S.n n, atom (S.n + 1) 8])
    | _, _ => none

def jobsRule (sizes : List Nat) (Js : List Job) (a : List Arg) (S : State) : Option (State × List Str) :=
  Js.findSome? (jobRule sizes · a S)

def selectRule (a : List Arg) (S : State) : Option (State × List Str) :=
  (solidAt a 0).bind fun k => (solidAt a 1).bind fun o => (solidAt a 2).bind fun c => (solidAt a 3).map fun c' => made S (.select k o c c') 32

/-- The atom is state `k` after `n` permutations. -/
def stateOf (S : State) (a : Nat) : Option (Nat × Num) :=
  match S.ext a with
  | some (.inl (.after k n)) => some (k, n)
  | some (.inl (.perm ..)) => some (a, ⟨none, 0⟩)
  | _ => none

/-- The string holds the blocks of the stream from number `n` on. -/
def blocksFrom (S : State) (k : Nat) (n : Num) : Str → Bool
  | [] => true
  | .seg ⟨a, 0, 168⟩ :: r => stateOf S a = some (k, n) && blocksFrom S k ⟨n.ghost, n.c + 1⟩ r
  | _ => false

def fewer (c : Nat) : Cond N := .lt (atom c 8) [.const 256 8]

def sampled (S : State) (k : Nat) (n : Num) : State × List Str :=
  let y := (S.push ⟨.ext (.inr (.begun k n)), none⟩).intern ⟨.ext (.inr (.count k n)), none⟩
  (y.2, [atom S.n 512, atom y.1 8])

def sampleRule (b : Nat) (a : List Arg) (S : State) : Option (State × List Str) :=
  match a with
  | [.part p, .part x@(.seg ⟨s, _, _⟩ :: _), _, .part c] =>
    (stateOf S s).bind fun (k, n) =>
      if blocksFrom S k n x ∧ x.len = 168 * b then
        match p, c with
        | _, [.const 0 8] => if n = ⟨none, 0⟩ then some (sampled S k ⟨none, b⟩) else none
        | [.seg ⟨u, 0, 512⟩], [.seg ⟨v, 0, 8⟩] =>
          if S.ext u = some (.inr (.begun k n)) ∧ S.ext v = some (.inr (.count k n)) ∧ (fewer v).value S.known = some true
          then some (sampled S k ⟨n.ghost, n.c + b⟩) else none
        | _, _ => none
      else none
  | _ => none

def callRule (T : Target) : Call → List Arg → State → Option (State × List Str)
  | .common c => commonRule c
  | .jobs Js => jobsRule (jobs T 0 Js).sig.outSizes Js
  | .riding Js r r' => fun a S => if (jobs T 0 Js).sig.status then none else
      ridingRule (jobsRule (jobs T 0 Js).sig.outSizes Js) (jobs T 0 Js).sig.inSizes.length r r' a S
  | .select _ => selectRule
  | .sample b => sampleRule b

/-! ## The end of sampling -/

def find (S : State) (x : KX) : Option Nat := (findNode (.ext (.inr x)) S.rev).filter fun a => S.ext a = some (.inr x)

def full (S : State) : Piece → Option N
  | .seg ⟨a, 0, 512⟩ =>
    match S.ext a with
    | some (.inr (.begun k n)) => (find S (.count k n)).bind fun c =>
        if (fewer c).value S.known = some false then some (.inr (.holds (.plain 0 3328) (.entry k) 512)) else none
    | _ => none
  | _ => none

def PT.under : PT → Nat → Bool
  | .zero, _ => true
  | .cbd _ x, k | .expand _ x, k | .decode12 x, k => x.below k
  | .entry a, k => Nat.blt a k
  | .ntt t, k | .inv t, k => t.under k
  | .add a b, k | .sub a b, k | .mul a b, k => a.under k && b.under k

def KX.below : KX → Nat → Bool
  | .holds _ t _, k | .pack12 t, k | .squeeze _ t, k => t.under k
  | .select a b c d, k => a.below k && b.below k && c.below k && d.below k
  | .small x, k => x.below k
  | .begun a n, k | .count a n, k => Nat.blt a k && n.below k
  | .ends a, k => Nat.blt a k

def facts : Facts N where
  below | .inl n => n.below | .inr x => x.below
  holds S n | [p] => full S p = some n | _ => false
  decide S n := (Cond.sat n).value S.known

/-! ## The loop that squeezes further blocks -/

/-- Renumbers three atoms from `base` on and forgets all others. -/
def rename (a p c base : Nat) (l : Str) : Str :=
  Str.norm (l.map fun
    | .seg s => if s.a = a then .seg { s with a := base } else if s.a = p then .seg { s with a := base + 1 }
        else if s.a = c then .seg { s with a := base + 2 } else .junk s.n
    | x => .junk x.len)

/-- The state, the coefficients and their count after `n + 1` blocks. -/
def three (S : State) (k : Nat) (n : Num) (vals : List Str) : Option (Nat × Nat × Nat) :=
  let atoms := vals.flatten.filterMap fun | .seg s => some s.a | _ => none
  (atoms.find? fun a => stateOf S a = some (k, n)).bind fun a =>
    (atoms.find? fun p => S.ext p = some (.inr (.begun k ⟨n.ghost, n.c + 1⟩))).bind fun p =>
      (atoms.find? fun c => S.ext c = some (.inr (.count k ⟨n.ghost, n.c + 1⟩))).map fun c => (a, p, c)

def covers : Str → Str → Bool
  | [], x => Nat.beq x.len 0
  | p :: r, x => Nat.ble p.len x.len && covers r (x.drop p.len) &&
    match p with
    | .junk _ => true
    | p => (x.take p.len).norm == [p]

def allCover : List Str → List Str → Bool
  | [], [] => true
  | a :: r, x :: t => covers a x && allCover r t
  | _, _ => false

def enter (S : State) (init : List Str) : Option (State × List Str × Nat × Nat × List Str) :=
  (init.flatten.findSome? fun | .seg s => (match S.ext s.a with | some (.inr (.count k ⟨none, n + 1⟩)) => some (k, n) | _ => none) | _ => none).bind
    fun (k, n) => (three S k ⟨none, n⟩ init).bind fun (a, p, c) => (find S (.ends k)).map fun _ =>
      let φ := init.map (rename a p c (S.n + 1))
      ((((S.push ⟨.free, none⟩).push ⟨.ext (.inl (.after k ⟨some S.n, 0⟩)), none⟩).push ⟨.ext (.inr (.begun k ⟨some S.n, 1⟩)), none⟩).push
        ⟨.ext (.inr (.count k ⟨some S.n, 1⟩)), none⟩, φ, k, S.n, φ)

def again (l : Nat × Nat × List Str) (S : State) (vals : List Str) : Bool :=
  (fewer (l.2.1 + 3)).value S.known = some true &&
    (three S l.1 ⟨some l.2.1, 1⟩ vals).any fun (a, p, c) => allCover l.2.2 (vals.map (rename a p c (l.2.1 + 1)))

def rules (T : Target) (table : List Nat → Option Call) : Rules N (Nat × Nat × List Str) where
  call tag a S := (table tag).bind (callRule T · a S)
  upTo _ _ _ := false
  join := joinBy facts fun S => shared full S.n
  enter := enter
  again := again

end PQ.Kem
