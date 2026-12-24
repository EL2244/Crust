import LowerBounds.Resharing.Statement
/-! # A small resharing: one old party, three new parties, any two sign

An old party holds a key `k` in a finite field and hands it to three new parties as Shamir shares of degree one, so
`N = 3` and `f = 1`. Each new party posts a hello. Once the old party sees enough hellos it sends each of those parties
its share on a private link, and stops. To sign, a party with an approval sends its share to the others, and a party
with two shares puts out the key. The verifier is ideal: it holds the key and accepts the key alone. So a forgery
needs the key, and a bound on forgery holds against unbounded attackers.

The modes differ in what the old party does about a party that has not said hello. -/
noncomputable section
namespace LowerBounds.Resharing.Toy
open Classical

/-- What the old party does about a silent party: post its share on the board (`reveal`), leave it on the private
link (`links`), wait for all three hellos (`wait`), or nothing (`drop`). In `stay` it does nothing either, but every
new party holds its share from the start. -/
inductive Mode | reveal | links | wait | drop | stay

/-- A state: the key and the slope (held by the old party), a new party's share, and whether the party has posted
its hello or, for the old party, has dealt and stopped. -/
structure St (K : Type) where
  poly : K × K
  mine : Option K
  done : Bool

/-- Data is a hello (`none`) or the share of a named party. There is one text. Tokens are ideal, and not used. -/
abbrev T (K : Type) : Sorts := .ideal 3 Unit Unit (Option (Fin 3 × K)) Unit (St K) Unit Unit K Unit K

variable {K : Type} [Field K] [Fintype K]

/-- The point of party `j`. -/
def pt (j : Fin 3) : K := (j.val + 1 : ℕ)
/-- The share of party `j` for the key `x.1` and the slope `x.2`. -/
def share (x : K × K) (j : Fin 3) : K := x.1 + x.2 * pt j
/-- The key from two shares, by interpolation at zero. -/
def recon (a b : Fin 3 × K) : K := (pt b.1 * a.2 - pt a.1 * b.2) / (pt b.1 - pt a.1)

/-- The first share for party `i` that comes from the old party. -/
def fromOld (i : Fin 3) (l : List ((T K).P × (T K).Data)) : Option K :=
  l.findSome? fun x => match x with
    | (.old _, some (j, v)) => if j = i then some v else none
    | _ => none

/-- The first share of another party that comes from a new party. -/
def fromNew (i : Fin 3) (l : List (Msg (T K))) : Option (Fin 3 × K) :=
  l.findSome? fun m => match m.src, m.data with
    | .new _, some (j, v) => if j = i then none else some (j, v)
    | _, _ => none

/-- Party `j`'s hello is on the board. -/
def Said (b : (T K).Board) (j : Fin 3) : Prop := (Party.new j, none) ∈ b

/-- The number of hellos for which the old party waits. -/
def need : Mode → ℕ
  | .wait => 3
  | _ => 2

/-- The step of the new party `i`. -/
def stepNew (i : Fin 3) (s : St K) (inp : Input (T K)) : St K × Output (T K) :=
  let mine := s.mine.or (fromOld i (inp.inbox.map (fun m => (m.src, m.data)) ++ inp.board))
  (⟨s.poly, mine, true⟩,
    { sends := if () ∈ inp.oks then mine.toList.flatMap fun v => (List.finRange 3).map fun j => (.new j, some (i, v))
        else []
      posts := if s.done then [] else [none]
      signs := []
      out := if () ∈ inp.oks then mine.bind fun v => (fromNew i inp.inbox).map (recon (i, v)) else none })

/-- The step of the old party. -/
def stepOld (md : Mode) (s : St K) (inp : Input (T K)) : St K × Output (T K) :=
  if s.done = false ∧ need md ≤ (Finset.univ.filter (Said inp.board)).card then
    (⟨s.poly, s.mine, true⟩,
      { sends := ((List.finRange 3).filter fun j => md = .links ∨ Said inp.board j).map
          fun j => (.new j, some (j, share s.poly j))
        posts := ((List.finRange 3).filter fun j => md = .reveal ∧ ¬ Said inp.board j).map
          fun j => some (j, share s.poly j)
        signs := [], out := none })
  else (s, ⟨[], [], [], none⟩)

/-- The rule in the mode `md`. -/
def rule (md : Mode) : Rule (T K)
  | .new i => stepNew i
  | .old _ => stepOld md

/-- Signing is ideal. -/
abbrev sign : (T K).P → (T K).Sign := idealSign
/-- No coin is used. -/
def coins : (T K).Coins := fun _ => ((), fun _ => ())

/-- The world with the key `x.1` and the slope `x.2`. -/
def world (md : Mode) (x : K × K) : World (T K) where
  key := x.1
  pub := ()
  start :=
    { host := fun q => match q with
        | .old _ => ⟨x, none, false⟩
        | .new i => ⟨0, if md = .stay then some (share x i) else none, false⟩
      queue := fun _ => [], minted := fun _ => [], board := [], orc := ((), fun _ _ _ => false), clock := 0, out := none }
  sign := sign
  coins := coins

/-- The system in the mode `md`: key and slope are uniform, and the verifier accepts the key alone. -/
def sys (K : Type) [Field K] [Fintype K] (md : Mode) : System (T K) where
  rule := rule md
  verify := fun k _ _ s => s = k
  μ := (PMF.uniformOfFintype (K × K)).map (world md)
  κ := .pure coins
  init := fun _ => ⟨0, none, false⟩
  stopped := fun c => (c.host (.old ())).done = true

/-- The two parties outside a set of one party. -/
def rest (F : Finset (Fin 3)) : Fin 3 × Fin 3 := if 0 ∈ F then (1, 2) else if 1 ∈ F then (0, 2) else (0, 1)

/-- The order of signing: the two parties outside `F` act in turn, with all messages delivered and with approvals. -/
def order (F : Finset (Fin 3)) : List (Ev (T K)) :=
  [.act (.new (rest F).1) (fun _ _ => true) [()], .act (.new (rest F).2) (fun _ _ => true) [()]]

/-- The schedule that keeps `L` late: the two other parties say hello, and then the old party acts. -/
def late (L : Finset (Fin 3)) : Schedule (T K) where
  next b _ _ := .act (if b.length = 0 then .new (rest L).1 else if b.length = 1 then .new (rest L).2 else .old ())
    (fun _ _ => true) []
  D := 3

/-- Delays are bounded for the parties outside `F`: the old party acts only once their hellos have arrived. -/
def Prompt (F : Finset (Fin 3)) (sch : Schedule (T K)) : Prop :=
  ∀ (c : Cfg (T K)) o pick oks, sch.at c = .act (.old o) pick oks → ∀ i ∉ F, Said c.board i

/-- An attacker that holds the network and one new party, follows the rule on a schedule that delivers no approval,
and then computes without bound on its view, forges with chance at most `1/|K|`. -/
def Safe (K : Type) [Field K] [Fintype K] (md : Mode) : Prop :=
  ∀ (z : Fin 3) (sch : Schedule (T K)) (A : View (T K) {z} → (T K).Coins → Option K), Unapproved () sch →
    (sys K md).forges {z} sch () A ≤ (Fintype.card K : ENNReal)⁻¹

end LowerBounds.Resharing.Toy
