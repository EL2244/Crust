import KeyMoves.Statement.Symbols

/-! # Moves of a key on rows: what places hold, and what all see

An act of the adversary makes one honest place take one step, on a message that the act holds. A step that fails a test is refused and changes nothing,
so the adversary may try again. Only the last test of Verdict is made once. An honest party of specs/moulin-majority.md stops at a failed test, which gives
the adversary less against safety. In the claims on progress the adversary does not touch the runs of good places. -/
namespace KeyMoves
open Finset Function Common
variable (T : Sorts)

/-- One run at one place. `step` counts what it has sent. 0 and 1 are the rounds of keys, and 2 follows the task. A set-up has 3 after Send and 4 after
Roots. A resharing has 3 after the deal, 4 after the echo of round 3, 5 after the reply to it, 6 after round 5, 7 once it has sent the echo of round 6,
8 and 9 after rounds 7 and 8, and 10 once the offset has passed. -/
structure Run where
  (invite : Invite T) (me : Role)
  /-- The leaves that it signed, and those that it got and that passed. -/
  (out got : Role → Option (Leaf T))
  /-- The point of an old party, loaded at the invitation. -/
  point : T.V
  (rid th : T.Name)
  step : ℕ := 0
  list : List (Role × Nonce) := []
  disputed : List Role := []
  /-- The places toward which it has shown coins. -/
  opened : List (Com T × ℕ) := []
  task : Option (Task T) := none
  /-- The keys of nodes in a set-up. -/
  node : Finset ℕ → Key T := fun _ => .own 0
  /-- `m(i)` and the share of the coin at an old party, the row at a new one. -/
  (mask : Cell T := 0) (share : T.B := 0) (row : List (Cell T) := [])
  /-- From replies: the hashes of cells, the coin, the listed rows and the offset. `opening` is `Q(j)` of the long opening. -/
  (seals : List (ℕ × List (ℕ × Seal T)) := []) (coin : T.B := 0) (rows : List (ℕ × List T.B) := []) (opening offset : T.V := 0)

/-- A stored sharing. A row is kept by its cells, and the points under `kid₀` have no row and no sheet. -/
structure Stored where (point : T.V) (row : Option ((ℕ → Cell T) × Sheet T))
/-- What Accept writes. -/
structure Setup where
  (K : Com T) (kind : Kind) (L : Finset ℕ) (rid : T.Name) (pair : ℕ → Key T) (node : Finset ℕ → Key T)
  admitted : Bool := false
/-- A working key. Each of its points is a function of the shift and of pieces under `use`. -/
structure Work where (su : T.Name) (use : Use T) (shift : T.V)
/-- A padded load at a preparer: `S(j) - ϱ(j)`, and after the reply the last digest with its own term of Verdict. -/
structure Load where (order : Order T) (wire : T.V) (last : Option (T.Name × T.B) := none)

structure Local where
  /-- The one list that the place takes, with its index. -/
  seat : Option (Com T × ℕ) := none
  gen : Option (Genesis T) := none
  gone : Bool := false
  count : ℕ := 0
  /-- The number of the kept encapsulation toward a place. -/
  kept : Com T → ℕ → Option ℕ := fun _ _ => none
  runs : ℕ → Option (Run T) := fun _ => none
  /-- Keys that it stored before genesis: the number of the key and the point at 0. -/
  firsts : T.Name → Option (ℕ × T.V) := fun _ => none
  rows : List (T.Name × Stored T) := []
  setups : T.Name → Option (Setup T) := fun _ => none
  works : T.Name → Option (Work T) := fun _ => none
  /-- The newest salt, with its sharing and set-up. -/
  salt : Option (Nonce × T.Name × T.Name) := none
  loads : T.Name → Option (Load T) := fun _ => none
  /-- Open requests, each with the line that it went to. -/
  asked : ℕ → Option (Request T × ℕ) := fun _ => none
  /-- Claims by committee, line, name and key, and cells by name and line. -/
  claims : List (Com T × ℕ × T.Name × ℕ) := []
  cells : T.Name → ℕ → Option (Cell T × Option (Key T)) := fun _ _ => none
  /-- The number of blocks after genesis in its view. -/
  view : ℕ := 0

/-- What honest places have sent beside values, and the keys that were shown. The adversary sees all of it. -/
structure Logs where
  sigs : List (Place × T.Name) := []
  tags : List (Key T × T.Name) := []
  wraps : List (Wrap T) := []
  shown : List (Key T) := []
/-- A key generation or a deal, as an ideal step. `zero` has the value 0 at 0, and it names the points that the adversary knows. -/
structure Birth where
  (K : Com T) (kind : Kind) (L : Finset ℕ) (heard : T.Name) (list : List ((ℕ × ℕ) × T.Name)) (dealer : Bool) (zero : List T.V)
/-- A block after genesis. A last block names the voters of the next epoch and the next committee. -/
abbrev Block := Option (Com T × Com T)
/-- A record of the past for the claims, the simulator, the reduction on the engine and the test of premise (G) in `publish`. No step of a place reads it. -/
structure History where
  /-- What line `j` wrote at Accept under `su`. -/
  accepted : T.Name → ℕ → Option (Setup T) := fun _ _ => none
  admitted : List T.Name := []
  /-- The names `rid` under which an honest place has disclosed or complained. -/
  opened : List T.Name := []
  stored : List (Place × Com T × ℕ × T.Name × ℕ) := []
  lost : List Place := []
  /-- The committees on whose claims a place has erased. -/
  triggers : List (Setting T × Com T) := []

structure State where
  logs : Logs T := {}
  /-- The cell under each honest hash, by its salt. -/
  bound : List (Key T × Cell T) := []
  place : Place → Local T := fun _ => {}
  births : ℕ → Option (Birth T) := fun _ => none
  gens : Setting T → Option (Genesis T) := fun _ => none
  chain : Setting T → List (Block T) := fun _ => []
  past : History T := {}

/-- A position of the table: a key and a label. Positions with no key form the private table of the functionality. -/
abbrev Pos := Option (Key T) × T.Name
abbrev Tab := Prog (Pos T) fun _ => Val T
/-- Code that reads the table and may refuse. -/
abbrev Code := OptionT (Tab T)
/-- A step shows values and gives a new state. -/
abbrev Step := Code T (List (Val T) × State T)

variable {T} {α : Type}
/-- A program that draws nothing, read on the table `t`. A draw has no value. -/
def tabVal (t : Pos T → Val T) : Tab T α → Option α
  | .ret a => some a
  | .draw .. => none
  | .ask z k => tabVal t (k (t z))
/-- The result of code on the table `t`, or `none` for a refusal. -/
def val (t : Pos T → Val T) (c : Code T α) : Option α := (tabVal t c.run).join

variable (D : Design T) (st : State T)
def read (k : Key T) (w : Word T) : Code T (Val T) := OptionT.lift (call (R := fun _ => Val T) (some k, D.H w))
def sumOver {X M : Type} [AddCommGroup M] (l : List X) (g : X → Code T M) : Code T M := List.sum <$> l.mapM g
def some? {X : Type} (x : Option X) : Code T X := OptionT.mk (pure x)
def ofCell (c : Cell T) : Val T := (c, 0)
def ofVec (v : T.V) : Val T := ((v, 0), 0)
def ofCheck (b : T.B) : Val T := ((0, b), 0)

namespace State
abbrev Knows (k : Key T) : Prop := knows D st.logs.shown k = true
/-- A signature under the link key of line `j` of `K` is valid. -/
abbrev Signed (K : Com T) (j : ℕ) (w : Word T) : Prop := ∃ x ∈ K.line j, D.named x.2 = true ∨ (x.2, D.H w) ∈ st.logs.sigs
/-- The adversary has a valid tag. -/
abbrev Tagged (k : Key T) (w : Word T) : Prop := st.Knows D k ∨ (k, D.H w) ∈ st.logs.tags
/-- The adversary has these keys under a stream from an honest place, or knows them. -/
abbrev Wrapped (w : Wrap T) : Prop := w ∈ st.logs.wraps ∨ ∀ k ∈ w.keys, st.Knows D k
def put (p : Place) (x : Local T) : State T := { st with place := update st.place p x }
def putRun (p : Place) (n : ℕ) (r : Option (Run T)) : State T := st.put p { st.place p with runs := update (st.place p).runs n r }
def sign (p : Place) (ws : List (Word T)) : State T := { st with logs.sigs := st.logs.sigs ++ ws.map fun w => (p, D.H w) }
def tag (xs : List (Key T × Word T)) : State T := { st with logs.tags := st.logs.tags ++ xs.map fun x => (x.1, D.H x.2) }
def wrap (ws : List (Wrap T)) : State T := { st with logs.wraps := st.logs.wraps ++ ws }
def «show» (ks : List (Key T)) : State T := { st with logs.shown := st.logs.shown ++ ks }
/-- An honest place that has not erased, with its list and index. -/
def seat (p : Place) : Code T (Com T × ℕ) := do
  guard (D.named p = false ∧ (st.place p).gone = false); some? (st.place p).seat
/-- The same, after genesis. -/
def member (p : Place) : Code T (Com T × ℕ × Genesis T) := do
  let (K, j) ← st.seat D p; pure (K, j, ← some? (st.place p).gen)
/-- Run number `n` of an honest place, at the given step. -/
def run (p : Place) (n step : ℕ) : Code T (Run T) := do
  let _ ← st.seat D p; let r ← some? ((st.place p).runs n); guard (r.step = step); pure r
end State
/-- The rings of the setting for which the place drew its keys. Genesis is taken only with this profile. -/
def Design.at (p : Place) : Rings T := D.rings (D.home p).1.profile

end KeyMoves
