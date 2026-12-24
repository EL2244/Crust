import KeyMoves.Statement.Runs

/-! # Moves of a key on rows: the set-up that opens whole

Section 3 of proofs/key-moves-by-rows.md. A part is a list of keys under a stream. The adversary hands on a part that an honest place sent, or keys that it knows. Other
bytes give the taker strings that nobody chose, and keys of the adversary's own stand for these. -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} (D : Design T) (st : State T)

namespace Run
variable (r : Run T)
/-- `κ` and the pair key toward line `l`. -/
def kappa (l : ℕ) : Key T := .prf (r.key D ⟨false, l⟩) (D.H (.setup r.rid (min r.me.index l) (max r.me.index l)))
def pairKey (l : ℕ) : Key T := .prf (r.key D ⟨false, l⟩) (D.H (.last r.rid (min r.me.index l) (max r.me.index l)))
/-- The stream for the part from `g` to `x`, where `l` is the other end. -/
def stream (l g x : ℕ) : Key T := .prf (r.kappa D l) (D.H (.send r.rid g x))
/-- The key of a node: the one that came in a part if the node adds this place, or else from the parent, or from `κ` of the two makers of a top. The count
bounds the steps toward the top, and at 0 the key is one that the adversary knows. Each call gives one more than the number of nodes, which no node of a forest
that passes its tests uses up (`nodeKey_fuel`). -/
def nodeKey (y : Layout) (came : Finset ℕ → Key T) : ℕ → Finset ℕ → Key T
  | 0, _ => .own 0
  | n + 1, W => if y.Adds r.sets.1 r.me.index W then came W else match y.parent W with
    | some W' => .prf (nodeKey y came n W') (D.H (.down r.rid W))
    | none => .prf (r.kappa D (((y.makers r.sets.1 W).erase r.me.index).headD 0)) (D.H (.top r.rid W))
/-- The entry for the pair with `l`: the marks of all members that hold neither, and the print. -/
def entry (y : Layout) (l : ℕ) : (ℕ × ℕ) × T.Name := let a := min r.me.index l; let b := max r.me.index l
  ((a, b), D.H (.entry r.rid a b ((y.members.filter fun W => a ∉ W ∧ b ∉ W).map fun W => (W, r.node W)) (r.pairKey D l)))
end Run
/-- A run of a set-up at the given step, with its committee, kind and forest. -/
def State.setupRun (p : Place) (n step : ℕ) : Code T (Run T × Com T × Kind × Layout) := do
  let r ← st.run D p n step
  match r.invite with
  | .setup K kind _ => pure (r, K, kind, D.forest K kind r.sets.1)
  | _ => failure
/-- All pairs of members, each once. -/
def pairs (L : Finset ℕ) : List (ℕ × ℕ) := (rising L).flatMap fun j => ((rising L).filter (j < ·)).map (j, ·)
/-- The name of a set-up, formed from the task, the hash of invitation and nonces, and the list. -/
def suOf (K : Com T) (kind : Kind) (L : Finset ℕ) (heard : T.Name) (list : List ((ℕ × ℕ) × T.Name)) : T.Name :=
  D.H (.su (D.H (.rid (.setup K kind L) heard)) list)

/-- (U1) Send. -/
def send (p : Place) (n : ℕ) : Step T := do
  let (r, _, _, y) ← st.setupRun D p n 2
  let g := r.me.index; let L := r.sets.1
  let part (x : ℕ) : Wrap T := ⟨r.stream D x g x, (y.part L g x).map (r.nodeKey D y (fun _ => .own 0) (y.nodes.length + 1))⟩
  let takers := (rising L).filter fun x => y.part L g x ≠ []
  pure ([], ((st.putRun p n (some { r with step := 3 })).wrap (takers.map part)).tag D (r.tags 2 (takers.map fun x => (⟨false, x⟩, .part (part x)))))

/-- (U2) Roots, on one part of the right length from each giver, with a valid tag. The entries are public values of the keys' symbols. -/
def roots (p : Place) (n : ℕ) (part : ℕ → Wrap T) : Step T := do
  let (r, _, _, y) ← st.setupRun D p n 3
  let x := r.me.index; let L := r.sets.1; let givers := (rising L).filter fun g => y.part L g x ≠ []
  guard (∀ g ∈ givers, (part g).stream = r.stream D g g x ∧ (part g).keys.length = (y.part L g x).length ∧ st.Wrapped D (part g) ∧
    r.Hears D st 2 ⟨false, g⟩ (.part (part g)))
  let came (W : Finset ℕ) := ((givers.flatMap fun g => (y.part L g x).zip (part g).keys).lookup W).getD (.own 0)
  pure ([], st.putRun p n (some { r with step := 4, node := r.nodeKey D y came (y.nodes.length + 1) }))

/-- (U3) Accept. The list has one entry for each pair, and all own entries stand in it. The run leaves the memory. -/
def accept (p : Place) (n : ℕ) (list : List ((ℕ × ℕ) × T.Name)) : Step T := do
  let (r, K, kind, y) ← st.setupRun D p n 4
  let j := r.me.index; let L := r.sets.1
  guard (list.map Prod.fst = pairs L ∧ ∀ l ∈ L.erase j, r.entry D y l ∈ list)
  let su := D.H (.su r.rid list); let s : Setup T := { K, kind, L, rid := r.rid, pair := r.pairKey D, node := r.node }
  let st := st.putRun p n none; let x := st.place p
  let st := (st.put p { x with setups := update x.setups su (some s) }).sign D p [.claim K j .accept su]
  pure ([], { st with past.accepted := update st.past.accepted su (update (st.past.accepted su) j (some s)) })

/-- (U4) Admit, on a record with the signatures of all members. -/
def admit (p : Place) (kind : Kind) (L : Finset ℕ) (heard : T.Name) (list : List ((ℕ × ℕ) × T.Name)) : Step T := do
  let (K, _) ← st.seat D p
  let su := suOf D K kind L heard list; let x := st.place p; let s ← some? (x.setups su)
  guard (∀ l ∈ L, st.Signed D K l (.claim K l .accept su))
  pure ([], { st.put p { x with setups := update x.setups su (some { s with admitted := true }) } with past.admitted := su :: st.past.admitted })

/-- A place may drop a set-up at any time, with all that stands on it. Rows and first points stay. -/
def dropSetup (p : Place) (su : T.Name) : Step T := do
  let _ ← st.seat D p; let x := st.place p
  pure ([], st.put p { x with
    setups := update x.setups su none, works := fun kid => (x.works kid).filter (·.su ≠ su)
    salt := x.salt.filter (·.2.2 ≠ su), loads := fun name => (x.loads name).filter (·.order.su ≠ su) })

/-- An admitted set-up of an honest place, with the index and the forest. -/
def State.admitted (p : Place) (su : T.Name) : Code T (Setup T × ℕ × Layout) := do
  let (_, j) ← st.seat D p; let s ← some? ((st.place p).setups su); guard (s.admitted = true); pure (s, j, D.forest s.K s.kind s.L)

end KeyMoves
