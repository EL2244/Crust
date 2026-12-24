import LargeTables.Proof.Engine.Peeks
import LargeTables.Proof.Engine.Values

/-! The peeks at hidden values, and the four worlds: real or own values (fake), with or without the move of Blind (moved). -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting
variable {G : Setting} (C C' : Finset G.H)

variable (G) in
/-- A run with the points that the simulator takes on given wires, and the digest after each public reply. -/
structure Past where
  L : G.Live
  fake : (ρ : G.Rg) → G.Wire ρ → G.P ρ
  trail : List G.Dg := []
/-- The run as the world plays it. -/
def Past.as (p : Past G) (fake : Bool) (j : G.H) : G.Live :=
  if fake then { p.L with priv := if j ∈ C' then p.L.priv else 0, given := p.fake } else p.L
/-- The digest after i public replies. -/
def Past.digest (p : Past G) (i : ℕ) : G.Dg := if i = 0 then p.L.rid else p.trail.getD (i - 1) p.L.rid
variable (G) in
/-- The known streams of a program, and the runs of all parties on one name. -/
structure Snap where (known : G.Table) (runs : G.H → Option (Past G)) (good : Prop)
namespace Snap
variable (S : Snap G) (fake : Bool) (t : G.Table)
def table : G.Table := Table.mix C C' t S.known
def points (j : G.H) : G.Pts := ((S.runs j).map fun p => (p.as C' fake j).points (S.table C C' t) j).getD 0
def values : G.Slotted := through Cᶜ (S.points C C' fake t)
/-- All honest parties but j have sent the message after k replies, under the digest of p after i public replies. -/
def Others (j : G.H) (p : Past G) (k i : ℕ) : Prop := ∀ l ∉ C, l ≠ j → ∃ p' ∈ S.runs l, k ≤ p'.L.taken ∧ p'.digest i = p.digest i
/-- The message of j completes Blind. -/
def Completes (j : G.H) (p : Past G) : Prop := p.L.taken = p.L.levels + 2 ∧ S.Others C j p (p.L.levels + 2) (p.L.prog.height + 2)
/-- The shifts and points that the simulator names. -/
def shift (P : G.Program) : G.Vals := let y := S.points C C' true t
  (fun ρ x => (P.shape ρ x).values Cᶜ (y · ρ (.prog x)), fun ρ l a => (G.kind G.bit).out ((G.kind G.bit).extend Cᶜ
    (fun j => (G.down ρ l).red (y j ρ (.seed l) + y j ρ (.root l))) ((G.kind G.bit).slots.a a)))
def vectors : G.Vectors := fun ρ x l => (G.kind ρ).extend Cᶜ (S.points C C' fake t · ρ (.prog x)) ((G.kind ρ).pts.x l)
def priv (j : G.H) : G.Priv := ((S.runs j).map (·.L.priv)).getD 0
end Snap

/-- The reply is of the kind that the run awaits, and the tests that read no stream hold. -/
def Due (L : G.Live) (j : G.H) : G.Reply → Prop
  | .slices .. => L.taken + 1 ≤ L.prog.depth
  | .notes n => L.taken = L.prog.depth ∧ n j = L.note
  | .level _ => L.prog.depth < L.taken ∧ L.taken < L.levels
  | .echo _ => L.taken = L.levels
  | .form .. => L.taken = L.levels + 1
  | .blind _ => L.taken = L.levels + 2
  | .last _ y => L.taken = L.levels + 3 ∧ ∀ ρ ∈ L.prog.rings, listAt ρ G.f y ((G.kind ρ).slots.a G.base) + L.blinded ρ = 0
/-- The tests that read streams. -/
def Tests (L : G.Live) (t : G.Table) (j : G.H) : G.Reply → Prop
  | .slices sum _ => ∀ u : Fin 3, L.taken + 1 = u.val + 1 → L.taken + 1 ≤ 2 → sum = ∑ l ∈ univ.erase j, t.mac u L.rid l j
  | .echo sum => sum = ∑ l ∈ univ.erase j, t.mac 2 L.now l j
  | .form sum y _ => L.Holds t j false G.f' sum y
  | .last sum y => L.Holds t j true G.f sum y
  | _ => True

variable (G) in
inductive Peek
  | send (j : G.H) (p : Past G) (S : Snap G)
  | test (j : G.H) (p : Past G) (S : Snap G) (e : G.Reply)
  /-- All outputs, at the first pass on a name. -/
  | first (P : G.Program) (S : Snap G) (given : G.Vectors)
  | result (j : G.H) (p : Past G) (S : Snap G) (made : Option (G.H → G.Outs))
@[reducible] def Peek.Ans : Peek G → Type
  | .send .. => G.Sent | .test .. => Prop | .first .. => Option (G.H → G.Outs) | .result .. => G.Outs
variable (G) in
/-- The hidden streams, and for each name the values r of the move. -/
abbrev Omega := G.Table × (G.Dg → G.Ver)
/-- The message, with the move. -/
def message (fake moved : Bool) (ω : Omega G) (j : G.H) (p : Past G) (S : Snap G) : G.Sent :=
  let m := (p.as C' fake j).message (S.table C C' ω.1) j
  if moved ∧ S.Completes C j p then match m with
    | .blind a => .blind fun ρ => if ρ ∈ p.L.prog.rings then
        a ρ + p.L.prog.offset (S.values C C' fake ω.1) p.L.seen p.L.opened (ω.2 p.L.rid) ρ else a ρ
    | m => m
  else m
def answer (fake moved : Bool) (ω : Omega G) : (q : Peek G) → PMF q.Ans
  | .send j p S => pure (message C C' fake moved ω j p S)
  | .test j p S e => pure (Tests (p.as C' fake j) (S.table C C' ω.1) j e)
  | .first Pr S given => if fake then
      if Pr.Within (S.shift C C' ω.1 Pr) then (fun piece => some (Pr.outs C' (Pr.run (Pr.start C' given S.priv piece (S.shift C C' ω.1 Pr)) Pr.depth)
        (S.vectors C C' true ω.1))) <$> Pr.pieces else pure none
    else pure (some fun l ρ x => if Pr.output ρ x then some ((Pr.shape ρ x).used, S.vectors C C' false ω.1 ρ x l) else none)
  | .result j p S made => pure (if fake then (made.map (· j)).getD fun _ _ => none else p.L.outs (S.table C C' ω.1) j)
def world (fake moved : Bool) : Peeks.World (Peek.Ans (G := G)) (Omega G) := ⟨unif _, answer C C' fake moved⟩
/-- The message in the second middle game. -/
def wideMessage (fake : Bool) (ω : Omega G) (j : G.H) (p : Past G) (S : Snap G) : G.Sent :=
  let m := (p.as C' fake j).message (S.table C C' ω.1) j
  if S.Completes C j p then match m with
    | .blind a => .blind fun ρ => if ρ ∈ p.L.prog.rings then
        a ρ + p.L.prog.widened (S.values C C' fake ω.1) p.L.seen p.L.opened (ω.2 p.L.rid) ρ else a ρ
    | m => m
  else m
def wideAnswer (fake : Bool) (ω : Omega G) : (q : Peek G) → PMF q.Ans
  | .send j p S => pure (wideMessage C C' fake ω j p S)
  | x => answer C C' fake true ω x
def wide (fake : Bool) : Peeks.World (Peek.Ans (G := G)) (Omega G) := ⟨unif _, wideAnswer C C' fake⟩

end LargeTables.Engine
