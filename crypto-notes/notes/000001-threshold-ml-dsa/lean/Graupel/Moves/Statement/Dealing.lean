import Graupel.Moves.Statement.Game
import Graupel.Statement.Smudging
/-! # Graupel under adaptive corruption across resharing: the values that runs of resharing deal

A run that moves a sharing of the key reads secrets in four steps: an old signer deals, and a new party adds its points,
sends its list and keeps its share. The file gives these steps as requests with rules on public data (serve). With no flood
they are the parties' steps. With a flood they are those of the simulator, which the layer toSign runs on shares of 0. It
deals no blind. It fixes all lists of a run at the first one, and it explains them later: at each corruption it moves
streams that no one has read by a polynomial that vanishes at the corrupted parties, so that no message changes. -/
noncomputable section
namespace Graupel.Reshare.Moves.Deal
open Classical Finset Function Common
open Graupel.Tamper (away)
variable {L : Line} {Z : Type} {R : Z → Type}

/-- The bytes of a dealer's 40 blinds. -/
abbrev Blinds := Fin 40 → BlindBytes
/-- The requests on the run rid: name it, deal as old signer j, add points as new party i, list, keep the share, and read
the stream of a pair or the bytes of a dealer after a corruption. known gives the streams with corrupted machines. -/
inductive Call (L : Line)
  | join (rid : Digest) (q : Request L) | deal (rid : Digest) (j : Party) (fresh : Seed) (known : ByParty Point)
  | add (rid : Digest) (i : Party) (x known : ByParty Point) | list (rid : Digest) (i : Party) (w : Weights)
  | keep (rid : Digest) (i : Party) (name : Digest) | point (rid : Digest) (j i : Party) | blinds (s : Seat L) (rid : Digest) (fresh : Seed)
/-- The replies, where none is a refusal. A new share is kept for a machine. -/
abbrev Call.Reply : Call L → Type
  | join .. | add .. => Unit | deal .. => Option (ByParty Point) | list .. => Option Values | keep .. => Option (Seat L)
  | point .. => Option Point | blinds .. => Option Blinds
/-- Marks the requests that read a value after a corruption. -/
def Call.reads : Call L → Bool | point .. | blinds .. => true | _ => false
/-- The private tables: the stream of old signer j and new party i in a run, and the bytes of a dealer. -/
abbrev Cell (L : Line) := (Digest × Party × Party) ⊕ Seat L × Digest × Seed
abbrev Cell.Ans : Cell L → Type := Two (fun _ => Point) fun _ => Blinds
def Cell.law : (z : Cell L) → PMF z.Ans | .inl _ => unif _ | .inr _ => unif _
/-- The public record of a run: the request, the dealers with their strings,
the new parties that added, the pairs whose stream was read from the table, and the weights of its lists. -/
structure Run (L : Line) where
  (q : Request L) (dealt : Party → Option Seed) (added : Finset Party) (shut : Set (Party × Party)) (weights : Option Weights)
/-- The runs with their names, the machines that hold a share, the corrupted parties of each committee, and
the number of runs with a list. -/
structure Record (L : Line) where
  (runs : Digest → Option (Run L)) (names : List Digest) (held : Seat L → Bool) (fallen : L.Place → Finset Party) (lists : ℕ)
def Record.start : Record L := ⟨fun _ => none, [], fun _ => false, fun _ => ∅, 0⟩
/-- The machine is corrupted now, as one of fewer than t of its committee. -/
def Record.Falls (r : Record L) (s : Seat L) : Prop := s.2 ∉ r.fallen s.1 ∧ #(r.fallen s.1) + 1 < L.t s.1
def Record.fall (r : Record L) (s : Seat L) : Record L := { r with fallen := update r.fallen s.1 (insert s.2 (r.fallen s.1)) }
/-- At the change, the machines of committee 0 hold their shares. -/
def Record.dealt (r : Record L) : Record L := { r with held := fun s => s.1 = 0 }
/-- The shares and the points that were added. Each function on parties stands for a vector that is computed once, when it is
set. The other fields serve the simulator: what was added to each stream, the
bytes written for a dealer, the lists of a run, and the bytes that wait for its dealers. -/
structure Stock (L : Line) where
  (share : Seat L → RQ) (sum : Digest → Party → Point) (moved : Digest × Party × Party → Point)
  (written : Seat L × Digest × Seed → Option Blinds) (lists : Digest → Option (Party → Values)) (pool : Digest → List Blinds)
/-- The dealer's shares of the secret x, on the coefficients a. -/
def Stock.start (x : RQ) (a : Fin (L.t 0 - 1) → RQ) : Stock L :=
  ⟨fun s => if s.1 = 0 then x + ∑ k, point s.2 ^ (k.val + 1) • a k else 0, 0, 0, fun _ => none, fun _ => none, fun _ => []⟩
/-- The named vectors are added to the shares of committee 0. -/
def Stock.changed (s : Stock L) (v : Party → RQ) : Stock L := { s with share := fun y => if y.1 = 0 then s.share y + v y.2 else s.share y }
/-- The values of blinds modulo Q. -/
def worth (u : Blinds) : Values := fun l => blind (u l)
/-- Moves the blinds of the polynomial of dealer j by δ k at each new party k, and keeps what j sent. -/
def Stock.shift (s : Stock L) (rid : Digest) (T : ℕ) (j : Party) (δ : Party → Values) : Stock L := { s with
  moved := fun z => s.moved z + if z.1 = rid ∧ z.2.1 = j then (if z.2.2 ∈ low T then (0, δ z.2.2) else -(0, δ z.2.2)) else 0
  sum := update s.sum rid fun k => s.sum rid k + (0, δ k) }
variable (T : Table) (cell : (z : Cell L) → Prog Z R z.Ans) (flood : Option (Weights → Prog Z R Values))
/-- The stream of a pair: the known one, or that of the table with what was added to it. -/
def Stock.stream (s : Stock L) (rid : Digest) (j i : Party) (known : Option Point) : Prog Z R Point :=
  known.elim ((· + s.moved (rid, j, i)) <$> cell (.inl (rid, j, i))) pure
/-- The rules and the values. With flood = none these are the steps of the parties. With a flood, an honest dealer deals
no blind, and the first list of a run fixes all its lists: the value at 0 holds the blinds of all
honest dealers but one, and the flood in place of the last blind and of the weighted errors. -/
def serve : (x : Call L) → Record L × Stock L → Prog Z R (x.Reply × Record L × Stock L)
  | .join rid q, (r, s) => pure ((), if r.runs rid = none ∧ q.Admits then
      { r with runs := update r.runs rid (some ⟨q, fun _ => none, ∅, ∅, none⟩), names := rid :: r.names } else r, s)
  | .deal rid j fresh known, (r, s) => match r.runs rid with
    | some y => let N := L.n y.q.new; let T' := L.t y.q.new
      if j ∈ y.q.signers \ r.fallen y.q.old ∧ r.held (y.q.old, j) ∧ y.dealt j = none ∧
          On (fun i => i.val < N ∧ i ∈ r.fallen y.q.new) known then do
        let b ← if flood.isSome then pure 0 else worth <$> cell (.inr ((y.q.old, j), rid, fresh))
        let p ← each 128 fun i => if i.val < N then s.stream cell rid j i (known i) else pure 0
        let v : Point := (lagrange y.q.signers j • s.share (y.q.old, j), b)
        pure (some fun i => if i ∈ low T' ∨ N ≤ i.val then none else some (through T' v p i + p i), { r with
          runs := update r.runs rid (some { y with
            dealt := update y.dealt j (some fresh), shut := y.shut ∪ {z : Party × Party | z.1 = j ∧ z.2.val < N ∧ known z.2 = none} }) }, s)
      else pure (none, r, s)
    | none => pure (none, r, s)
  | .add rid i x known, (r, s) => match r.runs rid with
    | some y => if i.val < L.n y.q.new ∧ i ∉ r.fallen y.q.new ∧ i ∉ y.added ∧ On (· ∈ y.q.signers ∩ r.fallen y.q.old) known then
        (fun p => ((), { r with
          runs := update r.runs rid (some { y with
            added := insert i y.added, shut := y.shut ∪ {z : Party × Party | z.2 = i ∧ z.1 ∈ y.q.signers ∧ known z.1 = none} }) }, { s with
          sum := update s.sum rid (update (s.sum rid) i
            (∑ j ∈ y.q.signers, if i ∈ low (L.t y.q.new) then p j else (x j).getD 0 - p j)) })) <$>
          each 128 fun j => if j ∈ y.q.signers then s.stream cell rid j i (known j) else pure 0
      else pure ((), r, s)
    | none => pure ((), r, s)
  | .list rid i w, (r, s) => match r.runs rid with
    | some y => let C := r.fallen y.q.new
      if i ∈ y.added \ C ∧ (∀ k : Party, k.val < L.n y.q.new → k ∈ y.added ∪ C) ∧ y.weights.elim (r.lists < 2 ^ 32) (· = w) ∧
          ∀ l k, |w l k| ≤ 128 then
        let r' := { r with runs := update r.runs rid (some { y with weights := some w }), lists := r.lists + y.weights.isNone.toNat }
        match flood, s.lists rid with
        | some _, some l => pure (some (l i), r', s)
        | some f, none => do
          let u ← each (#(y.q.signers \ r.fallen y.q.old) - 1) fun _ => sample (unif Blinds); let e ← f w
          let l k := listOf T w (s.sum rid k) + away C k • (∑ n, worth (u n) + e - listOf T w 0)
          pure (some (l i), r', { s with lists := update s.lists rid (some l), pool := update s.pool rid (List.ofFn u) })
        | none, _ => pure (some (listOf T w (s.sum rid i)), r', s)
      else pure (none, r, s)
    | none => pure (none, r, s)
  | .keep rid i _, (r, s) => match r.runs rid with
    | some y => pure (if i ∈ y.added \ r.fallen y.q.new ∧ ¬ r.held (y.q.new, i) then
        (some (y.q.new, i), { r with held := update r.held (y.q.new, i) true },
          { s with share := update s.share (y.q.new, i) (s.sum rid i).1 }) else (none, r, s))
    | none => pure (none, r, s)
  | .point rid j i, (r, s) => if ∃ y ∈ r.runs rid, (j, i) ∈ y.shut ∧ (j ∈ r.fallen y.q.old ∨ i ∈ r.fallen y.q.new) then
      (some ·, r, s) <$> s.stream cell rid j i none else pure (none, r, s)
  | .blinds m rid fresh, (r, s) => if m.2 ∈ r.fallen m.1 then
      (some ·, r, s) <$> (s.written (m, rid, fresh)).elim (cell (.inr (m, rid, fresh))) pure else pure (none, r, s)
/-- What the simulator does in the run rid when the machine m is corrupted. A dealer gets its blinds: the next bytes
that wait, or those of the table before the first list. For a new party, the polynomial of the least honest dealer moves,
so that the party's point fits its list. -/
def Stock.fit (r : Record L) (m : Seat L) (s : Stock L) (rid : Digest) : Prog Z R (Stock L) :=
  match r.runs rid with
  | none => pure s
  | some y => let C := r.fallen y.q.new; let T' := L.t y.q.new
    if m.1 = y.q.old ∧ m.2 ∈ y.q.signers then
      match s.lists rid, y.dealt m.2 with
      | some _, d => let u := (s.pool rid).headD 0
        pure { s.shift rid T' m.2 fun k => away C k • worth u with
          pool := update s.pool rid (s.pool rid).tail
          written := d.elim s.written fun fresh => update s.written (m, rid, fresh) (some u) }
      | none, some fresh => (fun u => s.shift rid T' m.2 fun k => away C k • worth u) <$> cell (.inr (m, rid, fresh))
      | none, none => pure s
    else match s.lists rid, y.weights with
      | some l, some w => pure (if m.1 = y.q.new then
          s.shift rid T' ((y.q.signers \ r.fallen y.q.old).min.getD 0) fun k =>
            basis (·.elim 0 point) (insertNone (insert m.2 C)) (point k) (some m.2) • (l m.2 - listOf T w (s.sum rid m.2)) else s)
      | _, _ => pure s
/-- The same in all runs. -/
def Stock.fall (r : Record L) (m : Seat L) (s : Stock L) : Prog Z R (Stock L) := r.names.foldlM (Stock.fit T cell r m) s
/-- The flood of the simulator: forty draws of a discrete Gaussian at the width of a blind. -/
def flooding : PMF Values := (each 40 fun _ => gauss NoiseDraw.blind.deviation 0).map fun v l => v l
end Graupel.Reshare.Moves.Deal
