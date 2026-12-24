import Graupel.Moves.Proof.SumPlan
import Common.Hops.Proof.Eval
/-! # The box of resharing on fixed coins -/
noncomputable section
namespace Graupel.Reshare.Moves.Deal
open Classical Finset Function Common Common.Hop
open Graupel.Tamper (away any)
open Sums.Box (host exact)
variable {L : Line}

/-! ## The public record -/
/-- The table and the record. They do not depend on coins. -/
abbrev Pub (L : Line) := Option Table × Record L
/-- The run that a request names. -/
def Call.rid : Call L → Digest | .join n _ | .deal n .. | .add n .. | .list n .. | .keep n .. | .point n .. | .blinds _ n _ => n
/-- The rules of the four steps of a party in a run. -/
def Rule (r : Record L) (y : Run L) : Call L → Prop
  | .deal _ j _ known => j ∈ y.q.signers \ r.fallen y.q.old ∧ r.held (y.q.old, j) ∧ y.dealt j = none ∧
      On (fun i => i.val < L.n y.q.new ∧ i ∈ r.fallen y.q.new) known
  | .add _ i _ known => i.val < L.n y.q.new ∧ i ∉ r.fallen y.q.new ∧ i ∉ y.added ∧ On (· ∈ y.q.signers ∩ r.fallen y.q.old) known
  | .list _ i w => i ∈ y.added \ r.fallen y.q.new ∧ (∀ k : Party, k.val < L.n y.q.new → k ∈ y.added ∪ r.fallen y.q.new) ∧
      y.weights.elim (r.lists < 2 ^ 32) (· = w) ∧ ∀ l k, |w l k| ≤ 128
  | .keep _ i _ => i ∈ y.added \ r.fallen y.q.new ∧ ¬ r.held (y.q.new, i)
  | _ => False
/-- The run of a step that meets its rule. -/
def gate (r : Record L) (c : Call L) : Option (Run L) := (r.runs c.rid).bind fun y => if Rule r y c then some y else none
theorem gate_some {r : Record L} {c y} : gate r c = some y ↔ r.runs c.rid = some y ∧ Rule r y c := by
  unfold gate; cases r.runs c.rid <;> aesop
/-- The record after a request. -/
def after (r : Record L) (c : Call L) : Record L := match c, gate r c with
  | .join n q, _ => if r.runs n = none ∧ q.Admits then
      { r with runs := update r.runs n (some ⟨q, fun _ => none, ∅, ∅, none⟩), names := n :: r.names } else r
  | .deal n j fresh known, some y => { r with runs := update r.runs n (some { y with
      dealt := update y.dealt j (some fresh), shut := y.shut ∪ {z : Party × Party | z.1 = j ∧ z.2.val < L.n y.q.new ∧ known z.2 = none} }) }
  | .add n i _ known, some y => { r with runs := update r.runs n (some { y with
      added := insert i y.added, shut := y.shut ∪ {z : Party × Party | z.2 = i ∧ z.1 ∈ y.q.signers ∧ known z.1 = none} }) }
  | .list n _ w, some y => { r with runs := update r.runs n (some { y with weights := some w }), lists := r.lists + y.weights.isNone.toNat }
  | .keep _ i _, some y => { r with held := update r.held (y.q.new, i) true }
  | _, _ => r
/-- The table and the record after a call of the box. -/
def next : Sums.Box.Call L → Pub L → Pub L
  | .deal c, (some T, r) => (some T, after r c)
  | .fall m, (T, r) => (T, if r.Falls m then r.fall m else r)
  | .change T _, (none, r) => (some T, r.dealt)
  | _, p => p

/-! ## The values -/
/-- Where the bytes of a dealer lie, and the bytes for the dealers of each run with a list. -/
abbrev Dealer (L : Line) := Seat L × Digest × Seed
abbrev Pools := Digest → Fin 128 → Blinds
variable (P : Digest × Party × Party → Point) (U : Dealer L → Blinds)
/-- The private tables. -/
def tables : (z : Cell L) → z.Ans | .inl z => P z | .inr z => U z
/-- A stream on fixed tables. -/
def Stock.flow (s : Stock L) (n : Digest) (j i : Party) (known : Option Point) : Point := known.getD (P (n, j, i) + s.moved (n, j, i))
/-- The honest signers of a request. -/
abbrev honest (r : Record L) (q : Request L) : Finset Party := q.signers \ r.fallen q.old
/-- The reply and the values after a request on a run. o holds the secret and the pools of the simulator. -/
def dealing (T : Table) (o : Option (RQ × Pools)) (r : Record L) (s : Stock L) : (c : Call L) → c.Reply × Stock L
  | .join .. => ((), s)
  | .deal n j fresh known => ((gate r (.deal n j fresh known)).map fun y =>
      let p (i : Party) := if i.val < L.n y.q.new then s.flow P n j i (known i) else 0
      let v : Point := (lagrange y.q.signers j • s.share (y.q.old, j), if o.isSome then 0 else worth (U ((y.q.old, j), n, fresh)))
      fun i => if i ∈ low (L.t y.q.new) ∨ L.n y.q.new ≤ i.val then none else some (through (L.t y.q.new) v p i + p i), s)
  | .add n i v known => ((), (gate r (.add n i v known)).elim s fun y => { s with
      sum := update s.sum n (update (s.sum n) i (∑ j ∈ y.q.signers,
        if i ∈ low (L.t y.q.new) then s.flow P n j i (known j) else (v j).getD 0 - s.flow P n j i (known j))) })
  | .list n i w => (gate r (.list n i w)).elim (none, s) fun y => match o, s.lists n with
    | some _, some l => (some (l i), s)
    | some (x, V), none => let u (k : Fin (#(honest r y.q) - 1)) := V n (.ofNat 128 k)
      let l k := listOf T w (s.sum n k) + away (r.fallen y.q.new) k •
        (∑ k, worth (u k) + (worth (V n (.ofNat 128 (#(honest r y.q) - 1))) + listOf T w (x, 0)) - listOf T w 0)
      (some (l i), { s with lists := update s.lists n (some l), pool := update s.pool n (List.ofFn u) })
    | none, _ => (some (listOf T w (s.sum n i)), s)
  | .keep n i name => (gate r (.keep n i name)).elim (none, s) fun y =>
      (some (y.q.new, i), { s with share := update s.share (y.q.new, i) (s.sum n i).1 })
  | .point n j i => (if ∃ y ∈ r.runs n, (j, i) ∈ y.shut ∧ (j ∈ r.fallen y.q.old ∨ i ∈ r.fallen y.q.new) then
      some (s.flow P n j i none) else none, s)
  | .blinds m n fresh => (if m.2 ∈ r.fallen m.1 then some ((s.written (m, n, fresh)).getD (U (m, n, fresh))) else none, s)
/-- The reply and the values after a call of the box. -/
def act (x : RQ) (o : Option (RQ × Pools)) : (y : Sums.Box.Call L) → Pub L → Stock L → y.Reply × Stock L
  | .deal c, (some T, r), s => dealing P U T o r s c
  | .deal c, _, s => (any (R := Call.Reply) c, s)
  | .fall m, (T, r), s => if r.Falls m then (some (s.share m), match o, T with
      | some _, some T => eval (tables P U) (s.fall T call r m) | _, _ => s) else (none, s)
  | .change _ v, (none, _), s => ((), s.changed v)
  | .change .., _, s => ((), s)
  | .gap c S, (_, r), s => (if L.t c ≤ #S ∧ ∀ j ∈ S \ r.fallen c, r.held (c, j) then
      some (∑ j ∈ S \ r.fallen c, lagrange S j • s.share (c, j) - x) else none, s)
/-- One call of the box on fixed coins. -/
def step (x : RQ) (o : Option (RQ × Pools)) (y : Sums.Box.Call L) (t : Option Table × Record L × Stock L) :
    y.Reply × Option Table × Record L × Stock L :=
  ((act P U x o y (t.1, t.2.1) t.2.2).1, (next y (t.1, t.2.1)).1, (next y (t.1, t.2.1)).2, (act P U x o y (t.1, t.2.1) t.2.2).2)

/-! ## One run at a time -/
/-- What the values hold on one run. -/
@[ext] structure Part (L : Line) where
  (moved : Party → Party → Point) (sum : Party → Point) (lists : Option (Party → Values)) (pool : List Blinds)
  (written : Seat L → Seed → Option Blinds)
def Stock.at (s : Stock L) (n : Digest) : Part L := ⟨fun j k => s.moved (n, j, k), s.sum n, s.lists n, s.pool n, fun m f => s.written (m, n, f)⟩
/-- A point is added to the stream of a low party and taken from a pad. -/
def signed (T : ℕ) (k : Party) (v : Point) : Point := if k ∈ low T then v else -v
def Part.shift (a : Part L) (T : ℕ) (j : Party) (δ : Party → Values) : Part L := { a with
  moved := fun j' k => a.moved j' k + if j' = j then signed T k (0, δ k) else 0, sum := fun k => a.sum k + (0, δ k) }
/-- The least honest signer. -/
abbrev least (r : Record L) (q : Request L) : Party := (honest r q).min.getD 0
/-- What a corruption does to the values of the run n. -/
def Part.fit (T : Table) (r : Record L) (m : Seat L) (n : Digest) (a : Part L) : Part L :=
  match r.runs n with
  | none => a
  | some y => let C := r.fallen y.q.new; let T' := L.t y.q.new
    if m.1 = y.q.old ∧ m.2 ∈ y.q.signers then
      match a.lists, y.dealt m.2 with
      | some _, d => { a.shift T' m.2 fun k => away C k • worth (a.pool.headD 0) with
          pool := a.pool.tail, written := fun m' f => if m' = m ∧ d = some f then some (a.pool.headD 0) else a.written m' f }
      | none, some fresh => a.shift T' m.2 fun k => away C k • worth (U (m, n, fresh))
      | none, none => a
    else match a.lists, y.weights with
      | some l, some w => if m.1 = y.q.new then a.shift T' (least r y.q) fun k =>
          basis (·.elim 0 point) (insertNone (insert m.2 C)) (point k) (some m.2) • (l m.2 - listOf T w (a.sum m.2)) else a
      | _, _ => a
end Graupel.Reshare.Moves.Deal
