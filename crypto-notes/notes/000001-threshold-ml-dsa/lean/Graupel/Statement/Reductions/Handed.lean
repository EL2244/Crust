import Graupel.Statement.Reductions.Held
/-! # Graupel's reductions: from stored shares to offsets

The file gives the layer `toHeldWith`, which answers requests on shares in named records (`Ask`) by requests for sums
with offsets. In the game `handedWith`, a device of the proof, honest parties store their shares of the opening key,
as the dealer and the runs of resharing give them. The layer runs the same code on a sharing of 0 and holds no key.

The claims on signing alone read the records of the first sharing, and they send no step of resharing (`hand`) and no
list. -/
open Graupel.Proof.Sign
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Draws Table)
export Graupel (Party ZQ)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (Ends added)
end Graupel.Proof.Two.Up.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Finset Function Common
open Common (Game Layer)
open Graupel.Proof.Sign (Public Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Offsets (Rid Cell)
variable {Q Y α β : Type} {V : Q → Type} {E : Sign.Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ)

/-- A step of resharing on shares of the opening key with 40 blinds. -/
abbrev Step (S : Setup E) := Offsets.Call ZQ S.Share Values 128
/-- The processes and the records of all committees. -/
abbrev Disks (S : Setup E) := Offsets.State ZQ S.Share Values 128
/-- The requests: add errors to the table, ask for a step `x` on the sums for committee `r`, where party `j` reads its
record `name j`, pass on a step of resharing that shows no share, or ask process `p` for its list under the weights
`ρ`. -/
inductive Ask (S : Setup E)
  | add (e : E.sub.R) | sum (x : Up.Sums.Call) (r : ℕ) (name : Party → ℕ) | hand (q : Step S) | list (p : ℕ) (ρ : Rho)
/-- The replies. A list comes with its run and its party. -/
abbrev Ask.Reply : Ask S → Type
  | add _ => Bool | sum x .. => x.Reply E | hand q => Option q.Reply | list .. => Option (Rid 128 × Party × Values)
/-- Marks oracle calls. The layers of the claims after a tampered or an ideal key generation read it. -/
def Ask.isOra : Ask S → Bool | sum x .. => x.isOra | _ => false
/-- The share of party `j` in its named record, or 0 if there is none. -/
def stored (d : Disks S) (r : ℕ) (name : Party → ℕ) (j : Party) : S.Share := (d.disk r (name j) j).getD 0
/-- Runs `p`, unless `x` is the first step of an attempt and an honest signer lacks its record. That request is refused. -/
def guarded {σ : Type} (d : Disks S) (r : ℕ) (name : Party → ℕ) (s : σ) :
    (x : Up.Sums.Call) → Prog Q V (x.Reply E × σ) → Prog Q V (x.Reply E × σ)
  | .moment y, p => if ∀ j ∈ y.set \ R.bad r, (d.disk r (name j) j).isSome then p else pure (none, s)
  | _, p => p
/-- The answers of the oracles and of the random function for streams. Used in the proof alone. -/
abbrev Both (S : Setup E) : Sign.Top ⊕ Cell 128 → Type := Two (Top.Ans E) fun _ => S.Share × Values
/-- The answers on shares of the opening key. `up` reads oracles, `read` reads streams and `draw` gives the parties'
draws. Lists are counted once for each run. Used in the proof alone. -/
def handing (T : Table E) (up : (z : Sign.Top) → Prog Q V (z.Ans E)) (read : Cell 128 → Prog Q V (S.Share × Values))
    (draw : (c : Draws) → Prog Q V c.Ans) : (x : Ask S) → State S (Vec 5 Fq) × Disks S → Prog Q V (x.Reply × State S (Vec 5 Fq) × Disks S)
  | .add e, (s, d) => pure ((s.add R e).1, (s.add R e).2, d)
  | .sum x r name, (s, d) => guarded R d r name (s, d) x ((fun y => (y.1, y.2, d)) <$>
      s.sum R C (added T s.e) (fun r f => real (R.at r) (added T s.e) f up draw) x r (stored d r name))
  | .hand q, (s, d) => if q.shows then pure (none, s, d) else
      (fun y => (some y.1, s, y.2)) <$> R.targets.answer .nothing read (fun _ _ => sample blind) q d
  | .list p ρ, (s, d) => if Ranged ρ then (fun y => let new := y.1.elim false fun v => decide (d.echo v.1 = none)
      (y.1, { s with fixed := s.fixed || new, lists := s.lists + new.toNat }, y.2)) <$>
      R.targets.answer .nothing read (fun _ _ => sample blind) (.list p (R.weights (added T s.e) ρ)) d
    else pure (none, s, d)
/-- A map that reads an output, the values of all records and the table. The claims use the map that returns the output. -/
abbrev Look (S : Setup E) (α β : Type) := α → (ℕ → ℕ → Party → Option S.Share) → Table E → β
/-- The game on stored shares. It draws the dealer's keys and shares the opening key in committee 0. The caller gets the
published values and the corrupt shares, and it wins if the last step accepts, the rows have short errors and at most
`H` runs have a list. `look` reads each record less `ell r i` times the key. Used in the proof alone. -/
def handedWith (look : Look S α β) (v : Ends E β) : Game (Given S) (Ask.Reply (S := S)) α :=
  .on (V := Both S) (laws (Top.dist E) fun _ => unif _) (do
      let κ ← (start E).via fun z => call (Sum.inl z); let a ← sample (unif _); let y := R.targets.shared (S.whole κ) a
      pure ((κ.table.toPublic, y.1), κ, State.start, y.2))
    (fun x s => (fun r => (r.1, s.1, r.2)) <$>
      handing R C s.1.table (fun z => call (Sum.inl z)) (fun c => call (Sum.inr c)) (fun c => sample c.dist) x s.2)
    fun a s => (· && decide (R.Short s.1 (added s.1.table s.2.1.e) ∧ s.2.1.lists ≤ H)) <$>
      (v (look a (fun r name i => (s.2.2.disk r name i).map (· - R.targets.ell r i • S.whole s.1)) (added s.1.table s.2.1.e))
        s.1.table.pk s.2.1.t.mus).via fun z => call (Sum.inl z)
/-- The same game, whose last step reads the caller's output. Used in the proof alone. -/
def handed (v : Ends E α) := handedWith R C H (fun a _ _ => a) v

/-- Programs that ask for sums with offsets and read streams from the layer's private oracle. -/
abbrev Under (S : Setup E) := Prog (Call S ⊕ Cell 128) (Two Call.Reply fun _ => S.Share × Values)
/-- One request below. -/
def asked (x : Call S) : Under S x.Reply := call (Sum.inl x)
/-- The state of the layer: the table with the added error, the processes and records on the secret 0, and the list from
below that each run keeps. -/
structure Bare (S : Setup E) where (T : Table E) (d : Disks S) (y : Rid 128 → Option Values)
/-- A step of resharing on the layer's own records. The lowest honest dealer of a run adds no blinds. -/
def bare (q : Step S) (d : Disks S) : Under S (q.Reply × Disks S) := R.targets.answer .nothing (fun c => call (Sum.inr c))
  (fun ρ j => sample (if R.targets.Head ρ.task j then .pure 0 else blind)) q d
/-- The answers of `toHeldWith`. -/
def relaying : (x : Ask S) → Bare S → Under S (x.Reply × Bare S)
  | .add e, s => (fun b => (b, if b then { s with T := added s.T e } else s)) <$> asked (.add e)
  | .sum x r name, s => guarded R s.d r name s x ((·, s) <$> asked (.sum x r (stored s.d r name)))
  | .hand q, s => if q.shows then pure (none, s) else (fun y => (some y.1, { s with d := y.2 })) <$> bare R q s.d
  | .list p ρ, s => if Ranged ρ then let w := R.weights s.T ρ
      bare R (.list p w) s.d >>= fun
      | (some (k, i, v), d) => (fun z => (some (k, i, v + R.targets.ell k.task.target i • (z - w.const)),
          { s with d := d, y := update s.y k (some z) })) <$> (s.y k).elim ((·.getD 0) <$> asked (.list ρ)) pure
      | (none, d) => pure (none, { s with d := d })
    else pure (none, s)
/-- **From stored shares and resharing to sums with offsets.** The layer runs a caller of the game `handedWith` on the
game `held`. It reads A and the uniform halves of the table by three oracle calls. It shares the secret 0 in the first
committee and gives the caller the published values with the shares of that committee's corrupt parties. It runs every
resharing itself on this sharing of 0. In distribution, the share of honest party `j` of committee `r` in the game
`handedWith` is the stored value plus `ell r j` times the key, where `ell r j` is the value at the point `j + 1` of
the polynomial `away r`, which is 1 at 0 and 0 at the point of each corrupt party of `r`. The game below adds that
term, so the layer passes a request for a sum on with its stored values as the offsets. It refuses the first step of
an attempt if an honest signer has no record, a list with weights out of range, and a passed step that would show a
share. An added error goes below, and the layer adds it to its own table if it is accepted. At the first list of a run
it asks below for one list `z` of 40 noisy weighted values and keeps it. A refusal past the cap on lists is read as 0,
and the game `handedWith` is then lost. For party `i` of the new committee `r`, it returns the list from its own run
on the sharing of 0, plus `ell r i` times (`z` less the constant part of the weights). The noise in `z` stands for the
blinds of the honest dealer with the lowest index, which the layer leaves out. At the end it applies `look` to the
caller's output, its stored values and the table. The streams between honest parties are a private oracle of the
layer. -/
def _root_.Graupel.Reductions.toHeldWith (look : Look S α β) : Layer (Given S) (Ask.Reply (S := S)) α (Public E) (Call.Reply (S := S)) β where
  σ := Bare S
  Z := Cell 128
  V _ := S.Share × Values
  ν _ := unif _
  first i := do
    let A ← asked (.sum (.ora (.inr (.a i.rho))) 0 0); let a ← asked (.sum (.ora (.inr (.main i.seed))) 0 0)
    let a' ← asked (.sum (.ora (.inr (.sub i.seed))) 0 0); let y := R.targets.shared 0 (← sample (unif _))
    pure ((i, y.1), ⟨⟨i, A, a, a'⟩, y.2, fun _ => none⟩)
  host := relaying R
  last a s := pure (look a s.d.disk s.T)
/-- `toHeldWith`, returning the caller's output unchanged. -/
def _root_.Graupel.Reductions.toHeld (α : Type) := Reductions.toHeldWith R fun (a : α) _ _ => a
end Graupel.Proof.Two.Up.Held
