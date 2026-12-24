import AllLive.Proof.Box.FreshBase
/-! # The box of nonces as code on Rime's interface of written points

A completion asks for its nonces and the values at their points in one call of `set` for each attempt. In the world that
keeps old values this is the box with the whole table, and in the world that writes new values it is the box that writes
fresh values. -/
noncomputable section
namespace AllLive.Proof.Fresh
open Classical Common Function
open Finset hiding image
open Rime (B Cells)
open Rime.Core.Anew (Ask sets rd blank merge)
/-- Code on the interface of written points, whose draws are nonces. -/
abbrev Code := Rime.Core.Anew.C Pair
variable {r : Row} (C : Finset r.Party) (qs : ℕ)
abbrev St (r : Row) := Held.State r
def spots (s : St r) (mu : Dig) (off : r.Wraps) (k : Fin r.K) (y : Pair) : Fin 8 → Bytes :=
  Inner.points mu (Inner.cellsAt (r := r) s.k.a.2 (off k) (image s.k.a.2 y))
/-- All honest parties have bound. -/
def Full (c : Held.Content r) : Prop := ∀ j ∉ C, (c.y j).isSome
def joined (c : Held.Content r) (i : r.Party) (y : Fin r.K → Pair) : Held.Content r := { c with y := update c.y i (some y) }
/-- The number of complete sessions. -/
def full (l : List (Held.Content r)) : ℕ := l.countP fun c => Full C c
/-- The end of a game, on the hash. -/
def endP (o : Bytes × Sig) (s : St r) : P Bool := do
  let ok ← accepts call 55 s.k.pk o.1 o.2
  let mu ← digest call s.k.pk o.1
  pure (decide (¬ s.k.lost ∧ ok ∧ ∀ c ∈ s.contents, c.picks.isSome → List.ofFn c.mu ≠ mu))
/-- The steps, with the answers at 48 bytes read from the table `g`. -/
def code (g : Table) : (x : Inner.Call r) → St r → Code (x.Reply × St r)
  | .f y, s => (·, s) <$> rd g blank y
  | .bind m i off, s => match s.contents[m]? with
    | some c => if ¬ s.k.lost ∧ i ∉ C ∧ c.y i = none ∧ Held.Room qs s.contents i then
        if ¬ c.spoilt ∧ Full C (joined c i 0) then
          (fun d =>
            let y (k : Fin r.K) : Pair := ((d k).getD 0).1
            (some fun k => r.cell (image s.k.a.2 (y k)), { s with contents := s.contents.set m { joined c i y with
              picks := some fun k => pickOn (r := r) g s.k.t (Inner.cellsAt s.k.a.2 (off k) (image s.k.a.2 (y k)))
                ((d k).getD 0).2 } })) <$> sets (fun _ => nonceLaw r) (spots s c.mu off)
        else (fun y => (some fun k => r.cell (image s.k.a.2 (y k)), { s with contents := s.contents.set m (joined c i y) })) <$>
          sample (each r.K fun _ => nonceLaw r)
      else pure (none, s)
    | none => pure (none, s)
  | x, s => (Held.answer C qs false x s).via fun y => call (Ask.ask y)
def close (g : Table) (o : Bytes × Sig) (s : St r) : Code Bool := (endP o s).via (rd g blank)
end AllLive.Proof.Fresh
