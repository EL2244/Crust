import Refine.ChainBoard.Spec.Setup

/-!
# Entries, records and stored boards as bytes

A stored set of parties is its bitmap in reverse, since it is written as a number with the high byte first.
-/

noncomputable section
namespace Refine.ChainBoard.Spec

open Refine.Seed.Log (bytesOf)

/-- A length, at seven bits a byte, low bits first. The high bit of a byte says that another follows. -/
def length (n : ℕ) : Bytes := if n < 128 then [n] else (n % 128 + 128) :: length (n / 128)
/-- A string behind its length. -/
def string (b : Bytes) : Bytes := length b.length ++ b
/-- A value that may be absent, behind a flag. -/
def flagged {α : Type} (f : α → Bytes) : Option α → Bytes
  | none => [0]
  | some x => 1 :: f x

def Roots.bytes (r : Roots) : Bytes := flagged bytesOf r.table ++ be 4 r.size ++ flagged bytesOf r.keys
def Entry.bytes (e : Entry) : Bytes :=
  e.fields ++ (match e with | .root _ cover _ => string cover | _ => []) ++ string e.sig
def Record.bytes (r : Record) : Bytes :=
  be 8 r.view ++ be 8 r.parent ++ length r.seeds.length ++ r.seeds.flatMap (fun s => List.ofFn fun i => (s i).val) ++
    r.next.bytes ++ length r.entries.length ++ r.entries.flatMap Entry.bytes
def Place.bytes (a : Place) : Bytes :=
  a.post.step :: (be 4 a.post.size ++ bytesOf a.post.digest ++ (bitmap a.heads).reverse ++ (bitmap a.owed).reverse ++
    flagged (fun x => be 4 x.1 ++ bytesOf x.2) a.shown ++ (bitmap a.bundles).reverse)
def Session.bytes (s : Session) : Bytes :=
  be 2 s.round ++ be 2 s.named ++ [rank s.stage] ++ be 8 s.since ++ (bitmap s.participants).reverse ++
    (bitmap s.readers).reverse ++ s.roots.bytes ++
    (List.range' 1 s.rules.n).flatMap fun j => s.steps j :: flagged Place.bytes (s.posts j)
def Board.bytes (b : Board) : Bytes := b.running.bytes ++ (b.session.map Session.bytes).getD []

/-- A signature has 3,309 bytes, a cover 593 at most, and the signatures on a root fit the bound on entries among 128
parties. -/
def Entry.Capped : Entry → Prop
  | .root _ cover proof => cover.length ≤ 593 ∧ proof.length ≤ 285317
  | e => e.sig.length = 3309
/-- A record names a parent below 2^64 - 1, 17 seeds at most and 1,024 entries at most. -/
def Record.Capped (r : Record) : Prop :=
  r.parent + 1 < 2 ^ 64 ∧ r.seeds.length ≤ 17 ∧ r.entries.length ≤ 1024 ∧ ∀ e ∈ r.entries, e.Capped

end Refine.ChainBoard.Spec
