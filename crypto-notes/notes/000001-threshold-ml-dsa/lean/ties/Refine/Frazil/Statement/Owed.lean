import Refine.Frazil.Statement.Fit
/-! # What the coordinator owes

Section 6 of specs/frazil.md, on the specification alone: the entries that go ahead of a message. -/
noncomputable section
namespace Refine.Frazil.Fit
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Holder Desk
open frazil.profile (Profile)
open Common (Bytes)

/-- One whole entry of the kind Show, Close or Spend, and a run of n such entries. -/
def Closing (p : Profile) (e : Bytes) : Prop := ∃ x, Whole x ∧
  ((∃ n key, key.length = keyBytes p ∧ e = entry 2 x (le 1 n ++ key)) ∨ e = entry 3 x [] ∨ ∃ kind ≤ 3, e = entry 4 x (le 1 kind))
def Run (p : Profile) (n : ℕ) (o : Bytes) : Prop := ∃ l : List Bytes, l.length = n ∧ o = l.flatten ∧ ∀ e ∈ l, Closing p e
/-- All items have whole names, and each holder is owed a run of entries. -/
def Owing (g : key.Group) (b : Board) : Prop := (∀ x ∈ b.unspent g, Whole x.2) ∧ ∀ o ∈ b.owed, ∃ n, Run g.profile n o

/-- The last parts are not empty, are equal for all signers and begin with the kind of a List or Step. With the lever (I) the kind may also be 5, or each part
may begin with the kind of Respond. Nothing more is asked of their bytes. -/
def Lasts (p : Profile) (e : ℕ → Bytes) : Prop := (∀ j, e j ≠ []) ∧
  ((∀ j, e j = e 0) ∧ (byteAt (e 0) 0 < 2 ∨ Pulls p 4 ∧ byteAt (e 0) 0 = 5) ∨ Pulls p 4 ∧ ∀ j, byteAt (e j) 0 = 6)
/-- The message of a list to each signer is a run of at most 1,024 entries, and then its last part. This run, followed by what
stays owed, starts with all that b owes it at the call, and nothing stays owed unless the run is full. -/
def Led (p : Profile) (b : Board) (x : Move Next) : Prop := ∀ out, x.1 = .ok (.list out) ∨ x.1 = .ok (.step out) →
  ∃ S μ e, x.2.task = some (S, μ) ∧ Lasts p e ∧
    List.Forall₂ (fun j y => ∃ n ≤ 1024, ∃ o, Run p n o ∧ b.owed[j]! <+: o ++ x.2.owed[j]! ∧ (n < 1024 → x.2.owed[j]! = []) ∧ y = o ++ e j)
      (rising S) out

/-- **What is owed stays a run of whole entries** in all calls on boards whose books are in order. The call for salts and each message of a
list take up to 1,024 entries from the start of a debt, which a holder reads (Settles, at the cap of Statement.Party), and the rest stays owed.
By the definitions, and in no claim, a List can go out ahead of entries that would free its items, and a holder then refuses it. So a caller
pays a long debt by calls for salts first. No claim keeps a debt over other calls or bounds its length. -/
def Owes : Prop := ∀ g : key.Group, Served g.profile →
  (∀ n ≤ 1024, ∀ o, Run g.profile n o → paid g.profile o = o ∧ unpaid g.profile o = []) ∧ (∀ s, Owing g (fresh s g.profile.n.val)) ∧ ∀ b, FitBoard g.profile b → Books g b → Owing g b →
  (∀ s work counts, Owing g { b with schedule := s, work, counts } ∧ Owing g { b with owed := b.owed.map (unpaid g.profile) } ∧
    ∀ o ∈ b.owed, ∃ n ≤ 1024, Run g.profile n (paid g.profile o) ∧ (n < 1024 → unpaid g.profile o = [])) ∧
  Owing g { fresh b.schedule b.owed.length with counts := b.counts, turn := b.turn } ∧
  (∀ γ o m, γ.length = 64 → Admits g.profile o → Owing g (b.committed g γ o m).2 ∧ Owing g (b.dropped γ)) ∧ Owing g (b.abandon g) ∧
  ∀ x, (x = b.resume g ∨ (∃ S ctx M, x = b.begin g S ctx M) ∨ ∃ answers, b.round g answers = some x) → Owing g x.2 ∧ Led g.profile b x
/-- Read one by one, no entry is refused. Only a Show on an open list with a key that the holder does not accept is. -/
def Accepted (p : Profile) : Memory → List Bytes → Prop
  | _, [] => True
  | m, e :: l => (m.entry p e).1 ≠ .error .Test ∧ Accepted p (m.entry p e).2 l
/-- **A holder reads past a run** of no more than n entries to what follows, with the effect of each entry in turn, or it refuses a Show. -/
def Settles : Prop := ∀ p (m : Memory) n (l : List Bytes) rest, (∀ e ∈ l, Closing p e) → l.length ≤ n → Last rest →
  if Accepted p m l then m.settle p n (l.flatten ++ rest) = (.ok rest, l.foldl (fun m e => (m.entry p e).2) m)
  else (m.settle p n (l.flatten ++ rest)).1 = .error .Test

end Refine.Frazil.Fit
