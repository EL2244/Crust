import Ogive.Statement.Three.Game
import Ogive.Statement.Pairs.Game
/-! # Adaptive corruption: what both forms share

All parties start honest, and the adversary may corrupt one of them between two steps. Each party i runs the steps of the static game in the setting
whose party u is i. So its code reads its own keeper, the pieces of the key that it holds, the public oracles and the keyed cells under its keys, and
nothing else. A corruption shows all of these. The bytes of key generation and of the making of a pool with kits are outside the model, and they never show. The types of inputs and requests name the whole setting, and recast carries a value from one choice of u to
another with no change. -/
noncomputable section
namespace Ogive
open Classical Finset Function Common
variable {f : Form} {Γ : Setting} {α : Type}

/-- The setting with another party u. -/
abbrev Setting.beside (Γ : Setting) (u : Γ.Party) : Setting := { Γ with u := u }

/-! ## The same values under another u -/
section Recast
variable (u : Γ.Party)
def Use.recast : Use Γ → Use (Γ.beside u)
  | nonce a b => nonce a b | noise a b => noise a b | accept a => accept a | half a b => half a b | link a => link a | stage a => stage a
  | veil a b c => veil a b c | cover a => cover a | mate a b => mate a b | fill a b c => fill a b c
def Request.recast : Request Γ → Request (Γ.beside u)
  | first a b c => first a b c | later a b c => later a b c | release a b => release a b
def Point.recast : Point f Γ → Point f (Γ.beside u)
  | pool a b c => pool a b c | token a b c d => token a b c d | commit a b c d e => commit a b c d e
  | content a b c d e g => content a b c d e g | list a b c d e g => list a b c d e g | shift a b c => shift a b c | opened a b => opened a b
  | stream a b c x => stream a b c (x.recast u) | asked a r => asked a (r.recast u) | stage a b c d => stage a b c d
  | claim a b c d e => claim a b c d e | call a b => call a b | blind a b => blind a b | mask a b c => mask a b c | across a b => across a b
  | key a b c d => key a b c d | start a b => start a b | begin a b c d => begin a b c d | chain a b c => chain a b c | shows a b => shows a b
  | body a b c => body a b c | slot a b c d => slot a b c d
def Keyed.recast : Keyed Γ → Keyed (Γ.beside u)
  | tag a b => tag a b | pool a b => pool a b | gate a b c => gate a b c | «seal» a b c => «seal» a b c | link a b c => link a b c
  | common a b => common a b | mask a b c => mask a b c | number a b => number a b | piece a b c => piece a b c
def Ora.recast : Ora f Γ → Ora f (Γ.beside u) := Sum.map id (Sum.map (Point.recast u) (Keyed.recast u))
/-- An answer and a reply at the recast point, as ones at the point itself. -/
def Ora.back (z : Ora f Γ) : (z.recast u).Ans → z.Ans := cast (by
  rcases z with _ | x | x <;> (try cases x) <;> (try cases ‹Use Γ›) <;> rfl)
def Ora.seen (z : Ora f Γ) : (z.recast u).Reply → z.Reply := cast (by
  rcases z with _ | x | x <;> (try cases x) <;> (try cases ‹Use Γ›) <;> rfl)
def recast (p : Code f Γ α) : Code f (Γ.beside u) α := p.via fun z => z.back u <$> call (R := Ora.Ans) (z.recast u)
def Ask.recast (r : Ask f Γ) : Ask f (Γ.beside u) := ⟨r.pid, r.S, r.approvers, r.w, r.places, r.msg⟩
def Entry.recast (e : Entry f Γ) : Entry f (Γ.beside u) := ⟨e.i, e.d₁, e.r.recast u⟩
def Three.Named.recast (x : Three.Named Γ) : Three.Named (Γ.beside u) := ⟨x.mask, x.piece⟩
def Three.Move.recast : Three.Move Γ → Three.Move (Γ.beside u)
  | deal a => deal a | pool a b c => pool a b c | toss a x => toss a (x.recast u) | keep a b => keep a b | commit a b c d => commit a b c d
  | «open» a b c d e g => «open» a b c d e g | take a b c d e => take a b c d e | list a r => list a (r.recast u)
  | score a b r => score a b (r.recast u) | release a b c d => release a b c d | reclaim a b c => reclaim a b c
def Three.Move.back (m : Three.Move Γ) : (m.recast u).Reply → m.Reply := cast (by cases m <;> rfl)
def Pairs.Move.recast {slots : Bool} : Pairs.Move slots Γ → Pairs.Move slots (Γ.beside u)
  | deal a => deal a | toss a b c => toss a b c | keep a b => keep a b | commit a b c d => commit a b c d
  | «open» a b c d e g h => «open» a b c d e g h | take a b c d e => take a b c d e | list a r => list a (r.recast u)
  | flags a b c d e => flags a b c d e | «call» a b c d => «call» a b c d
def Pairs.Move.back {slots : Bool} (m : Pairs.Move slots Γ) : (m.recast u).Reply → m.Reply := cast (by cases m <;> rfl)
end Recast

namespace Adaptive
/-! ## What a party reads -/
/-- The value that code of the party u reads from a reply of the static game. A cell whose key u lacks gives a fixed value. -/
def read : (z : Ora f Γ) → z.Reply → z.Ans
  | .inl _, r | .inr (.inl _), r => r | .inr (.inr x), r => r.getD x.law.support_nonempty.some
/-- Code of the party i on the oracles of the adaptive game, and code of the party u on those of the static game. -/
def byParty (i : Γ.Party) (p : Code f (Γ.beside i) α) : Code f Γ α := recast (Γ := Γ.beside i) Γ.u (p.via fun z => read z <$> z.answer)
def here {Q : Type} {R : Q → Type} (p : Code f Γ α) : Prog (Ora f Γ ⊕ Q) (Two Ora.Reply R) α :=
  p.via fun z => read z <$> call (R := Two Ora.Reply R) (.inl z)
/-- A piece with the image t. A party keeps it in place of the piece that it lacks, whose image is public. -/
def standIn (t : Vec 6 Fq) : Pair := (0, centred t)
/-- What the adversary may call: the hashes, the keyed cells of the corrupt party once there is one, and a cell whose key all parties hold. At N = 3 the common key of
the one set is such a cell, since it is public. -/
def shown (bad : Option Γ.Party) : (z : Ora f Γ) → Code f Γ z.Reply
  | .inl y => fips y | .inr (.inl x) => H x | .inr (.inr x) => if (∃ v ∈ bad, (x.recast v).Known) ∨ ∀ v, (x.recast v).Known then some <$> F x else pure none
/-- The same in the reduction for the party u, where gone says that the adversary has corrupted u. -/
def passed {Q : Type} {R : Q → Type} (u : Γ.Party) (gone : Bool) :
    (z : Ora f Γ) → Prog (Ora f (Γ.beside u) ⊕ Q) (Two Ora.Reply R) z.Reply
  | .inr (.inr x) => if gone ∨ ∀ v, (x.recast v).Known then Ora.seen u (.inr (.inr x)) <$> call (R := Two Ora.Reply R) (.inl (.inr (.inr (x.recast u)))) else pure none
  | z => z.seen u <$> call (R := Two Ora.Reply R) (.inl (z.recast u))

/-! ## The win -/
/-- What a win asks of the forged message, given the party that is corrupt at the end. The log holds each List that a party answered while it was honest. -/
abbrev Aim (f : Form) (Γ : Setting) := Option Γ.Party → Goal f Γ
/-- Fewer than T parties are corrupt or approved the message. -/
def Unapproved : Aim f Γ := fun bad log msg => #{i | i ∈ bad ∨ ∃ e ∈ log, e.i = i ∧ e.r.msg = msg ∧ i ∈ e.r.approvers} < Γ.T
/-- No list on the message was answered by all parties of its set other than u. Here u is the corrupt party. If none is corrupt, it is enough that some party u fits. -/
def Unopened : Aim f Γ := fun bad log msg => ∃ u, (∀ v ∈ bad, v = u) ∧
  ¬ ∃ e ∈ log, e.r.msg = msg ∧ ∀ l, e.r.S l ≠ u → (⟨e.r.S l, e.d₁, e.r⟩ : Entry f Γ) ∈ log
end Adaptive
end Ogive
