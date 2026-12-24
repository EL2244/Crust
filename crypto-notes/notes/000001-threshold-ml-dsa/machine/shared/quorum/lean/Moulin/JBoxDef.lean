import Moulin.JPtDef
import Model.RO.RGame
/-! The store of the model over the oracle on Pt. Its tables are kept as in Model.RO.Box. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Classical
noncomputable section

abbrev BK := BSt K × KSt K.toKem
abbrev PP (α : Type) := Prog Pt Big α
def keep {X A : Type} (τ : Table X A) (x : X) (a : A) : Table X A := if look τ x = none then (x, a) :: τ else τ
def keysOf (b : Big) : Bytes × Bytes := Kem.keyGen (bytesOf b.y)
def roP {α : Type} (s : BK) (c : RCall) (f : BK → Big → PP α) : PP α := .ask (.ro c) fun b => f ({ s.1 with ro := keep s.1.ro c b }, s.2) b
def keyP {α : Type} (nk : Nat) (s : BK) (p : Party) (f : BK → Bytes × Bytes → PP α) : PP α :=
  match s.2.keys p with
  | some x => f s x
  | none => if nk ≤ s.2.nk then Prog.fail else .ask (.key p) fun b =>
      f (s.1, { s.2 with keys := E2E.upd s.2.keys p (some (keysOf b)), nk := s.2.nk + 1 }) (keysOf b)
def giveP (s : BK) (v : Bytes) : PP (BA K × BK) := .ret (.h s.1.vals.length, { s.1 with vals := s.1.vals ++ [v] }, s.2)
def encP' (s : BK) (sv : Nat) (tk : Tk) (i j : Place) (e : Bytes) : PP (BA K × BK) :=
  roP s (.key (s.1.val sv) (.coins tk i j e)) fun s x =>
    .ret (.ct (encI e (coinsOf x)).1 s.1.vals.length, { s.1 with vals := s.1.vals ++ [bytesOf (encI e (coinsOf x)).2] }, s.2)
def tagsP {α : Type} (th : Y) (i : Place) (w : Wt) : List (Place × Nat) → BK → (BK → List Bytes → PP α) → PP α
  | [], s, f => f s []
  | x :: l, s, f => roP s (.key (s.1.val x.2) (.vtag x.1 i th w)) fun s a => tagsP th i w l s fun s r => f s (a.take 64 :: r)
def boxP (cd : Codec) (nk cm : Nat) (s : BK) : BQ K → PP (BA K × BK)
  | .hash x => .ask (.h x) fun b => .ret (.y b.y, { s.1 with τ := keep s.1.τ x b.y }, s.2)
  | .ro c => roP s c fun s b => .ret (.big b, s)
  | .ek p => keyP nk s p fun s x => .ret (.ek x.1, s)
  | .hedge p => .ask (.hedge p) fun b => giveP ({ s.1 with hedges := keep s.1.hedges p b.y }, s.2) (bytesOf b.y)
  | .derive h c => roP s (.key (s.1.val h) c) fun s x => giveP s (x.take c.len)
  | .enc sv tk i j p => keyP nk s p fun s x =>
      if (look s.1.ro (.key (s.1.val sv) (.coins tk i j x.1))).isSome then encP' s sv tk i j x.1
      else if cm ≤ s.1.cnt p then Prog.fail else encP' ({ s.1 with cnt := E2E.upd s.1.cnt p (s.1.cnt p + 1) }, s.2) sv tk i j x.1
  | .encTo sv tk i j e => encP' s sv tk i j e
  | .dec p ct => keyP nk s p fun s x => giveP s (bytesOf (K.dec x.2 ct))
  | .pair a b i j cx lo hi => roP s (.key (s.1.val a) (.pair i j cx lo hi)) fun s x =>
      roP s (.key (s.1.val b) (.pair j i cx lo hi)) fun s y => giveP s (xorB (x.take 64) (y.take 64))
  | .eval h c => roP s (.key (s.1.val h) c) fun s x => .ret (.big x, s)
  | .check h c n tag => roP s (.key (s.1.val h) c) fun s x => .ret (.bit (decide (tag = x.take n)), s)
  | .vkey th i w l => tagsP th i w l s fun s tags => giveP s (sumOf tags)
  | .seal sk th i w m hs => roP s (.key (s.1.val sk) (.stream th i w)) fun s z =>
      .ret (.bytes (xorB (cd.plain m (hs.map s.1.val)) (z.take (cd.plain m (hs.map s.1.val)).length)), s)
  | .sum sk b => .ret (.bit (decide (b = s.1.val sk)), s)
  | .mention _ => .ret (.bit true, s)
  | .tell h => .ret (.bytes (s.1.val h), s)
/-- Two calls have answers that start with the same 64 bytes. -/
def Coll (τ : Table (RCall) Big) : Prop := ∃ c c' b b', look τ c = some b ∧ look τ c' = some b' ∧ c ≠ c' ∧ b.y = b'.y
/-- The lengths of the parts of a message give the length of its bytes. -/
def lenM : List Nat → Nat := fun l =>
  ((List.range 516).map fun n => lenP (l.getD (2 * n) 0) + 3 * l.getD (2 * n + 1) 0).sum + (l.drop 1032).sum
end
end Threshold.Moulin
