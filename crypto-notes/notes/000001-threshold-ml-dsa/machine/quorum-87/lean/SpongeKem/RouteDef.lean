import SpongeKem.Def
import SpongeJoin.Box
import Sponge.KemDef
import Model.SK.All
/-! Programs that ask H and the table of J apart, the chance that a point is asked of both, and the rules that honest calls keep. -/
namespace Threshold.Moulin.Ora.Rt
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AX Fields MM Spec Classical
open E2E.AK hiding under
open E2E.SK (All)
noncomputable section

abbrev pt (x : Bytes) : XQ := (.shake256, x, 0)
abbrev J := {x : Bytes // JPt (pt x)}
abbrev TP (α : Type) := Prog (Pt ⊕ J) (Big × Y) α
abbrev Two := Table Pt Big × Table J Big
def askA (p : Pt) : PP (Big × Y) := .ask p fun b => .ret (b, fun _ => 0)
/-- J from H, or from the table j. -/
def un : Pt ⊕ J → PP (Big × Y) | .inl p => askA p | .inr x => .ask (.h x.1) fun b => .ret (big0, b.y)
def fd (j : Tbl) : Pt ⊕ J → PP (Big × Y) | .inl p => askA p | .inr x => .ret (big0, j (pt x.1))
def patch : Table J Big → Tbl → Tbl | [], j => j | e :: l, j => setAt (patch l j) (pt e.1.1) e.2.y
/-- The mean of φ, where a point that is asked on both sides counts 1. -/
def Val (u : List Big) {α : Type} (φ : α → Two → Rat) : TP α → Two → Rat
  | .ret a, s => φ a s
  | .ask (.inl p) k, s => if ∃ x : J, p = .h x.1 ∧ look s.2 x ≠ none then 1 else (lazy u s.1 p).E fun r => Val u φ (k (r.1, fun _ => 0)) (r.2, s.2)
  | .ask (.inr x) k, s => if look s.1 (.h x.1) ≠ none then 1 else (lazy u s.2 x).E fun r => Val u φ (k (big0, r.1.y)) (s.1, r.2)
  | .coin d k, s => d.E fun b => Val u φ (k b) s
structure Laws (u : List Big) (D : Dist Tbl) (v w : Rat) : Prop where
  mass : D.mass = 1
  again : ∀ (x : J) (F : Tbl → Rat), D.E F = (unif u).E fun b => D.E fun j => F (setAt j (pt x.1) b.y)
  pos : 0 ≤ v ∧ 0 ≤ w
  all : ∀ z, (unif u).E (fun b => ind (decide (bytesOf b.y = z))) ≤ v
  take : ∀ z, (unif u).E (fun b => ind (decide ((bytesOf b.y).take 32 = z))) ≤ w
  drop : ∀ z, (unif u).E (fun b => ind (decide ((bytesOf b.y).drop 32 = z))) ≤ w

/-- The store, where ML-KEM asks J and PRF on their side and reads the rest from τ. -/
def lift {α : Type} (T : PP α) : TP α := onto (fun p => .ask (.inl p) fun a => .ret a.1) T
section
variable (τ : Tbl)
def askK (p : XQ) : TP Y := if h : JPt p then .ask (.inr ⟨p.2.1, rfl, rfl, h.2.2⟩) fun a => .ret a.2 else .ret (τ p)
def keyQ {α : Type} (nk : Nat) (s : BK) (p : Party) (f : BK → Bytes × Bytes → TP α) : TP α :=
  match s.2.keys p with
  | some x => f s x
  | none => if nk ≤ s.2.nk then Prog.fail else .ask (.inl (.key p)) fun b => (onto (askK τ) (KemO.keyGen (bytesOf b.1.y))).bind fun x =>
      f (s.1, { s.2 with keys := E2E.upd s.2.keys p (some x), nk := s.2.nk + 1 }) x
def encQ (s : BK) (sv : Nat) (tk : Tk) (i j : Place) (e : Bytes) : TP (BAA K × BK) :=
  let c : RCall := .key (s.1.val sv) (.coins tk i j e)
  .ask (.inl (.ro c)) fun b => (onto (askK τ) (KemO.encaps e (bytesOf (coinsOf b.1)))).map fun x =>
    (.a (.ct x.2 s.1.vals.length), { s.1 with ro := keep s.1.ro c b.1, vals := s.1.vals ++ [bytesOf (key32 x.1)] }, s.2)
def boxQ (cd : Codec) (nk cm : Nat) (s : BK) : BQA K → TP (BAA K × BK)
  | .q (.ek p) => keyQ τ nk s p fun s x => .ret (.a (.ek x.1), s)
  | .q (.enc sv tk i j p) => keyQ τ nk s p fun s x =>
      if (look s.1.ro (.key (s.1.val sv) (.coins tk i j x.1))).isSome then encQ τ s sv tk i j x.1
      else if cm ≤ s.1.cnt p then Prog.fail else encQ τ ({ s.1 with cnt := E2E.upd s.1.cnt p (s.1.cnt p + 1) }, s.2) sv tk i j x.1
  | .q (.encTo sv tk i j e) => encQ τ s sv tk i j e
  | .q (.dec p ct) => keyQ τ nk s p fun s x => (onto (askK τ) (KemO.decaps x.2 ct)).map fun y =>
      (.a (.h s.1.vals.length), { s.1 with vals := s.1.vals ++ [bytesOf (key32 y)] }, s.2)
  | .corruption p => keyQ τ nk s p fun s x => .ask (.inl (.hedge p)) fun b =>
      .ret (.opened x.1 x.2 (bytesOf b.1.y), { s.1 with hedges := keep s.1.hedges p b.1.y }, s.2)
  | q => lift (@boxPA (kit τ) cd nk cm s q)
end

/-- Neither an input of J or PRF, nor of the length of pk. -/
def Plain (x : Bytes) : Prop := ¬ JPt (pt x) ∧ x.length ≠ 2592
def calmQ {K : Kem1} : BQ K → Prop | .hash x => Plain x | _ => True
def calmA : BQA K → Prop | .q x => calmQ x | _ => True
/-- The seed of implicit rejection, and the points that change no count while Z holds these seeds. -/
def zOf (x : Bytes × Bytes) : Bytes := x.2.drop 3136
def Idle (Z : List Bytes) : Pt ⊕ J → Prop
  | .inl (.h x) => Plain x | .inl (.key _) => False | .inl _ => True | .inr x => x.1.length = 33 ∨ x.1.take 32 ∈ Z
/-- tr: the noted answers; kn: calls just made; at most n calls are noted. -/
inductive Fine {α : Type} (Q : α → List Bytes → Prop) : List Bytes → List (Bytes × Y) → Nat → AP K α → Prop
  | calm {tr kn n T} : Asks calmA T → All (Q · tr) T → Fine Q tr kn n T
  | note {tr kn n x k} : (JPt (pt x) → x.take 64 ∈ tr) →
      (∀ y, Fine Q (if x.length = 2592 then bytesOf y :: tr else tr) ((x, y) :: kn) n (k (.a (.y y)))) → Fine Q tr kn (n + 1) (.ask (.q (.hash x)) k)
  | again {tr kn n x y k} : (x, y) ∈ kn → Fine Q tr kn n (k (.a (.y y))) → Fine Q tr kn n (.ask (.q (.hash x)) k)
/-- The second program makes further calls of H. -/
inductive Pre {α : Type} : AP K α → AP K α → Prop
  | refl (T) : Pre T T
  | more {T x k} : (∀ y, Pre T (k (.a (.y y)))) → Pre T (.ask (.q (.hash x)) k)
  | both {x k k'} : (∀ y, Pre (k (.a (.y y))) (k' (.a (.y y)))) → Pre (.ask (.q (.hash x)) k) (.ask (.q (.hash x)) k')
def heads {K : Kem1} (s : RWorld K) : List (Party × E2E.Head) := s.procs.map fun P => (P.p, P.hd)
def next {K : Kem1} (l : List (Party × E2E.Head)) : RCmd K → RAns K → List (Party × E2E.Head)
  | .task p hd .., .hello .. => l ++ [(p, hd)]
  | .copy h, _ => l ++ l[h]?.toList
  | _, _ => l

/-- The parties ctl with the end fin, and the wrapper trn with its last calls. -/
structure Game (C R S N : Type) where
  ctl : S → C → AP K (R × S)
  fin : Out → S → AP K Bool
  trn : Tbl → N → C → Prog C R (R × N)
  last : N → Out → Prog C R Out
  own : N → C → Option J
  ans : Y → R
  tr : N → List Bytes
  I : N → S → Prop
  (ch cm : C → Nat)
variable {C R S N : Type} (g : Game C R S N)
def Game.ends (n : N) (z : S) (o : Out) : AP K Bool := ((g.last n o).via g.ctl z).bind fun r => g.fin r.1 r.2
def Game.bare (B : Prog C R Out) (z : S) : AP K Bool := (B.via g.ctl z).bind fun r => g.fin r.1 r.2
def Game.wrapped (O : Tbl) (B : Prog C R Out) (n : N) : Prog C R Out := (B.via (g.trn O) n).bind fun r => g.last r.2 r.1
structure Game.Ok : Prop where
  own : ∀ n q x, g.own n q = some x → x.1.take 64 ∉ g.tr n ∧ 1 ≤ g.ch q ∧ (∀ O, g.trn O n q = .ret (g.ans (O (pt x.1)), n)) ∧
    ∀ z, ∃ k, g.ctl z q = .ask (.q (.hash x.1)) k ∧ ∀ y, k (.a (.y y)) = .ret (g.ans y, z)
  other : ∀ n q O, g.own n q = none → (∀ O', g.trn O' n q = g.trn O n q) ∧ ∀ z,
    Pre (g.ctl z q) (((g.trn O n q).via g.ctl z).map fun r => (r.1.1, r.2)) ∧
    (g.I n z → Fine (fun r t => t = g.tr r.1.2 ∧ g.I r.1.2 r.2) (g.tr n) [] (g.ch q + 2 * g.cm q) ((g.trn O n q).via g.ctl z))
  ends : ∀ n z o, Pre (g.fin o z) (g.ends n z o) ∧ Fine (fun _ _ => True) (g.tr n) [] 2 (g.ends n z o)
end
end Threshold.Moulin.Ora.Rt
