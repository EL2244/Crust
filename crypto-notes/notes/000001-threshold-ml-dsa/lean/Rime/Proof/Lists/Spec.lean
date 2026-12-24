import Common.Hops.Statement.Solver
import Rime.Proof.OpenSessions.Plan
open Common Common.Hop Rime.Sess
noncomputable section
namespace Rime.Lists
open Classical Function Shared.Games Common Rime.Open Rime.Sess
variable {I Q QS Z α β σ N E : Type} {R : Q → Type} {RS : QS → Type} {V : Z → Type}

inductive Call (N : Type) | ask (l : N) | make | take (n : ℕ)
abbrev Call.Reply (E : Type) : Call N → Type | .ask _ => Dig | .make => Option (ℕ × Dig) | .take _ => Option (N × E)
def Call.isOra : Call N → Bool | .ask _ => true | _ => false
inductive Cell (N : Type) | print (l : N) | hash (a : Dig) | u (n : ℕ) | rest (n : ℕ)
abbrev Cell.Ans (E : Type) : Cell N → Type | .print _ | .hash _ | .u _ => Dig | .rest _ => E
def Cell.law [Fintype E] [Nonempty E] : (z : Cell N) → PMF (z.Ans E) | .print _ | .hash _ | .u _ | .rest _ => unif _
def lookup (t : List (ℕ × Dig)) (l : N) : Prog (Cell N) (Cell.Ans E) Dig :=
  .ask (.print l) fun a => match t.find? (·.2 = a) with
    | some p => .ask (.u p.1) .ret
    | none => .ask (.hash a) .ret
structure Late (N : Type) where (made : ℕ) (lists : List (ℕ × N)) (prints : List (ℕ × Dig))
variable [Fintype N] [Nonempty N] (m c : ℕ)
def late : (x : Call N) → Late N → Prog (Cell N) (Cell.Ans E) (x.Reply E × Late N)
  | .ask l, s => (·, s) <$> lookup s.prints l
  | .make, s => if s.made < m then .ask (.u s.made) fun u => .ret (some (s.made, u), { s with made := s.made + 1 })
      else .ret (none, s)
  | .take n, s => if n < s.made then match s.lists.find? (·.1 = n) with
      | some p => .ask (.rest n) fun r => .ret (some (p.2, r), s)
      | none => if s.lists.length < c then .draw (unif N) fun l => .ask (.print l) fun a => .ask (.rest n) fun r =>
          .ret (some (l, r), ⟨s.made, s.lists ++ [(n, l)], s.prints ++ [(n, a)]⟩) else .ret (none, s)
    else .ret (none, s)
def pass (ν : (z : Z) → PMF (V z)) (s₀ : σ) (h : (y : QS) → σ → Prog Z V (RS y × σ)) : Layer I (Common.Two R RS) α I R α where
  σ := σ
  Z := Z
  V := V
  ν := ν
  first i := pure (i, s₀)
  host
    | .inl x, s => .ask (.inl x) fun r => .ret (r, s)
    | .inr y, s => (h y s).via fun z => call (Sum.inr z)
  last a _ := pure a

variable {ℓ : Line} {W : World ℓ.n} (C' : PieceSet (setting ℓ W))
abbrev Rests (ℓ : Line) := Index ℓ → (Key × Dig) × B 8
abbrev Both (ℓ : Line) := Common.Two (Tries.Call.Reply (ℓ := ℓ)) (Call.Reply (N := Digests ℓ) (Rests ℓ))
abbrev Front (ℓ : Line) (W : World ℓ.n) := Common.Two (Both ℓ) (Own.Ans (W := W))
def askTable (x : Call (Digests ℓ)) : Prog _ (Front ℓ W) (x.Reply (Rests ℓ)) := call (R := Front ℓ W) (.inl (.inr x))
def embed : (z : Tries.Call ℓ ⊕ Sess.Own ℓ W) → Prog _ (Front ℓ W) (Common.Two Tries.Call.Reply Own.Ans z)
  | .inl x => call (R := Front ℓ W) (.inl (.inl x))
  | .inr (.h (.handle l)) => askTable (.ask l)
  | .inr z => call (R := Front ℓ W) (.inr z)
def lift (p : M ℓ W (Common.Two (Tries.Call.Reply (ℓ := ℓ)) (Own.Ans (W := W))) α) : M ℓ W (Front ℓ W) α := fun K => (p K).via embed
def cellOf (x : Digests ℓ × Rests ℓ) : Index ℓ → (Dig × Key × Dig) × Dig × B 8 :=
  fun k => (((x.1 k).1, (x.2 k).1), (x.1 k).2, (x.2 k).2)
def offer : M ℓ W (Front ℓ W) (Sess.Off ℓ × ℕ) := do
  let no ← Sess.number (2 * (ℓ.K + 4)); let r := (← up (askTable .make)).getD 0; pure (⟨no, 0, r.2⟩, r.1)
def step (g : Group (setting ℓ W)) (a : Share (setting ℓ W)) (room : Room) : (x : Req ℓ W) → Sess.Link ℓ W → ℕ →
    M ℓ W (Front ℓ W) (((Option x.Rep × Sess.Link ℓ W × List (Note (setting ℓ W))) × Bool) × ℕ)
  | .offer, s, n => if s.offer = none ∧ room.offer then do
      let o ← offer; pure (((some o.1.u, { s with offer := o.1 }, [.offer]), false), o.2)
    else pure (((none, s, []), false), n)
  | .commit u salt S, s, n => match s.offer with
    | some o => if o.u = u ∧ a.i ∈ S.1 ∧ room.offer ∧ room.commit then do
        let o := { o with cell := cellOf ((← up (askTable (.take n))).getD 0) }
        match ← lift (Sess.commit caller C' g a o salt S) with
        | some k => do
          let o' ← offer
          pure (((some (k.cm, k.sw, digests o.cell, o'.1.u), ⟨o'.1, some (k, none)⟩, [.offer, .commit]), false), o'.2)
        | none => pure (((none, { s with offer := none }, [.commit]), false), n)
      else pure (((none, s, []), false), n)
    | none => pure (((none, s, []), false), n)
  | x, s, n => (·, n) <$> lift (Sess.step caller C' g a room x s)
abbrev Held (ℓ : Line) (W : World ℓ.n) := Sess.State ℓ W × (Parties ℓ × ℕ × ℕ → ℕ)
def answer : (x : Dealt.Call (Sess.Sig ℓ W)) → Held ℓ W → Prog _ (Front ℓ W) (x.Reply × Held ℓ W)
  | .request i l free x, (s, t) => match s.group, s.shares i with
    | some g, some E =>
      let r := room (G := setting ℓ W) (s.log.map (g.gid, ·)) g.gid
      (fun r => ((r.1.1.1.1, r.1.1.1.2.2), { s with
        links := update s.links (i, l) r.1.1.1.2.1, log := r.1.1.1.2.2.map (i, ·) ++ s.log, lost := s.lost || r.1.1.2
        kept := r.2 }, update t (i, l) r.1.2)) <$>
        (step C' g ⟨i, s.ks i, E⟩ { r with offer := free && r.offer } x (s.links (i, l)) (t (i, l))).run s.kept
    | _, _ => pure ((none, []), s, t)
  | x, (s, t) => (fun r => (r.1, r.2, t)) <$> (Sess.answer caller C' x s).via embed
def front : Layer (Input ℓ W) (Replies ℓ W) Dealt.Output (Key × Mat) (Both ℓ) (Bytes × Bytes) where
  σ := Held ℓ W
  Z := Sess.Own ℓ W
  V := Own.Ans
  ν := Own.law
  first i := (fun y => (y.1, y.2, fun _ => 0)) <$> starts i.1 i.2
  host := answer C'
  last o _ := pure (format o.1 o.2.1, o.2.2.1)
abbrev back (ℓ : Line) (W : World ℓ.n) : Layer (Key × Mat) (Both ℓ) (Bytes × Bytes) (Key × Mat) (Tries.Call.Reply (ℓ := ℓ)) (Bytes × Bytes) :=
  pass Cell.law ⟨0, [], []⟩ (late (E := Rests ℓ) W.qOff W.qC)
def toTriesLate := (front C').comp (back ℓ W)

def frontReads (t : Sess.Cells ℓ W) : (x : Dealt.Call (Sess.Sig ℓ W)) → Prog _ (Front ℓ W) x.Reply := fun x => (Sess.reads (T := Sess.Sig ℓ W)
  (fun x => overlaid (base true) x { Kept.empty with cells := t }) (fun y => Sess.above (Tries.Call.f y)) x).via embed
def backReads (t : List (ℕ × Dig)) : (y : Tries.Call ℓ ⊕ Call (Digests ℓ)) →
    Prog _ (Common.Two (Tries.Call.Reply (ℓ := ℓ)) (Cell.Ans (N := Digests ℓ) (Rests ℓ))) (Both ℓ y)
  | .inl x => .ask (.inl x) .ret
  | .inr (.ask l) => (lookup t l).via fun z => call (Sum.inr z)
  | .inr .make => pure none
  | .inr (.take _) => pure none
def lateReads (t : Sess.Cells ℓ W × List (ℕ × Dig)) (x : Dealt.Call (Sess.Sig ℓ W)) := (frontReads t.1 x).via (readsBoth backReads t.2)
def Shape : Prop := ∀ (ℓ : Line) (W : World ℓ.n) (C' : PieceSet (setting ℓ W)),
  (toTriesLate C').Reads isOra Tries.Call.isOra (fun s => (s.1.1.kept.cells, s.2.prints)) lateReads (max · 2) ∧
  ∃ Inv, (∀ s, Inv s → {p | s.1.1.kept.cells p ≠ none}.encard ≤ ((ℓ.K + 5) * W.qC : ℕ) ∧ s.2.prints.length ≤ W.qC) ∧
    (toTriesLate C').Steps isOra (every Tries.Call.isOra) Inv (3 * work ℓ) ∧
    (toTriesLate C').Steps isOra (onBelow Tries.Call.isOra) Inv (work ℓ) ∧
    (toTriesLate C').Steps isOra (onBelow (!Tries.Call.isOra ·)) Inv (2 ^ ℓ.n)
def Codes : Prop := ∀ j, 2 ≤ j → ∀ (ℓ : Line) (W : World ℓ.n),
  Coded (R' := Tries.Call.Reply (ℓ := ℓ)) isOra Tries.Call.isOra (lateReads (W := W)) j
end Rime.Lists
