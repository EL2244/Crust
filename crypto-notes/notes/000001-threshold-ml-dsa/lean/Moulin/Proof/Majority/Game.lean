import Moulin.Engine.Network
import Moulin.Proof.Majority.Member
open Common Common.Coin
noncomputable section
namespace Moulin.Engine.Maj
open Classical Finset
variable {G : Setup} {m : Type → Type}

structure Common (G : Setup) where (body : Body G) (nonces : Party G → ℕ ⊕ ℕ) (aux : Party G → List ℕ) (handle : Piece)
def Common.near (t : Task G) (r : Common G) : ℕ → Common G
  | 0 => ⟨{ vals := r.body.vals }, r.nonces, fun j => if j ∈ t.new then r.aux j else [], r.handle⟩
  | 3 => ⟨{}, fun _ => .inr 0, fun j => if j ∈ t.new then r.aux j else [], r.handle⟩
  | 4 => ⟨{ vals := r.body.vals.take 6, y := r.body.y }, fun _ => .inr 0, fun _ => [], r.handle⟩
  | _ => ⟨{}, fun _ => .inr 0, fun _ => [], r.handle⟩
def nearAll (t : Task G) : List (Common G) → List (Common G) | [] => [] | r :: l => r.near t l.length :: nearAll t l
structure Digest (G : Setup) where (t : Task G) (past : List (Common G))
abbrev Rid (G : Setup) := Task G × (Party G → Option (ℕ ⊕ ℕ)) × List Fp
def Digest.rid (d : Digest G) : Option (Rid G) :=
  d.past.getLast?.map fun r => (d.t, fun j => if j ∈ d.t.old ∪ d.t.new then some (r.nonces j) else none, r.body.vals)
def Digest.upto (d : Digest G) (n : ℕ) : Digest G := ⟨d.t, d.past.drop (d.past.length - n)⟩
def Digest.near (d : Digest G) : Digest G := match d.t.kind with | .hand .. => ⟨d.t, nearAll d.t d.past⟩ | _ => d
def Digest.held (d : Digest G) (j : Party G) : Digest G := if j ∈ d.t.old then d else d.near
structure Private (G : Setup) where (named : Party G → Option (Arc × Arc)) (handed : Party G → Dealing → Fp) (off : Engine.Dealt)
structure Run (G : Setup) where
  (seat : Party G) (dg : Digest G) (own : Private G) (lo : Inputs) (log : List (Sent G × Body G × (Party G → Engine.Dealt)))
  (wait : Option (Option Echo × (Got G → Flow G (Kept G)))) (kept : Option (Kept G))
def Run.Leads (a : Run G) : Prop := (honest a.dg.t.old).head? = some a.seat
structure Tag (G : Setup) where (seat : Party G) (echo : Echo) (dg : Digest G) (x : Fin 3 → F4)
abbrev Table (G : Setup) := Party G → Party G → Arc
instance : Fintype (Table G) := have : Finite (Party G → Arc) := inferInstance; .ofFinite _
structure World (G : Setup) where
  (runs : List (Run G)) (tags : List (Tag G)) (tables : List (Rid G × Table G)) (fours : List (Digest G × Coin))
  (passed : List ℕ)
def World.empty : World G := ⟨[], [], [], [], []⟩
def Echo.senders (t : Task G) : Echo → Finset (Party G) | one | gate => t.old ∪ t.new | two => t.old | four => t.new
variable (w : World G)
def World.tag (e : Echo) (d : Digest G) (j : Party G) : Option (Tag G) :=
  w.tags.find? fun τ => τ.seat = j ∧ τ.echo = e ∧ τ.dg.held j = d.held j
def World.nearTag (e : Echo) (d : Digest G) (j : Party G) : Option (Tag G) :=
  w.tags.find? fun τ => τ.seat = j ∧ τ.echo = e ∧ τ.dg.near = d.near
def World.Tagged (e : Echo) (d : Digest G) : Prop := ∀ j ∈ e.senders d.t \ G.C, (w.tag e d j).isSome
def World.NearTagged (e : Echo) (d : Digest G) : Prop := ∀ j ∈ e.senders d.t \ G.C, (w.nearTag e d j).isSome
def World.Tests (i : Party G) (e : Echo) (d : Digest G) : Prop := if i ∈ d.t.old then w.Tagged e d else w.NearTagged e d
def World.mate (d : Digest G) (j : Party G) : Option (Run G) :=
  w.runs.find? fun b => b.seat = j ∧ b.dg.rid.isSome ∧ b.dg.rid = d.rid
def World.Keyed (a : Run G) : Prop := ∀ j ∉ G.C, a.own.named j = none ∧ ∀ b ∈ w.mate a.dg j, b.own.named a.seat = none

structure Rules (G : Setup) where (nb : ℕ) (plan : Task G → Plan G)
variable (ρ : Rules G)
def Rules.steps (t : Task G) (j : Party G) : Flow G (Kept G) :=
  if j ∈ t.old then (ρ.plan t).member t j else newcomer j (t.to.getD 0)
def World.table (d : Digest G) : Table G := (d.rid.bind (w.tables.lookup ·)).getD 0
def World.before (a : Run G) : Own G := let T := w.table a.dg
  ⟨fun j => (a.own.named j).getD (if j ∈ G.C then 0 else (T a.seat j, T j a.seat)), a.own.handed, a.lo, 0⟩
def World.seals (d : Digest G) (i : Party G) : Points G := (w.mate d i).elim 0 fun b => (ρ.plan d.t).seals d.t i (w.before b)
def World.own (a : Run G) : Own G := { w.before a with
  given := if 3 ≤ a.dg.past.length then a.own.off + ∑ i ∈ a.dg.t.old \ G.C, w.seals ρ a.dg i (some a.seat) else 0 }
def World.holds (d : Digest G) (j : Party G) : Engine.Dealt :=
  if j ∈ d.t.new then (w.mate d j).elim 0 (w.own ρ · |>.given) else ∑ i ∈ d.t.old \ G.C, w.seals ρ d i (some j)
def World.shares (d : Digest G) (j : Party G) : Var → Fp := (w.mate d j).elim 0 fun b => (ρ.plan d.t).shares d.t j (w.before b)
def World.entry (a : Run G) : Option (Outputs G) := do
  let out ← (← a.kept).out
  pure ⟨a.dg.t, out.told, fun j => out.held.map (shareOf a.dg.t j (w.shares ρ a.dg j)), w.holds ρ a.dg,
    fun j => (w.mate a.dg j).elim 0 (·.lo.2.2)⟩

variable (F : Face G)
structure Mode (m : Type → Type) where
  (outer : (x : F.Q) → m (F.R x)) (table : World G → Rid G → m (Table G)) (loose : World G → ℕ → Run G → m Inputs)
  (four : World G → Digest G → m (Option Coin)) (gate : World G → ℕ → Run G → F.W → m (Option F.T))
abbrev Seen (G : Setup) := Option (Body G × (Party G → Engine.Dealt))
inductive Move (F : Face G)
  | base (x : F.Q) | start (j : Party G) (t : Task G) | audit (c : ℕ) | coin (d : Digest G)
  | gate (c : ℕ) (l : Party G → Fin 3 → F4) (v : F.W) | reply (c : ℕ) (r : Common G) (p : Private G) | look
variable {F}
abbrev Move.Reply : Move F → Type
  | .base x => Option (F.R x) | .start .. | .reply .. => Seen G | .audit _ => Option (Own G)
  | .coin _ => Option Coin | .gate .. => Option F.T | .look => List (Party G × Digest G × Option Echo)
def sight (t : Task G) (j : Party G) (s : Sent G) (o : Own G) : Body G × (Party G → Engine.Dealt) :=
  (s.body o, fun i => if s.echo = some .one ∧ j ∈ t.old ∧ i ∈ t.new ∩ G.C then (ρ.plan t).seals t j o (some i) else 0)
def World.settle (c : ℕ) (a : Run G) (p : Flow G (Kept G)) : Seen G × World G :=
  let t := a.dg.t; let o := { w with runs := w.runs.set c a }.own ρ a
  let put (b : Run G) (τ : List (Tag G)) : World G := { w with runs := w.runs.set c b, tags := τ ++ w.tags }
  match p with
  | .fly s k => (some (sight ρ t a.seat s o),
      put { a with wait := some (s.echo, k), log := (s, sight ρ t a.seat s o) :: a.log }
        ((s.echo.filter (a.seat ∈ ·.senders t)).toList.map (⟨a.seat, ·, a.dg, 0⟩)))
  | .done kept => (some ({ last := kept.last o }, 0),
      put { a with wait := none, kept := kept } [⟨a.seat, .gate, a.dg, kept.last o⟩])
  | .fail => (none, put { a with wait := none } [])
def World.Admits (c : ℕ) (a : Run G) (e : Option Echo) (r : Common G) : Prop :=
  (a.dg.past = [] → r.nonces a.seat = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) ∧
  (∀ y ∈ a.log.head?, (y.1.lists = .said → r.body.y a.seat = y.2.1.y a.seat) ∧
    (y.1.lists = .coin → r.body.coin a.seat = y.2.1.coin a.seat)) ∧
  ∀ n ∈ e, w.Tests a.seat n a.dg ∧ (n = .one → w.Keyed a)
def World.Closes (d : Digest G) (l : Party G → Fin 3 → F4) : Prop :=
  (∀ j ∈ dealers d.t, j ∉ G.C → ∀ τ ∈ w.tag .gate d j, l j = τ.x) ∧ ∃ v ∈ listedValue d.t l, v 0 * v 1 = v 2
variable [Monad m] (μ : Mode F m)
def World.draw (d : Digest G) : m (World G) := match d.rid with
  | some R => if (w.tables.lookup R).isSome then pure w else (fun T => { w with tables := (R, T) :: w.tables }) <$> μ.table w R
  | none => pure w
def World.four (d : Digest G) : m (Option Coin × World G) := match w.fours.lookup d.near with
  | some g => pure (some g, w)
  | none => (fun g => (g, g.elim w fun g => { w with fours := (d.near, g) :: w.fours })) <$> μ.four w d
def answer : (x : Move F) → World G → m (x.Reply × World G)
  | .base x, w => if F.outer x then (fun r => (some r, w)) <$> μ.outer x else pure (none, w)
  | .start j t, w => let c := w.runs.length
    if t.Ok ∧ j ∈ (t.old ∪ t.new) \ G.C ∧ c < ρ.nb ∧ ((honest t.old).head? = some j ∧ t.to.isSome →
        w.runs.countP (fun a => a.Leads ∧ a.dg.t.to.isSome) < G.R) then
      let a : Run G := ⟨j, ⟨t, []⟩, ⟨fun _ => none, 0, 0⟩, 0, [], none, none⟩
      pure (World.settle { w with runs := w.runs ++ [a] } ρ c a (ρ.steps t j))
    else pure (none, w)
  | .reply c r p, w => do
    let some a := w.runs[c]? | pure (none, w)
    let some (e, k) := a.wait | pure (none, w)
    if w.Admits c a e r then
      let n := a.dg.past.length
      let (some g, w) ← (if e = some .four then w.four μ a.dg else pure (some 0, w)) | pure (none, w)
      let b : Run G := { a with
        dg := ⟨a.dg.t, r :: a.dg.past⟩
        own := ⟨if n = 0 then p.named else a.own.named, if n = 1 then p.handed else a.own.handed,
          if n = 2 then p.off else a.own.off⟩ }
      let w ← w.draw μ b.dg
      let lo ← if n = 1 ∧ a.seat ∈ a.dg.t.old ∧ a.dg.t.to.isSome then μ.loose w c b else pure a.lo
      pure (w.settle ρ c { b with lo := lo } (k ⟨r.body, g⟩))
    else pure (none, { w with runs := w.runs.set c { a with wait := none } })
  | .coin d, w => if (d.t.new \ G.C).Nonempty ∧ w.NearTagged .four d ∧ w.NearTagged .one (d.upto 2) then w.four μ d
    else pure (none, w)
  | .gate c l v, w => do
    let some a := w.runs[c]? | pure (none, w)
    if a.Leads ∧ a.kept.isSome ∧ c ∉ w.passed ∧ w.Tagged .gate a.dg ∧ w.Closes a.dg l then
      (fun r => (r, if r.isSome then { w with passed := c :: w.passed } else w)) <$> μ.gate w c a v
    else pure (none, w)
  | .audit c, w => pure ((w.runs[c]?.filter (·.kept.isNone)).elim (none, w) fun a =>
      (some (w.own ρ a), { w with runs := w.runs.set c { a with wait := none } }))
  | .look, w => pure (w.runs.map fun a => (a.seat, a.dg, a.wait.bind (·.1)), w)
def drawLoose (exact : Bool) : Mid F Inputs := do
  let lo : (Fin 127 → Place → Fp) × (Fin 127 → Low → Fq) ← Coin.unif _
  pure (lo.1, lo.2, ← family fun _ : Low => Coin.call (Top.draw exact (.wide 13 0)))
def real : Mode F (Mid F) where
  outer x := Coin.call (Top.base x)
  table _ _ := Coin.unif _
  loose _ _ _ := drawLoose false
  four _ d := inTop F (F.box none (.toss (d.t.to.getD 0) 0))
  gate w _ a v := (w.entry ρ a).elim (pure none) fun e => Coin.call (Top.enter v e)
end Moulin.Engine.Maj
