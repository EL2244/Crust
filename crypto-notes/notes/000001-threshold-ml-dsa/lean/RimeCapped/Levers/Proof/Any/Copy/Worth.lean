import RimeCapped.Levers.Proof.Any.Plan
import RimeCapped.Levers.Proof.Copy.Worth
/-! # Any T of N: the chance on a box with a copy, from any state -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function MeasureTheory Common Levers.Row
open scoped ENNReal
variable {G : Sharing}

/-- The part of the state of a box that does not belong to the source. -/
structure Desk (G : Sharing) where
  (books : Party G → Books G.ρ) (entries : Name G → Option (Box.Entry G)) (armed : Name G → Option (Box.Armed G))
abbrev Desk.on (d : Desk G) (S : Source G) (s : S.τ) : Box.State S := ⟨d.books, d.entries, d.armed, s⟩
def Desk.empty : Desk G := ⟨fun _ => .empty, fun _ => none, fun _ => none⟩
namespace Desk
variable (d : Desk G) (n : Name G)
def index : G.ρ.Index := ((d.entries n).map (·.k)).getD 0
def kept (x : Box.Arm G) (I : G.ρ.Places) : Option (Vec 6 ℤ) :=
  (every fun i => ((d.entries (x.members n i)).bind (·.refined.join)).bind fun v => if v.1 = I then some v.2 else none).map (∑ i, · i)
/-- The test of a draw, and the desk after it. -/
def MayDraw (i : Party G) (ℓ : ℕ) (arm : Option (Box.Arm G)) : Prop :=
  (d.books i).MayDraw ℓ ∧ ∀ x ∈ arm, Peak G.ρ.P x.c ∧ Injective (fun l => (x.members (i, (d.books i).att) l).1) ∧
    x.h < min G.ρ.T (holders G) ∧ ∀ l, ∃ u ∈ d.entries (x.mates l), u.lead = none ∧ u.refined = none
def drawn (i : Party G) (ℓ : ℕ) (arm : Option (Box.Arm G)) (r : Option (G.ρ.Index × Pair)) : Desk G :=
  let n := (i, (d.books i).att)
  ⟨update d.books i ((d.books i).drawn 1), fun m => (update d.entries n (r.map fun r => ⟨ℓ, r.1, none, none, false⟩) m).map fun u =>
    if ∃ x ∈ arm, ∃ l, x.members n l = m then { u with lead := some n } else u,
    update d.armed n (do pure ⟨← arm, (← r).2, none, none⟩)⟩
def refined (u : Box.Entry G) (I : G.ρ.Places) (r : Option (Vec 6 ℤ)) : Desk G :=
  { d with entries := update d.entries n (some { u with refined := some (r.map (I, ·)) }) }
/-- The attempt n if it may respond on c, the desk after its response, and what the response shows. -/
def ready (c : Challenge) : Option (Box.Entry G) := (d.entries n).filter fun u =>
  ¬ u.responded ∧ (d.books n.1).MayAnswer u.slot ∧ Peak G.ρ.P c
def responded (u : Box.Entry G) (I : G.ρ.Places) (c : Challenge) (z : Option (Box.Armed G × Pair)) : Desk G :=
  ⟨update d.books n.1 ((d.books n.1).answered u.slot I c), update d.entries n (some { u with responded := true }),
    z.elim d.armed fun x => update d.armed n (some { x.1 with response := some x.2 })⟩
def shown (u : Box.Entry G) : Option Pair := u.lead.bind fun m => (d.armed m).bind fun x =>
  x.response.filter fun _ => ∀ l, ∃ v ∈ d.entries (x.arm.members m l), v.responded
end Desk
theorem answer_respond (early : Bool) (S : Source G) (A : Mat) (d : Desk G) (s : S.τ) (n : Name G) (c : Challenge) :
    Box.answer early S A (.respond n c) (d.on S s) = (d.ready n c).elim (pure (none, d.on S s)) fun u =>
      u.refined.join.elim (pure (none, d.on S s)) fun y =>
        (((d.armed n).filter (·.arm.c = c)).bind fun x => (d.kept n x.arm y.1).map (x, ·)).elim (pure none) (fun x => (fun z => some (x.1, z)) <$>
          if early then pure (x.1.z.1, x.1.z.2 + x.2) else onCoset (ρ := G.ρ.summed (x.1.arm.h + 1)) (S.e / (x.1.arm.h + 1)) A
            (S.centre s (n.1, u.slot) n x.1.arm.c + x.1.arm.shift) y.1
            (x.1.arm.t + ∑ l, point (d.index (x.1.arm.members n l)) + modq x.2)) >>= fun z =>
        pure (some ((d.responded n u y.1 c z).shown u), (d.responded n u y.1 c z).on S (z.elim (S.closed (n.1, u.slot) s) fun x =>
          S.answered (n.1, u.slot) (x.1.arm.h + 1) y.1 c x.1.arm.shift x.2 s)) := rfl
/-- The number of open slots, and the responses that used the pool. -/
abbrev Ledger (G : Sharing) := ℕ × List (ℕ × G.ρ.Places × Challenge)
/-- The pool and the vectors of the slots. -/
abbrev Vectors (G : Sharing) := Centre × (Name G → Centre)
/-- The state of the source with a copy. -/
def pack (V φ : Centre) (ω : Tape G) (s : Vectors G) (g : Ledger G) : (copy G V φ ω).τ := (s.1, s.2, g)
/-- The chance on a box with a copy, from any state. -/
def onTape (early : Bool) (A : Mat) (φ V : Centre) (ω : Tape G) (p : Box.Player G Prop) (T : Bytes → Option Out) (d : Desk G)
    (g : Ledger G) (s : Vectors G) : ℝ≥0∞ := worth (Box.answer early (copy G V φ ω) A) p T (d.on _ (pack V φ ω s g))
theorem run_copy (early : Bool) (A : Mat) (φ V : Centre) (ω : Tape G) (p : Box.Player G Prop) (T : Bytes → Option Out) :
    law (Box.run early (copy G V φ ω) A p) T True = onTape early A φ V ω p T .empty (0, []) (V, 0) := rfl

/-- The cell of a slot (false) or of an attempt (true). -/
def Tape.cell (ω : Tape G) (b : Bool) (n : Name G) : Centre := (ω n.1).at b n.2
/-- The vector of a new slot and what a response on h nonces uses, in both parts. -/
def cutOf (g : Ledger G) (V ω : Centre) : Centre :=
  ((part1 G.ρ).cut ((part1 G.ρ).shared (holders G) g.1 g.2) V.1 ω.1, (part2 G.ρ).cut ((part2 G.ρ).shared (holders G) g.1 g.2) V.2 ω.2)
def takenOf (h : ℕ) (I : G.ρ.Places) (c : Challenge) (φ shift : Centre) (z : Pair) : Centre :=
  ((part1 G.ρ).taken h I c φ.1 shift.1 z.1, (part2 G.ρ).taken h I c φ.2 shift.2 z.2)
section
variable (V φ : Centre) (ω : Tape G) (s : Vectors G) (g : Ledger G) (m : Name G)
theorem copy_e : (copy G V φ ω).e = G.ρ.η := rfl
theorem copy_N : (copy G V φ ω).N = G.Ns' := rfl
theorem copy_centre (n : Name G) (c : Challenge) :
    (copy G V φ ω).centre (pack V φ ω s g) m n c = centreOf G.ρ c φ (s.2 m) (ω.cell true n) := rfl
theorem copy_opened : (copy G V φ ω).opened m (pack V φ ω s g) =
    pack V φ ω (s.1 - cutOf g s.1 (ω.cell false m), update s.2 m (cutOf g s.1 (ω.cell false m))) (g.1 + 1, g.2) := rfl
theorem copy_answered (h : ℕ) (I : G.ρ.Places) (c : Challenge) (shift : Centre) (z : Pair) :
    (copy G V φ ω).answered m h I c shift z (pack V φ ω s g) =
      pack V φ ω (s.1 + s.2 m - takenOf h I c φ shift z, s.2) (g.1 - 1, (h, I, c) :: g.2) := rfl
theorem copy_closed : (copy G V φ ω).closed m (pack V φ ω s g) = pack V φ ω (s.1 + s.2 m, s.2) (g.1 - 1, g.2) := rfl
end

theorem measurable_cell (b : Bool) (n : Name G) : Measurable fun ω : Tape G => ω.cell b n :=
  (measurable_at b n.2).comp (measurable_pi_apply n.1)
section
variable {Y : Type} [MeasurableSpace Y] {n : ℕ}
theorem measurable_cut {ρ : Row} (X : Part ρ n) (L : Matrix (Fin (n * 256)) (Fin (n * 256)) ℝ) {f g : Y → Vec n ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun y => X.cut L (f y) (g y) :=
  (((measurable_mulVec _).comp hf).const_smul X.p).add ((measurable_mulVec _).comp hg)
theorem measurable_cutOf (g : Ledger G) {f f' : Y → Centre} (hf : Measurable f) (hf' : Measurable f') :
    Measurable fun y => cutOf g (f y) (f' y) :=
  (measurable_cut _ _ hf.fst hf'.fst).prodMk (measurable_cut _ _ hf.snd hf'.snd)
end
end RimeCapped.Levers.Any
