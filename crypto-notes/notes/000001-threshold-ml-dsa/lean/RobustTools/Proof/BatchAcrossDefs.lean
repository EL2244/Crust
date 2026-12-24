import RobustTools.Proof.BatchPlan
/-! The middle world of the wider engine, and a shadow of its state in which the spoils of the caller are undone. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues lagrange)
open SeedEngine.Setting SeedEngine.Proof.Game Extra
open scoped ENNReal
variable {G : Setting} [G.Chosen]

section Hosts
variable (y₀ : G.Entry) (X : G.Profile) (M : G.Program → G.Matching)
/-- The step on a reply, with the helper. -/
def takes₀ (s : G.Sim) (i : G.H) (n : ℕ) (c : G.Copy) (e : G.Str) : Plays G (G.Sent × G.Sim) :=
  let P := c.req.prog
  match s.tracks c.view.rid with
  | some T => if c.view.len < P.last then do
      match ← advance (fun z => adv (.hash z)) X P i c.view c.sent e with
      | none => pure (.stop, s)
      | some v =>
        let T ← if i ∈ P.preparers then follows₀ P v T >>= spoils₀ (M P) P (s.table P) v.rid else pure T
        sends₀ X (M P) s i n { c with view := v } T
    else pure (.stop, s)
  | none => pure (.stop, s)

/-- The answers of the middle world. -/
def plusMid : (c : Plus G) → G.Sim × Aux G → Plays G (c.Ans × G.Sim × Aux G)
  | .fix k, (s, a) => (fun r => (r.1, r.2, a)) <$> front₀ X M (.fix k) s
  | .enter i n, (s, a) => match s.runs i n with
    | .joining c => if ¬ a.spoiled c.view.rid ∧ AllIn s.runs c.req.prog c.view.rid ∧ s.tracks c.view.rid ≠ none then
        (fun r => (spoken r.1 (r.2.runs i n), r.2, a)) <$> front₀ X M (.join i n (macs s i c) fun _ => y₀) s
      else pure (none, s, a)
    | _ => pure (none, s, a)
  | .hear i n e, (s, a) => match s.runs i n with
    | .live c => if ¬ a.spoiled c.view.rid then do
        let _ ← usr (.give i n fun _ => y₀)
        (fun r => (spoken r.1 (r.2.runs i n), r.2, a)) <$> takes₀ X M s i n c e
      else pure (none, s, a)
    | _ => pure (none, s, a)
  | .spoil P rid, (s, a) => match s.tracks rid with
    | some T => if ¬ a.spoiled rid ∧ AllIn s.runs P rid then
        (fun T' => (told P T', s, { a with spoiled := fun n => a.spoiled n ∨ (T'.spoil.isSome ∧ n = rid) })) <$>
          spoils₀ (M P) P (s.table P) rid { T with doomed := True }
      else pure (none, s, a)
    | none => pure (none, s, a)
  | c, s => (plusFront y₀ X M c s).via fun d => call (Sum.inl d)

variable (G) in
abbrev MidP := (G.Sim × Aux G) × Vault G × Tape G
def midP (mode : Bool) : (c : Plus G) → MidP G → PMF (c.Ans × MidP G) := under (inner X M mode) (plusMid y₀ X M)
def runMidP (mode : Bool) {α : Type} (p : Prog (Plus G) Plus.Ans α) : PMF (α × MidP G) :=
  (unif (Omega G)).bind fun ω => lawWith (midP y₀ X M mode) p ((Sim₀, .start), Vault.first ω, Tape.first)

/-- The helper's state with the names in the set marked as spoiled and opened. -/
def mark (O : G.Dg → Prop) (V : Vault G) : Vault G :=
  { V with
    F := { V.F with records := fun rid => (V.F.records rid).map fun B => { B with spoiled := B.spoiled ∨ O rid } }
    opened := fun rid => if O rid then (V.opened rid).or (some (V.F.hid rid)) else V.opened rid }
/-- The state of the middle world over its shadow. -/
def act (m : Mid G) (a : Aux G) : MidP G := ((m.1, a), mark a.spoiled m.2.1, m.2.2)
/-- A step on the shadow. A spoil of the caller reads the record and leaves it. -/
def shadow (c : Plus G) (m : Mid G) (a : Aux G) : PMF ((c.Ans × Aux G) × Mid G) :=
  match c with
  | .spoil P rid => .pure (if ¬ a.spoiled rid ∧ AllIn m.1.runs P rid then
      (((m.2.1.F.records rid).map fun B => (m.2.1.F.streams P rid, B.car, B.priv), { a with spoiled := fun n => a.spoiled n ∨ n = rid }), m)
    else ((none, a), m))
  | c => (lawWith (inner X M true) (plusMid y₀ X M c (m.1, a)) m.2).map fun r => ((r.1.1, r.1.2.2), r.1.2.1, r.2)
/-- A step of the parties, in the same form. -/
def leftOf (c : Plus G) (a : Aux G) (s : G.Real × Tape G) : PMF ((c.Ans × Aux G) × G.Real × Tape G) :=
  (plusReal y₀ X M c (s, a)).map fun r => ((r.1, r.2.2), r.2.1)

/-- Nothing is stored. -/
def Bare (F : G.Func) : Prop := F.store = (fun _ _ => none) ∧ ∀ rid B, F.records rid = some B → B.las = 0
/-- The check is complete on the view, and all tested values are zero. -/
def GoodAt (m : Mid G) (v : G.View) : Prop := m.2.1.F.known.isSome ∧ m.2.1.kside.isSome ∧ ∃ B, m.2.1.F.records v.rid = some B ∧
  v.len = B.req.prog.last ∧ (∀ j ∈ B.req.prog.preparers \ G.corrupt, (m.1.told v.now j).isSome) ∧
  ∀ c ∈ X.rings B.req.prog, ∀ t, ∑ b, B.req.prog.tested c none (m.2.1.world v.rid B) v.seen t b = 0
/-- What holds beside the invariant of the middle game. -/
structure Kept (m : Mid G) (a : Aux G) : Prop where
  filed : ∀ rid, a.spoiled rid → (m.2.1.F.records rid).isSome
  bare : Bare m.2.1.F
  good : ∀ v, a.good v → GoodAt X m v
end Hosts

/-- The premises on setting and profile. -/
structure Sure (X : G.Profile) (M : G.Program → G.Matching) : Prop where
  (ok : G.Ok) (profile : X.Ok M) (robust : ∀ x y, X.parse x = some y → Robust y.prog)

end RobustTools.Proof.Batch
