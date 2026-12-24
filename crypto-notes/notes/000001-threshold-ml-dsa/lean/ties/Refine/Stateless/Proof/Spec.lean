import Refine.Stateless.Statement.Game
/-!
# The moves of the game on the code, as steps on bytes

specPlay answers each move of Statement.Game as play does, with each call of the crate replaced by the step on bytes that
Statement.Steps gives for it. GamePlay proves that play is specPlay under those claims, and GameMoves that the relay answers
as specPlay does until a forgery.
-/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open Refine.Nunatak (H)
open nunatak_stateless (Abort)

theorem _root_.Refine.Stateless.Keys.fits_whole {K : Keys} (h : ∃ n, K.M = .full n) (s : Listing) (e : ℕ) : K.Fits s e := by
  obtain ⟨n, h⟩ := h; simp [Keys.Fits, h, Marks.full]
theorem _root_.Refine.Stateless.Keys.report_whole {K : Keys} (h : ∃ n, K.M = .full n) : K.report = K.Z.report := by
  obtain ⟨n, h⟩ := h; funext mu e f; simp [Keys.report, Seals.report, h, Marks.full]
/-- With full marks, a start needs a valid session and the facts alone. -/
theorem starts_whole {K : Keys} (h : ∃ n, K.M = .full n) (s : Listing) (e : Party) (l : List Offered) : starts K s e l =
    if ¬ s.Valid then .error .Order else if s.attempts then
      (K.Z.needed (muOf H (.of K.a K.t) s.msg) s e l).map fun _ (ν : Index) => (Seals.rounding l ν).getD 0 else .ok 0 := by
  rw [starts, if_neg (not_not.2 (K.fits_whole h s e))]

variable (O : Oracles) (J : Party) (D : Dealt)
/-- The true values on the message of a session. -/
abbrev truthOf (s : Listing) : Values := trueValues H D.K.a.2 D.s D.K.piece D.F D.κ (muAt D.K.a D.K.t s)
/-- The tags that the dealer makes for the prover P on the piece of W. -/
def madeOf (s : Listing) (P W : Party) (i : Item) : Poly → Tag := let l := label (muAt D.K.a D.K.t s)
  itemTags (D.κ P W) l i (itemPart D.K.a.2 ((D.F l i.1).1 W) ((D.F l i.1).2 i.2 W))
/-- The dealt tags of the evaluator e, with the errors of a corrupt dealer. -/
def dealtOf (s : Listing) (err : Errors) (e : Party) (i : Item) (r : Poly) : Tag :=
  madeOf D s e (s.model.other e) i r + if s.model.D = J then err e (maskAt i r) r else 0
/-- The setting of the evaluator e after its start with the rounding g, with the true w₁. -/
def settingOf (s : Listing) (err : Errors) (e : Party) (g : Index → Vec 5 (ZMod 8)) : Setting :=
  setting O D.K s e g (truthOf D s).w1 (dealtOf J D s err e)
/-- g on the listed nonces, and the true value elsewhere, where no step reads it. -/
def onListed (s : Listing) (g : Index → Vec 5 (ZMod 8)) (ν : Index) : Vec 5 (ZMod 8) :=
  if ν ∈ (s.listed.map (·.1)).dedup then g ν else (truthOf D s).g ν
/-- The reports of e on the facts. -/
def reportsOf (s : Listing) (e : Party) (fs : List Told) : List Bytes := fs.map (D.K.Z.report (muAt D.K.a D.K.t s) e)
abbrev SPlay := Except (Option Abort)
def ofStep {α : Type} : Except Abort α → SPlay α
  | .ok a => .ok a
  | .error e => .error (some e)
def silentS {α : Type} : SPlay α → SPlay α
  | .ok a => .ok a
  | .error _ => .error none
/-- The evaluator after the rounding, in a session that passed: E₁ if first, and else E₂. -/
def readyS (p : Slice U8 × Slice U8 × Errors) (first : Bool) : SPlay (Party × Listing × Setting) :=
  (started true (if first then p.1 else p.2.1)).elim (.error none) .ok >>= fun y =>
  let e := if first then y.1.model.E₁ else y.1.model.E₂
  if e = J then .error none else
  ofStep (starts D.K y.1 e y.2) >>= fun g => .ok (e, y.1, settingOf O J D y.1 p.2.2 e (onListed D y.1 g))
def CorruptS (p : Slice U8 × Slice U8 × Errors) (first : Bool) : Prop :=
  ∃ x ∈ started true p.1, (if first then x.1.model.E₁ else x.1.model.E₂) = J
def sixS (p : Slice U8 × Slice U8 × Errors) : SPlay Bytes := do let (_, _, L) ← readyS O J D p false; pure L.step6
/-- Step 7: the message, E₁, its listing and setting, and the result of the step. -/
def sevenS (p : Slice U8 × Slice U8 × Errors) (m6 : Bytes) :
    SPlay (Bytes × Party × Listing × Setting × (Bytes × List Told × List Item)) := do
  let (e, s, L) ← readyS O J D p true
  let x ← (if CorruptS J p false then pure m6 else sixS O J D p)
  let z ← ofStep (L.step7 x)
  pure (z.1, e, s, L, z)
def eightS (p : Slice U8 × Slice U8 × Errors) (m7 : Bytes) : SPlay (Bytes × Party × Listing × List Told) := do
  let (e, s, L) ← readyS O J D p false
  let x ← (if CorruptS J p true then pure m7 else silentS ((·.1) <$> sevenS O J D p []))
  let z ← ofStep (L.step8 x)
  pure (z.1, e, s, z.2)
def nineS (p : Slice U8 × Slice U8 × Errors) (m6 m8 : Bytes) : SPlay (Party × Listing × (List Told × Option Bytes)) := do
  let y ← sevenS O J D p m6
  let x ← (if CorruptS J p false then pure m8 else silentS ((·.1) <$> eightS O J D p []))
  let u ← ofStep (y.2.2.2.1.step9 y.2.2.2.2.2.2 x)
  pure (y.2.1, y.2.2.1, u)
def entryS (st : State) (k : ℕ) : SPlay (Slice U8 × Slice U8 × Errors) := (st.passed[k]?).elim (.error none) .ok
/-- The honest evaluators of a valid session. -/
def honestS (s : Listing) : SPlay (List Party) :=
  if s.Valid then .ok ([s.model.E₁, s.model.E₂].filter (· ≠ J)) else .error (some .Order)
def specPlay : (m : Move) → State → SPlay ((match m with
    | .nonces _ => List (Vec 5 (ZMod 8)) × List Bytes | .attempts .. => List (Vec 6 (ZMod 16) × (Poly → Tag))
    | .step6 _ => Bytes | .step7 .. | .step8 .. => Bytes × List Bytes | .step9 .. => List Bytes × Option Bytes) × State)
  | .nonces rq, st => do
    let (s, _) ← (started false rq).elim (.error none) .ok
    let es ← honestS J s
    let g (i : Item) := (truthOf D s).g i.1
    pure ((s.listed.map g, es.flatMap fun e => reportsOf D s e (s.listed.map fun i => .rounding i.1 (g i))),
      { st with approved := insert s.msg st.approved })
  | .attempts rq₁ rq₂ err, st => do
    let (s, l₁) ← (started true rq₁).elim (.error none) .ok
    let (s', l₂) ← (started true rq₂).elim (.error none) .ok
    if s' ≠ s then .error none else
    let es ← honestS J s
    es.forM fun e => (ofStep (starts D.K s e (if e = s.model.E₁ then l₁ else l₂))).map fun _ => ()
    pure (s.listed.map fun i => ((truthOf D s).w1 i,
        if J = s.model.E₁ ∨ J = s.model.E₂ then madeOf D s J (s.model.other J) i else 0),
      { st with passed := st.passed ++ [(rq₁, rq₂, err)], approved := insert s.msg st.approved })
  | .step6 k, st => do let p ← entryS st k; pure (← sixS O J D p, st)
  | .step7 k m6, st => do
    let p ← entryS st k; let y ← sevenS O J D p (bytes m6.val)
    pure ((y.1, reportsOf D y.2.2.1 y.2.1 y.2.2.2.2.2.1), st)
  | .step8 k m7, st => do
    let p ← entryS st k; let y ← eightS O J D p (bytes m7.val)
    pure ((y.1, reportsOf D y.2.2.1 y.2.1 y.2.2.2), st)
  | .step9 k m6 m8, st => do
    let p ← entryS st k; let y ← nineS O J D p (bytes m6.val) (bytes m8.val)
    pure ((reportsOf D y.2.1 y.1 y.2.2.1, y.2.2.2), st)

end Refine.Stateless.Code
