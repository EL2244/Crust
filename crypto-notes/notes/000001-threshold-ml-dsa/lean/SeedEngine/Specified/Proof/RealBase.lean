import SeedEngine.Specified.Proof.HopsCore
/-! The honest parties as code in query form, and the steps that only the real world needs, as claims. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α : Type}

variable (S) in
/-- A party reads the whole stream, and then the values as its program does. -/
def realRoute : (c : G.Ask) → HopsProg S (Ask.Ans G c)
  | .inl z => call (R := HopsAns S) (.inl z)
  | .inr (_, P, u) => S.read P u <$> call (R := HopsAns S) (.inr u)

variable (S) in
/-- The honest parties as code in query form. -/
def realCode (X : G.Profile) : HopsCode S G.Real := fun c s => (asks X c s).via (realRoute S)

/-- The mark that known streams are named. -/
def realMark (s : G.Real) : G.Real := { s with known := some fun _ => s.hid }

variable (X : G.Profile) (I : Intake G) (C : Finset G.Sets) (F : S.short.Fn)

/-- The honest parties of the specification, with uniform salts. -/
def realUnsalted : (c : S.Act) → G.Real × Option S.short.Named → S.Solving (c.Ans × G.Real × Option S.short.Named)
  | .draw i _, s => if i ∉ G.corrupt ∧ s.1.known.isSome then
      (fun a => (some a, { s.1 with
        count := update s.1.count i (s.1.count i + 1), salt := update s.1.salt i (some a), stood := update s.1.stood i s.1.store },
        s.2)) <$> sample (unif G.Dg)
    else pure (none, s)
  | c, s => opened X I C F c s

/-- Their world, with uniform answers in place of all hidden keys. -/
def realUnsaltedWorld (A : S.Holder α) : PMF α := (unif S.short.Streams).bind fun r =>
  Y.oracle.law ((Prod.fst <$> A.serve (realUnsalted X I C F) (.first (Classical.arbitrary _), none)).via (Keyed.answering r))

/-- Hashed fresh bytes against uniform salts. -/
def RealSalts : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (I : Intake G) (C : Finset G.Sets)
  (F : S.short.Fn) (α : Type) (A : S.Holder α) (N : Counts) (p m : ℕ), Keeps A N p m →
    statDist (keyed X I C F (hiddenKeys C) A) (realUnsaltedWorld X I C F A) ≤ N.salts * (p + N.salts) / Fintype.card Y.Fresh

/-- Parties that split and complete strings are the parties in query form behind the layer for strings. -/
def RealStrings : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (I : Intake G) (C : Finset G.Sets)
  (F : S.short.Fn) (α : Type) (A : S.Holder α),
    realUnsaltedWorld X I C F A = hopsShortWorld C F (hopsOuter X I (realCode S X) realMark realStage (.first (Classical.arbitrary _)) A)

/-- The code is fit for the step. -/
def RealFit : Prop := ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (X : G.Profile) (short : Finset G.Tail),
  (∀ x y, X.parse x = some y → ∀ t ∉ short,
    (∀ r u, y.prog.coins r (u, t) = y.prog.coins r (0, t)) ∧ ∀ b u, y.prog.expand b (u, t) = y.prog.expand b (0, t)) →
  ∃ Inv : Set G.Dg → G.Real → Prop, HopsFit short (realCode S X) realMark realStage Inv ∧ Inv ∅ (.first (Classical.arbitrary _))

end SeedEngine.Specified.Proof
