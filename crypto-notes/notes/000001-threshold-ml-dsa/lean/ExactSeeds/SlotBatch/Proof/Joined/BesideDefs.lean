import ExactSeeds.SlotBatch.Proof.Joined.SignsDefs
/-! # The coordinator beside corrupt parties: the states after the batch, and the steps of the proof -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Aside
open Classical Finset Function Common Setup
open SlotRuns (Engine Wire)
open SeedEngine.Setting (real)
open ExactSeeds.Proof.Runs (output)
open LowerBounds.Exact (law)
open scoped ENNReal

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (pk : Online.Key) (x : J.Session)
  (na ng : ℕ) (lead : G.H) (salt : J.E.H → J.E.Dg)
/-- The last digest in the book of `lead`. -/
def last (book : G.H → J.Book) : G.Dg := (book lead).out.elim (Classical.arbitrary _) (J.digest ·.digest)
/-- The run after the batch. -/
def after : Option (G.H → J.Book) → J.Caller (Option Sig)
  | some book => x.runPartBeside H C pk na ng book (last lead book)
  | none => pure none
/-- The books of corrupt parties, with the output. -/
def both : J.Caller (Option (G.H → J.Book) × Option Sig) := x.prepareBeside C lead salt >>= fun p => (p, ·) <$> after H C pk x na ng lead p
/-- The points of a preparer on the outputs of the batch. -/
def held (book : G.H → J.Book) (st : J.State) (j : G.H) : G.Wires := points (if j ∈ C then [book j] else (st.party j).books) 0
/-- All honest preparers have passed one batch with the name and the last digest in the books of corrupt parties, and the points of all
preparers on each sharing of an output lie on one polynomial of degree `f`. -/
def Passed (book : G.H → J.Book) (st : J.State) : Prop := ∃ rid g, (∀ j, (book j).rid = rid ∧ ∃ o ∈ (book j).out, o.digest = g) ∧
  (∀ j ∈ J.preparers x.y \ C, ∃ B, (st.party j).books = [B] ∧ B.rid = rid ∧ ∃ o ∈ B.out, o.digest = g) ∧
  ∀ c w t, Wire.batch c w = some 0 → ∃ v y, ∀ j ∈ J.preparers x.y,
    held C book st j c w t = (G.pts c).fill ((G.slots c).a t) G.plus.1 v y j
/-- The memories after the batch. -/
structure Prepared (st : J.State) : Prop where
  one : OneInput x st
  known : st.known = some (x.streams, x.key)
  idle : ∀ j, (st.party j).mind.runs = [] ∧ (st.party j).sights = []
  approves : ∀ j ∈ x.S \ C, x.msg ∈ (st.party j).mind.approves
  ready : ∀ j B, (st.party j).books = [B] → ∀ o ∈ B.out,
    (∀ i < x.y.r.attempts.length, J.gives B.x o.shown .low i → (st.party j).mind.ready (0, i) = true) ∧
    ∀ i < x.y.r.gates, (st.party j).mind.hold .gate (0, i) = .free
end One

/-- On the real engine all honest preparers pass, but for the chance that a coin meets a node. -/
def RealPasses : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
    (x : J.Session) (lead salt) (k na ng k' : ℕ), J.Fits a.2 C k' → G.Fits C k' → x.Lays ∅ k →
  mean ((real J.X).law (play H C a s (both H C (a, image a.2 s) x na ng lead salt)))
    (fun r => ind (¬ ∃ book ∈ r.1.1, Passed C x book r.2)) ≤
    (Prep.Design.program x.y).nodeChance
/-- Uniform openings decide which attempts give output, and the values are drawn afterwards. -/
def PageLaw : Prop := ForAll fun {Γ _} J h H E C cap a s hid => ∀ (x : (J a.2).Session) (lead salt) (k na : ℕ), x.Lays ∅ k →
  (∀ r ∈ (lawWith (right J h H E C cap a s hid) (x.prepareBeside C lead salt) (Right.start J h a)).support,
    Drawn J h H C cap s x r.2.2.1.2) ∧
  ∀ (V : Held (rule J h) → ℝ≥0∞) (V₀ V₁ : ℝ≥0∞), (∀ z (named : ℕ → Vec 6 ℤ), (∀ g p, 0 ≤ named g p ∧ named g p ≤ Γ.f * 1023) →
    mean (law ((scene J h H C cap a s).vals.go 0 (batchOf x) z named (Held.empty _))) V ≤ V₁) →
    mean (lawWith (right J h H E C cap a s hid) (x.prepareBeside C lead salt) (Right.start J h a)) (fun r => worth na V V₀ r.2) ≤
      mean (Batch.openings (J a.2).D.batch x.y.r) fun o => if ∀ i < na, o.Gives (J a.2).D.batch 0 x.y.r .low i then V₁ else V₀
/-- If all attempts of the run give output, the run gives what the values fix, but for the chance that a coin meets a node. -/
def RunGood : Prop := ForAll fun {_ G} J h H _ C cap a s hid => ∀ (x : (J a.2).Session) (lead) (k na ng : ℕ) (book) (u : Left J h a)
  (v : Right J h a), x.Takes ∅ k na ng → Rel H C s u v → Prepared C x u.1 → (u.2.1 = fun _ => none) → Passed C x book u.1 →
  AllGive na u.1 → Drawn J h H C cap s x v.2.1.2 →
  mean (lawWith (left J h H C a s hid) (x.runPartBeside H C (a, image a.2 s) na ng book (last lead book)) u) (fun r => ind (¬ Bad C cap r.2 ∧
    result H C a s r.1 r.2.1 ≠ SlotRuns.Proof.signedOnly x.msg (output (E := scene J h H C cap a s) (x.part na ng) v.2.1.2.values))) ≤
    na * .ofReal G.nodeChance
end ExactSeeds.SlotBatch.Joined.Proof.Aside
