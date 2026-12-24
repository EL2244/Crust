import ExactSeeds.Joined.Statement.Part
import ExactSeeds.Joined.Proof.TopRun
import ExactSeeds.Shares.Proof.HonestTopIdeal
/-! # The honest coordinator: the states after the batch, and the steps of the proof -/
noncomputable section
namespace ExactSeeds.Joined.Proof
open Classical Finset Function Common Setup
open Shares (Engine)
open SeedEngine.Setting (real)
open ExactSeeds.Proof.Runs (Scene laid output)
open LowerBounds.Exact (law)
open scoped ENNReal

/-- Each call of the program meets `ok`. -/
def Only {Q α : Type} {R : Q → Type} (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only ok (k b)
  | .ask c k => ok c ∧ ∀ r, Only ok (k r)

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (x : J.Session)
/-- The calls after the starts of the batch. -/
def Late : J.Calls → Prop
  | .inl (.inl _) | .inr (.join ..) | .inr (.round ..) | .inr (.verdict ..) => True
  | _ => False
/-- The last digest of the batch, with the output. -/
def both (H : Bytes → Out) (pk : Online.Key) (na ng : ℕ) : J.Caller (J.E.Dg × Option Sig) :=
  x.prepare >>= fun g => (g, ·) <$> x.runPart H pk na ng g
/-- The request of the batch as the rules read it. -/
def batchOf : BatchReq Γ.N :=
  ⟨J.preparers x.y, if Γ.fixed then some x.O else none, x.y.r.kept, x.y.r.fresh, x.y.r.gates, x.y.r.attempts⟩
/-- All preparers have passed their one batch with the last digest `g`. -/
def Passed (g : J.E.Dg) (st : J.State) : Prop :=
  ∀ j ∈ J.preparers x.y, ∃ B, (st.party j).books = [B] ∧ ∃ o ∈ B.out, o.digest = g
/-- The first `k` attempts give output at each party that has passed. -/
def AllGive (k : ℕ) (st : J.State) : Prop := ∀ j, ∀ B ∈ (st.party j).books, ∀ o ∈ B.out, ∀ i < k, J.gives B.x o.shown .low i
/-- The books hold one input, which names the order of the session, and only preparers have a book. -/
def OneInput (st : J.State) : Prop := ∃ name, J.order name = some x.y ∧ ∀ j, (j ∉ J.preparers x.y → (st.party j).books = []) ∧
  ∀ B ∈ (st.party j).books, B.x = name ∧ B.req = batchOf x
/-- The memories after the batch. -/
structure Prepared (st : J.State) : Prop where
  one : OneInput x st
  idle : ∀ j, (st.party j).mind.runs = [] ∧ (st.party j).sights = []
  approves : ∀ j ∈ x.S, x.msg ∈ (st.party j).mind.approves
  ready : ∀ j B, (st.party j).books = [B] → ∀ o ∈ B.out,
    (∀ i < x.y.r.attempts.length, J.gives B.x o.shown .low i → (st.party j).mind.ready (0, i) = true) ∧
    ∀ i < x.y.r.gates, (st.party j).mind.hold .gate (0, i) = .free
/-- The output, the pairs that were given and the signed messages. -/
def result (H : Bytes → Out) (C : Finset G.H) (a : Rho × Mat) (s : Pair) (o : Option Sig) (st : J.State) : Completes.Outcome :=
  (o, {y | st.Given H C a s y.1 y.2}, {m | st.Signed C m})
variable {x} {C : Finset G.H} {k : ℕ}
theorem _root_.ExactSeeds.Joined.Setup.Session.Fits.lays (F : x.Fits C k) : x.Lays C k :=
  ⟨F.parse, F.read, F.unpacked, F.honest, F.sets, F.attempts⟩
theorem _root_.ExactSeeds.Joined.Setup.Session.Lays.length (F : x.Lays C k) : x.y.r.attempts.length = k := by
  rw [F.attempts.1]; simp
/-- A run on all attempts and gates is a run on a part. -/
theorem _root_.ExactSeeds.Joined.Setup.Session.Fits.takes (F : x.Fits C k) :
    x.Takes C k x.y.r.attempts.length x.y.r.gates :=
  ⟨F.lays, by have := F.sizes; have := F.lays.length; omega⟩
end One

variable {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (H : Bytes → Out)
  (C : Finset G.H) (cap : ℕ) (a : Rho × Mat) (s : Pair)
/-- The data of the game over the ideal engine. -/
abbrev scene : Scene := ⟨H, Γ, rule J h, C, cap, a, s⟩
variable {a} (x : (J a.2).Session)
/-- The state of the ideal game after the batch. -/
structure Drawn (st : Protocol.State Γ.N (Held (rule J h))) : Prop where
  batches : st.batches = [] ∨ ∃ going spoiled passed, st.batches = [⟨batchOf x, going, spoiled, passed⟩]
  values : ∀ T ∈ st.batches, T.going = true → (∀ i < x.y.r.attempts.length, st.owner (0, i) = some (0, i)) ∧
    ∃ named kp f m ω ζ, st.values = laid (scene J h H C cap a s) (batchOf x) 0 named (Held.empty _) kp f m ω ζ
  rest : st.errors = (fun _ _ => none) ∧ st.settled = (fun _ => none) ∧ st.signed = [] ∧ st.given = []
variable {J h} in
/-- The batch went on and was not spoiled. Then the worth is `V` of the values if the first `k` attempts give output, and else `V₀`. -/
def worth (k : ℕ) (V : Held (rule J h) → ℝ≥0∞) (V₀ : ℝ≥0∞) (v : Right J h a) : ℝ≥0∞ :=
  ⨆ (rid) (B ∈ v.1.inner.desk.state.1.records rid) (y ∈ v.1.inner.desk.state.2 rid) (_ : ¬ B.spoiled)
    (_ : ∃ T ∈ v.2.1.2.batches, T.going = true), if ∀ i < k, y.2 .low i then V v.2.1.2.values else V₀

/-! ## The steps -/

/-- On the real engine all preparers pass, but for the chance that a coin meets a node. -/
def RealPasses : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
    (x : J.Session) (k na ng k' : ℕ), J.Fits a.2 C k' → G.Fits C k' → x.Lays C k →
  mean ((real J.X).law (play H C a s (both x H (a, image a.2 s) na ng))) (fun r => ind (¬ Passed x r.1.1 r.2)) ≤
    (Prep.Design.program x.y).nodeChance
/-- Uniform openings decide which attempts give output, and the values are drawn afterwards. -/
def PageLaw : Prop := ForAll fun {Γ _} J h H E C cap a s hid => ∀ (x : (J a.2).Session) (n k : ℕ), x.Lays C n →
  (∀ r ∈ (lawWith (right J h H E C cap a s hid) x.prepare (Right.start J h a)).support, Drawn J h H C cap s x r.2.2.1.2) ∧
  ∀ (V : Held (rule J h) → ℝ≥0∞) (V₀ V₁ : ℝ≥0∞), (∀ z (named : ℕ → Vec 6 ℤ), (∀ g p, 0 ≤ named g p ∧ named g p ≤ Γ.f * 1023) →
    mean (law ((scene J h H C cap a s).vals.go 0 (batchOf x) z named (Held.empty _))) V ≤ V₁) →
    mean (lawWith (right J h H E C cap a s hid) x.prepare (Right.start J h a)) (fun r => worth k V V₀ r.2) ≤
      mean (Batch.openings (J a.2).D.batch x.y.r) fun o => if ∀ i < k, o.Gives (J a.2).D.batch 0 x.y.r .low i then V₁ else V₀
/-- If the attempts of the run give output, it gives what the values fix, but for the chance that a coin meets a node. -/
def RunGood : Prop := ForAll fun {_ G} J h H _ C cap a s hid => ∀ (x : (J a.2).Session) (k na ng : ℕ) (g) (u : Left J h a)
  (v : Right J h a), x.Takes C k na ng → Rel H C s u v → Prepared x u.1 → (u.2.1 = fun _ => none) → Passed x g u.1 → AllGive na u.1 →
  Drawn J h H C cap s x v.2.1.2 →
  mean (lawWith (left J h H C a s hid) (x.runPart H (a, image a.2 s) na ng g) u) (fun r => ind (¬ Bad C cap r.2 ∧
    result H C a s r.1 r.2.1 ≠ Shares.Proof.signedOnly x.msg (output (E := scene J h H C cap a s) (x.part na ng) v.2.1.2.values))) ≤
    na * .ofReal G.nodeChance
end ExactSeeds.Joined.Proof
