import ExactSeeds.SlotSpecified.Statement.Signs
import ExactSeeds.SlotSpecified.Proof.Keyed
import ExactSeeds.SlotSpecified.Witness.WinsRun
/-! # A signature in the game on the engine as specified: the steps -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Real Has real)
open SeedEngine.Specified (Lots Sizes salted above)
open SeedEngine.Specified.Witness (untilVerdict)
open SeedEngine.Setup.Setting (Serves Look)
open SeedEngine.Setup.Proof.Feed (value)
open Joined.Proof.Keys (truePoints)
open Joined.Proof.Whole (kidOf)
open Specified.Proof (Handed Tally)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} (H : Bytes → Out) {α : Type}

/-! ## Under the key -/

section Under
variable {A : Mat}
/-- A call for one key, as calls under a key. -/
def raise (β : G.H → (Z.Y A).Beside) : (c : (S.J A).Calls) → Prog (Under Z A) Under.Ans ((S.J A).Answers c)
  | .inl (.inl z) => ((Z.Y A).expand z).via fun w => call (R := Under.Ans) (.hash w)
  | .inl (.inr z) => call (R := Under.Ans) (.oracle z)
  | .inr (.draw i) => call (R := Under.Ans) (.draw i (β i))
  | .inr x => call (R := Under.Ans) (.ask x)
/-- One batch and one run, in these calls. -/
def raised (β : G.H → (Z.Y A).Beside) (x : (S.J A).Session) (pk : Online.Key) : Prog (Under Z A) Under.Ans (Bytes × Sig) :=
  (fun o => (x.msg, o.getD ⟨[], 0, 0⟩)) <$> (x.sign H pk).via (raise β)
/-- Each call comes with named answers and points. -/
def handed (told : Proof.Told Z A) (y : G.H → G.Wires) (p : Prog (Under Z A) Under.Ans α) : Prog (Handed Z A) Handed.Ans α :=
  p.via fun x => call (R := Handed.Ans) (told, y, x)
/-- The program behind the code that hands calls on. -/
def typed (ω : Lots (Z.Y A)) (g : (Z.low A).long.Streams) (D : Prog (Handed Z A) Handed.Ans α) : (S.J A).Caller α :=
  Prod.fst <$> D.serve (fun c v => handOn ω g c.1 c.2.1 c.2.2 v) (notes₀ _ ω.2, fun _ => [])
end Under
/-- The message is signed, the pair is given, and the verifier accepts it. -/
def Done (kid : S.Kid) (key : G.H → G.Wires) (o : Bytes × Sig) (st : kid.J.State) : Prop :=
  st.Signed ∅ o.1 ∧ st.GivenOn H ∅ kid.pk key o.1 o.2 ∧
    accepts (LowerBounds.Exact.fixedHash H) 55 (.of kid.pk.1 kid.pk.2) o.1 o.2 = pure True
/-- The same in the game for one ideal key. -/
def DoneAlone {J : Setup Γ G} (a : Rho × Mat) (s : Pair) (o : Bytes × Sig) (st : J.State) : Prop :=
  st.Signed ∅ o.1 ∧ st.Given H ∅ a s o.1 o.2 ∧ accepts (LowerBounds.Exact.fixedHash H) 55 (.of a (image a.2 s)) o.1 o.2 = pure True
/-- The chance of a failure on the answers r under the key. -/
def storeFails (kid : S.Kid) (r : Proof.Told Z (mat kid)) (key : G.H → G.Wires) (p : Prog (Under Z (mat kid)) Under.Ans (Bytes × Sig)) : ℝ≥0∞ :=
  mean (LowerBounds.Exact.law (p.serve (fun x w => onStore Z H ∅ kid (fun _ l => pure (r l)) key x w) (Store.start Z kid)))
    fun z => ind ¬ Done H kid key z.1 z.2.1.1
/-- The same on uniform hidden answers, with true points. -/
def cellFails (rho : Rho) (s : Pair) (D : Prog (Handed Z (S.K.expandA rho)) Handed.Ans (Bytes × Sig)) : ℝ≥0∞ :=
  mean (unif (Proof.Told Z (S.K.expandA rho))) fun r =>
    mean (lawWith (Specified.Proof.Keyed.eager H ∅ s) D ((Store.start Z (kidOf S rho s), r, none), 0)) fun z =>
      ind ¬ Done H (kidOf S rho s) (truePoints (S.J (S.K.expandA rho)) (S.K.expandA rho) s z.2.2) z.1 z.2.1.1.1.1
/-- The same in the game for one ideal key. -/
def typedFails {J : Setup Γ G} (a : Rho × Mat) (s : Pair) (B : J.Caller (Bytes × Sig)) : ℝ≥0∞ :=
  mean ((real J.X).law (Setup.play H ∅ a s B)) fun r => ind ¬ DoneAlone H a s r.1 r.2

/-! ## Key generation -/

/-- The parties of key generation on the answers v. -/
def stepOn (v : Z.top.short.Streams) (z : S.E.H → Z.Y₀.Beside) : (c : S.E.Call) → S.E.Real → Z.Y₀.Code (c.Ans × S.E.Real)
  | .fix _, x => pure ((), x)
  | .draw i, x => salted call i (z i) x
  | .hash h, x => (·, x) <$> Z.Y₀.expand h
  | c, x => SeedEngine.Specified.step S.X (filling Z.fill₀) Z.top call (fun _ l => pure (v l)) c x
variable (p : S.E.Plan) (wrap : S.E.H → ℕ → S.E.Msg → S.E.Str)
/-- The name of the key, and what the parties have stored, after key generation. -/
def madeLaw (v : Z.top.short.Streams) (z : S.E.H → Z.Y₀.Beside) : PMF (S.Kid × S.Memory) :=
  let t₀ : S.E.Table := Classical.arbitrary _
  (lawWith (under (ro Z.Y₀.law) (stepOn v z))
    ((untilVerdict S.X p wrap).serve (copied ∅) (copy₀ S, ⟨0, fun _ => [], fun _ _ => none⟩))
    ({ Real.first t₀ with known := some fun _ => t₀ }, fun _ => none)).map fun r => (keyOf p r.1.2.1 r.1.1.2.1, r.1.2.2)
/-- All parties have stored true points of one short key. -/
def Gave (a : S.Kid × S.Memory) : Prop := ∃ (s : Pair) (named : G.H → G.Wires), size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧
  a.1.2.2 = image (mat a.1) s ∧ ∀ i, a.2.keys i a.1 = some (truePoints a.1.J (mat a.1) s named i)
/-- An answer for a call that is not taken. -/
def spare {A : Mat} : (x : Under Z A) → x.Ans
  | .hash z => ((Z.Y A).law z).support_nonempty.some
  | .oracle z => (G.uniform z).support_nonempty.some
  | .draw .. | .ask _ => .refused
  | .clock .. => none
variable {P : SeedEngine.Setup.Setting} {B β σ : Type} {RB : B → Type}
/-- The coordinator: the set-up, the admissions, key generation, and the program K under the key. -/
def leads (z : S.E.H → Z.Y₀.Beside) (pre : Prog B RB β) (run : S.E.H → P.Id)
    (K : (kid : S.Kid) → Prog (Under Z (mat kid)) Under.Ans (Bytes × Sig)) : Attacker Z P RB := do
  let _ ← pre.via fun c => call (R := Act.Ans RB) (.setup (.inl c))
  admits run (univ \ S.E.corrupt).toList
  let y ← ((untilVerdict S.X p wrap).serve Joined.Witness.Keygen.mirror (copy₀ S)).via (lift fun j _ => z j)
  let kid := keyOf p y.2 y.1.2.1
  (kid, ·) <$> (K kid).via fun x => (·.getD (spare x)) <$> call (R := Act.Ans RB) (.under kid x)
/-- The set-up stands still, all holders have stored under one name, and each reads the answers v under its keys. -/
def Holds (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (v : Z.top.short.Streams) (run : S.E.H → P.Id)
    (h : (c : B ⊕ P.Look) → σ → PMF (Two RB Look.Ans c × σ)) (u : σ) : Prop :=
  ∃ (look : (c : P.Look) → c.Ans) (n : P.Dg), (∀ c, h (.inr c) u = .pure (look c, u)) ∧
    (∀ j, ∃ a, look (.result (run j)) = some a ∧ a.party = T.same j ∧ T.fits a.terms ∧ a.name = n) ∧
    ∀ j l, Has j (Z.top.short.keyOf l) → value T F look j (run j) l = v l
/-- The answers under a key. -/
def part (v : Z.top.short.Streams) (kid : S.Kid) : Proof.Told Z (mat kid) := fun l =>
  (v (.inr (Z.lift _ ((Z.low _).short.keyOf l), ⟨kid, l⟩))).2

/-! ## The steps -/

/-- From the world under a key to the game for one ideal key. -/
def ToTyped : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (H : Bytes → Out) (z : Sizes) (rho : Rho) (s : Pair)
  (D : Prog (Handed Z (S.K.expandA rho)) Handed.Ans (Bytes × Sig)) n c, Z.Fits S.K.expandA ∅ z → Tally D n c →
  let A := S.K.expandA rho
  cellFails H rho s D ≤ mean (unif (Lots (Z.Y A) × (Z.low A).long.Streams)) (fun x => typedFails H (rho, A) s (typed x.1 x.2 D)) +
    .ofReal (reading Z A z n c)
/-- Behind the code that hands calls on, the session plays as it does alone. -/
def AsSession : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (H : Bytes → Out) (rho : Rho) (s : Pair) (k k' : ℕ)
  (x : (S.J (S.K.expandA rho)).Session) β told y ω g, let A := S.K.expandA rho
  (S.J A).Fits A ∅ k' → x.Fits ∅ k → (∀ Q Q', (Z.low A).read Q = (Z.low A).read Q') →
  (∀ Q j r sent e m, (S.J A).X.read Q r e = some m → (∀ w, Q.when w = r → Q.owner w = some j → m w = sent w) → Z.fill A Q j r sent e = e) →
  ∃ t u, typedFails H (rho, A) s (typed (Z := Z) ω g (handed told y (raised H β x ((rho, A), image A s)))) ≤
    .ofReal (1 - Setup.Session.delivers { x with table := t, streams := u, key := y } H ∅ (rho, A) s)
/-- On uniform answers, the world under a stored key is that world. -/
def ToCell : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (H : Bytes → Out) (rid : S.E.Dg) (rho : Rho) (s : Pair)
  (named : G.H → G.Wires) (p : Prog (Under Z (S.K.expandA rho)) Under.Ans (Bytes × Sig)), let A := S.K.expandA rho
  mean (unif (Proof.Told Z A)) (fun r => storeFails H (rid, rho, image A s) r (truePoints (S.J A) A s named) p) ≤
    mean (unif (Proof.Told Z A)) fun told => cellFails H rho s (handed told named p)
/-- Key generation passes and gives true points, but for a node or a short stream. -/
def Makes : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (p : S.E.Plan) wrap t η (k : ℕ)
  (v : Z.top.short.Streams) z, Ready Z p wrap t η → S.Fits S.K.expandA ∅ k → Steady (D := Unit) (fun _ _ => v) p.prog t →
  (∃ r x, p.prog.out r x ≠ none) →
  mean (madeLaw p wrap v z) (fun a => ind ¬ Gave a) ≤ (2 * p.calls : ℕ) * (p.prog.nodeChance + .ofReal η)
/-- The run splits into its two phases. -/
def Splits : Prop := ∀ (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (H : Bytes → Out) (P : SeedEngine.Setup.Setting)
  (B β σ : Type) (RB : B → Type) (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (v : Z.top.short.Streams) (p : S.E.Plan) wrap z
  (pre : Prog B RB β) (run : S.E.H → P.Id) (K : (kid : S.Kid) → Prog (Under Z (mat kid)) Under.Ans (Bytes × Sig)) (msg : Bytes)
  (h : (c : B ⊕ P.Look) → σ → PMF (Two RB Look.Ans c × σ)) (u₀ : σ) (sz : Sizes), Z.Fits S.K.expandA ∅ sz →
  (∀ s l, p.lasting s l = none) → (∀ kid, Leaves (fun o => o.1 = msg) (K kid)) →
  (∀ r ∈ (lawWith h (pre.via fun c => .ask (.inl c) .ret) u₀).support, Holds T F v run h r.2) →
  mean (lawWith h (above T S.X (filling Z.fill₀) F (tested H ∅ (Answered H ∅ msg) (leads p wrap z pre run K))) u₀) (fun r => ind ¬ r.1) ≤
    mean (madeLaw p wrap v z) fun a => if Gave a then (if Odd H a.1 msg then 0 else
      storeFails H a.1 (part v a.1) (fun i => (a.2.keys i a.1).getD 0) (K a.1)) else 1
end ExactSeeds.SlotBatch.Joined.Specified.Witness.Signing
