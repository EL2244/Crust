import Graupel.Adaptive.Keygen.Statement.Claim
import Graupel.Keygen.Whole.Proof.Plan
/-! # Key generation under adaptive corruption: the steps for the game with one party

All draws are made first. A run then depends on the sum w of all shares, on the stored keys and on the first state of h. The
steps are those of the static proof, whose laws, stand-ins and checks serve as they are. -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Held Names Draw Point View Reply Stream Coin Made Lead Others Public Tuple Ideal Kit layout handed
  Next rowGap uploaded standing Fine chosenKeys chosenKit Free tuple seeds)
open Graupel.Keygen.Checks (P' Upload)
open Graupel.Release (Entry)
open scoped ENNReal

/-! ## A run on fixed draws -/
abbrev Answers := Tab Ask.Ans
abbrev dist : (z : Ask) → PMF z.Ans := laws Query.law Stream.dist
/-- The answers that the code on views reads. -/
def part (t : Answers) : Graupel.Keygen.Whole.Answers | .inl z => t (.inl (.inl z)) | .inr z => t (.inr z)
variable (T N : ℕ) (h : Party) {E : Evaluator} (F : Primitives E) (c : Count)
/-- The named shares, the state of h with no shares in it, the state of signing and the record. -/
abbrev Stage := Option Names × Solo × Config (scheme F T N) × List Entry
def Solo.holding (s : Solo) (σ : Option Names) (w : Held) : Solo := { s with held := handed N (others N h) (σ.getD 0) w h }
def fixed (w : Held) (K : Party × Party → Key) : (x : Solo.Call T N F ⊕ Names) → Stage T N F →
    Code (Tamper.Named (Solo.Call.Ans T N F) Names x × Stage T N F)
  | .inr σ, (n, s, u) => pure ((), if n.isSome then (n, s, u) else (some σ, { s with round := 22 }, u))
  | .inl x, (n, s, u) => (fun r => (r.1, n, { r.2.1 with held := 0 }, r.2.2)) <$> Solo.answer T N h F K x (s.holding N h n w, u)
def first : Config (scheme F T N) := ⟨⟨View.start.table, []⟩, blank T N, ()⟩
variable (B : (solo T N h F c).Adversary)
/-- Whether B wins, and the last state of h with the shares in it. -/
def program (w : Held) (K : Party × Party → Key) (s : Solo) : Code (Prop × Solo) := do
  let r ← (B ()).serve (fixed T N h F w K) (none, s, first T N F, [])
  pure (← (solo T N h F c).last r.1 (K, r.2.2), r.2.2.1.holding N h r.2.1 w)
def outcome (t : Answers) (L : Lead) (ω : Fin 4 → Coin) (R : Others) (y : Party → Point) : PMF (Prop × Solo) :=
  (lawWith (ro dist) (program T N h F c B (L.whole ω R) R.keys (.start L.draw (R.streams h) y)) t).map Prod.fst
/-- The mean of φ over all draws and the real run. -/
def overall (φ : Made → Draw → (Fin 4 → Coin) → Others → Prop × Solo → ℝ≥0∞) : ℝ≥0∞ :=
  mean Made.law fun κ => mean Draw.law fun f => mean (unif (Fin 4 → Coin)) fun ω => mean Others.law fun R =>
    mean (outcome T N h F c B (fun _ => none) (Keygen.Whole.real κ f) ω R 0) (φ κ f ω R)

/-! ## The order of a run -/
/-- What holds at each state of a run, where s holds the shares. -/
structure Orderly (s : Solo) (t : Answers) : Prop where
  range : ∀ ι v, s.sent ι = some v → 23 ≤ ι ∧ ι ≤ 31 ∧ (s.round = 0 ∨ ι ≤ s.round)
  now : 23 ≤ s.round → s.round ≤ 31 ∧ (s.sent s.round).isSome
  first : ∀ v, s.sent 23 = some v → v = .start
  next : ∀ ι v', 23 ≤ ι → s.sent (ι + 1) = some v' → ∃ v, s.sent ι = some v ∧ Next (part t) ι v v' ∧ s.Passes T v' ι
  changed : s.changed → s.round = 31 ∧ s.view.check s.held + (s.view.commits h + ∑ j with j.val < N ∧ j ≠ h, s.view.commits j) = 0
/-- The view on which h sent in round ι. -/
def Solo.at (s : Solo) (ι : ℕ) : View := (s.sent ι).getD .start
/-- What holds once h has sent in round 31, on the view v of that round. -/
structure Settled (s : Solo) (t : Answers) (v : View) : Prop where
  all : ∀ ι, 23 ≤ ι → ι ≤ 31 → (s.sent ι).isSome
  kept : ∀ ι, ι ≤ 31 → let u := s.at ι; (24 ≤ ι → u.came = v.came ∧ u.coin 0 = v.coin 0) ∧ (25 ≤ ι → u.table = v.table) ∧
    (26 ≤ ι → u.coin 1 = v.coin 1 ∧ u.bits = v.bits) ∧ (27 ≤ ι → u.shown = v.shown) ∧
    (28 ≤ ι → u.coin 2 = v.coin 2 ∧ u.weights = v.weights) ∧ (29 ≤ ι → u.forms = v.forms) ∧
    (30 ≤ ι → u.coin = v.coin ∧ u.factors = v.factors)
  seeds : v.table.ρ = (v.coin 0).bytes 10 ∧ v.table.seed = (v.coin 0).bytes 12
  answers : part t (.inl (.expandA v.table.ρ)) = some v.table.A ∧ part t (.inl (.halvesSk v.table.seed)) = some v.table.halvesSk ∧
    part t (.inl (.halvesOk v.table.seed)) = some v.table.halvesOk ∧ t (.inr (.projection (v.coin 1))) = some v.bits ∧
    t (.inr (.claims (v.coin 2))) = some v.weights ∧ t (.inr (.forms (v.coin 3))) = some v.factors
  tests : (∀ b, v.forms (.bit b) = 1) ∧ v.K1 T ∧ v.K2 T ∧ v.K3 T ∧ v.K4 T
def Fit (T N : ℕ) (h : Party) : Prop := 2 ≤ T ∧ T ≤ N ∧ N ≤ 128 ∧ h.val < T
/-- The order of a stage: h waits until the shares are named, h never falls, and fewer than T parties do. -/
structure Good (w : Held) (u : Stage T N F × Answers) : Prop where
  order : Orderly T N h (u.1.2.1.holding N h u.1.1 w) u.2
  waits : u.1.1 = none → u.1.2.1.round = 21
  empty : u.1.2.1.held = 0
  few : h ∉ fallen T N F u.1.2.2.1 ∧ #(fallen T N F u.1.2.2.1) < T
/-- The state u' keeps what the state u has fixed. -/
structure Later (u u' : Stage T N F × Answers) : Prop where
  names : ∀ σ, u.1.1 = some σ → u'.1.1 = some σ
  sent : ∀ ι v, u.1.2.1.sent ι = some v → u'.1.2.1.sent ι = some v
  table : ∀ z a, u.2 z = some a → u'.2 z = some a
  changed : u.1.2.1.changed → u'.1.2.1.changed
  fallen : fallen T N F u.1.2.2.1 ⊆ fallen T N F u'.1.2.2.1
  draws : u'.1.2.1.draw = u.1.2.1.draw ∧ u'.1.2.1.lift = u.1.2.1.lift
abbrev served (w : Held) (K : Party × Party → Key) := under (ro dist) (fixed T N h F w K)
/-- The order holds at the start and after each answer, and it gives Settled. -/
def Orders : Prop := ∀ T N h (E : Evaluator) (F : Primitives E), Fit T N h →
  (∀ w f x y t, Good T N h F w ((none, .start f x y, first T N F, []), t)) ∧
  (∀ w K x u, Good T N h F w u → ∀ r ∈ (served T N h F w K x u).support, Good T N h F w r.2 ∧ Later T N F u r.2) ∧
  ∀ s t, Orderly T N h s t → s.round = 31 → Settled T s t s.view

/-! ## Events at the change -/
section
variable (L : Lead) (ω : Fin 4 → Coin) (R : Others) (s : Solo)
/-- The upload of Graupel.Keygen.Checks on the view v, with no claim on shares. -/
def upload (v : View) : Upload layout := uploaded T N univ L ω R (L.start N univ R) v
def FalseRow : Prop := s.changed ∧ (rowGap L ω R s.view ≠ 0 ∨ s.view.coin ≠ ω)
def FalseForm : Prop := s.changed ∧ s.view.coin = ω ∧ rowGap L ω R s.view = 0 ∧ ∃ f, Keygen.Whole.gap L ω R s.view f ≠ 0
def TrueForms : Prop := s.changed ∧ s.view.coin = ω ∧ ∀ f, Keygen.Whole.gap L ω R s.view f = 0
def FalseItem : Prop := let U := upload T N L ω R s.view; TrueForms L ω R s ∧ U.Sized ∧ U.False T
end

/-! ## The run on stand-ins -/
/-- The table of the oracles with the three answers on the first coin, and with all six answers. -/
def opened (P : Public) : Answers :=
  update (update (update (fun _ => none) (.inl (.inl (.expandA P.table.ρ))) (some P.A)) (.inl (.inl (.halvesSk P.table.seed)))
    (some P.halves.1)) (.inl (.inl (.halvesOk P.table.seed))) (some P.halves.2)
def planted (P : Public) : Answers :=
  update (update (update (opened P) (.inr (.projection (P.coin 1))) (some P.bits)) (.inr (.claims (P.coin 2))) (some P.weights))
    (.inr (.forms (P.coin 3))) (some P.factors)
/-- The shares of the dealer. -/
def sharing (ok : Coefficients) : PMF (Party → RQ) := (unif (Fin (T - 1) → RQ)).map fun a i =>
  ringElement ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k
/-- The chance of a win on stand-ins with a fine table and true coins. -/
def worth (P : Public) (κ : Made) (X : Tuple) : ℝ≥0∞ := mean Others.law fun R => mean (sharing T κ.ok) fun x =>
  mean (outcome T N h F c B (planted P) (standing P κ X) P.coin R (unlisted P ∘ x)) fun r =>
    ind (r.1 ∧ Fine P κ X R r.2.view ∧ r.2.view.coin = P.coin)

/-! ## The ideal game -/
/-- The states that the dealer hands out, for the table t, the handle d, the shares x and the keys K. -/
def dealt (t : Table) (d : Digest) (x : Party → RQ) (K : Party × Party → Key) : Config (scheme F T N) :=
  ⟨⟨t, []⟩, fun i => holding ⟨i, T, N, t, d, x i, fun j => K (min i j, max i j)⟩, ()⟩
def verdict (f : Forgery types) (u : After.Play F T N) : Prog Query Query.Ans Prop :=
  (fun forged => u.changed ∧ Tamper.Short u.κ ∧ forged) <$> (model F T N).forged 4 (c.new T N F u.record) f u.g
/-- The game after the ideal key generation, with ρ and the table's seed from one coin. -/
def tied (A : After.Adversary After.ideal F T N) : ℝ := (Env.random Query.law).Pr do
  let κ ← (IdealKeygen.tiedKeys seeds).via fun z => call (R := Query.Ans) (.inl z)
  let x ← sample (sharing T κ.ok); let K ← sample (unif (Party × Party → Key))
  let r ← (A (After.fill 0 κ.table, fun _ => none)).serve (After.answer After.ideal F T N Tamper.Release.Answered)
    ⟨false, false, κ, dealt T N F κ.table (F.hash (.sharing κ.table.toPublished T N)) x K, []⟩
  verdict T N F c r.1 r.2
/-- The ideal game answers the reduction's calls, and the private streams go to the table. -/
def below : (x : After.Call After.ideal F T N ⊕ Stream) → After.Play F T N →
    Code (Two (After.Reply After.ideal F T N) Stream.Ans x × After.Play F T N)
  | .inl x, u => onQuery (After.answer After.ideal F T N Tamper.Release.Answered x u)
  | .inr z, u => (·, u) <$> call (Sum.inr z)
/-- The chance of a win from the state after the choice. The dealer's first table t and handle d are any. -/
def afterChoice (P : Public) (κ : Made) (I : Ideal) (R : Others) (t : Table) (d : Digest) (x : Party → RQ)
    (K : Party × Party → Key) : ℝ≥0∞ := let kit := chosenKit P κ I R
  mean (lawWith (ro dist) (do
    let r ← ((B ()).serve (answering T N h F) ⟨kit, false, .start kit.lead.draw (R.streams h) 0, ∅, 0⟩).serve (below T N F)
      ⟨true, false, chosenKeys P κ I, dealt T N F t d x K, []⟩
    onQuery (verdict T N F c (r.1.2.kept r.1.1) r.2)) (opened P)) fun r => ind r.1

/-! ## The steps -/
/-- One statement for all games with one party. -/
def Each (p : ∀ T N h (E : Evaluator) (F : Primitives E) c, (solo T N h F c).Adversary → Prop) : Prop :=
  ∀ T N h E F c B, Fit T N h → p T N h E F c B
def Front : Prop := Each fun T N h _ F c B =>
  .ofReal ((solo T N h F c).chance N (others N h) B) = overall T N h F c B fun _ _ _ _ r => ind r.1
def Plants : Prop := Each fun T N h _ F c B => ∀ φ, overall T N h F c B φ =
  mean Public.law fun P => mean Made.law fun κ => mean Draw.law fun f => mean Others.law fun R =>
    mean (outcome T N h F c B (planted P) (Keygen.Whole.real κ f) P.coin R 0) (φ κ f P.coin R)
def MacCheck : Prop := Each fun T N h _ F c B =>
  overall T N h F c B (fun κ f ω R r => ind (FalseRow (Keygen.Whole.real κ f) ω R r.2)) ≤ .ofReal (1 / P' ^ 3)
def FormCheck : Prop := Each fun T N h _ F c B => ∀ n, Law.Calls (fun _ => true) (B ()) n →
  overall T N h F c B (fun κ f ω R r => ind (FalseForm (Keygen.Whole.real κ f) ω R r.2)) ≤ .ofReal (1 / P' ^ 3 + n / P' ^ 12)
/-- On true forms the tests of h give those of Graupel.Keygen.Checks, and the bits are 1. -/
def Tested : Prop := ∀ T N L ω R s t v, 1 ≤ T → Settled T s t v → (∀ f, Keygen.Whole.gap L ω R v f = 0) →
  L.bit = 1 ∧ Graupel.Keygen.Checks.Passes T (upload T N L ω R v) (fun _ => v.shown) (v.bits, v.weights) ∧
  (Keygen.Whole.Bounded L.value → (upload T N L ω R v).Sized)
def ItemCheck : Prop := Each fun T N h _ F c B => ∀ n, Law.Calls (fun _ => true) (B ()) n →
  overall T N h F c B (fun κ f ω R r => ind (FalseItem T N (Keygen.Whole.real κ f) ω R r.2)) ≤
    .ofReal (2 ^ (-136.26 : ℝ) + 2 ^ (-133.88 : ℝ) + 2 * n / P' ^ 12)
/-- A true upload gives a fine table. -/
def Facts : Prop := ∀ T N (P : Public) (κ : Made) f R (v : View), 2 ≤ T → T ≤ 128 → Keygen.Whole.Bounded κ.value → Free κ.value (tuple P κ.value f) →
  v.table = { P.table with t := v.table.t, bodiesSk := v.table.bodiesSk, bodiesOk := v.table.bodiesOk } →
  ¬ (upload T N (Keygen.Whole.real κ f) P.coin R v).False T → Fine P κ (tuple P κ.value f) R v
/-- While the returned coins are true, the run on stand-ins with a dealer's shares behind the points mirrors the real run. -/
def Mirrors : Prop := Each fun T N h _ F c B => ∀ (P : Public) (κ : Made) f (G : Others → View → Prop), κ.bit = 1 →
  (∀ R y, G { R with streams := y } = G R) →
  (mean Others.law fun R => mean (outcome T N h F c B (planted P) (Keygen.Whole.real κ f) P.coin R 0)
      fun r => ind (r.1 ∧ r.2.view.coin = P.coin ∧ G R r.2.view)) ≤
    mean Others.law fun R => mean (sharing T κ.ok) fun x =>
      mean (outcome T N h F c B (planted P) (standing P κ (tuple P κ.value f)) P.coin R (unlisted P ∘ x)) fun r => ind (r.1 ∧ G R r.2.view)
/-- The ideal draw of Γ lies within 50 of its centre. -/
def Tight (I : Ideal) (x : Graupel.Keygen.Whole.Place → ℤ) : Prop :=
  ∑ k, (I.gamma k - (Graupel.Keygen.Whole.bar x k + I.prepared.centre k)) ^ 2 ≤ 50 ^ 2
def IdealRun : Prop := Each fun T N h _ F c B => ∀ P κ (I : Ideal) t d,
  (∀ k, |I.prepared.centre k| ≤ 1 / 2) → Tight I κ.value → worth T N h F c B P κ I.tuple ≤
    mean Others.law fun R => mean (sharing T κ.ok) fun x => mean (unif (Party × Party → Key)) fun K =>
      afterChoice T N h F c B P κ I R t d x K
def IdealStart : Prop := Each fun T N h _ F c B => ∀ φ : Public → Made → Ideal → ℝ≥0∞,
  (∀ P κ, ∀ I ∈ (Graupel.Keygen.Whole.ideal P κ.value).support, ∀ t d, φ P κ I ≤ mean Others.law fun R =>
    mean (sharing T κ.ok) fun x => mean (unif (Party × Party → Key)) fun K => afterChoice T N h F c B P κ I R t d x K) →
  (mean Public.law fun P => mean Made.law fun κ => ind (KeyTest κ.s) * mean (Graupel.Keygen.Whole.ideal P κ.value) (φ P κ)) ≤
    .ofReal ((1 + 2 ^ (-182 : ℝ)) * tied T N F c ((toIdeal T N h F).run B))
/-- For an evaluator that does not read the table's seed, the seeds may be drawn apart. -/
def Reseeds : Prop := ∀ T N (E : Evaluator) (F : Primitives E) c (A : After.Adversary After.ideal F T N), IdealKeygen.Blind E →
  tied T N F c A = after T N F c (reseeded T N F A)
/-- The calls of the layer that plays all parties but h. -/
def GuessCalls : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Adversary T N loads D F c) qH M h,
  Counted T N loads D F c A qH M → Law.Calls (fun _ => true) (guess T N h F loads D A ()) (qH + 6 * M)
end Graupel.Adaptive.Keygen
