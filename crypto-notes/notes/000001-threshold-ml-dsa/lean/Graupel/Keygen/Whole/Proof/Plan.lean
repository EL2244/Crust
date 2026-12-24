import Graupel.Keygen.Whole.Statement.Claim
import Graupel.Keygen.Whole.Proof.Laws.Plan
import Common.Tools.OracleTable
/-! # Key generation: the runs (Games 4 and 5, and the reduction)

All draws are made first. A run then depends on the sum w of all shares, on the first state and on a value that is added
to each stored share. -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Common.Threshold
open Checks (P' Upload primeQ)
open Moulin (Fp)
open Graupel.Release (Entry)
open Tamper (away Short)
open scoped ENNReal

/-! ## A run on fixed draws -/
abbrev Answers := Tab (Two Oracle.Ans Stream.Ans)
def dist : (z : Oracle ⊕ Stream) → PMF (Two Oracle.Ans Stream.Ans z) | .inl z => z.dist | .inr z => z.dist
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
/-- The named shares, the state of key generation with no shares in it, the state of signing and the record. -/
abbrev Stage := Option Names × Run × Config (scheme F T N) × List Entry
def Run.holding (s : Run) (σ : Option Names) (w : Held) : Run := { s with held := handed N C (σ.getD 0) w }
def fixed (w : Held) (lift : Party → RQ) : (x : Call T N F ⊕ Names) → Stage T N F →
    Code (Tamper.Named (Call.Ans T N F) Names x × Stage T N F)
  | .inr σ, (n, s, g) => pure ((), if n.isSome then (n, s, g) else (some σ, { s with round := fun _ => 22 }, g))
  | .inl (.inr (.inr (i, r))), (n, s, g, l) => if i ∉ honest N C then pure (none, n, s, g, l) else
      (fun y => (y.1.bind Sum.getLeft?, n, { y.2 with held := 0 },
        (y.1.bind Sum.getRight?).elim g fun p => ⟨{ g.log with pub := p.table },
          update g.state i ⟨{ p with share := p.share + lift i }, fun _ => .idle, fun _ => none⟩, ()⟩, l)) <$>
        (s.holding N C n w).step T N C loads i r
  | .inl x, (n, u) => (fun r => (r.1, n, r.2)) <$> (host T N C loads F).answer x u
def firstConfig : Config (scheme F T N) :=
  ⟨⟨View.start.table, C.toList.map .corrupt⟩, fun i => ⟨⟨i, T, N, View.start.table, 0, 0, 0⟩, fun _ => .idle, fun _ => none⟩, ()⟩
variable (A : Adversary T N C loads F)
/-- Whether A wins, and the last state with the shares in it. -/
def program (w : Held) (s : Run) (lift : Party → RQ) : Code (Prop × Run) := do
  let r ← (A ()).serve (fixed T N C loads F w lift) (none, s, firstConfig T N C F, [])
  pure (← (host T N C loads F).last r.1 r.2.2, r.2.2.1.holding N C r.2.1 w)
def outcome (t : Answers) (L : Lead) (ω : Fin 4 → Coin) (R : Others) (lift : Party → RQ) : PMF (Prop × Run) :=
  (lawWith (ro dist) (program T N C loads F A (L.whole ω R) (L.start N C R) lift) t).map Prod.fst
def real (κ : Made) (f : Draw) : Lead := ⟨κ.value, κ.bit, f⟩
/-- The mean of φ over all draws and the real run. -/
def overall (φ : Made → Draw → (Fin 4 → Coin) → Others → Prop × Run → ℝ≥0∞) : ℝ≥0∞ :=
  mean Made.law fun κ => mean Draw.law fun f => mean (unif (Fin 4 → Coin)) fun ω => mean Others.law fun R =>
    mean (outcome T N C loads F A (fun _ => none) (real κ f) ω R 0) (φ κ f ω R)

/-! ## The order of a run -/
/-- The program returns a if its calls are answered from the table t. -/
def Reads {α : Type} (t : Answers) : Code α → α → Prop
  | .ret a, b => a = b | .draw .., _ => False | .ask z k, b => ∃ u, t z = some u ∧ Reads t (k u) b
/-- A reply to round ι moves the view from v to v'. -/
def Next (t : Answers) (ι : ℕ) (v v' : View) : Prop := ∃ r p, v.take ι r = some p ∧ Reads t p v'
/-- What holds at each state of a run, where s holds the shares. -/
structure Orderly (s : Run) (t : Answers) : Prop where
  range : ∀ j ι v, s.sent j ι = some v → j ∈ honest N C ∧ 23 ≤ ι ∧ ι ≤ 31 ∧ (s.round j = 0 ∨ ι ≤ s.round j)
  now : ∀ j ∈ honest N C, 23 ≤ s.round j → s.round j ≤ 32 ∧ (s.sent j (min (s.round j) 31)).isSome
  first : ∀ j v, s.sent j 23 = some v → v = .start
  next : ∀ j ι v', 23 ≤ ι → s.sent j (ι + 1) = some v' →
    ∃ v, s.sent j ι = some v ∧ Next t ι v v' ∧ s.Passes T N C loads j v v' ι
  pads : ∀ ι v, (∀ j ∈ honest N C, (s.sent j ι).map (·.padName ι) = some (v.padName ι)) →
    ∑ j ∈ honest N C, s.pads j ι = ∑ j ∈ honest N C, s.share T j v ι
  stored : ∀ j ∈ honest N C, s.round j = 32 → s.stored.isSome ∧ ∃ v, s.sent j 31 = some v ∧ s.Passes T N C loads j v v 31
  someone : s.stored.isSome → ∃ j ∈ honest N C, s.round j = 32
/-- The view on which the honest parties sent in round ι, if they share one. -/
def Run.at (s : Run) (ι : ℕ) : View := (s.sent (lead N C) ι).getD .start
/-- What holds once a party has stored, on the common view v of round 31. -/
structure Settled (s : Run) (t : Answers) (v : View) : Prop where
  common : ∀ ι, 23 ≤ ι → ι ≤ 31 → s.Echo N C ι (s.at N C ι)
  kept : ∀ ι, ι ≤ 31 → let u := s.at N C ι; (24 ≤ ι → u.came = v.came ∧ u.coin 0 = v.coin 0) ∧ (25 ≤ ι → u.table = v.table) ∧
    (26 ≤ ι → u.coin 1 = v.coin 1 ∧ u.bits = v.bits) ∧ (27 ≤ ι → u.shown = v.shown) ∧
    (28 ≤ ι → u.coin 2 = v.coin 2 ∧ u.weights = v.weights) ∧ (29 ≤ ι → u.forms = v.forms) ∧
    (30 ≤ ι → u.coin = v.coin ∧ u.factors = v.factors ∧ u.lists = v.lists)
  seeds : v.table.ρ = (v.coin 0).bytes 10 ∧ v.table.seed = (v.coin 0).bytes 12
  answers : t (.inl (.expandA v.table.ρ)) = some v.table.A ∧ t (.inl (.halvesSk v.table.seed)) = some v.table.halvesSk ∧
    t (.inl (.halvesOk v.table.seed)) = some v.table.halvesOk ∧ t (.inr (.projection (v.coin 1))) = some v.bits ∧
    t (.inr (.claims (v.coin 2))) = some v.weights ∧ t (.inr (.forms (v.coin 3))) = some v.factors
  tests : (∀ b, v.forms (.bit b) = 1) ∧ v.K1 T ∧ v.K2 T ∧ v.K3 T ∧ v.K4 T ∧ v.K5 T N
  lists : ∀ j ∈ honest N C, v.lists j = v.list (s.points T N C j)
  check : ∑ j ∈ honest N C, v.check (s.held j) + ∑ c ∈ C with c.val < N, v.commits c = 0
def Fit (T N : ℕ) (C : Finset Party) : Prop := T ≤ N ∧ N ≤ 128 ∧ #C < T
/-- The order holds at the start and after each answer, and so at the end, and it gives Settled. -/
def Orders : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E), Fit T N C →
  (∀ (L : Lead) R w t, Orderly T N C loads ((L.start N C R).holding N C none w) t) ∧
  (∀ w lift x (u : Stage T N F × Answers), Orderly T N C loads (u.1.2.1.holding N C u.1.1 w) u.2 →
    (u.1.1 = none → ∀ j, u.1.2.1.round j = 21) → ∀ r ∈ (under (ro dist) (fixed T N C loads F w lift) x u).support,
      Orderly T N C loads (r.2.1.2.1.holding N C r.2.1.1 w) r.2.2 ∧ (r.2.1.1 = none → ∀ j, r.2.1.2.1.round j = 21) ∧
      ∀ z a, u.2 z = some a → r.2.2 z = some a) ∧
  (∀ A (L : Lead) ω R lift t, ∀ r ∈ (lawWith (ro dist) (program T N C loads F A (L.whole ω R) (L.start N C R) lift) t).support,
    Orderly T N C loads r.1.2 r.2 ∧ (r.1.1 → r.1.2.stored.isSome) ∧ (∀ z a, t z = some a → r.2 z = some a) ∧
    r.1.2.draws = (L.start N C R).draws ∧ r.1.2.streams = (L.start N C R).streams ∧ ∃ σ, r.1.2.held = handed N C σ (L.whole ω R)) ∧
  ∀ s t, Orderly T N C loads s t → s.stored.isSome → Settled T N C s t (s.at N C 31)

/-! ## Events at the store -/
section
variable (L : Lead) (ω : Fin 4 → Coin) (R : Others) (s : Run)
/-- The values that the forms read, the error of a returned form, and the error of the long row. -/
def values (v : View) : Cell → Fp := (L.whole ω R).1 + v.shift
def gap (v : View) (f : Form) : Fp := v.form f (values L ω R v) 1 - v.forms f
def rowGap (v : View) : Moulin.F := ∑ f, gap L ω R v f • v.factors f
/-- The upload of Graupel.Keygen.Checks. -/
def uploaded (v : View) : Upload layout :=
  let z := values L ω R v
  let centre (k : Fin 128) : ℤ := rounded k * L.value (.auto k) + if k = 0 then 116906 else 0
  { upload v.table with
    secret := fun i => L.value (places.symm i), centre, u := fun k => (z (.bare (.gamma k)) - centre k : Fp)
    mask := fun i => z (.bare (.mask i)), mask₂ := fun r => z (.bare (.second r)), mask₃ := fun r => z (.bare (.third r))
    honest := (honest N C).image (·.val + 1), point := fun _ i k => ((s.points T N C (.ofNat _ (i - 1))).1 k).val
    d := fun k => v.opened (.ok k)
    digitMask := fun l c k => z (.bare (.digit ⟨.rows l c, k⟩)), digitMaskT := fun c k => z (.bare (.digit ⟨.key c, k⟩))
    digitMaskS := fun l c k => z (.bare (.digit ⟨.shares l c, k⟩))
    maskPoint := fun l c i => ((s.points T N C (.ofNat _ (i - 1))).2 l c).val }
def FalseRow : Prop := let v := s.at N C 31; s.stored.isSome ∧ (rowGap L ω R v ≠ 0 ∨ v.coin ≠ ω)
def FalseForm : Prop := let v := s.at N C 31; s.stored.isSome ∧ v.coin = ω ∧ rowGap L ω R v = 0 ∧ ∃ f, gap L ω R v f ≠ 0
def TrueForms : Prop := let v := s.at N C 31; s.stored.isSome ∧ v.coin = ω ∧ ∀ f, gap L ω R v f = 0
def FalseItem : Prop := let U := uploaded T N C L ω R s (s.at N C 31); TrueForms N C L ω R s ∧ U.Sized ∧ U.False T
def Right : Prop := TrueForms N C L ω R s ∧ ¬ (uploaded T N C L ω R s (s.at N C 31)).False T
end

/-! ## The run on stand-ins -/
def Public.law : PMF Public := do pure ⟨← unif _, ← unif _, ← unif _, ← unif _, ← unif _, ← unif _⟩
/-- The table of the oracles with the three answers on the first coin, and with all six answers. -/
def Public.opened (P : Public) : Answers :=
  update (update (update (fun _ => none) (.inl (.expandA P.table.ρ)) (some P.A)) (.inl (.halvesSk P.table.seed)) (some P.halves.1))
    (.inl (.halvesOk P.table.seed)) (some P.halves.2)
def Public.planted (P : Public) : Answers :=
  update (update (update P.opened (.inr (.projection (P.coin 1))) (some P.bits)) (.inr (.claims (P.coin 2))) (some P.weights))
    (.inr (.forms (P.coin 3))) (some P.factors)
section
variable (P : Public) (κ : Made) (X : Tuple) (R : Others)
def rowsOf (x : Place → ℤ) : Halves := phi x P.table X.gamma X.e.seeds + X.e.rows
def standing : Lead := standIn P X.toSeen (rowsOf P X κ.value) (image P.A κ.s)
def lifted (i : Party) : RQ := away C i • ringElement κ.ok
/-- The keys that the stored table names. -/
def keysAt (v : View) : Keys :=
  ⟨v.table, κ.s, X.gamma + drift X.toSeen R v, κ.g, (κ.sk, X.e.seeds + seedMove (rowsOf P X κ.value) v), κ.ok⟩
/-- The table has the drawn seeds and halves and the true t, all errors are short, and Γ is near its centre. -/
def Fine (v : View) : Prop :=
  v.table = { P.table with t := image P.A κ.s, bodiesSk := v.table.bodiesSk, bodiesOk := v.table.bodiesOk } ∧
  Short (keysAt P κ X R v) ∧ ∑ k, ((keysAt P κ X R v).Γ k - bar κ.value k) ^ 2 ≤ 11586 ^ 2
/-- The chance of a win on stand-ins with a fine table. -/
def worth : ℝ≥0∞ := mean Others.law fun R =>
  mean (outcome T N C loads F A P.planted (standing P κ X) P.coin R (lifted C κ)) fun r => ind (r.1 ∧ Fine P κ X R (r.2.at N C 31))
end
/-- Two leads give the same vectors, rows, t and bits. -/
def Same (P : Public) (L L' : Lead) : Prop :=
  (tuple P L.value L.draw).toSeen = (tuple P L'.value L'.draw).toSeen ∧
  rowsOf P (tuple P L.value L.draw) L.value = rowsOf P (tuple P L'.value L'.draw) L'.value ∧
  image P.A (pairOf L.value) = image P.A (pairOf L'.value) ∧ L.bit = L'.bit

/-! ## The ideal game after the choice -/
section
variable (P : Public) (κ : Made) (I : Ideal) (R : Others)
def chosenBodies : Halves := phi κ.value P.table I.gamma I.seeds + I.hard.rows
def chosenKeys : Keys := let b := chosenBodies P κ I
  ⟨{ P.table with t := image P.A κ.s, bodiesSk := b.1, bodiesOk := b.2 }, κ.s, I.gamma, κ.g, (κ.sk, I.seeds), κ.ok⟩
def chosenKit : Kit := let b := chosenBodies P κ I
  ⟨P, I.prepared, b, R, standIn P I.prepared.toSeen (b + I.prepared.rests.rows + phi 0 P.table I.prepared.move 0) (image P.A κ.s)⟩
/-- The ideal game answers the reduction's calls, and the private streams go to the table. -/
def below : (x : IdealKeygen.Call F T N ⊕ Stream) → Bool × (Bool × Keys × Config (scheme F T N)) × List Entry →
    Code (Two (IdealKeygen.Reply F T N) Stream.Ans x × Bool × (Bool × Keys × Config (scheme F T N)) × List Entry)
  | .inl x, u => onOracle (IdealKeygen.answer F T N C (fun _ _ _ _ _ => True) x u)
  | .inr z, u => (·, u) <$> call (Sum.inr z)
/-- The chance of a win from the state after the choice. The dealer's handles h and shares x are any, and K holds its keys. -/
def afterChoice (h : Digest) (x : Party → RQ) (K : Party × Party → Key) : ℝ≥0∞ :=
  let k := chosenKeys P κ I; let kit := chosenKit P κ I R
  let g : Config (scheme F T N) := ⟨⟨k.table, C.toList.map .corrupt⟩,
    fun i => ⟨⟨i, T, N, k.table, h, x i, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩, ()⟩
  mean (lawWith (ro dist) (do
    let r ← ((A ()).serve (toIdeal T N C loads F).host (kit, false, kit.lead.start N C R)).serve (below T N C F) (true, (false, k, g), [])
    (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> onOracle (Graupel.Release.goal F T N r.2.2.2 r.1.1 r.2.2.1.2.2))
    P.opened) fun r => ind r.1
end

/-! ## The steps -/
/-- A makes at most n calls of any kind. -/
def Within (n : ℕ) : Prop := Law.Calls (fun _ => true) (A ()) n
def Front : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) A, Fit T N C →
  .ofReal (forge T N C loads F A) = overall T N C loads F A fun _ _ _ _ r => ind r.1
def Plants : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) A φ, overall T N C loads F A φ =
  mean Public.law fun P => mean Made.law fun κ => mean Draw.law fun f => mean Others.law fun R =>
    mean (outcome T N C loads F A P.planted (real κ f) P.coin R 0) (φ κ f P.coin R)
def MacCheck : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) A, Fit T N C →
  overall T N C loads F A (fun κ f ω R r => ind (FalseRow N C (real κ f) ω R r.2)) ≤ .ofReal (1 / P' ^ 3)
def FormCheck : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) A n, Fit T N C → Within T N C loads F A n →
  overall T N C loads F A (fun κ f ω R r => ind (FalseForm N C (real κ f) ω R r.2)) ≤ .ofReal (1 / P' ^ 3 + n / P' ^ 12)
/-- On true forms the tests of the parties give those of Graupel.Keygen.Checks, and the bits are 1. -/
def Tested : Prop := layout.Fits ∧ ∀ T N C L ω R s t v, Fit T N C → Settled T N C s t v → (∀ f, gap L ω R v f = 0) →
  L.bit = 1 ∧ Checks.Passes T (uploaded T N C L ω R s v) (fun _ => v.shown) (v.bits, v.weights) ∧
  (Bounded L.value → (uploaded T N C L ω R s v).Sized)
def ItemCheck : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) A n, Fit T N C → Within T N C loads F A n →
  overall T N C loads F A (fun κ f ω R r => ind (FalseItem T N C (real κ f) ω R r.2)) ≤
    .ofReal (2 ^ (-136.26 : ℝ) + 2 ^ (-133.88 : ℝ) + 2 * n / P' ^ 12)
/-- A true upload gives a fine table. -/
def Facts : Prop := ∀ T N C (P : Public) (κ : Made) f R s v, Fit T N C → Bounded κ.value → Free κ.value (tuple P κ.value f) →
  v.table = { P.table with t := v.table.t, bodiesSk := v.table.bodiesSk, bodiesOk := v.table.bodiesOk } →
  ¬ (uploaded T N C (real κ f) P.coin R s v).False T → Fine P κ (tuple P κ.value f) R v
def StandsIn : Prop := ∀ P (κ : Made) f, κ.bit = 1 → Same P (real κ f) (standing P κ (tuple P κ.value f))
def SameForms : Prop := ∀ P L L' ω R (f : Form), Same P L L' →
  ∑ c, (f.factor P.table P.bits P.weights c : Fp) * (L.whole ω R).1 c =
    ∑ c, (f.factor P.table P.bits P.weights c : Fp) * (L'.whole ω R).1 c
def SameUploads : Prop := ∀ P L L', Same P L L' → L.draw.rows P.table = L'.draw.rows P.table ∧
  L.draw.projected P.bits = L'.draw.projected P.bits ∧ L.value - L.draw.mask = L'.value - L'.draw.mask ∧ ∀ l c,
    (∑ k, P.weights.2.2 l c k * (L.draw.dealt.1 k).val + (L.draw.dealt.2 l c).val : ZMod (primeQ l)) =
      ∑ k, P.weights.2.2 l c k * (L'.draw.dealt.1 k).val + (L'.draw.dealt.2 l c).val
def Deals : Prop := ∀ T N C (i x : Party) (c : Point) (y u : Party → Point), Fit T N C → i.val < N →
  through T N i c (fun j => if j ∈ C then y j else u j + away C j • c) x =
    away C x • c + through T N i 0 (fun j => if j ∈ C then y j else u j) x ∧ (x ∈ C → away C x = 0)
def Mirrors : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) A (P : Public) (κ : Made) f R (G : View → Prop),
  Fit T N C → κ.bit = 1 →
  mean (outcome T N C loads F A P.planted (real κ f) P.coin R 0)
      (fun r => ind (r.1 ∧ (r.2.at N C 31).coin = P.coin ∧ G (r.2.at N C 31))) ≤
    mean (outcome T N C loads F A P.planted (standing P κ (tuple P κ.value f)) P.coin R (lifted C κ))
      fun r => ind (r.1 ∧ G (r.2.at N C 31))
def IdealRun : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) A P κ (I : Ideal) h x, Fit T N C →
  (∀ k, |I.prepared.centre k| ≤ 1 / 2) → I.Close κ.value → (∀ g : Group, g.Seed → I.prepared.rests g = 0 ∧ I.hard g = 0) →
  worth T N C loads F A P κ I.tuple ≤
    mean Others.law fun R => mean (unif (Party × Party → Key)) fun K => afterChoice T N C loads F A P κ I R h x K
def IdealStart : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) A (φ : Public → Made → Ideal → ℝ≥0∞),
  (∀ P κ, ∀ I ∈ (ideal P κ.value).support, ∀ h x, φ P κ I ≤
    mean Others.law fun R => mean (unif (Party × Party → Key)) fun K => afterChoice T N C loads F A P κ I R h x K) →
  (mean Public.law fun P => mean Made.law fun κ => ind (KeyTest κ.s) * mean (ideal P κ.value) (φ P κ)) ≤
    .ofReal ((1 + 2 ^ (-182 : ℝ)) * IdealKeygen.forgeTied seeds F T N C (fun _ _ _ _ _ => True) (tied T N C loads F A))
end Graupel.Keygen.Whole
