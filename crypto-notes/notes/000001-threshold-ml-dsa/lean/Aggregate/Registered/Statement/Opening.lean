import Aggregate.Flat3.Statement.Opening
import Aggregate.Outer.Proof.Opening.Stream
open Aggregate.Flat3 Aggregate.Iop.Inner Aggregate.Iop.Inner.Open

/-!
# The registered form's opening: two tables

The table of slots has one claim and the table of folds has three. Each goes through the ring switch and its column
rounds. A random multiple of the second then joins the first as the upper block of one table, whose first level is
checked against both committed words at once. The later levels are those of the opening of one table.
-/

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.WordReading
open Aggregate.Flat3 (Word' bind bindSteps boundarySteps BoundariesOk)

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]
  (cm : ℕ → K) (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- A committed table: log2 of its columns, and the code of a column. -/
structure Table where
  kappa : ℕ
  code : Code
@[inherit_doc Table]
def Table.group (t : Table) : Inner.Group := ⟨t.kappa, t.code.n, t.code.rate, t.code.agree⟩

/-- Rounds that bind the positions `low + m` down to `low`. The last run draws one more element. -/
def bindThen (low : ℕ) : ℕ → E → (ℕ → E) → Prot ((E × (ℕ → E)) × E)
  | 0, h, pt => send (E × E) fun c => draw (E × E) fun y =>
      ret ((c.1 + y.1 * (h + c.2 + y.1 * c.2), Function.update pt low y.1), y.2)
  | m + 1, h, pt => send (E × E) fun c => draw E fun y =>
      bindThen low m (c.1 + y * (h + c.2 + y * c.2)) (Function.update pt (low + m + 1) y)

/-- The ring switch on the slices `sl` at the row point `pr` and the column point `pc`, and the column rounds. -/
def switched (t : Table) (ids : Finset ℕ) (pr pc : ℕ → E) (sl : Fin 64 → E) : Prot (Word' E × E) :=
  draw (E × E) fun ch => (bindThen t.code.n (t.kappa - 1) (ringClaim β ch sl) 0).map fun o =>
  (⟨o.1.1, fun r => ringWeight (t.code.n + t.kappa) ch (Open.mix t.code.n pr fun b => pc (b - t.code.n)) (Open.mix t.code.n r o.1.2),
    fun row => ∑ col ∈ ids, eqv t.kappa (drop t.code.n o.1.2) col * row col, t.code⟩, o.2)

/-- Both tables up to the join. The three claims are batched by `u` and brought to one point, with the bits lowest, the
columns above them and the rows on top. -/
def both (t₀ t₁ : Table) (ids : Finset ℕ) (c : PointClaim E) (cs : Fin 3 → Claim E) : Prot (Word' E × Word' E × E) :=
  send (Fin 64 → E) fun sl₀ => check (∑ b : Fin 64, eqv 6 c.pbit b * sl₀ b = c.val) <|
  (switched β t₀ ids c.prow c.pcol sl₀).bind fun R =>
  (Flat3.bind 0 (6 + t₁.kappa + t₁.code.n) (∑ t : Fin 3, R.2 ^ t.val * (cs t).val) 0).bind fun o =>
  let pc := drop 6 o.2
  let pr := drop (6 + t₁.kappa) o.2
  send (Fin 64 → E) fun sl₁ =>
  check (o.1 = (∑ t : Fin 3, R.2 ^ t.val * eqPt t₁.code.n (cs t).prow pr * Open.ext t₁.kappa (cs t).wcol pc *
    Open.ext 6 (cs t).wbit o.2) * ∑ b : Fin 64, eqv 6 o.2 b * sl₁ b) <|
  (switched β t₁ (range (2 ^ t₁.kappa)) pr pc sl₁).map fun G => (R.1, G.1, G.2)

/-- The positions of the queries to both words. -/
abbrev Places (c c' : Code) : Type := (Fin c.queries → Fin (2 ^ (c.n + c.rate))) × (Fin c'.queries → Fin (2 ^ (c'.n + c'.rate)))
/-- The weight of the joined table after the queries `d`. The second table lies where the top variable is 1 and the
variables above its own are 0. -/
def joinedWeight (R G : Word' E) (zj zd : E) (d : Places R.code G.code × E) (r : ℕ → E) : E :=
  (1 + r R.code.n) * (R.w r + d.2 ^ G.code.queries * Flat3.rowsTerm cm R.code.n _ (fun q => d.1.1 q) d.2 r) +
    r R.code.n * ((∏ b ∈ Ico G.code.n R.code.n, (1 + r b)) *
      (zj * G.w r + Flat3.rowsTerm cm G.code.n _ (fun q => d.1.2 q) d.2 r)) + oodTerm (R.code.n + 1) zd d.2 r

/-- The first boundary, which commits tree `j` and reads the trees `i₀` and `i₁`, then the later ones. -/
def joined (i₀ i₁ j : ℕ) : List ℕ → List Level → Word' E → Word' E → E → Iop (ℕ → E) Unit
  | g :: gs, lv :: rest, R, G, zj =>
    let size := R.code.n + 1 - lv.fold
    .commit j Unit fun _ => .after (draw E ret) fun zd => .send E fun vd =>
    .after (ground g (Places R.code G.code × E) ret) fun d =>
    .read i₀ _ (fun q => d.1.1 q) fun rows => .read i₁ _ (fun q => d.1.2 q) fun rows' =>
    .after (Flat3.bind size lv.fold (R.h + zj * G.h + d.2 * vd + (d.2 ^ G.code.queries * Flat3.rowsClaim _ R.fold rows d.2 +
      Flat3.rowsClaim _ G.fold rows' d.2)) 0) fun o =>
    .after (check (1 + o.2 R.code.n ≠ 0 ∧ ∀ b, size ≤ b → b ≤ R.code.n → o.2 b ≠ 0) (ret ())) fun _ =>
    Flat3.boundaries cm j gs rest ⟨o.1, fun r => joinedWeight cm R G zj zd d (Open.mix size r o.2),
      fun row => Open.ext lv.fold (fun k => row k) (drop size o.2), lv.code (R.code.n + 1)⟩
  | _, _, _, _, _ => .done none

/-- The opening. -/
def openingOf (t₀ t₁ : Table) (ids : Finset ℕ) (i₀ i₁ j : ℕ) (levels : List Level) (pows : List ℕ) (c : PointClaim E)
    (cs : Fin 3 → Claim E) : Iop (ℕ → E) Unit :=
  .after (both β t₀ t₁ ids c cs) fun o => joined cm i₀ i₁ j pows levels o.1 o.2.1 o.2.2

/-! ## Its steps -/

/-- The positions come from halves of words, counted across both sets. -/
def places (c c' : Code) : Decode (Places c c') := WordReading.map (Decode.rows (c.queries + c'.queries) 32) fun x =>
  (fun i => StreamProof.cut _ (x (Fin.castAdd _ i)), fun i => StreamProof.cut _ (x (Fin.natAdd _ i)))
variable (el : Decode E) (lst : ∀ n, Decode (Fin n → E)) (root : Decode Unit)
/-- The steps of `switched`, of `both` and of the opening. -/
def switchSteps (t : Table) : List Step :=
  .draw (el.pair el) :: bindSteps el (t.kappa - 1) ++ [.msg (el.pair el), .draw (el.pair el)]
@[inherit_doc switchSteps]
def bothSteps (t₀ t₁ : Table) : List Step :=
  .msg (lst 64) :: switchSteps el t₀ ++ (bindSteps el (6 + t₁.kappa + t₁.code.n) ++ .msg (lst 64) :: switchSteps el t₁)
@[inherit_doc switchSteps]
def openingSteps (t₀ t₁ : Table) : List Level → List Step
  | [] => bothSteps el lst t₀ t₁
  | lv :: rest => bothSteps el lst t₀ t₁ ++ .msg root :: .draw el :: .msg el ::
      .draw (Decode.word.pair ((places t₀.code t₁.code).pair el)) :: bindSteps el lv.fold ++
      boundarySteps el lst root rest (lv.code (t₀.code.n + 1))

/-! ## Its lines -/

/-- The tests and lines of the opening. -/
def OpeningOk (Q : ℕ) (κ : ℚ) (t₀ t₁ : Table) : List Level → List ℕ → Prop
  | lv :: rest, g :: gs =>
    let c := t₀.code
    let c' := t₁.code
    let next := lv.code (c.n + 1)
    (1 ≤ t₀.kappa ∧ 1 ≤ t₁.kappa ∧ Code.Ok { c with queries := 0 } ∧ Code.Ok { c' with queries := 0 } ∧ c'.n ≤ c.n) ∧
    (((2 ^ 32 + 2 ^ 31) * c.L : ℕ) / (Q : ℚ) ≤ κ ∧ ((2 ^ 32 + 2 ^ 31) * c'.L : ℕ) / (Q : ℚ) ≤ κ ∧
      c.fold Q + (9 * c'.L : ℕ) / Q ≤ κ ∧ c'.fold Q + (c.L * c'.L : ℕ) / Q ≤ κ) ∧
    g ≤ 56 ∧ 1 ≤ lv.fold ∧ lv.fold ≤ c.n + 1 ∧ Code.Ok { next with queries := 0 } ∧
      (next.L ^ 2 * 2 ^ c.n : ℕ) / (Q : ℚ) ≤ κ ∧
      (max c.miss c'.miss + (next.L * (c.queries + c'.queries + 1) : ℕ) / Q) / 2 ^ g ≤ κ ∧ next.fold Q ≤ κ ∧
      Flat3.BoundariesOk Q κ gs rest next
  | _, _ => False

/-- **The opening is sound:** if each pair of tables from the two lists has a false claim, each round leaves doom with
`κ` at most, and a doomed end refuses. -/
def OpenSound : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (cm : ℕ → K) (t₀ t₁ : Table) (ids : Finset ℕ) (i₀ i₁ j : ℕ)
    (levels : List Level) (pows : List ℕ) (κ : ℚ) (f₀ f₁ : Tab K) (c : PointClaim E) (cs : Fin 3 → Claim E)
    (ws : ℕ → ℕ → ℕ → E), Cantor cm → OpeningOk (Fintype.card E) κ t₀ t₁ levels pows → ids ⊆ range (2 ^ t₀.kappa) →
    i₀ ≠ j → i₁ ≠ j → (∀ x, ∀ k ∈ ids, ws i₀ x k = algebraMap K E (f₀ x k)) →
    (∀ x, ∀ k < 2 ^ t₁.kappa, ws i₁ x k = algebraMap K E (f₁ x k)) →
    (∀ a ∈ Inner.listAt cm t₀.group ids f₀, ∀ b ∈ Inner.listAt cm t₁.group (range (2 ^ t₁.kappa)) f₁,
      ¬ (c.Holds β t₀.group a ∧ ∀ t, (cs t).Holds β t₁.group b)) →
    Doomed (ENNReal.ofReal κ) (fun _ => True) ((openingOf cm β t₀ t₁ ids i₀ i₁ j levels pows c cs).tree ws)

end Aggregate.Registered
