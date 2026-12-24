import Aggregate.Flat3.Statement.Opening
import Aggregate.Inner.Statement.OpeningWords
import Aggregate.Inner.Statement.VerifierBase
open Aggregate.Flat3 Aggregate.Iop.Fields Aggregate.Iop.Inner.Open Aggregate.Iop.Keccak

/-!
# The two proofs with scalar folds

The middle proof of a tree and the outer proof near category 3 draw their coins from the field of 2^256 elements and
fold by one coin a round. The Keccak layers of the second draw from a field of 2^192 elements. This file lists both
verifiers and states their round errors. A listing holds the true value
of the system's matrices where the code reads a value and defers its test. It leaves out tests that a coin or a value
is not zero. So it accepts whatever the code accepts together with the deferred test of the table, which a circuit folds
for the middle proof and the verifier makes near category 3. The matrices are free. The middle systems have round
errors alone, and draw from the inner hash, where a round error gives no bound alone. The other four are compiled in
`Aggregate.High`.
-/

noncomputable section
namespace Aggregate.More
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Inner.Open
open Aggregate.Flat3 (bind)
open scoped TensorProduct

variable {K E F : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Field F] [Algebra K F]

/-- The point of the powers `t, t^2, t^4, …`. -/
def powers (t : E) : ℕ → E := fun b => t ^ 2 ^ b

/-- A system whose matrices and coins lie in one field. `Y` generates that field over the words. -/
structure System (K E : Type) [Field K] [Algebra (ZMod 2) K] where
  ly : Layout
  (MU M lty ty : ℕ)
  Ms : ℕ → Fin 4 → ℕ → ℕ → E
  β : Module.Basis (Fin 64) (ZMod 2) K
  Y : E
  stmt : List K
/-- The same system in the form of the outer proof, which fixes the relation. -/
def System.sys (X : System K E) : Sys K E E := ⟨X.ly, 0, X.MU, X.M, X.lty, X.ty, X.Ms, .id, 0, X.β, X.stmt⟩

/-! ## Rows and statement -/
section Rest
variable (X : System K E)
/-- The weight of word `i` in a block of eight words of the statement. -/
def low (t : E) (i : ℕ) : E := X.Y ^ (i % 4) * if i < 4 then 1 else t
/-- The claim on the statement, and its weight at a logical point. -/
def stClaim (t : E) : E := ∑ j ∈ range (2 ^ (X.ly.sl - 3)), eqv (X.ly.sl - 3) (drop 2 (powers t)) j *
  ∑ i ∈ range 8, low X t i * algebraMap K E (X.stmt.getD (8 * j + i) 0)
@[inherit_doc stClaim]
def stWeight (t : E) (q : ℕ → E) : E := (∑ i ∈ range 8, low X t i * eqv 3 q i) *
  eqPt (X.ly.sl - 3) (drop 2 (powers t)) (drop 3 q) *
  eqv (X.ly.mu - X.ly.sl) (drop X.ly.sl q) ((X.ly.top - 2 ^ X.ly.sl) >>> X.ly.sl)

variable [Fintype E]
/-- The rounds on the rows, as in the outer proof, with no nonce. -/
def rows (τ : ℕ → E) : ℕ → E × (ℕ → E) → Prot (E × (ℕ → E))
  | 0, st => ret st
  | k + 1, st =>
    if 5 ≤ k then send (E × E) fun c => draw E fun r =>
      rows τ k (st.1 + r * (r + 1) * c.2 + (r + τ k) * c.1, Function.update st.2 k r)
    else send (E × E × E) fun c => draw E fun r =>
      rows τ k (c.1 + r * (st.1 + c.2.1 + c.2.2) + r ^ 2 * c.2.1 + r ^ 3 * c.2.2, Function.update st.2 k r)
/-- A claim: a value and a weight. -/
abbrev Linear (E : Type) := E × ((ℕ → E) → E)
/-- From the row point `τ` to one claim, which joins the claims `bits` and `sample` with those on rows and statement. The
middle proof has no sample, and its last coin is then idle. -/
def rest (bits sample : Linear E) (τ : ℕ → E) : Prot (Linear E) :=
  (rows τ X.ly.m (0, τ)).bind fun st => send (E × E × E) fun v =>
  check (wl τ st.2 * (v.1 * v.2.1 + v.2.2) = st.1) <|
  draw ((Fin 2 → E) × E × (Fin 3 → E)) fun d =>
  let rs := pt0 d.1; let t := d.2.1; let m := d.2.2
  ret (bits.1 + m 0 * X.sys.rowClaim rs 0 v + m 1 * stClaim X t + m 2 * sample.1, fun p =>
    bits.2 p + m 0 * X.sys.tabLam 0 (X.sys.stackPt (logicalPt X.ly p) st.2 rs) + m 1 * stWeight X t (logicalPt X.ly p) +
      m 2 * sample.2 p)
end Rest

/-! ## The opening, in two levels -/

/-- How the rows of a level are drawn. -/
structure Ask (c : Open.Code) where
  Ω : Type
  [finite : Fintype Ω]
  [inhabited : Nonempty Ω]
  row : Ω → Fin c.queries → ℕ
attribute [instance] Ask.finite Ask.inhabited
/-- Uniform rows, and rows in families. -/
def uniform (c : Open.Code) : Ask c := { Ω := Fin c.queries → Fin (2 ^ (c.n + c.rate)), row d i := d i }
@[inherit_doc uniform]
def families (c : Open.Code) : Ask c := { Ω := Fin c.queries → Fin (2 ^ 21), row d i := c.pos i (d i) }

/-- The two codes with their counts of folds and grinding values. At a direct last level each row is tested alone. -/
structure Plan where
  (c₀ c₁ : Open.Code) (k₀ k₁ g₀ g₁ : ℕ) (direct : Bool)

variable (cm : ℕ → K) [Fintype E]
/-- The claim of `t` rows `xs` with the values `y`. Query `i` weighs `γ^(t + s - i)`. -/
def queried (n t s : ℕ) (xs : Fin t → ℕ) (y : ℕ → E) (γ : E) : Linear E :=
  (∑ i : Fin t, γ ^ (t + s - i) * y (xs i),
    fun r => ∑ i : Fin t, γ ^ (t + s - i) * ∏ b ∈ range n, (1 + r b + r b * algebraMap K E (cm (xs i >>> b))))
/-- The last rounds, on the table `fin` in the clear. -/
def last (n : ℕ) (fin : ℕ → E) (c : Linear E) : Prot Unit :=
  (Flat3.bind 0 n c.1 0).bind fun o => check (c.2 o.2 * Open.ext n fin o.2 = o.1) (ret ())
/-- The opening of the claim `c` on the committed word `W`. -/
def opening (P : Plan) (A₀ : Ask P.c₀) (A₁ : Ask P.c₁) (W : ℕ → ℕ → E) (c : Linear E) : Prot Unit :=
  (Flat3.bind P.c₀.n P.k₀ c.1 0).bind fun o =>
  send (ℕ → ℕ → E) fun next => draw E fun z => send E fun v => ground P.g₀ (A₀.Ω × E) fun d =>
  let q := queried cm P.c₀.n _ 1 (A₀.row d.1) (fun x => Open.ext P.k₀ (W x) (drop P.c₀.n o.2)) d.2
  (Flat3.bind P.c₁.n P.k₁ (o.1 + d.2 * v + q.1) 0).bind fun o' =>
  let w r := let p := Open.mix P.c₁.n r o'.2
    c.2 (Open.mix P.c₀.n p o.2) + q.2 p + d.2 * eqPt P.c₀.n (fun b => z ^ 2 ^ (P.c₀.n - 1 - b)) p
  let y x := Open.ext P.k₁ (next x) (drop P.c₁.n o'.2)
  send (Fin (2 ^ P.c₁.n) → E) fun fin =>
  if P.direct then ground P.g₁ A₁.Ω fun d' =>
    check (∀ i, y (A₁.row d' i) = enc P.c₁.n (pt0 fin) (pts E cm (A₁.row d' i))) (last P.c₁.n (pt0 fin) (o'.1, w))
  else ground P.g₁ (A₁.Ω × E) fun d' =>
    let q' := queried cm P.c₁.n _ 0 (A₁.row d'.1) y d'.2
    last P.c₁.n (pt0 fin) (o'.1 + q'.1, fun r => w r + q'.2 r)

/-- The first code as a group of columns, and the table of words that a member of its list gives. -/
def Plan.group (P : Plan) : Inner.Group := ⟨P.k₀, P.c₀.n, P.c₀.rate, P.c₀.agree⟩
@[inherit_doc Plan.group]
def Plan.words (P : Plan) (a : Tab K) (u : ℕ) : K :=
  if u < 2 ^ (P.c₀.n + P.k₀) then a (u / 2 ^ P.c₀.n) (u % 2 ^ P.c₀.n) else 0

/-! ## The middle proof -/
namespace Bare
open Aggregate.Iop.Keccak
/-- The rounds of the Keccak layers with no nonce. -/
def cubic (claim : E) : Prot (E × E) := send (E × E × E) fun c => draw E fun r =>
  ret (c.1 + r * (claim + (r + 1) * (c.2.1 + (r + 1) * c.2.2)), r)
@[inherit_doc cubic]
def eqRound (n : ℕ) (o claim : E) : Prot (E × E) := send (Fin n → E) fun h => draw E fun r =>
  ret (claim + o * ∑ i, h i + ∑ i : Fin n, r ^ (i.1 + 1) * h i, r)
@[inherit_doc cubic]
def close (w : Fin 5 → E) (claim : E) : Prot (E × E) := send (Fin 5 → E) fun B => draw E fun η =>
  ret (claim + ∑ x, w x * (B x + B (x + 2) + B (x + 1) * B (x + 2)) + ∑ x : Fin 5, η ^ (x.1 + 1) * B x, η)
@[inherit_doc cubic]
def column (claim : E) : Prot (E × E) := send (E × E) fun c => draw E fun r =>
  ret (c.1 + r * (claim + c.2 + r * c.2), r)
/-- The top layer, at a point of powers. -/
def top (ly : Layout) : Prot (Keccak.Form E) := draw (E × E) fun d =>
  (Keccak.rounds (fun k => eqRound
    (if (6 ≤ k ∧ k < 9) ∨ (9 + (ly.lu - 3) ≤ k ∧ k < 9 + (ly.lu - 2 + ly.lf)) then 3 else 2) (powers d.2 k))
    0 (9 + ly.fv)).bind fun o => (close (topWeight ly d.1 o.2) o.1).bind fun c =>
  ret ⟨c.1, c.2, o.2, topCarried ly (topWeight ly d.1 o.2) c.2 o.2⟩
/-- A lower layer, and the linear check. -/
def lower (ly : Layout) (i : ℕ) (f : Keccak.Form E) : Prot (Keccak.Form E) :=
  (Keccak.rounds (fun k => if k < 9 then cubic else eqRound 2 (f.r k)) f.claim (9 + ly.fv)).bind fun o =>
  (close (lowWeight f o.2) o.1).bind fun c =>
  let kf := pl o.2 0 * shifted f (fun z => eqv 6 o.2 z) 0
  ret ⟨c.1, c.2, o.2, (f.car.map fun e => (e.1, e.2.1, e.2.2 * kf)) ++ constants i (lowWeight f o.2 0 * pl o.2 0)⟩
@[inherit_doc lower]
def lincheck (ly : Layout) (f : Keccak.Form E) : Prot ((ℕ → E) × (Fin 64 → E)) :=
  (Keccak.rounds (fun _ => column) (f.claim + known ly f) (6 + ly.lf)).bind fun o =>
  send (Fin 64 → E) fun s => check (lastSum ly f o.2 s = o.1) <|
  ret (fun i => if i < ly.lu then onU ly f.r i else if i < ly.lu + 6 + ly.lf then o.2 (i - ly.lu) else 0, s)
/-- The six layers and the linear check. -/
def layers (ly : Layout) : Prot ((ℕ → E) × (Fin 64 → E)) :=
  ([4, 3, 2, 1, 0].foldl (fun p i => p.bind (lower ly i)) (top ly)).bind (lincheck ly)
end Bare

variable (X : System K E) (P : Plan) (cols : ℕ) (f : Tab K)
/-- The check of a middle proof, after the commitment to the word `f` of `cols` columns. -/
def middle : Prot Unit :=
  (Bare.layers X.ly).bind fun o => draw ((E × E) × E) fun d =>
  (rest X (ringClaim X.β d.1 o.2, ringWeight X.ly.mu d.1 o.1) (0, 0) (powers d.2)).bind
    (opening cm P (families _) (families _) (wordE E (range cols) f))

/-! ## The outer proof near category 3 -/

/-- The claim on words from slices over the smaller field `F`, which has three limbs. The weight is computed in the
tensor product of the two fields. -/
def limbs (β : Module.Basis (Fin 64) (ZMod 2) K) (ζ : Module.Basis (Fin 3) K F) (mu : ℕ) (δ : ℕ → E) (rp : ℕ → F)
    (s : Fin 64 → F) : Linear E :=
  (∑ i ∈ range 64, ∑ l : Fin 3, eqv 8 δ (i + 64 * l) *
      algebraMap K E (ζ.repr (∑ z : Fin 64, algebraMap K F (β z) * s z ^ 2 ^ i) l),
    fun p => ∑ i ∈ range 64, ∑ l : Fin 3, eqv 8 δ (i + 64 * l) *
      (ζ.baseChange E).repr (∏ b ∈ range mu, ((1 + p b) ⊗ₜ[K] (1 : F) + (1 : E) ⊗ₜ[K] (rp b ^ 2 ^ i))) l)
/-- The check: a sample that fixes one member of the list, the Keccak layers over `F` with their nonces, and the rest. -/
def high [Fintype F] (ζ : Module.Basis (Fin 3) K F) : Prot Unit :=
  draw E fun z => send E fun v => (step3 (E := F) X.ly).bind fun o => draw ((Fin 8 → E) × E) fun d =>
  (rest X (limbs X.β ζ X.ly.mu (pt0 d.1) o.1 o.2) (v, eqPt X.ly.mu (powers z)) (powers d.2)).bind
    (opening cm P (uniform _) (uniform _) (wordE E (range cols) f))

/-! ## The systems and the claims -/

/-- A layout with its stack (MU, M, lty), its count of columns and its opening. Agreements and list parameters serve the
analysis alone. -/
structure Pinned where
  ly : Layout
  (MU M lty cols : ℕ)
  plan : Plan
/-- The two layouts of the three middle systems: that of `lc = 8`, and the one that `lc = 10` and `lc = 14` share. -/
def middles : List Pinned := [
  ⟨⟨20, 6, 0, 128, 29, 14, 13, 344064⟩, 20, 19, 4, 43, ⟨14, 7, 60, 216252, 3⟩, ⟨9, 10, 41, 18414, 4⟩, 6, 5, 22, 20, false⟩,
  ⟨⟨20, 6, 0, 149, 29, 14, 14, 229376⟩, 20, 19, 4, 50, ⟨14, 7, 60, 216252, 3⟩, ⟨9, 10, 41, 18414, 4⟩, 6, 5, 22, 20, false⟩]
/-- The four systems near category 3, with the bytes 61, 63, 93 and 95. -/
def highs : List Pinned := [
  ⟨⟨20, 6, 0, 128, 1, 13, 12, 393216⟩, 20, 18, 4, 40, ⟨14, 12, 31, 1114078, 8⟩, ⟨9, 15, 25, 98379, 8⟩, 6, 5, 406, 404, true⟩,
  ⟨⟨20, 6, 0, 128, 1, 13, 12, 393216⟩, 20, 18, 4, 40, ⟨14, 10, 37, 535195, 24⟩, ⟨9, 14, 26, 68200, 12⟩, 6, 5, 86, 281, true⟩,
  ⟨⟨20, 6, 0, 149, 1, 14, 12, 294912⟩, 20, 19, 4, 46, ⟨14, 12, 31, 1114078, 8⟩, ⟨9, 15, 25, 98379, 8⟩, 6, 5, 406, 404, true⟩,
  ⟨⟨20, 6, 0, 149, 1, 14, 12, 294912⟩, 20, 19, 4, 46, ⟨14, 10, 37, 535195, 24⟩, ⟨9, 14, 26, 68200, 12⟩, 6, 5, 86, 281, true⟩]

open Aggregate.Iop.Fields in
/-- The system of a pin at the pinned fields, for a table number, matrices and a statement. -/
def Pinned.system (y : Pinned) (ty : ℕ) (Ms : ℕ → Fin 4 → ℕ → ℕ → E4) (stmt : List Fields.K) : System Fields.K E4 :=
  ⟨y.ly, y.MU, y.M, y.lty, ty, Ms, β, Y, stmt⟩
/-- The statement fits, and no member of the list of the committed word is a witness. -/
def Pinned.Lost (y : Pinned) (ty : ℕ) (Ms : ℕ → Fin 4 → ℕ → ℕ → E4) (stmt : List Fields.K)
    (f : Tab Fields.K) : Prop := ty < 2 ^ y.lty ∧ stmt.length ≤ 2 ^ y.ly.sl ∧
  ∀ a ∈ listAt Fields.cm y.plan.group (range y.cols) f, ¬ (y.system ty Ms stmt).sys.Witness (y.plan.words a)

/-- **The middle proof.** Each round errs with at most 2^-218. -/
def MiddleRounds : Prop := ∀ y ∈ middles, ∀ ty Ms stmt f, y.Lost ty Ms stmt f →
  Doomed (ENNReal.ofReal ((1 / 2 ^ 218 : ℚ) : ℝ)) (fun _ => True) (middle Fields.cm (y.system ty Ms stmt) y.plan y.cols f)
/-- **The outer proof near category 3.** Each round errs with at most 2^-206, for a smaller field of 2^192 elements with
any basis over the words. -/
def HighRounds : Prop := ∀ (F : Type) [Field F] [Fintype F] [Algebra Fields.K F] (ζ : Module.Basis (Fin 3) Fields.K F),
  ∀ y ∈ highs, ∀ ty Ms stmt f, y.Lost ty Ms stmt f →
  Doomed (ENNReal.ofReal ((1 / 2 ^ 206 : ℚ) : ℝ)) (fun _ => True) (high Fields.cm (y.system ty Ms stmt) y.plan y.cols f ζ)

end Aggregate.More
