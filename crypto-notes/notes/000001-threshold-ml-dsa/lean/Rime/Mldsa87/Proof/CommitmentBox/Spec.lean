import Rime.Mldsa87.Proof.BoxCall
import Rime.Mldsa87.Proof.Commitments.RowSpec
import Rime.Mldsa87.Proof.Figures.Spec
import Rime.Mldsa87.Proof.Gains
/-! # The stamped form: from real columns to the gadget, on games

The step of the proof in which eligible commitments (those of the honest party with the least number in a signer set)
trade their real columns for uniform ones or for columns that carry a public gadget. A caller gets the matrix and
plays all keys. It sees the images of the columns and the cells of a commitment, calls the session identifier and the
digits of its entries, and asks it once. An ask stands for its Sign. An entry is a pair of a commitment and a value μ.
A commitment has type R (real), U (uniform columns, and it aborts when asked) or G (columns with the gadget). Four
solvers of MLWE pay for the step.

*The opening sampler.* A commitment of type G answers by opening its cells to digits and a nonce. The gadget and this
sampler (Opener) are parameters. Only the sampler's law is constrained, by the distances far and farSum and the mass
lost, which are terms of the bound on forgery. No program here gives the sampler and no claim bounds its cost, so an
advantage here speaks of a feasible solver only once a feasible sampler is named.

*The first step of a solver.* It draws a role for each of the n commitments that the cap allows, from exact laws.
toMarks also draws Gaussians on the reals (Tok.lift). -/
open Common.Hop Rime.Lemmas.Hybrids Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF cellLaw)
open Rime.Lemmas.Hybrids (cond)
open Rime.Lemmas.Binding (Ex ind)
open Rime.Lemmas.OneRound.Tok (scheme Widths hop bias kinds tape)
/-- One stacked vector for each attempt. -/
abbrev Cores (ρ : Row) := Fin ρ.K → Pair
/-- One image for each column. -/
abbrev Cols (ρ : Row) := Fin ρ.m → Vec 8 Fq
/-- One cell for each attempt. -/
abbrev Tops (ρ : Row) := Fin ρ.K → Bound 13
/-- The digits of all attempts. -/
abbrev Mixes (ρ : Row) := Fin ρ.K → Digits ρ
/-- The gadget gad, as any map from the matrix, and the opening sampler for one attempt, as any maps on uniform coins of
type Cn. serves names the cells on which its distances from its laws are measured, and φ is the chance of failure in
these laws. one opens a cell to digits, a core and a free part. sum opens a cell to digits and the summed nonce of h
signers, at the centre that c and e give and at the offset o. -/
structure Opener (ρ : Row) (Cn : Type) where
  (gad : Mat → Cols ρ) (serves : Bound 13 → Prop) (φ : ℝ) (one : Mat → Bound 13 → Cn → Digits ρ × Option (Pair × Pair))
  (sum : Mat → (h : ℕ) → (c : Challenge) → (e : Pair) → (o : Vec 8 Fq) → Bound 13 → Cn → Digits ρ × Option Pair)
variable {ρ : Row} {n : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)
/-- The largest distance of the map one from its law, over good matrices and served cells. The law draws uniform digits,
fails with the chance φ, and else draws core and free part given the cell. -/
def Opener.far : ℝ := (⨆ (A) (d) (_ : Lat.Good ρ.V A ∧ O.serves d), tv
  (Lat.late (prodPMF (gauss₂ √(32 * ρ.V) √ρ.V) (gauss₂ √ρ.vx1 √ρ.vx2))
    (fun r u => encode 13 (image A (r.1 + r.2) - mix u (O.gad A))) O.φ d) ((unif Cn).map (O.one A d))).toReal
/-- The chance that one cell is not served. -/
def Opener.lost : ℝ := (Ex (cellLaw (encode 13)) fun d => indB (¬ O.serves d)).toReal
/-- The chance that at least one of K attempts fails. -/
def Opener.fails : ℝ := 1 - (1 - O.φ) ^ ρ.K
/-- The chance η of type U, chosen so that (1 - η)(1 - φ)^K = 1 - 2^-eb, the chance that a real commitment does not abort. -/
def Opener.share : ℝ := 1 - (1 - 1 / 2 ^ ρ.eb) / (1 - O.φ) ^ ρ.K
/-- φ is a chance below 1 that leaves room for type U. -/
def Opener.Ok : Prop := 0 ≤ O.φ ∧ O.φ < 1 ∧ 0 < O.share
/-- Four of the gains are not negative. -/
def _root_.Common.Gains.Plus (v : Gains) : Prop := ∀ k n m μ, 0 ≤ μ →
  0 ≤ v.hideX k n μ ∧ 0 ≤ v.hideE k n μ ∧ 0 ≤ v.freshX k n m μ ∧ 0 ≤ v.freshE k n m μ
/-- The vectors of a commitment whose draws succeed, under the laws of Sample or under exact Gaussians. -/
def bodies (ρ : Row) (exact : Bool) : PMF (Body ρ) := (each ρ.slots fun j => let v := ρ.width j
    if exact then Constants.gaussAt √v.1 √v.2 0 else sampLaw (v.1, 1) (v.2, 1)).map fun v =>
  ⟨fun k => v ((k.castAdd _).castAdd _), fun k => v ((k.natAdd _).castAdd _), fun a => v (a.natAdd _)⟩
/-- For each attempt, the columns R mixed by the digits, plus the free part. -/
def blend (R : Fin ρ.m → Pair) (u : Mixes ρ) (g : Cores ρ) : Cores ρ :=
  fun k => (mix (u k) fun a => (R a).1, mix (u k) fun a => (R a).2) + g k

namespace Tokens
/-- The caller's calls. show gives the images of the columns, with no bit dropped, and the cells of a commitment. ct (the
session identifier) and digits are the oracles. ask gives none for a refusal, some none for an abort, and else the
cores and the mixed columns plus free parts. -/
inductive Call (ρ : Row) (n : ℕ)
  | «show» (θ : Fin n) | ct (θ : Fin n) (mu : Dig) | digits (θ : Fin n) (mu : Dig) (k : Fin ρ.K) | ask (θ : Fin n) (mu : Dig)
abbrev Call.Reply : Call ρ n → Type
  | .show _ => Cols ρ × Tops ρ | ct .. => Dig | digits .. => Digits ρ | ask .. => Option (Option (Cores ρ × Cores ρ))
def Call.isOra : Call ρ n → Bool | ct .. | digits .. => true | _ => false
abbrev Caller (ρ : Row) (n : ℕ) := Mat → Prog (Call ρ n) Call.Reply Bool
/-- The checks of an ask on an entry: Narrow holds, and the session identifier passes. -/
def Passes (u : Mldsa87.Mixes ρ) (ct : Dig) : Prop := narrow u ∧ low ρ.wb ct

/-- All that a commitment can show, fixed in advance. -/
abbrev Tape (ρ : Row) := Tok.Tape Dig (Mldsa87.Mixes ρ) Dig (Cores ρ) (Cores ρ) (Cols ρ) (Tops ρ)
/-- The game on fixed tapes. A win counts only if each commitment was asked on the entry that a names, or never asked
where a names none. -/
def taped (A : Mat) (ts : Fin n → Tape ρ) (a : Fin n → Option Dig) : Game Mat (Call.Reply (ρ := ρ) (n := n)) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) (pure (A, (fun _ => none : Fin n → Option Dig))) (fun
    | .show θ, s => pure (((ts θ).1, (ts θ).2.1), s)
    | .ct θ mu, s => pure (((ts θ).2.2 mu).1.2, s)
    | .digits θ mu k, s => pure (((ts θ).2.2 mu).1.1 k, s)
    | .ask θ mu, s => let e := (ts θ).2.2 mu
      pure (if s θ = none ∧ Passes e.1.1 e.1.2 then (some e.2, update s θ (some mu)) else (none, s)))
    fun b s => pure (b && decide (s = a))
/-- The chances of a win on fixed tapes, split by the entries that are asked. -/
def table (B : Caller ρ n) (A : Mat) : Tok.Table n Dig (Mldsa87.Mixes ρ) Dig (Cores ρ) (Cores ρ) (Cols ρ) (Tops ρ) :=
  fun ts a => .ofReal ((taped A ts a).chance B)
/-- The data that the theorem over a table reads: the test on session identifiers, the sampler, the table and the two
chances. -/
def setup (B : Caller ρ n) : Tok.Play ρ n Dig Cn Dig where
  pass y := low ρ.wb y = true
  passes := (fun (Y : Type) [Fintype Y] (p : Y → Prop) y (h : p y) =>
    (⟨y, mem_filter.2 ⟨mem_univ _, h⟩⟩ : (univ.filter p).Nonempty)) Dig _ 0 (by simp [low, le, Rime.B.take, Rime.B.slice])
  op := O.one
  serves := O.serves
  V := table B
  η₁ := O.share
  φ := O.φ

/-- What a commitment shows, and the law of its answer on given digits. -/
structure Head (ρ : Row) where (D : Cols ρ) (d : Tops ρ) (late : Mldsa87.Mixes ρ → PMF (Option (Cores ρ × Cores ρ)))
/-- A real commitment on the vectors b, with the coin of an abort. -/
def realHead (A : Mat) (b : Body ρ) : Head ρ := ⟨fun a => image A (b.r a), fun k => encode 13 (image A (b.x k + b.g k)),
  fun u => (Box.abortLaw ρ).map fun stop => if stop then none else some (b.x, blend b.r u b.g)⟩
/-- Type U with the chance share, and else type G with the ideal law in place of the sampler: it aborts with the chance
fails, or draws its nonces given cells and digits. -/
def lateHead (A : Mat) : PMF (Head ρ) := let S := scheme ρ O.gad A
  Tok.mix O.share ((unif (Cols ρ)).bind fun D => S.mu.map fun d => ⟨D, d, fun _ => pure none⟩)
    (S.PR.bind fun R => S.mu.map fun d => ⟨S.D true R, d, fun u => Tok.mix O.fails (pure none)
      ((Lemmas.Hybrids.cond S.P fun w => S.rd1 w u = d).map fun w => some (w.1, blend R u w.2))⟩)
/-- The matrix, the heads drawn so far and the commitments that were asked. -/
structure Shown (ρ : Row) (n : ℕ) where (A : Mat) (heads : Fin n → Option (Head ρ)) (asked : Finset (Fin n))
/-- The head of a commitment, drawn at its first use. -/
def Shown.head (s : Shown ρ n) (H : Mat → PMF (Head ρ)) (θ : Fin n) : PMF (Head ρ × Shown ρ n) :=
  (s.heads θ).elim ((H s.A).map fun h => (h, { s with heads := update s.heads θ (some h) })) fun h => pure (h, s)
/-- The game whose heads have the law H, with uniform digits and session identifiers. A win asks that the matrix is good
and that each drawn cell is served. -/
def drawn (H : Mat → PMF (Head ρ)) (serves : Bound 13 → Prop) : Game Mat (Call.Reply (ρ := ρ) (n := n)) Bool :=
  .on (V := fun _ : Fin n × Dig => Mldsa87.Mixes ρ × Dig) (fun _ => unif _)
    ((fun A => (A, (⟨A, fun _ => none, ∅⟩ : Shown ρ n))) <$> sample (unif Mat)) (fun
    | .show θ, s => (fun r => ((r.1.D, r.1.d), r.2)) <$> sample (s.head H θ)
    | .ct θ mu, s => (fun v => (v.2, s)) <$> call (θ, mu)
    | .digits θ mu k, s => (fun v => (v.1 k, s)) <$> call (θ, mu)
    | .ask θ mu, s => do
      let r ← sample (s.head H θ); let v ← call (θ, mu)
      if θ ∉ s.asked ∧ Passes v.1 v.2 then (some ·, { r.2 with asked := insert θ s.asked }) <$> sample (r.1.late v.1)
      else pure (none, r.2))
    fun b s => pure (b && decide (Lat.Good ρ.V s.A ∧ ∀ θ, ∀ h ∈ s.heads θ, ∀ k, serves (h.d k)))

/-- How a solver plays a commitment: real, with its coin of abort; with the gadget; mute, which aborts when asked; or as a
shadow, which answers on marked entries alone, with digits and an answer fixed in advance. -/
inductive Role (ρ : Row)
  | real (b : Body ρ) (stop : Bool) | gadget (R : Fin ρ.m → Pair) (d : Tops ρ) | mute (D : Cols ρ) (d : Tops ρ)
  | shadow (D : Cols ρ) (d : Tops ρ) (u : Mldsa87.Mixes ρ) (ans : Option (Cores ρ × Cores ρ))
/-- The private tables of a solver, by entry: session identifiers, digits, coins of the sampler, marks, and session
identifiers that pass. -/
inductive Side (ρ : Row) (n : ℕ)
  | ct (θ : Fin n) (mu : Dig) | digits (θ : Fin n) (mu : Dig) (k : Fin ρ.K) | coins (θ : Fin n) (mu : Dig) (k : Fin ρ.K)
  | mark (θ : Fin n) (mu : Dig) | pass (θ : Fin n) (mu : Dig)
instance : Nonempty {y : Dig // low ρ.wb y = true} := ⟨⟨0, by simp [low, le, B.take, B.slice]⟩⟩
abbrev Side.Ans (Cn : Type) (M : ℕ) : Side ρ n → Type
  | ct .. => Dig | digits .. => Digits ρ | coins .. => Cn | mark .. => Fin (M + 1) | pass .. => {y : Dig // low ρ.wb y = true}
def Side.law (M : ℕ) : (z : Side ρ n) → PMF (z.Ans Cn M) | ct .. | digits .. | coins .. | mark .. | pass .. => unif _
section
variable {M : ℕ} (z : ℕ) (A : Mat) (θ : Fin n) (mu : Dig)
def side (x : Side ρ n) : Prog (Side ρ n) (Side.Ans Cn M) (x.Ans Cn M) := call x
/-- An entry of a shadow is marked with the chance z/(M + 1). -/
def Role.marked : Role ρ → Prog (Side ρ n) (Side.Ans Cn M) Bool
  | shadow .. => (·.val < z) <$> side (.mark θ mu) | _ => pure false
/-- The columns and cells that a role shows. -/
def Role.shown : Role ρ → Cols ρ × Tops ρ
  | real b _ => ((realHead A b).D, (realHead A b).d) | gadget R d => ((scheme ρ O.gad A).D true R, d)
  | mute D d | shadow D d .. => (D, d)
/-- The session identifier of an entry, which passes if the entry is marked. -/
def Role.ct (r : Role ρ) : Prog (Side ρ n) (Side.Ans Cn M) Dig := do
  if ← r.marked z θ mu then (·.1) <$> side (.pass θ mu) else side (.ct θ mu)
/-- The digits of an entry: from the sampler for the gadget, the fixed ones at a marked entry, and else uniform. -/
def Role.digits (k : Fin ρ.K) : Role ρ → Prog (Side ρ n) (Side.Ans Cn M) (Digits ρ)
  | gadget _ d => (fun c => (O.one A (d k) c).1) <$> side (.coins θ mu k)
  | r@(shadow _ _ u _) => do if ← r.marked z θ mu then pure (u k) else side (.digits θ mu k)
  | _ => side (.digits θ mu k)
/-- The answer of a role on the digits u. -/
def Role.answer (u : Mldsa87.Mixes ρ) : Role ρ → Prog (Side ρ n) (Side.Ans Cn M) (Option (Cores ρ × Cores ρ))
  | real b stop => pure (if stop then none else some (b.x, blend b.r u b.g))
  | gadget R d => (fun c => (Lat.stack fun k => O.one A (d k) (c k)).2.map fun w =>
      (fun k => (w k).1, blend R u fun k => (w k).2)) <$> each ρ.K fun k => side (.coins θ mu k)
  | mute .. => pure none
  | r@(shadow _ _ _ ans) => (if · then ans else none) <$> r.marked z θ mu
end
/-- The roles of all commitments, the number z of values that mark an entry, a test that reads which commitments were
asked and which of them on a marked entry, and whether the output is flipped. -/
structure Cast (ρ : Row) (n : ℕ) where (roles : Fin n → Role ρ) (z : ℕ) (fin : (Fin n → Option Bool) → Prop) (flip : Bool)
/-- A solver of MLWE. Its first step draws a cast from its challenge by pre. It then plays the calls of commitments by
their roles, and outputs the caller's bit, under the cast's test and flip. -/
def solver (M : ℕ) (pre : Mat → Vec 8 Fq → PMF (Cast ρ n)) :
    Layer Mat (Call.Reply (ρ := ρ) (n := n)) Bool (Mat × Vec 8 Fq) Nothing Bool where
  σ := (Mat × Cast ρ n) × (Fin n → Option Bool)
  Z := Side ρ n
  V := Side.Ans Cn M
  ν := Side.law M
  first i := (fun r => (i.1, (i.1, r), fun _ => none)) <$> sample (pre i.1 i.2)
  host
    | .show θ, s => pure ((s.1.2.roles θ).shown O s.1.1, s)
    | .ct θ mu, s => (·, s) <$> lower ((s.1.2.roles θ).ct s.1.2.z θ mu)
    | .digits θ mu k, s => (·, s) <$> lower ((s.1.2.roles θ).digits O s.1.2.z s.1.1 θ mu k)
    | .ask θ mu, s => lower do
      let r := s.1.2.roles θ; let z := s.1.2.z; let u ← each ρ.K fun k => r.digits O z s.1.1 θ mu k; let ct ← r.ct z θ mu
      if s.2 θ = none ∧ Passes u ct then do
        pure (some (← r.answer O s.1.1 θ mu (z := z) u), s.1, update s.2 θ (some (← r.marked z θ mu)))
      else pure (none, s)
  last b s := pure (s.1.2.flip != (b && decide (s.1.2.fin s.2)))
/-- Draws an index by the size of its weight, takes its cast, and flips the output if the weight is negative. -/
def mixed {ι : Type} (I : Finset ι) (x : ι → ℝ) (cast : ι → Mat → Vec 8 Fq → PMF (Cast ρ n)) (A : Mat) (y : Vec 8 Fq) :
    PMF (Cast ρ n) := (wP fun o : Option ι => o.elim 0 fun i => if i ∈ I then .ofReal |x i| else 0).bind fun o =>
  o.elim (pure ⟨fun _ => .mute 0 0, 0, fun _ => False, false⟩) fun i => (cast i A y).map ({ · with flip := decide (x i < 0) })
section
variable (w : Widths ρ) (A : Mat)
/-- m images with the challenge y at place i, uniform ones before it and samples of MLWE after it. -/
def columns (V₁ V₂ : ℝ) (i : Fin ρ.m) (y : Vec 8 Fq) : PMF (Cols ρ) :=
  (piPMF fun j => if j < i then unif _ else (gauss₂ √V₁ √V₂).map (image A)).map (update · i y)
/-- A mute role that shows the columns D. -/
def muted (D : Cols ρ) : PMF (Role ρ) := (scheme ρ O.gad A).mu.map (.mute D)
/-- Type G (true) or type R (false), with the columns R. -/
def kind (b : Bool) (R : Fin ρ.m → Pair) : PMF (Role ρ) := let S := scheme ρ O.gad A
  if b then S.mu.map (.gadget R) else S.P.bind fun x => (bias O.fails).map (.real ⟨x.1, x.2, R⟩)
/-- The same with columns from their law. -/
def plain (b : Bool) : PMF (Role ρ) := (scheme ρ O.gad A).PR.bind (kind O A b)
/-- A mute role with uniform columns. -/
def typeU : PMF (Role ρ) := (unif (Cols ρ)).bind (muted O A)
/-- A shadow whose columns are Ds plus the images of the summand in q, with the digits of q and the hint h. -/
def shadowed (Ds : Cols ρ) (q : (Fin ρ.m → Pair) × Mldsa87.Mixes ρ) (h : Cores ρ) : PMF (Role ρ) :=
  let S := scheme ρ O.gad A; let D := Ds + S.D false q.1
  S.Px.bind fun x => (bias O.fails).map fun stop => .shadow D (S.rdB x h D q.2) q.2 (if stop then none else some (x, h))
/-- The law of the first summand of the columns, when each column is a sum of two vectors. -/
def first : PMF (Fin ρ.m → Pair) := piPMF fun _ => gauss₂ √w.one.S √w.two.S
/-- The law of the second summand. -/
def second : PMF (Fin ρ.m → Pair) := piPMF fun _ => gauss₂ √w.one.P √w.two.P
end
/-- The law from which solvers draw the types G or R of the other commitments. -/
abbrev sides (ρ : Row) (n : ℕ) : PMF (Fin n → Bool) := kinds (Tok.step ρ n) n
variable (w : Widths ρ)
/-- The cast that puts the challenge into column i of the aborting commitment θ. -/
def cols (θ : Fin n) (i : Fin ρ.m) (A : Mat) (y : Vec 8 Fq) : PMF (Cast ρ n) := (columns A ρ.vc1 ρ.vc2 i y).bind fun D =>
  (piPMF (update (fun k => Tok.mix O.share (if k < θ then typeU O A else (scheme ρ O.gad A).PR.bind fun R =>
    muted O A ((scheme ρ O.gad A).D false R)) (plain O A false)) θ (muted O A D))).map (⟨·, 0, fun _ => True, false⟩)
/-- The cast for runs that never ask θ, with the challenge in its column i and the gadget added if b holds. -/
def never (b : Bool) (θ : Fin n) (i : Fin ρ.m) (A : Mat) (y : Vec 8 Fq) : PMF (Cast ρ n) :=
  (columns A ρ.vc1 ρ.vc2 i y).bind fun D => (sides ρ n).bind fun κ =>
    (piPMF (update (fun k => Tok.mix O.share (typeU O A) (plain O A (κ k))) θ
      (muted O A ((scheme ρ O.gad A).D b 0 + D)))).map (⟨·, 0, (· θ = none), false⟩)
/-- The cast for runs that ask θ, with the challenge in column i of another commitment θ' that shares the first summand of
θ's columns. -/
def mates (b : Bool) (θ θ' : Fin n) (i : Fin ρ.m) (A : Mat) (y : Vec 8 Fq) : PMF (Cast ρ n) := let S := scheme ρ O.gad A
  (columns A w.one.P w.two.P i y).bind fun D => (sides ρ n).bind fun κ => (first w).bind fun R => (second w).bind fun R' =>
    (piPMF (update (update (fun k => Tok.mix O.share (if k < θ' then (second w).bind fun T =>
      muted O A (S.D b R + S.D false T) else typeU O A) (plain O A (κ k))) θ' (muted O A (S.D b R + D))) θ
      (kind O A b (R + R')))).map (⟨·, 0, fun a => (a θ).isSome, false⟩)
/-- The cast in which commitments of type U become shadows on the challenge. A run counts if exactly one commitment is
asked on a marked entry. -/
def marks (z : ℕ) (b : Bool) (i : Fin ρ.m) (A : Mat) (y : Vec 8 Fq) : PMF (Cast ρ n) :=
  (columns A w.one.Z w.two.Z i y).bind fun y => (sides ρ n).bind fun κ => (piPMF fun _ => bias O.share).bind fun sh =>
    (piPMF fun _ => prodPMF (second w) (unif (Mldsa87.Mixes ρ))).bind fun q => (Tok.lift O.gad w b A y q).bind fun p =>
      (piPMF fun θ => if sh θ then shadowed O A p.1 (q θ) (p.2 θ) else plain O A (κ θ)).map
        (⟨·, z, fun a => ∃! θ, a θ = some true, false⟩)
/-- The rates z j / (M + 1) of marks for j in I, their factors u j, and the error err with which their sum gives a slope. -/
structure Rates where (M : ℕ) (I : Finset ℕ) (z : ℕ → ℕ) (u : ℕ → ℝ) (err : ℝ)
def Rates.rate (r : Rates) (j : ℕ) : ℝ := r.z j / (r.M + 1)
/-- The rates give the slope within err for values that grow at c, and each rate is a chance. -/
def Rates.Ok (r : Rates) (c : ℝ) : Prop := Mark.Nodes c r.I r.rate r.u r.err ∧ ∀ j ∈ r.I, r.z j ≤ r.M + 1
/-- The sum of the sizes of the factors. -/
def Rates.total (r : Rates) : ℝ := ∑ j ∈ r.I, |r.u j|
variable (n) (r : Rates)
/-- The solver at the widths of a column that makes aborting commitments uniform. It draws a commitment and a column, and
does not run the sampler. -/
def toCols := solver O 0 (mixed univ (fun _ => 1) fun x : Fin n × Fin ρ.m => cols O x.1 x.2)
/-- The solver at the widths of a column for commitments that are never asked. It draws a side (with the gadget or
without), a commitment and a column. -/
def toNever := solver O 0 (mixed univ (fun x => if x.1 then -1 else 1) fun x : Bool × Fin n × Fin ρ.m => never O x.1 x.2.1 x.2.2)
/-- The solver at the widths of the second summand of a column, on the side b. It draws two commitments and a column. -/
def toMates (b : Bool) := solver O 0 (mixed univ (fun _ => 1) fun x : Fin n × Fin n × Fin ρ.m => mates O w b x.1 x.2.1 x.2.2)
/-- The solver at the widths of the first summand of a column given the hints. It draws a rate by the size of its factor,
a side and a column. -/
def toMarks := solver (n := n) O r.M (mixed (r.I ×ˢ univ) (fun x => if x.2.1 then -r.u x.1 else r.u x.1)
  fun x : ℕ × Bool × Fin ρ.m => marks O w (r.z x.1) x.2.1 x.2.2)

variable {n} (B : Caller ρ n) (v : Gains) (g : More) (N : ℕ)
/-- The first of the pair of gains for moving the law of an entry by K far. -/
def xT : ℝ := v.hideX 1 (N + 2) (ρ.K * O.far) + g.backX 1 (N + 2) (ρ.K * O.far)
/-- The second of that pair. -/
def eT : ℝ := v.hideE 1 (N + 2) (ρ.K * O.far) + g.backE 1 (N + 2) (ρ.K * O.far)
/-- The term of toMarks, with the factor total times 2 m. -/
def advA : ℝ := r.total * (2 * ρ.m) * mlwe w.one.Z w.two.Z ((toMarks n O w r).run B)
/-- The terms of toMates, with the factor n² m. -/
def advS : ℝ := n ^ 2 * ρ.m * ∑ b, mlwe w.one.P w.two.P ((toMates n O w b).run B)
/-- The term of toNever, with the factor 2 n m. -/
def advN : ℝ := 2 * n * ρ.m * mlwe ρ.vc1 ρ.vc2 ((toNever n O).run B)
/-- The term of toCols, with the factor n m. -/
def advU : ℝ := n * ρ.m * mlwe ρ.vc1 ρ.vc2 ((toCols n O).run B)
/-- The price of the step: the four terms with their weights in η and 2^-wb, the error of the rates, the gains, the cells
not served, and matrices that are not good. -/
def tok : ℝ := (1 - O.share) * (1 / 2 ^ ρ.wb / O.share * (advA O w r B + r.total / 2 ^ 3799 + r.err) +
    O.share * advS O w B + advN O B + 2 * n * ((2 ^ 10 * n + 1) * xT O v g N ^ 2 + eT O v g N + ρ.K * O.lost)) +
  O.share * advU O B + (3 * n + 1) / 2 ^ 3799
/-- The bound on the game with real commitments, where y bounds the game with the types U and G. -/
def bound (y : ℝ) : ℝ := Real.exp (Tok.kap ρ n) *
  ((√(y + eT O v g N) + xT O v g N) ^ 2 + n * ρ.K * O.lost + tok O w r B v g N)

/-- A claim for each row that passes Sizes, sampler that meets Ok, widths and caller. -/
def Each (P : ∀ (ρ : Row) (n : ℕ) (Cn : Type) [Fintype Cn] [Nonempty Cn], Opener ρ Cn → Widths ρ → Caller ρ n → Prop) : Prop :=
  ∀ (ρ : Row) (n : ℕ) (Cn : Type) [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) w B, ρ.Sizes → O.Ok → P ρ n Cn O w B
/-- The same for a caller that meets the gains and sends at most N messages. -/
def Ruled (P : ∀ (ρ : Row) (n : ℕ) (Cn : Type) [Fintype Cn] [Nonempty Cn], Opener ρ Cn → Widths ρ → Caller ρ n →
    Gains → More → ℕ → Prop) : Prop := Each fun ρ n Cn _ _ O w B => ∀ (v : Gains) (g : More) N,
  v.Bounds Call.isOra B → v.Plus → g.Bounds Call.isOra B → g.Marks Call.isOra B → Sends Call.isOra B N → P ρ n Cn O w B v g N
def Sounds : Prop := Each fun ρ _ _ _ _ _ _ B => ∀ A, Tok.Sound (narrow · = true) (low ρ.wb · = true) (table B A)
def Before : Prop := Each fun ρ _ _ _ _ O w B =>
  (drawn (fun A => (bodies ρ true).map (realHead A)) fun _ => True).chance B ≤ (hop O.gad w (setup O B)).before
def Rules : Prop := Ruled fun ρ _ _ _ _ O _ B v g N => ∀ A,
  Tok.Entries (table B A) (ρ.K * Tok.farOne O.gad (setup O B)) (xT O v g N) (eT O v g N) ∧
  Tok.Marks (table B A) (g.mark 1 (N + 2))
def After : Prop := Ruled fun ρ n _ _ _ O w B v g N => ∃ p, (hop O.gad w (setup O B)).after ≤ p + n * ρ.K * O.lost ∧
  Near p ((drawn (lateHead O) O.serves).chance B) (xT O v g N) (eT O v g N)
def Gaps : Prop := Each fun ρ n _ _ _ O w B => let H := hop O.gad w (setup O B)
  ∀ A y b θ i, let col := fun (V₁ V₂ : ℝ) test => Lat.atColumn (gauss₂ √V₁ √V₂) image test i A y
  let run := fun M pre => ENNReal.ofReal (odds ((solver O M pre).run B (A, y)))
  col ρ.vc1 ρ.vc2 (fun A => H.testU A θ) = run 0 (cols O θ i) ∧
  col ρ.vc1 ρ.vc2 (fun A D => Ex (sides ρ n) fun κ => H.testN A b θ κ D) = run 0 (never O b θ i) ∧
  (∀ θ', col w.one.P w.two.P (fun A D => Ex (sides ρ n) fun κ => H.testS A b θ θ' κ D) = run 0 (mates O w b θ θ' i)) ∧
  ∀ M z : ℕ, z ≤ M + 1 → col w.one.Z w.two.Z (fun A y => Ex (sides ρ n) fun κ =>
    H.testA A (z / (M + 1)) κ (Tok.lift O.gad w b A y)) = run M (marks O w z b i)
def Mixes : Prop := Each fun ρ n _ _ _ O _ B => ∀ (ι : Type) (I : Finset ι) (x : ι → ℝ) M
  (cast : ι → Mat → Vec 8 Fq → PMF (Cast ρ n)) A y, (∀ i A y, ∀ c ∈ (cast i A y).support, c.flip = false) → ∑ i ∈ I, |x i| ≠ 0 →
  ENNReal.ofReal (odds ((solver O M (mixed I x cast)).run B (A, y))) =
    Lat.joined I x (fun i A y => .ofReal (odds ((solver O M (cast i)).run B (A, y)))) A y
/-- The main claim of this module, for 1 to 2^68 commitments and rates that meet Ok: the chance with real commitments is
at most bound at the chance with the types U and G. -/
def Jump : Prop := Ruled fun ρ n _ _ _ O w B v g N => 1 ≤ n → n ≤ 2 ^ 68 → ∀ r : Rates, r.Ok (g.mark 1 (N + 2)) →
  (drawn (fun A => (bodies ρ true).map (realHead A)) fun _ => True).chance B ≤
    bound O w r B v g N ((drawn (lateHead O) O.serves).chance B)
/-- A solver answers an oracle call from the matrix and its cast by at most two calls of private tables, and a message by
at most 3 K + 4. This holds for every first step. -/
def Shape : Prop := ∀ (ρ : Row) (n : ℕ) (Cn : Type) [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) M pre,
  let L := solver (n := n) O M pre
  (∃ ans, L.Reads Call.isOra (fun _ => false) (·.1) ans fun _ => 2) ∧
  L.Steps Call.isOra (fun _ => true) (fun _ => True) (3 * ρ.K + 4) ∧
  ∀ z, ∃ (_ : Fintype (L.V z)) (_ : Nonempty (L.V z)), L.ν z = unif (L.V z)
end Tokens
end Rime.Mldsa87
