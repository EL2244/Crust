import Rime.Mldsa87.Proof.CommitmentBox.Spec
/-! # The stamped form: the ideal box, and the solvers of MLWE and SelfTargetMSIS

The ideal box signs from the image t_* of the hidden piece alone. It holds FIPS 204's hash, the table of names, and
the digits and offsets of active commitments. The caller says whether a commitment fits, and the layer toIdeal says so
if it has type G and each honest signer has a listed commitment. In this module T is the cap on commitments, not the
threshold. Each attempt has one coin for each honest signer, of chance 1/M on a grid. In the mode planted, at an
attempt whose coins are all true, the box fixes the challenge first, opens the cell by the sampler, and programs the
digits and the hash. Both solvers run the sampler O.sum, also inside their answers to oracle calls, and no program
here gives it. The chain ends at SelfTargetMSIS alone, with no end at key-only forgery. -/
open Common.Hop Rime.Lemmas.OneRound Rime.Mldsa87.Constants Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87
open Classical Finset Function Shared.Games Common
open Rime.Lemmas.Hybrids (cond)
open Rime.Mldsa87.Box (head Named)
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)
/-- One discrete Gaussian with the variances of a sum of h cores and h free parts, around the centre that c and e give. -/
def sumLaw (ρ : Row) (h : ℕ) (c : Challenge) (e : Pair) : PMF Pair :=
  gaussAt √(h * (32 * ρ.V + ρ.vx1)) √(h * (ρ.V + ρ.vx2)) (centre ρ.L c e)
/-- The cell of Z at the offset o, under the digits u. -/
def Opener.cell (A : Mat) (o : Vec 8 Fq) (Z : Pair) (u : Digits ρ) : Bound 13 := encode 13 (image A Z - o - mix u (O.gad A))
/-- The largest distance of sum from its law, over good matrices, served cells, numbers of signers from 1 to the
threshold, challenges that pass the filter, centres and offsets. -/
def Opener.farSum : ℝ := (⨆ (A) (d) (h) (c) (e) (o) (_ : Lat.Good ρ.V A ∧ O.serves d ∧ 1 ≤ h ∧ h ≤ ρ.t ∧ admissible ρ.filt c),
  tv (Lat.late (sumLaw ρ h c e) (O.cell A o) O.φ d) ((unif Cn).map (O.sum A h c e o d))).toReal
namespace Ideal
/-- Whether the commitment fits, its honest signers H with its own party, the total, its cells d, the sums P of the other
honest signers' images, and the part e of the honest shares that the hidden piece does not give. -/
structure Slot (ρ : Row) where
  (fits : Bool) (H : Finset (Fin ρ.n)) (lead : Fin ρ.n) (total : Parts ρ) (d : Tops ρ) (P : Fin ρ.K → Vec 8 Fq) (e : Pair)
/-- deal takes the sum of the other images and shows t_*. plant makes a commitment active. peek is the Sign of party i on
an entry of a commitment that fits. It gives none for a refusal, some none for an abort, and else the flags, with the
sum of the honest responses, before the masks and without the mixed columns, for each attempt that all honest signers
have now accepted. -/
inductive Call (ρ : Row) (T : ℕ)
  | f (y : Bytes) | gm (h : B 55) | digits (tk : Fin T) (mu : Dig) (k : Fin ρ.K) | offset (tk : Fin T) (mu : Dig) (k : Fin ρ.K)
  | deal (rest : Vec 8 Fq) | plant (tk : Fin T) (a : Slot ρ) | peek (tk : Fin T) (mu : Dig) (i : Fin ρ.n)
abbrev Call.Reply : Call ρ T → Type
  | f _ => Out | gm _ => B 9 | digits .. => Digits ρ | offset .. => Offsets | deal _ => Option (Vec 8 Fq) | plant .. => Bool
  | peek .. => Option (Option (Fin ρ.K → Bool × Option (Vec 7 Fq)))
def Call.isOra : Call ρ T → Bool | f _ | gm _ | digits .. | offset .. => true | _ => false
abbrev Caller (ρ : Row) (T : ℕ) := Key × Mat → Prog (Call ρ T) Call.Reply (Dig × Bytes)
/-- What fixes the laws of an active commitment's entries, beside the hash at c̃. -/
structure Data (ρ : Row) where (A : Mat) (t : Vec 8 Fq) (a : Slot ρ)
/-- The address of an entry, which may hold its data. -/
abbrev Addr (ρ : Row) (T : ℕ) := Option (Data ρ) × Fin T × Dig
/-- The tables: FIPS 204's hash, the table of names, and for each entry its digits and offsets (seed), its coins, its
planted answers (own) and the coins of the sampler (dice). -/
inductive Cell (ρ : Row) (T : ℕ)
  | f (y : Bytes) | gm (h : B 55) | seed (x : Addr ρ T) | coins (x : Addr ρ T) | own (x : Addr ρ T) | dice (x : Addr ρ T)
abbrev Cell.Ans (Cn : Type) : Cell ρ T → Type
  | f _ => Out | gm _ => B 9 | seed _ => Fin ρ.K → Digits ρ × Offsets | coins _ => Fin ρ.K → Fin ρ.n → Fin (2 ^ 128)
  | own _ => Fin ρ.K → Out | dice _ => Fin ρ.K → Cn
def Cell.law : (z : Cell ρ T) → PMF (z.Ans Cn) | f _ | gm _ | seed _ | coins _ | own _ | dice _ => unif _
abbrev X (ρ : Row) (T : ℕ) (Cn : Type) := Prog (Cell ρ T) (Cell.Ans Cn)
def cell (z : Cell ρ T) : X ρ T Cn (z.Ans Cn) := call z
/-- first has addresses with no data. plain and planted stop at a release whose input another attempt of the entry shares,
and planted programs the hash. -/
inductive Mode | first | plain | planted deriving DecidableEq
abbrev Slots (ρ : Row) (T : ℕ) := Fin T → Option (Data ρ)
/-- dealt holds t_* and the key. used tk i is some none after an abort, and some (some μ) after an answer on μ. -/
structure State (ρ : Row) (T : ℕ) where
  (rho : Key) (A : Mat) (star : Vec 8 Fq → Vec 8 Fq) (dealt : Option (Vec 8 Fq × Vec 8 Fq)) (lost : Bool) (slots : Slots ρ T)
  (used : Fin T → Fin ρ.n → Option (Option Dig)) (given : List Bytes)
/-- A coin is true with the chance Row.rate. -/
def heads (ρ : Row) (r : Fin (2 ^ 128)) : Bool := r.val < ⌊2 ^ 128 / ρ.M⌋₊
variable (m : Mode) (d : Data ρ) (tk : Fin T) (mu : Dig)
def addr : Addr ρ T := (if m = .first then none else some d, tk, mu)
/-- The commitment fits, and all coins of attempt k are true. -/
def Data.All (β : Fin ρ.K → Fin ρ.n → Fin (2 ^ 128)) (k : Fin ρ.K) : Prop := d.a.fits ∧ ∀ j ∈ d.a.H, heads ρ (β k j)
/-- c t_* plus the other honest signers' images. -/
def Data.offset (k : Fin ρ.K) (c : Challenge) : Vec 8 Fq := scale c d.t + d.a.P k
/-- The law of the sum at a release, given the digits and the challenge. -/
def Data.law (k : Fin ρ.K) (u : Digits ρ) (c : Challenge) : PMF Pair :=
  Lemmas.Hybrids.cond (sumLaw ρ #d.a.H c d.a.e) fun Z => O.cell d.A (d.offset k c) Z u = d.a.d k
/-- The coins, the planted answers and the sampler's coins of an entry. -/
structure Hidden (ρ : Row) (Cn : Type) where (β : Fin ρ.K → Fin ρ.n → Fin (2 ^ 128)) (own : Fin ρ.K → Out) (dice : Fin ρ.K → Cn)
/-- These values, which the mode planted alone reads at an oracle call. -/
def hidden : X ρ T Cn (Option (Hidden ρ Cn)) := let x := addr m d tk mu
  if m = .planted then do pure (some ⟨← cell (.coins x), ← cell (.own x), ← cell (.dice x)⟩) else pure none
/-- The sampler's result on the planted challenge of attempt k, if all its coins are true and the challenge passes the
filter. -/
def opened (h : Option (Hidden ρ Cn)) (k : Fin ρ.K) : X ρ T Cn (Option (Digits ρ × Option Pair)) :=
  (h.filter (d.All ·.β k)).elim (pure none) fun h => (fun y => (challenge ρ.filt y).map fun c =>
    O.sum d.A #d.a.H c d.a.e (d.offset k c) (d.a.d k) (h.dice k)) <$> cell (.f (take 64 (h.own k)))
/-- The sampler's results, the digits and the challenge inputs of an entry. -/
structure View (ρ : Row) where (r : Fin ρ.K → Option (Digits ρ × Option Pair)) (u : Mixes ρ) (x : Fin ρ.K → Bytes)
def view : X ρ T Cn (View ρ) := do
  let s ← cell (.seed (addr m d tk mu)); let r ← each ρ.K (opened O d (← hidden m d tk mu))
  let u (k : Fin ρ.K) := (r k).elim (s k).1 (·.1)
  pure ⟨r, u, fun k => pointAt d.A ρ.hidden mu (aim d.A d.a.total k (s k).2 (u k))⟩
/-- No other attempt of the entry has the input of attempt k. -/
def View.Lone (v : View ρ) (k : Fin ρ.K) : Prop := ∀ j, v.x j = v.x k → j = k
/-- The planted answer at y, if y is the input of an attempt with all coins true and a lone input, in the entry that its
first 64 bytes name. -/
def claim (s : Slots ρ T) (y : Bytes) : X ρ T Cn (Option Out) := if y.length = 1088 then do
    let mu : Dig := fun i => y.getD i 0; let g ← cell (.gm (head mu))
    if h : ∃ x : Fin T × Data ρ, Named x.1 mu g ∧ s x.1 = some x.2 then do
      let x := addr m h.choose.2 h.choose.1 mu; let v ← view O m h.choose.2 h.choose.1 mu
      let β ← cell (.coins x); let o ← cell (.own x)
      pure (if e : ∃ k, h.choose.2.All β k ∧ v.Lone k ∧ v.x k = y then some (o e.choose) else none)
    else pure none
  else pure none
/-- FIPS 204's hash, with the planted answers in the mode planted. -/
def read (s : Slots ρ T) (y : Bytes) : X ρ T Cn Out :=
  if m = .planted then claim O m s y >>= fun r => r.elim (cell (.f y)) pure else cell (.f y)
/-- The answers to oracle calls, from the data of active commitments alone. -/
def reading (s : Slots ρ T) : (x : Call ρ T) → X ρ T Cn x.Reply
  | .f y => read O m s y
  | .gm h => cell (.gm h)
  | .digits tk mu k => (s tk).elim (pure 0) fun d => do
    let u ← cell (.seed (addr m d tk mu)); pure ((← opened O d (← hidden m d tk mu) k).elim (u k).1 (·.1))
  | .offset tk mu k => (s tk).elim (pure (Classical.arbitrary _)) fun d => (fun u => (u k).2) <$> cell (.seed (addr m d tk mu))
  | .deal _ => pure none | .plant .. => pure false | .peek .. => pure none
/-- How the ideal box answers each call. -/
def answer : (x : Call ρ T) → State ρ T → X ρ T Cn (x.Reply × State ρ T)
  | .deal rest, s => pure <| if s.dealt = none then
      (some (s.star rest), { s with dealt := some (s.star rest, s.star rest + rest) }) else (none, s)
  | .plant tk a, s => pure <| match s.dealt with
    | some t => if s.slots tk = none ∧ (a.fits → a.lead ∈ a.H ∧ #a.H ≤ ρ.t ∧ ∀ k, O.serves (a.d k)) then
        (true, { s with slots := update s.slots tk (some ⟨s.A, t.1, a⟩) }) else (false, s)
    | none => (false, s)
  | .peek tk mu i, s => match s.slots tk with
    | some d => if ¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none then do
        if Named tk mu (← cell (.gm (head mu))) then do
          let v ← view O m d tk mu; let fail ← sample (each ρ.K fun _ => coin O.φ)
          let mark (r : Option Dig) := update s.used tk (update (s.used tk) i (some r))
          if i = d.a.lead ∧ ∃ k, (v.r k).elim (fail k) (·.2.isNone) then pure (some none, { s with used := mark none }) else do
            let p ← each ρ.K fun k => pick (read O m s.slots) ρ.filt (v.x k)
            let β ← cell (.coins (addr m d tk mu))
            let out (k : Fin ρ.K) : Prop := (p k).isSome ∧ d.All β k ∧ ∀ j ∈ d.a.H, mark (some mu) tk j = some (some mu)
            if m ≠ .first ∧ ∃ k, out k ∧ ¬ v.Lone k then pure (none, { s with lost := true }) else do
              let z ← sample (each ρ.K fun k => ((p k).filter fun _ => out k).elim (pure none) fun y =>
                (fun Z => some (modq Z.1 + scale y.c ((ρ.L : Fq)⁻¹ • modq d.a.e.1))) <$>
                  if m = .planted then pure (((v.r k).bind (·.2)).getD 0) else d.law O k (v.u k) y.c)
              pure (some (some fun k => ((p k).isSome && heads ρ (β k i), z k)),
                { s with used := mark (some mu), given := ((List.finRange ρ.K).filter (out ·)).map v.x ++ s.given })
        else pure (none, s)
      else pure (none, s)
    | none => pure (none, s)
  | x, s => (·, s) <$> reading O m s.slots x
/-- given: the forgery's input is not released. unset: no answer is, or would be, planted at it. -/
inductive Win | given | unset
/-- The verdict. -/
def ending (w : Win) (o : Dig × Bytes) (s : State ρ T) : X ρ T Cn Bool := s.dealt.elim (pure false) fun t => do
  (← accepted (read O m s.slots) ⟨s.rho, s.A, high t.2⟩ o.1 o.2).elim (pure false) fun x => match w with
    | .given => pure (decide (¬ s.lost ∧ x ∉ s.given))
    | .unset => (fun c => decide (¬ s.lost ∧ c = none)) <$> claim O m s.slots x
def blank (rho : Key) (A : Mat) (star : Vec 8 Fq → Vec 8 Fq) (lost : Bool) : State ρ T :=
  ⟨rho, A, star, none, lost, fun _ => none, fun _ _ => none, []⟩
variable (T)
/-- The ideal box. t_* is a sample of MLWE if real holds, and else uniform. With guard, the game is lost unless the matrix
is good. -/
def world (real guard : Bool) (m : Mode) (w : Win) : Game (Key × Mat) (Call.Reply (ρ := ρ) (T := T)) (Dig × Bytes) :=
  .on (Cell.law (Cn := Cn)) (do
    let i ← sample (unif (Key × Mat)); let t ← sample (if real then ρ.dist.exact.map (image i.2) else unif _)
    pure (i, blank i.1 i.2 (fun _ => t) (guard && decide (¬ Lat.Good ρ.V i.2)))) (answer O m) (ending O m w)

/-- The solver of MLWE at the widths of a piece. It uses the sample of its instance as t_*, keeps all tables as its own,
and accepts if the caller wins. -/
def toKey : Layer (Key × Mat) (Call.Reply (ρ := ρ) (T := T)) (Dig × Bytes) (Mat × Vec 8 Fq) Nothing Bool where
  σ := State ρ T
  Z := Cell ρ T
  V := Cell.Ans Cn
  ν := Cell.law
  first i := do let rho ← sample (unif Key); pure ((rho, i.1), blank rho i.1 (fun _ => i.2) false)
  host x s := lower (answer O .planted x s)
  last o s := lower (ending O .planted .given o s)
variable {T} in
/-- Calls of the base table of FIPS 204's hash go to the problem's hash. -/
def upper {α : Type} (p : X ρ T Cn α) : Prog (Bytes ⊕ Cell ρ T) (Two (fun _ => Out) (Cell.Ans Cn)) α :=
  p.via fun | .f y => call (Sum.inl y) | z => call (Sum.inr z)
/-- The solver of SelfTargetMSIS. It makes the target the group's key, and reads μ, w₁ and z off the forgery. For one hash
call it makes up to K + 1 calls of the problem's hash. -/
def toSis : Layer (Key × Mat) (Call.Reply (ρ := ρ) (T := T)) (Dig × Bytes) (Mat × Vec 8 Fq) (fun _ : Bytes => Out)
    (Bytes × Vec 8 (ZMod 16) × Vec 7 Fq) where
  σ := State ρ T
  Z := Cell ρ T
  V := Cell.Ans Cn
  ν := Cell.law
  first i := do let rho ← sample (unif Key); pure ((rho, i.1), blank rho i.1 (i.2 - ·) false)
  host x s := upper (answer O .planted x s)
  last o s := upper <| match s.dealt, Strong.sigDecode o.2 with
    | some t, some y => (fun r => (o.1.bytes, w1At ⟨s.rho, s.A, high t.2⟩ y (sampleInBall r), y.z)) <$> cell (.f y.ct)
    | _, _ => pure ([], 0, 0)

variable {T} (B : Caller ρ T) (v : Gains) (g : More) (N : ℕ)
/-- A bound on a layer's own calls for N messages. -/
def mine (ρ : Row) (N : ℕ) : ℕ := 4 * (ρ.K + 1) * (N + 2)
/-- The first of the pair of gains for planting: inputs that were met before, and the distance K farSum. -/
def xP (T : ℕ) : ℝ := let n := mine ρ N
  v.freshX 2 n T (ρ.K / 2 ^ 535) + v.hideX 2 n (ρ.K * O.farSum) + g.backX 2 n (ρ.K * O.farSum)
/-- The second of that pair. -/
def eP (T : ℕ) : ℝ := let n := mine ρ N
  v.freshE 2 n T (ρ.K / 2 ^ 535) + v.hideE 2 n (ρ.K * O.farSum) + g.backE 2 n (ρ.K * O.farSum)
/-- The gain of a search for an entry in which two attempts share an input. -/
def shared (ρ : Row) (v : Gains) (N : ℕ) : ℝ := max 0 (v.search 2 (mine ρ N) (ρ.K ^ 2 / 2 ^ 536))
/-- The bound on the ideal box: MLWE, 2^-3799 for a matrix that is not good, and SelfTargetMSIS with the factor 1 / (1 -
rate), under three steps of planting, plus shared. The weak win pays this factor too. -/
def bound : ℝ := let x := xP O v g N T; let e := eP O v g N T
  let unset := (√(selfTarget ((toSis T O).run B) + e) + x) ^ 2
  (√(mlweAt ρ.dist.exact ((toKey T O).run B) + 1 / 2 ^ 3799 + (√(1 / (1 - ρ.rate) * unset + e) + x) ^ 2 + e) + x) ^ 2
    + shared ρ v N
end Ideal
end Rime.Mldsa87
