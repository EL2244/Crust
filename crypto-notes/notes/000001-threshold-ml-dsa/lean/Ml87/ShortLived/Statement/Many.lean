import Ml87.ShortLived.Statement.Bound
import Ml87.Common.Ladder.Statement.Plant
import Ml87.Common.Tools.GaussTheta
-- A copy of `ShortLived.Statement.Many` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Many honest signers, and one SelfTargetMSIS target for all of them

The adversary of this game makes up to `U` honest signers of the kind of `ShortLived.Statement.Game` and plays each as
there, on one matrix and one `H`. It wins with a forgery under the key of the signer that it names, with more distinct
points than that signer has sessions on the message's digest.

Its bound has one term of SelfTargetMSIS and `U` terms of MLWE with a wider secret. A factor `stepFactor^U` stands on all
terms, which `ShortLived.Statement.ManyRows` bounds by `1 + 2^-23` at the rows for `U ≤ 2^40`, and which grows beyond (1.62 at
`U = 2^64`); `U` also enters the statistical terms. The proof turns the signers ideal one at a time, from the last made to the first:
an ideal signer has a uniform key vector and answers from hints on a share that the key does not hold, with its points
set. A step is the one-signer chain of `ShortLived.Proof.Plan` among signers that are real or ideal, except that the share
given its copy, a Gaussian of width at least `(6.5, 4.2)` at the rows, is split into a Gaussian of width `σ₀` and the rest
(`Common.Gauss.conv_gauss`), so that the step pays MLWE with the secret `D_σ₀` (MLWE-G). When all are ideal, each key
vector is planted from one uniform target (`Common.Ladder.plantedKey`, at a statistical cost), and a forgery solves
ML-DSA-87's own SelfTargetMSIS, in its form with two calls of `H`, once. A signer's ideal form programs points, so that the reductions keep a table of set
points over `H`.

**Limits.** The signers hold different keys: two signers with one key are a bad event of the proof, so the co-signers of a
key are played by the adversary, and a protocol pays a union over the groups of runs that it hands to this game. The game has
no corruption, which a protocol's layer adds by playing the other parties itself, and all signers share one set of
parameters. MLWE-G is an assumption of its own for each `σ₀` that `Splits` admits, narrow ones among them; the rows take
`σ₀ = (6.1, 3.3)`, wider than the stock secret, whose deviation is 1.41, and no claim here relates it to ML-DSA-87's own
MLWE. `Common.Ladder.PlantedSize` bounds `plantLoss` by `2^-190` for a uniform matrix. `Bound` is for classical adversaries,
and `BoundRules` for any that meet the rules on oracles; `ShortLived.Statement.ManyQuantum` reads it against quantum
adversaries (`BoundQuantum`) and shows each reduction a quantum program (`Solvers`), where the reductions' calls of `H` are
counted. Lean counts calls and not work: for each signer that is made, a reduction reads up to `cap` challenges ahead. An
ideal signer draws `3840 (cap + 1)` discrete Gaussians; the split signer of step `j` draws `3840 (cap + 2)` discrete ones
and continuous ones, among them correlated Gaussians of total dimension `3840 cap`. No term covers finite precision. -/
noncomputable section
namespace ShortLived.Many
open Common Common.Ladder ShortLived Classical Finset Function
open scoped ENNReal

/-! ## The game -/
/-- The adversary calls `H`, makes a new signer, or makes a move of `ShortLived.Move` at the signer that it names. -/
inductive Move (X Off : Type) | hash (x : Bytes) | new | signer (j : ℕ) (m : ShortLived.Move X Off)
/-- A new signer gets its number, the first free one while fewer than `U` exist. -/
abbrev Move.Reply {X Off : Type} : Move X Off → Type
  | .hash _ => Out | .new => Option ℕ | .signer _ m => m.Reply
def Move.isHash {X Off : Type} : Move X Off → Bool | .hash _ => true | .signer _ (.hash _) => true | _ => false
variable (S : Signer)
/-- A refused move: `none`, or for a call of `H` the call itself. -/
def refuse (hash : Bytes → Prg Out) : (m : ShortLived.Move S.X S.Off) → Prg m.Reply
  | .hash x => hash x | .key .. => pure none | .open .. => pure none | .answer _ => pure none
/-- The steps of `ShortLived.step`, with the hash `hash` in place of `H`. -/
def stepWith (hash : Bytes → Prg Out) (a : Rho × Mat) : (x : ShortLived.Move S.X S.Off) → State S → Prg (x.Reply × State S)
  | .hash x, st => (·, st) <$> hash x
  | .key r o, st => pure (match st.t with
    | none => (some (image a.2 (rotP r st.s) + o), { st with t := some (image a.2 (rotP r st.s) + o), r := r })
    | some _ => (none, st))
  | .open k msg g o, st => match st.t, st.sessions k with
    | some t, none => if k < S.cap then do
        let y ← sample S.nonce
        let x := S.form (image a.2 (rotP g y))
        let mu ← digest hash (PK.of a t) msg
        let (_, c) ← challengeOf hash mu (S.point o x)
        pure (some x, { st with sessions := update st.sessions k (some ⟨mu, c, y.1, g⟩) })
      else pure (none, st)
    | _, _ => pure (none, st)
  | .answer k, st => pure (match st.sessions k with
    | some e => if ∀ j, load st.sessions k j ≤ S.B * 2 ^ 32 then (some (rot e.g e.y + scale e.c (rot st.r st.s.1)), st)
      else (none, st)
    | none => (none, st))
/-- The signers by number, and the next free number. -/
structure Signers (S : Signer) where (slots : ℕ → Option (State S)) (next : ℕ)
/-- The game's steps, for at most `U` signers. -/
def step (U : ℕ) (a : Rho × Mat) : (x : Move S.X S.Off) → Signers S → Prg (x.Reply × Signers S)
  | .hash x, g => (·, g) <$> call x
  | .new, g => if g.next < U then do
      let s ← sample S.share
      pure (some g.next, ⟨update g.slots g.next (some ⟨s, none, 0, fun _ => none⟩), g.next + 1⟩)
    else pure (none, g)
  | .signer j m, g => match g.slots j with
    | some st => (fun r => (r.1, { g with slots := update g.slots j (some r.2) })) <$> ShortLived.step S a m st
    | none => (·, g) <$> refuse S call m
/-- The adversary names a signer and outputs a formatted message with signatures. -/
abbrev Adversary := Rho × Mat → Prog (Move S.X S.Off) Move.Reply (ℕ × Bytes × List Sig)
/-- A win: the named signer exists and `winsWith` holds for it. -/
def wins (hash : Bytes → Prg Out) (a : Rho × Mat) (out : ℕ × Bytes × List Sig) (t : ℕ → Option (Vec 8 Fq))
    (sessions : ℕ → ℕ → Option Session) : Prg Prop :=
  winsWith S hash a out.2 (t out.1) (sessions out.1)
def game (U : ℕ) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat))
  let r ← (𝒜 a).serve (step S U a) ⟨fun _ => none, 0⟩
  wins S call a r.1 (fun j => (r.2.slots j).bind (·.t)) fun j k => (r.2.slots j).bind (·.sessions k)
def chance (U : ℕ) (𝒜 : Adversary S) : ℝ := Pr (game S U 𝒜)

/-! ## The reductions -/
/-- A signer inside a reduction: the real one on its state, or the simulated one of `simStep` on fixed values. -/
inductive Slot (S : Signer)
  | real (st : State S) | sim (p : Fixed) (t : Option (Vec 8 Fq × Vec 8 Fq)) (sessions : ℕ → Option Session)
def Slot.key {S : Signer} : Slot S → Option (Vec 8 Fq) | .real st => st.t | .sim _ t _ => t.map (·.1)
def Slot.sessions {S : Signer} : Slot S → ℕ → Option Session | .real st => st.sessions | .sim _ _ ss => ss
/-- The points set so far, the signers with the shift of each planted key, and the next free number. -/
structure Desk (S : Signer) where
  (table : Bytes → Option Out) (slots : ℕ → Option (Slot S)) (shifts : ℕ → Vec 7 ℤ) (next : ℕ)
def Desk.empty {S : Signer} : Desk S := ⟨fun _ => none, fun _ => none, fun _ => 0, 0⟩
/-- A reduction's host. `make j` draws signer `j` when it is made, with a shift; `H` is read through the set points. -/
def simHost (U : ℕ) (a : Rho × Mat) (make : ℕ → Prg (Slot S × Vec 7 ℤ)) :
    (x : Move S.X S.Off) → Desk S → Prg (x.Reply × Desk S)
  | .hash x, d => (·, d) <$> look d.table x
  | .new, d => if d.next < U then do
      let m ← make d.next
      pure (some d.next, ⟨d.table, update d.slots d.next (some m.1), update d.shifts d.next m.2, d.next + 1⟩)
    else pure (none, d)
  | .signer j m, d => match d.slots j with
    | some (.real st) =>
      (fun r => (r.1, { d with slots := update d.slots j (some (.real r.2)) })) <$> stepWith S (look d.table) a m st
    | some (.sim p t ss) =>
      (fun r => (r.1, ⟨r.2.table, update d.slots j (some (.sim p r.2.t r.2.sessions)), d.shifts, d.next⟩)) <$>
        simStep S a p m ⟨d.table, t, ss⟩
    | none => (·, d) <$> refuse S (look d.table) m
/-- The run of the adversary on a reduction's host, and the win read through the set points. -/
def played (U : ℕ) (𝒜 : Adversary S) (a : Rho × Mat) (make : ℕ → Prg (Slot S × Vec 7 ℤ)) :
    Prg ((ℕ × Bytes × List Sig) × Desk S) := (𝒜 a).serve (simHost S U a make) .empty
def winsOn (a : Rho × Mat) (r : (ℕ × Bytes × List Sig) × Desk S) : Prg Prop :=
  wins S (look r.2.table) a r.1 (fun j => (r.2.slots j).bind Slot.key) fun j k => (r.2.slots j).bind (·.sessions k)
/-- A real signer with a share from the signer's own distribution. -/
def realSlot : Prg (Slot S × Vec 7 ℤ) := do
  let s ← sample S.share; pure (.real ⟨s, none, 0, fun _ => none⟩, 0)
/-- An ideal signer: its key at the request `o` is `key o` with its image part, and its hints are real on a share that the
key does not hold. -/
def idealSlot (W : Widths) (key : Vec 8 Fq → Vec 8 Fq × Vec 8 Fq) (shift : Vec 7 ℤ) : Prg (Slot S × Vec 7 ℤ) := do
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let s ← sample (gauss₂ W.s1 W.s2)
  let ys ← sample (each S.cap fun _ => gauss₂ W.y1 W.y2)
  let h k := if hk : k < S.cap then (scale (cs' k) s.1 + (ys ⟨k, hk⟩).1, scale (cs' k) s.2 + (ys ⟨k, hk⟩).2) else 0
  pure (.sim ⟨key, outs, cs, cs', h⟩ none fun _ => none, shift)
/-- The widths `σ'` of the rest, when the share given its copy is split into a Gaussian of width `σ₀` and the rest. -/
def rest (W : Widths) (B : ℝ) (σ0 : ℝ × ℝ) : ℝ × ℝ :=
  (√(Widths.post B W.s1 W.y1 ^ 2 - σ0.1 ^ 2), √(Widths.post B W.s2 W.y2 ^ 2 - σ0.2 ^ 2))
/-- The signer of step `j`: its key's image part is the challenge plus the image of the rest of the share given its copy,
and its hints come from the copy. -/
def splitSlot (W : Widths) (σ0 : ℝ × ℝ) (b : Vec 8 Fq) (a : Rho × Mat) : Prg (Slot S × Vec 7 ℤ) := do
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let x ← sample (copiedWith W S.B (gaussAt (rest W S.B σ0).1 (rest W S.B σ0).2) fun k : Fin S.cap => cs' k)
  let t := b + image a.2 x.1
  pure (.sim ⟨fun o => (t + o, t), outs, cs, cs', fun k => if hk : k < S.cap then x.2 ⟨k, hk⟩ else 0⟩ none fun _ => none, 0)
variable {S}
/-- MLWE with the secret `D_σ₀`, on ML-DSA-87's matrix. -/
def mlweG (σ0 : ℝ × ℝ) := World.rom.mlwe (gauss₂ σ0.1 σ0.2)
/-- **The MLWE-G reduction of step `j`.** Signers before `j` are real, signer `j` takes the challenge, and later signers are
ideal with uniform keys. So a reduction of a larger game that makes a signer at each of its events plays the real game up to
event `j`. -/
def toKeyG (W : Widths) (σ0 : ℝ × ℝ) (U j : ℕ) (𝒜 : Adversary S) : World.rom.Distinguisher (Vec 8 Fq) := fun a b => do
  let make (i : ℕ) : Prg (Slot S × Vec 7 ℤ) := if i < j then realSlot S
    else if i = j then splitSlot S W σ0 b a else do
      let t ← sample (unif (Vec 8 Fq)); idealSlot S W (fun o => (t + o, t)) 0
  winsOn S a (← played S U 𝒜 a make)
/-- An adversary of a larger game, which adds its own verdict to its output. -/
abbrev Judged (S : Signer) := Rho × Mat → Prog (Move S.X S.Off) Move.Reply (Prop × ℕ × Bytes × List Sig)
/-- The same adversary without its verdict. -/
def Judged.out (𝒜 : Judged S) : Adversary S := fun a => (·.2) <$> 𝒜 a
/-- **The MLWE-G reduction of step `j` for a larger game.** The signers are those of `toKeyG`, and it accepts on the verdict. -/
def toKeyT (W : Widths) (σ0 : ℝ × ℝ) (U j : ℕ) (𝒜 : Judged S) : World.rom.Distinguisher (Vec 8 Fq) := fun a b =>
  let make (i : ℕ) : Prg (Slot S × Vec 7 ℤ) := if i < j then realSlot S
    else if i = j then splitSlot S W σ0 b a else do
      let t ← sample (unif (Vec 8 Fq)); idealSlot S W (fun o => (t + o, t)) 0
  (·.1.1) <$> (𝒜 a).serve (simHost S U a make) .empty
/-- **The SelfTargetMSIS reduction.** Every signer is ideal, with a key planted from the target by a wide shift; the output
is a signature of the named signer whose point was not set, with the shift taken out of `z`. -/
def toSisMany (W : Widths) (U : ℕ) (𝒜 : Adversary S) (a : Rho × Mat) (t : Vec 8 Fq) : World.rom.Prog World.Target := do
  let make (_ : ℕ) : Prg (Slot S × Vec 7 ℤ) := do
    let g ← sample wideShift; let k ← sample (plantedKey a.2 t g)
    idealSlot S W (fun o => (k, k - o)) g
  let r ← played S U 𝒜 a make
  let key := ((r.2.slots r.1.1).bind Slot.key).getD 0
  let found ← r.1.2.2.mapM fun sg => do
    let x ← recompute (look r.2.table) (PK.of a key) r.1.2.1 sg; pure (x.1, x.2.1, sg.z - scale x.2.2 (modq (r.2.shifts r.1.1)))
  pure ((found.find? fun x => r.2.table (x.1 ++ w1Encode x.2.1) = none).getD ([], 0, 0))

/-! ## The bound -/
variable (S)
/-- The widths `σ₀` lie under the posterior widths, and the split is smooth: `2 post ≤ σ₀ σ'` in each part. -/
def Splits (W : Widths) (σ0 : ℝ × ℝ) : Prop := 0 < σ0.1 ∧ 0 < σ0.2 ∧
  σ0.1 < Widths.post S.B W.s1 W.y1 ∧ σ0.2 < Widths.post S.B W.s2 W.y2 ∧
  2 * Widths.post S.B W.s1 W.y1 ≤ σ0.1 * (rest W S.B σ0).1 ∧ 2 * Widths.post S.B W.s2 W.y2 ≤ σ0.2 * (rest W S.B σ0).2
/-- The factor of one rounding of the hints at width 2, as in `ShortLived.Proof.Plan`. -/
def chi : ℝ := Real.exp (2 * (S.cap + 1) * 3840 / 2 ^ 100)
/-- The factors of one step before the swap of MLWE-G: the sampler's excess on one signer's draws, the rounding of the
hints, and the split of the share given its copy. -/
def preFactor (eS : ℝ) : ℝ := (1 + eS) ^ (S.cap + 1) * chi S *
  ((1 + Common.Gauss.delta 2) / (1 - Common.Gauss.delta 2)) ^ 3840
/-- All factors of one step: the rounding of the hints on the way back too. -/
def stepFactor (eS : ℝ) : ℝ := preFactor S eS * chi S
/-- The calls of `H` in a game with `U` signers, the adversary's `q` and the game's own. -/
def calls (U q w : ℕ) : ℕ := q + U * (6 * S.cap + 2) + 8 * w + 4
/-- The right side of the bound. The factor on MLWE-G at step `j` is that of the steps before it and of its own part before
the swap, since that term is a signed advantage. -/
def side (W : Widths) (σ0 : ℝ × ℝ) (eS μ : ℝ) (U q w : ℕ) (𝒜 : Adversary S) : ℝ :=
  ∑ j ∈ Finset.range U, stepFactor S eS ^ (U - 1 - j) *
      (S.cap * (2 * calls S U q w + 4 * S.cap + 4) * μ + preFactor S eS * mlweG σ0 (toKeyG W σ0 U j 𝒜)) +
    stepFactor S eS ^ U * (World.rom.stmsis87 (toSisMany W U 𝒜) + U * Ladder.World.plantLoss World.rom +
      U ^ 2 / 2 ^ 15357 + (calls S U q w : ℝ) ^ 2 / 2 ^ 512)
/-- **Many signers**, against classical adversaries. -/
def Bound : Prop := ∀ (S : Signer) (W : Widths) (σ0 : ℝ × ℝ) (eS μ : ℝ) (U : ℕ), S.Fit W eS μ → Splits S W σ0 →
  ∀ (𝒜 : Adversary S) (q w : ℕ), (∀ a, (𝒜 a).Calls Move.isHash q) → (∀ a, Leaves (fun r => r.2.2.length ≤ w) (𝒜 a)) →
  chance S U 𝒜 ≤ side S W σ0 eS μ U q w 𝒜
/-- The right side under the rules `v` on oracles. A step pays for the at most `U cap` points that the other signers write
and for the rule on set points, with the other signers' `5 U cap` calls of `H` among the game's own. The end pays a
collision of digests and a value of `H` that begins as a signer's encoded key does. -/
def sideRules (W : Widths) (σ0 : ℝ × ℝ) (eS μ : ℝ) (U w : ℕ) (𝒜 : Adversary S) (v : Rules) : ℝ :=
  ∑ j ∈ Finset.range U, stepFactor S eS ^ (U - 1 - j) *
      (S.cap * (U * S.cap) * μ + v.set 1 (5 * U * S.cap + 4 * S.cap + 8 * w + 8) S.cap (S.cap * μ) +
        preFactor S eS * mlweG σ0 (toKeyG W σ0 U j 𝒜)) +
    stepFactor S eS ^ U * (World.rom.stmsis87 (toSisMany W U 𝒜) + U * Ladder.World.plantLoss World.rom +
      U ^ 2 / 2 ^ 15357 + v.collide 1 (5 * U * S.cap + 2) (1 / 2 ^ 512) + max 0 (v.search 1 (5 * U * S.cap + 2) (U / 2 ^ 512)))
/-- **Many signers, under the rules on oracles.** The adversary's calls of `H` enter only through `v`. -/
def BoundRules : Prop := ∀ (S : Signer) (W : Widths) (σ0 : ℝ × ℝ) (eS μ : ℝ) (U : ℕ), S.Fit W eS μ → Splits S W σ0 →
  ∀ (𝒜 : Adversary S) (w : ℕ) (v : Rules), (∀ a, Leaves (fun r => r.2.2.length ≤ w) (𝒜 a)) → v.Bounds Move.isHash 𝒜 →
  chance S U 𝒜 ≤ sideRules S W σ0 eS μ U w 𝒜 v
end ShortLived.Many
