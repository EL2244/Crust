import Ml87.Glaze.Game.Statement.EngineParts
import Ml87.Glaze.Game.Statement.Streams
-- A copy of `Glaze.Game.Statement.Cuts` at the constants of ML-DSA-87.
/-! # Glaze with oracles that are called part by part

In `Statement/All` and `Statement/Streams` one call of a stream or of the deal makes a solver draw a whole answer, and for Pool1 its size has no cap.
Here each oracle call names one part of an answer. The parties and the dealer read all parts where they read the whole, and the reductions keep
their tables part by part. These answers are cut: twists, `stream` and `whole` of the deal, the streams of Pool1 and Commit, and the coins of a block. Each other
answer is one part. `Statement/Twists` has the key-only forger, and `Statement/Parted` the bounds.

**Two changes on streams**, since a step of the model without them reads its stream before its checks. Commit checks first (`checked`), which changes no chance
(`SameGame`). A request for a pool of `2¹⁶` attempts or more does not run (`Capped`). No such pool gets coins (`OnEngine.Room`), so by reading a party refuses it.
Pool1 still reads its whole stream first, up to `2^31.6` bits also for a request that it refuses, and Pool5, Score and Prove read their short streams first.
**Counts.** A count of oracle calls now counts parts. By reading, one block of cSHAKE256 touches at most seven parts of these answers, so `2¹²⁸` calls may be `2^125.2`
blocks. The step from byte streams to parts is not written. `Cut.blocks` cuts a tape of bytes, such as the code reads. No reader of such a tape is
shown fair at this set. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image
open MoulinUnaided.EngineWire.Parts (Split)

/-! ## Cuts -/
/-- A value as finitely many parts, each with its distribution. -/
structure Cut (V : Type) extends Split V where [fin : Fintype ι]
attribute [instance] Cut.fin
namespace Cut
variable {V W I : Type}
/-- The value is one part. -/
@[reducible] def one (μ : PMF V) : Cut V := { ι := Unit, B _ := V, e := (Equiv.funUnique ..).symm, β _ := μ }
/-- The parts of both halves of a pair. -/
@[reducible] def both (σ : Cut V) (τ : Cut W) : Cut (V × W) where
  ι := σ.ι ⊕ τ.ι
  B := Two σ.B τ.B
  e := (σ.e.prodCongr τ.e).trans (Equiv.sumPiEquivProdPi (Two σ.B τ.B)).symm
  β | .inl i => σ.β i | .inr i => τ.β i
/-- The parts of all entries of a family. -/
@[reducible] def all [Fintype I] (σ : I → Cut V) : Cut (I → V) where
  ι := (i : I) × (σ i).ι
  B y := (σ y.1).B y.2
  e := (Equiv.piCongrRight fun i => (σ i).e).trans (Equiv.piCurry fun i => (σ i).B).symm
  β y := (σ y.1).β y.2
/-- The parts of another form of the value. -/
@[reducible] def along (e : V ≃ W) (σ : Cut W) : Cut V := { σ with e := e.trans σ.e }
/-- A tape of bytes, in blocks of cSHAKE256. -/
@[reducible] def blocks (k : ℕ) : Cut (Fin (k * 136) → Fin 256) :=
  .along ((finProdFinEquiv.symm.arrowCongr (.refl _)).trans (.curry ..)) (.all fun _ => .one (Common.unif _))
end Cut

/-! ## A protocol on oracles for parts -/
section
variable {τ : Types} {O α : Type} {RO : O → Type} (κ : (z : O) → Cut (RO z))
/-- A call names an oracle's point and one part of its answer. -/
abbrev Part := (z : O) × (κ z).ι
abbrev Part.Ans (y : Part κ) : Type := (κ y.1).B y.2
def Part.law (y : Part κ) : PMF y.Ans := (κ y.1).β y.2
/-- Reads all parts of an answer. -/
def gather (z : O) : Prog (Part κ) (Part.Ans κ) (RO z) := (κ z).e.symm <$> (univ : Finset (κ z).ι).toList.foldlM
  (fun v i => update v i <$> call (R := Part.Ans κ) ⟨z, i⟩) fun i => ((κ z).β i).support_nonempty.some
/-- The parties' code reads all parts where it calls an oracle. A step for which `early` names an answer gives it at once. -/
abbrev partScheme (S : Scheme τ O RO) (early : Command τ ⊕ S.In → S.State → Option (S.Out × List (Note τ))) :
    Scheme τ (Part κ) (Part.Ans κ) := { S with
  setup := S.setup.via (gather κ)
  step i run x c s := (early x s).elim ((S.step i run x c s).via fun
    | .inl z => onOracles (gather κ z) | .inr y => call (R := Two (Part.Ans κ) S.Ans) (.inr y)) fun y => pure (y, s)
  ideal bad c x z := (S.ideal bad c x z).via (gather κ)
  verify pub k m s := (S.verify pub k m s).via (gather κ) }
variable {S : Scheme τ O RO} {early : Command τ ⊕ S.In → S.State → Option (S.Out × List (Note τ))} (ok : Command τ ⊕ S.In → Prop)
/-- The same log, read as one of `S`. -/
def wholeLog (w : Log (partScheme κ S early)) : Log S := ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩
/-- The rules of `M`, where steps run on inputs that meet `ok` alone. -/
def partModel (M : Model S) : Model (partScheme κ S early) :=
  ⟨M.tolerates, fun w => M.corruptible (wholeLog κ w), M.mobile, fun w i run x => ok x ∧ M.allows (wholeLog κ w) i run x⟩
/-- The adversary that reads the whole answer and keeps the part. It drops the steps on other inputs. -/
def readWhole (A : Adversary (partScheme κ S early) α) : Adversary S α := fun x =>
  let move (y : Move S) : Prog (Move S) Move.Reply y.Reply := call y
  (A x).via fun
    | .oracle y => ((κ y.1).e · y.2) <$> move (.oracle y.1)
    | .step i run y => if ok y then move (.step i run y) else pure none
    | .corrupt i => move (.corrupt i) | .ideal c y => move (.ideal c y)
/-- Where `early` names an answer, the step of `S` calls oracles alone, gives this answer and keeps its state. -/
def Early (S : Scheme τ O RO) (early : Command τ ⊕ S.In → S.State → Option (S.Out × List (Note τ))) : Prop :=
  ∀ i run x c s, ∀ y ∈ early x s, ∃ p : Prog O RO Unit, S.step i run x c s = (fun _ => (y, s)) <$> onOracles p
end
variable {Γ : Setting} {ρ : Row}
/-- A protocol over the ideal coins, on oracles for parts. -/
abbrev OnEngine.Above.parted (P : Above Γ) (κ : (z : P.O) → Cut (P.RO z))
    (early : Command (types Γ) ⊕ P.scheme.In → P.scheme.State → Option (P.scheme.Out × List (Note (types Γ)))) : Above Γ where
  ν := Part.law κ
  S := partScheme κ P.scheme early
  setup := (partScheme κ P.scheme early).setup
  step := (partScheme κ P.scheme early).step

/-! ## The cuts of twists, of the deal and of the streams -/
section
variable (ω : Cut Γ.R.Word)
/-- The parts of a twist are those of its word, each row of coins, and the two shifts. -/
@[reducible] def twistCut : Cut (Twist Γ.R) := .along ⟨fun w => (w.word, w.coins, w.shift, w.shift'), fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩,
  fun _ => rfl, fun _ => rfl⟩ (.both ω (.both (.all fun _ => .one (Common.unif _)) (.one (Common.unif _))))
/-- The word of the printed rotation has one part for each vector. -/
@[reducible] def vectors : Cut Rotation.spec.Word := .all fun t => .one (Spec.kept t)
@[reducible] def glazeCut : (z : (glaze Γ).O) → Cut ((glaze Γ).RO z)
  | .inr (.inl (.inr (.tossOut ..))) => twistCut ω | z => .one ((glaze Γ).ν z)
/-- A call for one part of a twist, by toss seed, party and attempt. -/
abbrev Spin := Part (RO := fun _ : Dig × Party Γ.ρ × ℕ => Twist Γ.R) fun _ => twistCut ω
/-- An adversary that may also call for one part of a twist. -/
abbrev Spinner {O : Type} {RO : O → Type} (S : Scheme (types Γ) O RO) (α : Type) :=
  (types Γ).Pub × (Party Γ.ρ → Option S.State) → Prog (Move S ⊕ Spin ω) (Two Move.Reply (Part.Ans _)) α
variable {ω} {D : Draws Γ.Δ Γ.R}
/-- A call for a part of an answer of Glaze's own oracles is passed on. -/
def ownPart : (y : Part (glazeCut ω)) → Prog (Move D.scheme ⊕ Spin ω) (Two Move.Reply (Part.Ans _)) y.Ans
  | ⟨.inr (.inl (.inr (.tossOut s l n))), i⟩ => .ask (.inr ⟨(s, l, n), i⟩) .ret
  | y => .ask (.inl (.oracle y.1)) fun v => .ret ((glazeCut ω y.1).e v y.2)
/-- The adversary that reads the whole twist and keeps the part. -/
def wholeTwists {α : Type} (A : Spinner ω D.scheme α) : Adversary D.scheme α := fun x => (A x).via fun
  | .inl y => call y | .inr ⟨(s, l, n), i⟩ => .ask (.oracle (.inr (.inl (.inr (.tossOut s l n))))) fun v => .ret ((twistCut ω).e v i)
end
/-- The pieces under the noise of a group. -/
def Row.under (ρ : Row) (s : PieceSet ρ → Pair) (G : Finset (Party ρ)) : Pair := if ρ.noise G = none then 0 else ∑ U with Disjoint U.1 G, s U
/-- The parts of `stream` are the seed of each piece and the rest. Those of `whole` are the pieces and the noises. -/
@[reducible] def Ora₄.cut : (z : Ora₄ ρ) → Cut z.Ans
  | stream _ => .both (.all fun _ => .one (Common.unif _)) (.one (Common.unif _))
  | whole _ => .along ⟨fun d => (d.piece, d.estimate - ρ.under d.piece), fun x => ⟨x.1, x.2 + ρ.under x.1⟩, fun _ => by simp, fun _ => by simp⟩
      (.both (.all fun _ => .one (wide ρ ρ.α)) (.all fun G => .one ((ρ.noise G).elim (pure 0) fun a => wide ρ a)))
  | z => .one z.law

namespace All
variable (ω : Cut Γ.R.Word) (D : Draws Γ.Δ Γ.R) (oneKey : Bool) (d : ℕ)
@[reducible] def cuts : (z : (protocol D oneKey d).O) → Cut ((protocol D oneKey d).RO z) | .inl z => glazeCut ω z | .inr z => z.cut
abbrev parted : Above Γ := (protocol D oneKey d).parted (cuts ω D oneKey d) fun _ _ => none
def partedModel (n : Numbers) (Qr : ℕ) : Model (parted ω D oneKey d).scheme :=
  partModel (early := fun _ _ => none) (cuts ω D oneKey d) (fun _ => True) (model D oneKey d n Qr)
variable {ω D oneKey d}
/-- The adversary of the game with an ideal dealer. It keeps the oracles of the deal part by part. -/
def unseededParts (C : Finset (Party Γ.ρ)) {α : Type} (A : Adversary (parted ω D oneKey d).scheme α) : Spinner ω D.scheme α := fun (pub, st) => do
  let move (y : Move D.scheme) : Prog (Move D.scheme ⊕ Spin ω) (Two Move.Reply (Part.Ans _)) y.Reply := .ask (.inl y) .ret
  let s ← sample (Common.unif _); let κ ← sample (Common.unif _)
  let T := written oneKey C pub.1.1 (fun i => (st i).elim ⟨0, 0⟩ (·.1.1.1.2.2.key)) s κ
  Prod.fst <$> (A (pub, fun i => (st i).map (·, handed oneKey s i))).serve (fun
    | .oracle ⟨.inl y, i⟩, T => (·, T) <$> ownPart ⟨y, i⟩
    | .oracle y, T => (T y).elim ((fun v => (v, update T y (some v))) <$> sample y.law) fun v => pure (v, T)
    | .step i run y, T => (·, T) <$> move (.step i run y)
    | .ideal c y, T => (·, T) <$> move (.ideal c y)
    | .corrupt _, T => pure (none, T))
    ((fun | ⟨.inr z, i⟩ => (T z).map (z.cut.e · i) | _ => none) : (y : Part (cuts ω D oneKey d)) → Option y.Ans)
end All

namespace Streams
variable (ω : Cut Γ.R.Word) {P : Routine Γ.Δ Γ.R} (N : Tapes P.draws) (τ : Cut N.Tape) (oneKey : Bool) (d : ℕ)
/-- The parts for Pool1 are the words of each attempt, the seed of each block, the salt of each leaf and the two secrets. `τ` cuts the tape of Commit. The coins
of a block have three parts and one for each salt. -/
@[reducible] def cut : (z : Ora₅ Γ) → Cut (Ans N z)
  | .pool .. => .both (.all fun _ => .one do pure (← each 257 fun _ => normalWord, ← Common.unif _))
      (.both (.all fun _ => .one (Common.unif _)) (.both (.all fun _ => .one (Common.unif _)) (.one (Common.unif _))))
  | .commit .. => τ
  | .block .. => .along ⟨fun x => (x.col, x.more, x.mask, x.salt), fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩ (.both
      (.one (given (Common.unif _) (Game.Fair 0))) (.both (.one (Common.unif _)) (.both (.one (Common.unif _)) (.all fun _ => .one (Common.unif _)))))
  | z => .one (law N z)
/-- The parts of the tape of tries are the seed, the word of each radius, each `n₀`, and the 512 tries of each coefficient. -/
@[reducible] def triesCut (P : Routine Γ.Δ Γ.R) : Cut (tries P).Tape := .both (.one (Common.unif _)) (.all fun _ =>
  .both (.one (Common.unif _)) (.all fun _ => .both (.all fun t => .one (P.base t)) (.all fun _ => .one (Common.unif _))))
@[reducible] def cuts : (z : (protocol N oneKey d).O) → Cut ((protocol N oneKey d).RO z)
  | .inl (.inl z) => glazeCut ω z | .inl (.inr z) => cut N τ z | .inr z => z.cut
/-- A request for a pool names fewer than `2¹⁶` attempts, as each pool with coins does. -/
def Capped : Command (types Γ) ⊕ In₂ Γ × (Party Γ.ρ → Option Opening) → Prop | .inr (.pool1 _ _ B, _) => B * Γ.ρ.K < 2 ^ 16 | _ => True
/-- Commit refuses at once unless the pool is ready and the block is fresh. -/
def checked : Command (types Γ) ⊕ (protocol N oneKey d).scheme.In → (protocol N oneKey d).scheme.State →
    Option ((protocol N oneKey d).scheme.Out × List (Note (types Γ)))
  | .inr (.commit id b, _), s => if ∃ p ∈ s.1.1.1.1.2.1.pools id, p.tag ≠ none ∧ b < p.blocks ∧ p.stage b = .fresh then none
      else some ((.inner .refused, none), [])
  | _, _ => none
abbrev parted : Above Γ := (protocol N oneKey d).parted (cuts ω N τ oneKey d) (checked N oneKey d)
def partedModel (n : Numbers) (Qr : ℕ) : Model (parted ω N τ oneKey d).scheme := partModel (cuts ω N τ oneKey d) Capped (seededModel N oneKey d n Qr)
variable {ω N τ oneKey d}
/-- The adversary of the game with direct draws and an ideal dealer. It keeps the streams and the oracles of the deal part by part. -/
def unstreamedParts (C : Finset (Party Γ.ρ)) {α : Type} (A : Adversary (parted ω N τ oneKey d).scheme α) :
    Spinner ω P.draws.scheme α := fun (pub, st) => do
  let move (y : Move P.draws.scheme) : Prog (Move P.draws.scheme ⊕ Spin ω) (Two Move.Reply (Part.Ans _)) y.Reply := .ask (.inl y) .ret
  let s ← sample (Common.unif _); let κ ← sample (Common.unif _)
  let T := written oneKey C pub.1.1 (fun i => (st i).elim ⟨0, 0⟩ (·.1.1.1.2.2.key)) s κ
  Prod.fst <$> (A (pub, fun i => (st i).map (·, handed oneKey s i))).serve (fun
    | .oracle ⟨.inl (.inl y), i⟩, T => (·, T) <$> ownPart ⟨y, i⟩
    | .oracle y, T => (T y).elim ((fun v => (v, update T y (some v))) <$> sample y.law) fun v => pure (v, T)
    | .step i run y, T => (·, T) <$> if Capped y then move (.step i run y) else pure none
    | .ideal c y, T => (·, T) <$> move (.ideal c y)
    | .corrupt _, T => pure (none, T))
    ((fun | ⟨.inr z, i⟩ => (T z).map (z.cut.e · i) | _ => none) : (y : Part (cuts ω N τ oneKey d)) → Option y.Ans)
end Streams

/-! ## The claims -/
namespace OnParts
open MoulinUnaided.EngineWire (Indistinct)
/-- **The game on parts is the game on whole answers**, for each scheme and for the adversary that reads the whole answer and keeps the part. -/
def SameGame : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (κ : (z : O) → Cut (RO z)) (ν : (z : O) → PMF (RO z)) (S : Scheme τ O RO) early ok (M : Model S) C l
  (A : Adversary (partScheme κ S early) (Forgery τ)), (∀ z, (κ z).Fair (ν z)) → Early S early → let M' := partModel κ ok M
  M'.adv (.random (Part.law κ)) C (M'.unapproved l) A = M.adv (.random ν) C (M.unapproved l) (readWhole κ ok A)
/-- **The parts are independent**, with the stated distributions, and Commit may check first. -/
def CutsFair : Prop := (∀ ρ (z : Ora₄ ρ), z.cut.Fair z.law) ∧ vectors.Fair Rotation.spec.law ∧ (∀ k, (Cut.blocks k).Fair (Common.unif _)) ∧ ∀ Γ : Setting,
  (∀ ω : Cut Γ.R.Word, ω.Fair Γ.R.law → (twistCut ω).Fair Γ.R.twist) ∧ ∀ P : Routine Γ.Δ Γ.R, (Streams.triesCut P).Fair (Streams.tries P).law ∧
  ∀ N : Tapes P.draws, (∀ τ : Cut N.Tape, τ.Fair N.law → ∀ z, (Streams.cut N τ z).Fair (Streams.law N z)) ∧
    ∀ oneKey d, Early (Streams.protocol N oneKey d).scheme (Streams.checked N oneKey d)
/-- **The reductions act as those on whole answers.** -/
def DirectAlike : Prop := ∀ (Γ : Setting) (ω : Cut Γ.R.Word) oneKey d C (α : Type), ω.Fair Γ.R.law →
  (∀ D (A : Adversary (All.parted ω D oneKey d).scheme α) x,
    Indistinct (wholeTwists (All.unseededParts C A) x) (All.unseeded C (readWhole (early := fun _ _ => none) _ (fun _ => True) A) x)) ∧
  ∀ (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) (τ : Cut N.Tape) (A : Adversary (Streams.parted ω N τ oneKey d).scheme α) x, τ.Fair N.law →
    Indistinct (wholeTwists (Streams.unstreamedParts C A) x) (Streams.unstreamed (Streams.unseeded C (readWhole _ Streams.Capped A)) x)
/-- **Control.** Two whole answers are not light: the stream of Pool1 for `2¹⁶` blocks, and the tape of tries. -/
def WholesAreHeavy : Prop := ∀ ρ ∈ rows, ∀ L σ, let Γ := ρ.written L; let P : Routine Γ.Δ Γ.R := Γ.Δ.programs σ
  (∀ (N : Tapes P.draws) s id i, ¬ Light (2 ^ 23) (Streams.law N (.pool s id i (2 ^ 16)))) ∧ ¬ Light (2 ^ 23) (Streams.tries P).law
end OnParts

end Glaze.Game
