import NilasRoot.Statement.Nilas
import Graupel.Statement.Game
import MoulinUnaided.Statement.Claims
import Gyre.Engine.Statement.Scheme
import Nilas.Statement.Rows
/-! # Named roots

A root's own statement names its oracles in one type. `Root.over` splits them into the shared ones and the rest. The claims
then bound `Root.forge`, which is the root's term in each join and format, by the chance of a forgery in the root's own game.
In the games of Graupel, unaided Moulin and Gyre the root's parties are corrupted at the start, while those of the certified
scheme may be at any time its game allows. Commands to move the root's key can end the count of these joins also if the parties refuse them, and `NilasRoot/Refused` restates them for a key that counts from its birth. Policies, formats and the renaming of points are decided by choice and their
work is not counted, so the terms have their meaning for tests that are cheap to compute from the adversary's view.

The claims that count calls (`Counts`, `AtRows` and the counts of the `UnderRoot` claims) take as a premise that a step of
the root calls `H` a bounded number of times (`Works`). This is shown for each root below, for Rime and for
Majority Moulin. `Reductions` asks for a count of all the root's calls, which only the stock signer, unaided Moulin (`AllCalls`) and majority Moulin
have here, so under the other roots the step to quantum reductions has no instance. A bound by rules on oracles, which `Lifts`
asks for, stands here for the stock signer and Rime alone. Under Gyre the second reduction also runs the engine's reading of
the resource, a program that its game picks by choice: its calls are counted, its work is not. -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Threshold
variable {O S : Oracles} {α : Type}

/-- The oracles `S` are among the oracles `O`. -/
structure Oracles.Among (S O : Oracles) where
  (point : S.Z → O.Z) (inj : Injective point) (val : ∀ y, O.V (point y) = S.V y)
  (law : ∀ y, (O.ν (point y)).map (cast (val y)) = S.ν y)
variable (ι : S.Among O)
abbrev Oracles.Among.rest : Oracles := ⟨{x : O.Z // ¬ ∃ y, ι.point y = x}, fun x => O.V x.1, fun x => O.ν x.1⟩
/-- A point of `O`, as a call of a shared oracle or of one of the rest. -/
def Oracles.Among.place (x : O.Z) : (S.sum ι.rest).Code (O.V x) :=
  if h : ∃ y, ι.point y = x then cast ((ι.val _).symm.trans (congrArg O.V h.choose_spec)) <$> call (Sum.inl h.choose)
  else call (R := (S.sum ι.rest).V) (Sum.inr ⟨x, h⟩)
/-- The same root, on the split oracles. -/
abbrev Root.over (T : Root O) : Root (S.sum ι.rest) := { T with
  first := T.first.via ι.place
  host := fun x s => (T.host x s).via ι.place
  valid := fun k m w s => (T.valid k m w s).via ι.place }
/-- The same adversary, on the root's own names for its oracles. -/
def Root.joined (T : Root O) (B : (T.over ι).logged.Adversary α) : T.logged.Adversary α := fun i => (B i).via fun
  | .inl (.inl y) => cast (ι.val y) <$> call (R := Two O.V T.R) (.inl (ι.point y))
  | .inl (.inr x) => call (R := Two O.V T.R) (.inl x.1)
  | .inr x => call (R := Two O.V T.R) (.inr x)
def Splits : Prop := ∀ (O S : Oracles) (ι : S.Among O) (T : Root O) B, (T.over ι).forge B = T.forge (T.joined ι B) ∧
  (∀ q, (∀ i, Law.Calls Sum.isLeft (B i) q) → ∀ i, Law.Calls Sum.isLeft (T.joined ι B i) q) ∧
  (∀ v : Gains, v.Bounds Sum.isLeft B → v.Bounds Sum.isLeft (T.joined ι B)) ∧
  ∀ v : Rules, v.Bounds Sum.isLeft B → v.Bounds Sum.isLeft (T.joined ι B)

/-- A threshold scheme whose oracles hold `H`, as a root at the given level. -/
abbrev Root.scheme {τ : Types} {X : Scheme τ O.Z O.V} (ι : sharedH.Among O) (M : Model X) (C : Finset τ.Id)
    (enc : τ.Msg → Bytes) (level : Fin 5) := (Root.threshold M C enc level).over ι
/-- An adversary against that root, in the scheme's own game. -/
def inScheme {τ : Types} {X : Scheme τ O.Z O.V} {ι : sharedH.Among O} {M : Model X} {C enc level}
    (B : (Root.scheme ι M C enc level).logged.Adversary (τ.Key × Bytes × Forgery τ)) : Adversary X (Forgery τ) :=
  asThreshold (Root.joined ι (Root.threshold M C enc level) B)
/-- The root's term is the scheme's advantage at its level, and each call is one call, so caps of any kind carry over. -/
def InScheme : Prop := ∀ (O : Oracles) (τ : Types) (X : Scheme τ O.Z O.V) (ι : sharedH.Among O) (M : Model X) C enc level B,
  (Root.scheme ι M C enc level).forge B ≤ M.adv (.random O.ν) C (M.unapproved level) (inScheme B) ∧
  ∀ all (c : Threshold.Move X → Bool) n, (∀ i, Within all (fun
      | .inl (.inl y) => c (.oracle (ι.point y)) | .inl (.inr x) => c (.oracle x.1) | .inr x => c x.1) (B i) n) →
    ∀ i, Within all c (inScheme B i) n

abbrev graupelOracles : Oracles := ⟨Graupel.Oracle, Graupel.Oracle.Ans, Graupel.Oracle.dist⟩
def graupelHash : sharedH.Among graupelOracles := ⟨.H, fun _ _ h => by cases h; rfl, fun _ => rfl, fun _ => PMF.map_id _⟩
/-- Under Graupel, within the caps of its model, a certificate needs one request that all its honest signers took through
their approvers. -/
def UnderGraupel : Prop := ∀ E (F : Graupel.Primitives E) T N C B,
  (Root.scheme graupelHash (Graupel.model F T N) C id 4).forge B ≤ Graupel.forge F T N .opened C (inScheme B)

/-- Under Graupel a step of the root calls `H` at most 1,792 times. -/
def GraupelWorks : Prop := ∀ E (F : Graupel.Primitives E) T N C,
  (Root.scheme graupelHash (Graupel.model F T N) C id 4).toChallenger.Works true Sum.isLeft 1792

abbrev moulinOracles : Oracles := ⟨Moulin.IdealSigner.Oracle, Moulin.IdealSigner.Oracle.Answer, Moulin.IdealSigner.Oracle.law⟩
def moulinHash : sharedH.Among moulinOracles := ⟨.hash, fun _ _ h => by cases h; rfl, fun _ => rfl, fun _ => PMF.map_id _⟩
/-- The same under unaided Moulin, over its ideal preprocessing and channels. -/
def UnderMoulinUnaided : Prop := ∀ Q C B, (Root.scheme moulinHash (MoulinUnaided.model Q) C id 4).forge B ≤ MoulinUnaided.forgery Q C (inScheme B)
/-- Under unaided Moulin a step of the root calls `H` at most 39 times. -/
def MoulinUnaidedWorks : Prop := ∀ Q C, (Root.scheme moulinHash (MoulinUnaided.model Q) C id 4).toChallenger.Works true Sum.isLeft 39

open Gyre.Engine in
abbrev gyreOracles (p : Setup) : Oracles := ⟨Scheme.Oracle p, Scheme.Oracle.Ans p, Scheme.Oracle.law p⟩
def gyreHash (p) : sharedH.Among (gyreOracles p) := ⟨.inl, Sum.inl_injective, fun _ => rfl, fun _ => PMF.map_id _⟩
open Gyre.Engine.Scheme in
/-- Under Gyre's engine, over its ideal links, enough parties must take one request. Gyre's own theorem at a random `H`
(`Gyre.Engine.Scheme.AtRandomHash`) sets its caps by the number of processes, so the root's term counts that many key generations
and attempts, even for a root with one key; a theorem on capped runs would lower it. -/
def UnderGyre : Prop := ∀ p E B, (Root.scheme (gyreHash p) (model p E) p.C id 2).forge B ≤
  (model p E).adv (.random (Oracle.law p)) p.C ((model p E).unapproved 2) (inScheme B)

open Gyre.Engine.Scheme in
/-- Under Gyre's engine a step of the root calls `H` at most `8 · most p` times, so the counts of the joins apply under Gyre. -/
def GyreWorks : Prop := ∀ p E, (Root.scheme (gyreHash p) (model p E) p.C id 2).toChallenger.Works true Sum.isLeft (8 * most p)

/-- Under one stock ML-DSA-65 signer, the root's term is EUF-CMA of ML-DSA-65 as `Common.Hardness` models it, and a step makes
at most `2 L + 4` calls. -/
def UnderStock : Prop := ∀ (Z₀ : Oracles) L, let W := World.romWith Z₀.ν
  let T := Root.single (O := sharedH.sum Z₀) (W.mldsa false Stock.key L 55)
  (∀ B, T.forge B = W.euf65 false L fun pk => Prod.snd <$> B pk) ∧ T.Works true Sum.isLeft (2 * L + 4)

/-- For the stock signer and unaided Moulin the same numbers bound the calls of all oracles, as `Reductions` asks. -/
def AllCalls : Prop := (∀ (Z₀ : Oracles) L, (Root.single (O := sharedH.sum Z₀)
    ((World.romWith Z₀.ν).mldsa false Stock.key L 55)).Works true (fun _ => true) (2 * L + 4)) ∧
  ∀ Q C, (Root.scheme moulinHash (MoulinUnaided.model Q) C id 4).toChallenger.Works true (fun _ => true) 39

abbrev Join.Breaker (Y : Join) := Y.game.Adversary (Output Y × Y.leaf.Cert)
/-- **At Nilas's printed rows**, with stock identity keys, at most `2^128` calls of the oracles in all and `2^40` Offers. Under any
root, and any format that meets the conditions and is formed with no call (as the plain and the X.509 format are), the bound
ends at the root's advantage, forgeries of identity keys and ML-DSA-65's own MSIS, MLWE and SelfTargetMSIS. -/
def AtRows : Prop := ∀ r ∈ ShortLived.rows, ∀ T L n Z₀ root holds (forms : _ → _ → _ → Prop) View view read verify free,
  let P := Nilas.rowParams r T; let I := Nilas.stock L
  let Y : Join := ⟨sharedH, Z₀, labelled I.PK P.b, root, nilasLeaf P I n, holds, fun x f m => pure (forms x f m), View, view,
    read, verify, free⟩
  Y.Ok → ∀ (A : Y.Breaker) q N U m w₀, root.toChallenger.Works true Sum.isLeft w₀ →
    (∀ i, (A i).Calls Sum.isLeft q ∧ (A i).Calls Sum.isRight N ∧ (A i).Calls (Move.toLeaf (Y := Y) (·.1.isOffer)) U ∧
      Leaves (·.1.signed.sigs.length ≤ m) (A i)) →
    Nilas.calls P n (q + (w₀ + (1 + T * (2 * L + 4))) * (N + 1)) N m (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
    let B := asNilas P I ((toLeaf Y Prod.fst fun o _ => o.2).run A)
    Y.broken A ≤ Y.rootTerm A + (Nilas.outer r T L n B m + 1.004 * Nilas.lattice r T L n U B + 1 / 2 ^ 203)
end NilasRoot
