import Refine.SeedEngine.Statement.HonestShort
import Refine.SeedEngine.Statement.LinkRun
import Refine.SeedEngine.Statement.Relay
import Refine.SeedEngine.Statement.SealedSetup
import Refine.SeedEngine.Statement.Unsealing
/-! # An honest batch goes through under seals

These claims carry those on honest batches to sealed keys and to plans with guards that lie on fields once the guards are left out
(section 12 of specs/seed-engine.md). ReadsBare and SealedRunVerdict reach other plans too, and only SealedCode reads code.
Statement/Guarding joins them to the plans of the builder. No claim says what seals hide, or who can compute a tag. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- Keys without their seal, a plan without its guards, and a target on both. -/
def bareKeys (k : keys.Keys) : keys.Keys := { k with «seal» := none }
def barePlan (P : Plan) : Plan := { P with seals := none }
def Party.bare (x : Party) : Party := { x with plan := barePlan x.plan, print := none }

/-! ## Keys of one sealed set-up -/
/-- Holder j has the sealed keys k j. They agree once their seals are left out, and two holders hold one mark. -/
structure AgreeSealed (t : keys.Terms) (setup : Bytes) (seed : ℕ → Bytes) (k : ℕ → keys.Keys) : Prop where
  sealed : ∀ j < t.n.val, Seal.Sealed (k j)
  bare : Agree t setup seed fun j => bareKeys (k j)
  marks : ∀ j < t.n.val, ∀ l < t.n.val, l ≠ j → markOf (k j) l = markOf (k l) j
/-- **An honest sealed set-up gives such keys,** and so do the keys of a dealer under marks of zeros, as attach seals them. Keys with
the same stored forms, as load reads them, agree too. -/
def AgreesSealed : Prop := ∀ (t : keys.Terms) (k : ℕ → keys.Keys), (∀ j < t.n.val, Seal.Sealed (k j)) →
  (∀ l, Seal.Agreed t (.ok l) → (∀ j (h : j < l.length), Carries (k j) l[j]) → ∃ setup seed, AgreeSealed t setup seed k) ∧
  (∀ d s, (∀ j < t.n.val, Dealt t d s j (bareKeys (k j)) ∧ ∀ l < t.n.val, markOf (k j) l = zeros 64) → ∃ setup seed, AgreeSealed t setup seed k) ∧
  ∀ setup seed k', AgreeSealed t setup seed k' → (∀ j < t.n.val, Seal.form (k j) = Seal.form (k' j)) → AgreeSealed t setup seed k

/-! ## Single steps -/
/-- The plan has one or more guards, which prepare, and it lies on fields without them. -/
structure GuardedFields (P : Plan) : Prop where
  fields : OnFields (barePlan P)
  guards : guards P ≠ 0 ∧ guards P &&& preparers P = guards P
/-- **Join passes,** as with no seal. Sources and masks are those of the bare keys and plan, of which DrawShares speaks. -/
def SealedJoin : Prop := ∀ aes P setup seed k (s : ℕ → name.Salt) q held (x : ℕ → Party) (m : ℕ → Bytes) u, GuardedFields P →
  AgreeSealed P.terms setup seed k → (∀ j ∈ allTargets P, start (k j) (s j) q held P = .ok (x j, m j)) → let id := rid q held
  coordinate P ⟨id, some 0, u⟩ ((allTargets P).map m) = (.ok ((allTargets P).map fun j => (x j).kept), ⟨id, some 1, u⟩) ∧
  ∀ j ∈ allTargets P, let draw (a : Use) := drawn aes (barePlan P) (bareKeys (k j)) a id
    (x j).take aes (k j) (x j).kept = .error .missing ∨ ∃ x', (x j).take aes (k j) (x j).kept = .ok (.ok (), x') ∧
      x'.stage = .Ready ∧ x'.g = id ∧ x'.done = 0 ∧ x'.mem.points = (draw .Mask (draw .Source (x j).mem)).points
/-- All targets have prepared message r after the digest g, on keys of one sealed set-up, and send m. -/
structure SendingSealed (aes : Cipher) (P : Plan) (k : ℕ → keys.Keys) (r : ℕ) (g : Bytes) (x x' : ℕ → Party) (m : ℕ → Bytes) : Prop where
  plan : GuardedFields P
  keys : ∃ setup seed, AgreeSealed P.terms setup seed k
  state : ∀ j ∈ allTargets P, (x j).plan = P ∧ (x j).done + 1 = r ∧ (x j).g = g ∧ (x j).stage = .Prepared ∧ Typed P (x j).mem
  sent : ∀ j ∈ allTargets P, (x j).send aes (k j) = .ok (.ok (m j), x' j)
/-- The sum of tags that holder j kept, if its message of round r holds a list under a seal. -/
def keptSum (P : Plan) (r : ℕ) (x : ℕ → Party) (j : ℕ) : Bytes := if (listers P r).testBit j then (x j).sum else []
/-- **A sealed round passes.** The coordinator reads the messages b that the same targets send on the bare keys and plan, so the claims
on Sending speak of b. It gives the replies and the state of the round on the bare plan, and each reply ends with the sum that its target kept. The
target takes this sum off, and only the test of a coin can refuse. -/
def SealedRound : Prop := ∀ aes P k r g x x' m u, SendingSealed aes P k r g x x' m → r ≤ rounds P →
  ∃ (b reply : ℕ → Bytes) (c : Coordinator), let T := allTargets P
    Sending aes (barePlan P) (fun j => bareKeys (k j)) r g (fun j => (x j).bare) (fun j => { (x' j).bare with sum := (x j).sum }) b ∧
    unsealed P r g (T.map m) = T.map b ∧ coordinate (barePlan P) ⟨g, some r, u⟩ (T.map b) = (.ok (T.map reply), c) ∧
    coordinate P ⟨g, some r, u⟩ (T.map m) = (.ok (T.map fun j => reply j ++ keptSum P r x' j), c) ∧
    ∀ j ∈ T, (x' j).untagged (repliedTo P r j) (reply j ++ keptSum P r x' j) = .ok (reply j) ∧
      ∀ a, (x' j).take aes (k j) (reply j ++ keptSum P r x' j) = .ok a →
        a.2.g = c.g ∧ a.2.done = r ∧ (a.1 = .ok () ∨ a.1 = .error .Test ∧ (x j).claims ≠ [])
/-- **Verdict passes** at each target if the blinded sums add up to zero. -/
def SealedVerdict : Prop := ∀ aes P k g x x' m u, SendingSealed aes P k (rounds P + 1) g x x' m → Silent aes P k x →
  ∃ reply : ℕ → Bytes, coordinate P ⟨g, some (rounds P + 1), u⟩ ((allTargets P).map m) =
      (.ok ((allTargets P).map reply), ⟨g, some (rounds P + 2), u⟩) ∧
    ∀ j ∈ allTargets P, ((x' j).finish (reply j)).1 = .ok g ∧ ((x' j).finish (reply j)).2.stage = .Passed
/-- **Draws and the places of a message read no seal,** on all plans. So the claims on draws, pads of rounds and bundles in other rings and in
runs apply to the bare keys. The pads of Verdict read the marks, also where a Verdict ends a message under its seal in a run. -/
def ReadsBare : Prop := ∀ k, (∀ aes P rid D, drawnOn aes P k rid D = drawnOn aes P (bareKeys k) rid D) ∧
  (∀ x : Party, x.round k = x.round (bareKeys k)) ∧ ∀ P x r g, bundles k P x r g = bundles (bareKeys k) P x r g ∧
    ringBundleBytes k P x r g = ringBundleBytes (bareKeys k) P x r g
/-- Judging, on sealed keys and a run with guards. M are the messages without their seals and tags, which Unseals gives. -/
structure JudgingSealed (aes : Cipher) (P : Plan) (k : ℕ → keys.Keys) (r c : ℕ) (x y : ℕ → Online) (M : List Bytes) : Prop where
  plan : Plain P ∧ P.run = true ∧ verdictIn P r = some c ∧ guards P ≠ 0
  keys : ∃ setup seed, AgreeSealed P.terms setup seed k
  judge : ∃ (g : Bytes) (t : ℕ → Bytes), (∀ j ∈ allTargets P, (x j).plan = P ∧ (x j).me = j ∧ (x j).g = g ∧ (x j).judge aes (k j) c = .ok (t j, y j)) ∧
    ∀ v ∈ ranks P, M[v]!.drop (sentBy P r (holder P v) (places P r)) = t (holder P v)
  zero : ∀ v ∈ allTargets P, ∀ i < (ringsIn P r).length, let zero := Vec.zero (ringsIn P r)[i]! 1
    (allTargets P).foldl (fun sum j => sum.add ((x j).blindedTo aes (k j) c v)[i]!) zero = zero
/-- **A Verdict in a sealed run passes,** as in RunVerdict. No claim shows a whole sealed run after a message. -/
def SealedRunVerdict : Prop := ∀ aes P k r c x y M, JudgingSealed aes P k r c x y M → ∀ v ∈ ranks P, ∃ e, verdictTo P r M v = some e ∧
  ∀ (z : Online) (a : Bytes), z.plan = P → z.kept = (y (holder P v)).kept → (z.judged r (a ++ e)).1 = .ok ()

/-! ## A whole batch -/
/-- Going, with sealed rounds. -/
inductive GoingSealed (aes : Cipher) (P : Plan) (k : ℕ → keys.Keys) (T : Table) : (ℕ → Party) → Coordinator → Prop
  | join (s : ℕ → name.Salt) q held (x : ℕ → Party) (m : ℕ → Bytes) (y : ℕ → Party) u :
      (∀ j ∈ allTargets P, start (k j) (s j) q held P = .ok (x j, m j) ∧ (x j).take aes (k j) (x j).kept = .ok (.ok (), y j)) →
      (∀ j ∈ allTargets P, T.Covers j (y j).mem) → GoingSealed aes P k T y ⟨rid q held, some 1, u⟩
  | gift x c j y : GoingSealed aes P k T x c → Gift (x j) y → GoingSealed aes P k T (Function.update x j y) c
  | settle x c j : GoingSealed aes P k T x c → (x j).settle.1 = .ok () → GoingSealed aes P k T (Function.update x j (x j).settle.2) c
  | round x c (z x' y : ℕ → Party) m (reply : ℕ → Bytes) c' r : GoingSealed aes P k T x c →
      (∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem) → SendingSealed aes P k r c.g z x' m → r ≤ rounds P →
      coordinate P c ((allTargets P).map m) = (.ok ((allTargets P).map reply), c') →
      (∀ j ∈ allTargets P, (x' j).take aes (k j) (reply j) = .ok (.ok (), y j) ∧ T.Covers j (y j).mem) → GoingSealed aes P k T y c'
/-- The targets y hold the states x on the bare keys and plan, but for the bytes kept at Join and the sums of tags. -/
def Twins (P : Plan) (x y : ℕ → Party) : Prop := ∀ j ∈ allTargets P, ∃ a b, y j = { (x j).bare with kept := a, sum := b }
/-- **Seals change no run.** Up to Verdict, each sealed run has a twin on the bare keys and plan with the same state of the
coordinator, and each such run has a sealed twin. Salts are free but for their print, as in Going. -/
def SealedRuns : Prop := ∀ aes P setup seed k T c, GuardedFields P → AgreeSealed P.terms setup seed k →
  let Plain (y : ℕ → Party) := Going aes (barePlan P) (fun j => bareKeys (k j)) T y c
  (∀ x, GoingSealed aes P k T x c → ∃ y, Plain y ∧ Twins P x y) ∧ ∀ y, Plain y → ∃ x, GoingSealed aes P k T x c ∧ Twins P x y
/-- The premises of HonestBatch on a sealed run x, with the rules on the bare plan. All targets have prepared Verdict as z and send m. -/
structure EndsSealed (aes : Cipher) (P : Plan) (k : ℕ → keys.Keys) (T : Table) (c : Coordinator) (x z x' : ℕ → Party) (m : ℕ → Bytes) : Prop where
  rules : let Q := barePlan P; RunOk Q ∧ FlowOk Q ∧ Placed Q ∧ Panels Q ∧ Dealing Q ∧ T.Wired Q
  blinds : ∀ f ∈ P.folds.val, ∀ w ∈ f.further.val, T.values w.val = T.values f.blinds.val
  going : GoingSealed aes P k T x c
  prepared : ∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem ∧ T.Covers j ((z j).withBlinds aes (k j)).mem
  sending : SendingSealed aes P k (rounds P + 1) c.g z x' m
  claims : ClaimsHold P T.mem
  ties : P.link.isSome → ∃ y, HoldAll P z y ∧ (∀ j ∈ allTargets P, ∀ l ∈ (z j).link, l.weights = y.weights) ∧ ∀ m ≤ 1, TiesHold P y T.mem m
/-- **An honest sealed batch passes if the claims and ties of its callers hold.** The coordinator answers, and each target ends with its
digest. -/
def SealedBatch : Prop := ∀ aes P k T c x z x' m, EndsSealed aes P k T c x z x' m →
  ∃ reply : ℕ → Bytes, (coordinate P c ((allTargets P).map m)).1 = .ok ((allTargets P).map reply) ∧
    ∀ j ∈ allTargets P, ((x' j).finish (reply j)).1 = .ok c.g
/-- **Its end passes in the code.** Let the code hold the states x of the targets and c of the coordinator before Verdict. Then send gives
the messages m, round answers them, and finish gives the digest. -/
def SealedCode : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ P k T c x z x' m, RunOk P → EndsSealed aes P k T c x z x' m →
  ∃ reply : ℕ → Bytes,
    (∀ d, Coordinates P d c → ∀ M : Slice (alloc.vec.Vec U8), owned M.val = (allTargets P).map m →
      relay.Relay.round d M ⦃ e _ => Matches (fun a b => owned a.val = b) e (.ok ((allTargets P).map reply)) ⦄) ∧
    ∀ j ∈ allTargets P, ∀ s, Runs s (x j) → run.Run.send s (k j) ⦃ o s' => Matches Same o (.ok (m j)) ∧
      ∀ b : Slice U8, bytes b.val = reply j → run.Run.finish s' b ⦃ o' _ => Matches (fun a d => bytes a.val = d) o' (.ok c.g) ⦄ ⦄

/-- All claims of this file. -/
def HonestSealed : Prop := AgreesSealed ∧ SealedJoin ∧ SealedRound ∧ SealedVerdict ∧ ReadsBare ∧ SealedRunVerdict ∧ SealedRuns ∧ SealedBatch ∧ SealedCode
/-- The premises can be met: by a batch from Join through two rounds, of which the second is sealed, to the messages of Verdict, by a
round in which a target sends a list under a seal, and by the check of JudgingMet. Guards are set by hand in all three plans, and so are
the seals of the keys and the states of the last two. -/
def SealedRunMet : Prop := ∀ aes,
  (∃ P k T c x z x' m, RunOk P ∧ EndsSealed aes P k T c x z x' m ∧ rounds P = 2 ∧ sealers P 2 ≠ 0) ∧
  (∃ P k r g x x' m, SendingSealed aes P k r g x x' m ∧ r ≤ rounds P ∧ ∃ j ∈ allTargets P, (listers P r).testBit j) ∧
  ∃ P k r c x y M, JudgingSealed aes P k r c x y M ∧ (ranks P).length = 3 ∧ ringsIn P r = [.K]

end Refine.SeedEngine.Batch
