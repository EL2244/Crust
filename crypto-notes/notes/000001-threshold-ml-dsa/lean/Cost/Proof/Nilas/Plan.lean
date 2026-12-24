import Cost.Proof.Nilas.Base
/-! # Nilas on the machine: the parts of the proof -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Circuit Shape
/-- The identity keys sign, on `H` of any family of oracles with answers of `2^16` bits. On (the code of the secret key, the message). -/
def SignCode : Prop := ∀ L < 2 ^ 16, Made 52000 fun c => ∀ (O : Oracles), O.ρ = 2 ^ 16 → ∀ (k : (Rho × Mat) × Pair) (m : Bytes), Little 12 k.2 →
  Ex lib 0 O.port (pair (code k) (code m)) (Stock.sign O.hash 55 L k.1 k.2 m) (sized (2 ^ 16)) c
    (signFee O.g L + toll O.g ((code m).size + 2 ^ 10) + 2 ^ 4 * (code m).size)
/-- The test that a string is kept for vouches. On the code of (context, message). -/
def ReservedCode : Prop := ∀ T ≤ 128, Made 2000 fun c => ∀ E (ctx M : Bytes),
  Ev E (code (ctx, M)) (Reserved T ctx M) (sized 2) c (2 ^ 12 + 2 ^ 5 * (code (ctx, M)).size)
variable (P : Params) [Ok P]
/-- Open and Reveal, on (the code of the request's fields, the run); Reveal also gets the world. -/
def StepCodes : Prop :=
  (Made 10000 fun c => ∀ L g (r : Party P L) S ds salt sum terms w, party r w → let x := code (S, ds, salt, sum, terms)
    Ex lib 0 (points L (Ok.b (P := P)).2 g).port (pair x w) ((«open» P S ds salt sum terms r).via onO) (both (sized 400) party) c (stepFee g x.size)) ∧
  Made 20000 fun c => ∀ L g a (r : Party P L) n salt ds sum ctx M u w, world a u → party r w → let x := code (n, salt, ds, sum, ctx, M)
    Ex lib 0 (points L (Ok.b (P := P)).2 g).port (pair x (pair u w)) ((reveal P a n salt ds sum ctx M r).via onO) (both (sized 400) party) c (stepFee g x.size)
/-- The game's host, on (the code of the move, the world, the state). The reply is the code of what the adversary sees. -/
def HostCode : Prop := ∀ U < 2 ^ 64, Made (2 ^ 18) fun c => ∀ L g σ a (s : State P (stock L)) u w (x : Move P (stock L)), Monotone σ → ¬ x.isOracle →
  world a u → state U s w → Ex lib 0 (fullPort P.b L g σ) (pair (code x) (pair u w)) ((capped U a x s).via onFull)
    (fun y z => sized (replyBits U x) (seen x y.1) z.fst ∧ state U y.2 z.snd) c
    (hostFee g σ (code x).size + if isCorrupt x then U * ((P.cap + 1) * 2 ^ 12) else 0)
/-- The two tables of cells. -/
abbrev twin (b : ℕ) : Shape := node (Shape.table (num 0) (padded 23)) (Shape.table (num 0) (padded b))
variable {P} in
def fresh {L : ℕ} (keys : List ((stock L).PK × (stock L).SK)) : Desk P (stock L) := ⟨⟨keys, [], fun _ => none, 0, []⟩, fun _ => none, fun _ => none,
  fun _ => 0, fun _ => 0, fun _ => none, fun _ => none, fun _ => 0⟩
/-- The host of `toCore`, on (the code of the move, the desk). The desk holds the two tables of cells first. -/
def CoreCode : Prop := ∀ L < 2 ^ 16, ∀ U < 2 ^ 64, ∀ u < U, ∃ (desk : Rho × Mat → Rep (Desk P (stock L))) (start c : Code), start.size ≤ 200 ∧ c.size ≤ 2 ^ 21 ∧
  (∀ a d w, desk a d w → ∃ t t' rest, w = pair (pair t t') rest ∧ cells 23 d.shareCells t ∧ cells P.b d.nonceCells t') ∧
  (∀ a keys v w, world a v → keyring keys w → Ev lib (pair v w) (fresh keys) (fun d z => desk a d z ∧ z.fst = pair (num 0) (num 0)) start (2 ^ 10)) ∧
  ∀ g γ a d w (x : Move P (stock L)), ¬ x.isOracle → desk a d w → Ex lib 0 (lowPort P.b L g γ) (pair (code x) w) (coreHost P (stock L) U u a x d)
    (fun y z => sized (replyBits U x) (seen x y.1) z.fst ∧ desk a y.2 z.snd ∧
      (twin P.b).Writes keyBits w.fst z.snd.fst ((if isCorrupt x then U * (P.cap + 1) else 1) * (2 ^ 18 - 4) + 2)) c
    (coreFee g γ L (code x).size + if isCorrupt x then U * ((P.cap + 1) * 2 ^ 30) else 0)
end Cost.Nilas
