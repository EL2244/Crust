import Rep3.Spec.FromOrdinary
import Rep3.Spec.Recording
/-!
# How much of a stream the listings read

`ass:ctr` has content only for streams well under `2^64` blocks. The proofs are in `Rep3/EndToEnd/StreamLengths.lean`.
-/
namespace Faest.Rep3.E2E

/-- For one session without masks. The last case is 128s. -/
def sessionBits : ParamSet → Nat | .em128f => 2 ^ 27 | .f128f => 2 ^ 28 | .em128s => 2 ^ 30 | _ => 2 ^ 31

/-- Masks take twice as much. -/
def streamBits (s : ParamSet) (masked : Bool) : Job → Nat
  | .keyGen => 2 ^ 26
  | .presign b _ => sessionBits s * (if masked then 2 else 1) * b.size

/-- A layer is done in turns of at most `2^25` products. -/
def turns : Instr → List Instr
  | .layer ps => tab (ps.length / 2 ^ 25 + 1) fun c => .layer ((ps.drop (2 ^ 25 * c)).take (2 ^ 25))
  | i => [i]

/-- An early check after each instruction that leaves the unchecked products `full`. -/
def checkWhen (full : List Product → Bool) : (pending : List Product) → List Instr → List Instr
  | _, [] => []
  | ps, i :: l =>
    if full (ps ++ i.products) then i :: .check :: checkWhen full [] l else i :: checkWhen full (ps ++ i.products) l

def paced (full : List Product → Bool) : Scheduler := fun N => checkWhen full [] ((byRound N).flatMap turns)

/-- The rule for early checks waits for `2^27` bits of products and acts beyond `2^31`. The code checks early beyond 256 MiB of records,
which hold between `2^27.4` and `2^30.2` bits of products, by kind of gate, if the lanes are full. -/
def Paces (full : List Product → Bool) : Prop :=
  ∀ ps, (full ps → 2 ^ 27 ≤ Three.packedSize ps) ∧ (2 ^ 31 < Three.packedSize ps → full ps)

/-- The layers of S-boxes. -/
def layers (s : ParamSet) (job : Job) : Nat := if job = .keyGen then 10 else forestDepth s

/-- For each layer of a stretch, whether it belongs to a pair. -/
def paired : Stretch → List Bool
  | .direct => [false]
  | .masked p => p.flatMap fun pair => if pair then [true, true] else [false]

/-- The gadgets of `t` cover `depth` layers, and pairs occur only among the first 70, which are the top seven levels of the trees.
Any layers and `H₅` may have masks if `masked`, and otherwise nothing has. -/
def Tuning.Fits (t : Tuning) (depth : Nat) (masked : Bool) : Prop := ∀ ivpre, let plan := t.plan ivpre
  (plan.map Stretch.depth).sum = depth ∧ (∀ p ∈ plan, 0 < p.depth) ∧ true ∉ (plan.flatMap paired).drop 70 ∧
  (masked = false → plan = .replicate depth .direct ∧ t.maskedH5 = false)

/-- Our listings with the gadgets of `tuning`, with early checks, and with the arithmetic of the implemented check on one product in
each gate. -/
def recordedChoice (D : Scenario) {s : ParamSet} {T : Tables s.params} {sk : Bool} (e : D.C = faest s T sk)
    (tuning : Job → PK D.C.P → Bits → Tuning) (full : List Product → Bool) (job : Job) (pk : PK D.C.P) (ident : Bits) : Three.Choice :=
  ⟨ourListing D e { tuning job pk ident with sched := paced full } job pk, Three.recordedSettings⟩

/-- No masks. -/
def plain (s : ParamSet) {α : Type} (job : Job) (_ : α) (_ : Bits) : Tuning := .of (layers s job) none

/-- For up to 64 candidates and batches of any size. No check has more than the `2^20` blocks that the code admits, so that each check
folds as the code would. -/
def StreamsAreShort : Prop := ∀ (D : Scenario) s T sk (e : D.C = faest s T sk), s.params.lam = 128 → IsShake D.H → D.retries < 64 →
  ∀ (masked : Job → Bool) (tuning : Job → PK D.C.P → Bits → Tuning),
  (∀ job pk ident, (tuning job pk ident).Fits (layers s job) (masked job)) → ∀ full, Paces full →
    D.ValidMenu ⟨recordedChoice D e tuning full, fun job => streamBits s (masked job) job⟩ ∧
    ∀ job pk ident before after, (recordedChoice D e tuning full job pk ident).listing.Branch (before ++ .check :: after) →
      (Three.single (unchecked before)).blocks ≤ 2 ^ 20

/-- Masks on the first layers, of which the first are in pairs. -/
def Tuning.top (pairs single direct : Nat) (maskedH5 : Bool) : Tuning :=
  ⟨fun _ => .masked (.replicate pairs true ++ .replicate single false) :: .replicate direct .direct, maskedH5, byRound, Three.plainSettings⟩

/-- The gadgets that the code picks at the round prices `low` (the default of `tfaest`) and `high` fit. The test
`pairs_stay_in_the_top_seven_levels` in `tf-circuit/tests/masks.rs` reads this table from the code, for one presignature and one IV.
The tunings `Tuning.of` fit without masks (price 0) and with up to 35 pairs, and not with 36. -/
def SettingsFit : Prop :=
  (∀ row ∈ [(ParamSet.em128f, Tuning.top 16 88 10 false, Tuning.top 31 68 0 true), (.f128f, .top 16 88 20 false, .top 31 58 20 true),
      (.em128s, .top 16 78 50 false, .top 31 88 10 true), (.f128s, .top 16 78 60 false, .top 31 88 20 true)],
    row.2.1.Fits (forestDepth row.1) true ∧ row.2.2.Fits (forestDepth row.1) true) ∧
  (∀ depth, (Tuning.of depth none).Fits depth false) ∧
  (∀ depth ∈ [10, 130, 140, 160, 170], ∀ n, n ≤ 35 → 2 * n ≤ depth → (Tuning.of depth (some n)).Fits depth true) ∧
  ¬ (Tuning.of 130 (some 36)).Fits 130 true

/-- The hashes of the gate labels alone need more than `2^24` bits for each session, so no shorter length is valid. -/
def StreamsAreNeeded : Prop := ∀ (D : Scenario) s T sk (e : D.C = faest s T sk), s.params.lam = 128 → IsShake D.H →
  ∀ full length, D.ValidMenu ⟨recordedChoice D e (plain s) full, length⟩ → ∀ b nonce, 2 ^ 24 * b.size ≤ length (.presign b nonce)

/-- The last fold starts from at most 64 blocks, where the code stops folding, exactly for checks of at most `2^20` blocks. Without
early checks, a batch of `2^19` sessions has a check with more. -/
def EarlyChecksAreNeeded : Prop := (∀ T : Three.Transcript, T.plan.length ≤ 16 * 64 ↔ T.blocks ≤ 2 ^ 20) ∧
  ∀ (D : Scenario) s T sk (e : D.C = faest s T sk), s.params.lam = 128 → IsShake D.H → ∀ b nonce pk ident, 2 ^ 19 ≤ b.size →
    ∃ before after, (recordedChoice D e (plain s) (fun _ => false) (.presign b nonce) pk ident).listing.Branch
      (before ++ .check :: after) ∧ 2 ^ 20 < (Three.single (unchecked before)).blocks

end Faest.Rep3.E2E
