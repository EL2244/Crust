import Refine.AllLive.Statement.Ends
/-! # An honest run

The code's inner dealer, parties and coordinator hand their values on unchanged, from the seeds to the end of one session. Sums
says what this run gives, with no parcels, pads, masks or bytes in between: the coordinator steers on the sum of the
parties' cells, and combines Σ y + c Σ x under a key with t = A s₁ + s₂ for s = Σ x. Signs says that this gives a signature
if three bounds hold at an attempt that is asked for, and Valid that it verifies. How often all parties accept an attempt,
and how often the bounds hold, is not claimed. The nonces and the accept bits are those of the model's steps, whose
distribution is not judged. -/
noncomputable section
namespace AllLive.Tie
open Classical Finset Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row Record Signer rows deal encapsulate groupOf commit reveal flag shift format)

/-! ## The run on the code -/
/-- A call, with none for a refusal. -/
def passes {α : Type} (x : Result (Res α)) : OptionT Result α :=
  .mk (x >>= fun | .Ok a => ok (some a) | .Err _ => ok none)
/-- A step of a session, with none for a refusal. -/
def steps {α σ : Type} (x : Result (Res α × σ)) : OptionT Result (α × σ) :=
  .mk (x >>= fun | (.Ok a, s) => ok (some (a, s)) | (.Err _, _) => ok none)
/-- All parties make a call, in order. -/
def parties {α : Type} {n : ℕ} (f : Fin n → OptionT Result α) : OptionT Result (Fin n → α) := Common.each n f
/-- The values of all parties, in order. -/
def gathered {n : ℕ} (f : Fin n → alloc.vec.Vec U8) : OptionT Result (Slice (alloc.vec.Vec U8)) := .lift (listed (List.ofFn f))
/-- One key and one session. The run gives the record and the signature, if the session has one, and none at a refusal. -/
def honest [all_live.Ext] (r : Row) (seeds : r.Party → Dig) (coins : Dig) (fresh : r.Party → Seed) (ctx msg : Slice U8) :
    OptionT Result (Bytes × Option Bytes) :=
  OptionT.mk (params.Row.find (pieces r) (u16 r.T) (u16 r.N)) >>= fun row =>
  (parties fun i => .lift (dealer.enrol (arr _ (seeds i)))) >>= gathered >>= fun keys =>
  passes (dealer.deal row keys (arr _ coins)) >>= fun (record, parcels) =>
  (parties fun i : r.Party => passes (party.Signer.load (arr _ (seeds i)) (u16 (i.val + 1)) record.deref
    parcels.val[i.val]!.deref)) >>= fun x =>
  passes (group.Group.read record.deref) >>= fun g =>
  (parties fun i => passes ((x i).commit (arr _ (fresh i)))) >>= fun c =>
  (gathered fun i => (c i).2) >>= fun commits => passes (coordinator.Session.committed g commits) >>= fun s =>
  steps (s.reveal g ctx msg) >>= fun (request, s) =>
  (parties fun i => passes ((x i).reveal (c i).1 request.deref ctx msg)) >>= fun v =>
  (gathered fun i => (v i).2) >>= fun sds => steps (s.revealed g sds) >>= fun (request, s) =>
  (parties fun i => passes ((x i).flag (v i).1 request.deref)) >>= fun f =>
  (gathered fun i => (f i).2) >>= fun bits => steps (s.flagged g bits) >>= fun
  | (none, _) => pure (bytes record.val, none)
  | (some request, s) =>
    (parties fun i => passes ((x i).respond (f i).1 request.deref)) >>= gathered >>= fun responses =>
    steps (s.responded g responses) >>= fun (σ, _) => pure (bytes record.val, σ.map fun σ => bytes σ.val)

/-! ## The same run in plain terms -/
/-- The record, μ, and the piece, the nonces and the accept bits of each party. -/
structure Drawn (r : Row) where
  (record : Record r) (mu : Bytes) (x : r.Party → Pair) (y : r.Party → Fin r.K → Pair) (bits : r.Party → Fin r.K → Bool)
/-- These values as the model's steps give them. There are none if a key fails its check or repeats, a draw fails, or the
context passes 255 bytes. -/
def plainRun (φ : Fns) (O : Oracles) (r : Row) (seeds : r.Party → Dig) (coins : Dig) (fresh : r.Party → Seed) (ctx msg : Bytes) :
    Option (Drawn r) := do
  let ek i := φ.ek (seeds i)
  let s := seedFor O r coins ek
  let d ← run (κ := φ) O (deal (dealt φ r s) (encapsulate (dealt φ r s) ek) ek)
  let a i : Signer r := ⟨run (κ := φ) O (groupOf d.record), i, d.x i, d.keys i⟩
  let c ← Common.each r.N fun i => run (κ := φ) O (commit (a i) (fresh i))
  let f ← Common.each r.N fun i => do
    let e ← run (κ := φ) O (reveal (a i) (c i).1 ctx msg (fun j => (c j).1.cm) (∑ j, (c j).2))
    run (κ := φ) O (flag (a i) (c i).1 e fun j => (c j).1.sd)
  pure ⟨d.record, muOf φ O d.record ctx msg, d.x, fun i => (c i).1.y, fun i => (f i).bits⟩
namespace Drawn
variable {r : Row} (O : Oracles) (v : Drawn r) (k : Fin r.K) (p : Picked)
/-- The pieces sum to the secret of the key. -/
def Keyed : Prop := tOf v.record = image (O.mat v.record.rho) (∑ i, v.x i)
/-- The value that opens from the parties' cells. -/
def opened : Vec 6 Fq := r.opened (∑ i, r.cell (image (O.mat v.record.rho) (v.y i k)))
/-- What the exact sum of the commitments exceeds it by. -/
def rounding : Vec 6 ℤ := centred (∑ i, image (O.mat v.record.rho) (v.y i k) - v.opened O k)
/-- The pick of steering on that value. -/
def pick : Option Picked := steerAt O.fips r (O.mat v.record.rho) (tOf v.record) v.mu (v.opened O k)
/-- Σ y + c Σ x, over the integers. -/
def sum : Pair := ∑ i, v.y i k + shift p.c (∑ i, v.x i)
/-- The first two attempts that all parties accept and that have a pick. -/
def asked : List (Fin r.K) := ((List.finRange r.K).filter fun k => (∀ i, v.bits i k) ∧ (v.pick O k).isSome).take 2
/-- The signature of the first such attempt whose sum combines. -/
def signature : Option Bytes :=
  (v.asked O).findSome? fun k => (v.pick O k).bind fun p => signatureOf O v.record p (modq (v.sum k p).1)
/-- The distance of the verifier's value A z - c 2^d t₁ from 2 γ₂ w₁, up to 200, for the high bits w₁ of the pick. It sums the
distance that steering computed (in units of 1023/64, 2^15 to a cell), the rounding, the sum's second part and c t₀. -/
def gap : Vec 6 ℤ := fun i => p.C.o p.j i * 1023 / 64 + v.rounding O k i - (v.sum k p).2 i + scale p.c v.record.t0 i
/-- The response with its offset is short, each distance is under 2 γ₂, and at most 55 reach γ₂, with a slack of 200. -/
def Small : Prop := size (centred (modq (v.sum k p).1 + Rime.shiftOf p.C.shift)) < 524288 - 196 ∧
  (∀ i, |v.gap O k p i| + 200 < 523776) ∧ #{i | 261888 ≤ |v.gap O k p i| + 200} ≤ 55
end Drawn

/-! ## The claims -/
/-- **What an honest run gives.** Let the KEM open the dealer's N ciphertexts. Then the run on the code returns, and it stops
at a refusal just where plainRun gives none. Else parcels open, pads and masks cancel, the run gives the record and the
signature of the plain sums, and the pieces sum to the secret of the key. -/
def Sums : Prop := ∀ (φ : Fns) (O : Oracles) [all_live.Ext], Computes φ O → ∀ r ∈ rows, ∀ seeds coins fresh (ctx msg : Slice U8),
  (∀ i, let ek i := φ.ek (seeds i); let c := run (κ := φ) O (encapsulate (dealt φ r (seedFor O r coins ek)) ek i)
    φ.dec (seeds i) c.1 = c.2) →
  let o := plainRun φ O r seeds coins fresh (bytes ctx.val) (bytes msg.val)
  (honest r seeds coins fresh ctx msg).run = ok (o.map fun v => (recordBytes r v.record, v.signature O)) ∧ ∀ v ∈ o, v.Keyed O
/-- The rounding is at most half a cell of the commitments, and a little more, for each party. -/
def Rounds : Prop := ∀ O, ∀ r ∈ rows, ∀ (v : Drawn r) k, size (v.rounding O k) ≤ r.N * (2 ^ (22 - r.bits) + 8)
/-- **Small noise gives a signature.** -/
def Signs : Prop :=
  ∀ O r (v : Drawn r), v.Keyed O → ∀ k ∈ v.asked O, ∀ p ∈ v.pick O k, v.Small O k p → (v.signature O).isSome
/-- The game's verifier accepts that signature, on the context and the message of the run. -/
def Valid : Prop := ∀ φ O r seeds coins fresh ctx msg, ∀ v ∈ plainRun φ O r seeds coins fresh ctx msg, ∀ σ ∈ v.signature O,
  run (κ := φ) (r := r) O (accepts AllLive.fips 55 (pkOf O v.record) (format ctx msg) (Fips204.decodeSig σ))
def Correct : Prop := Sums ∧ Rounds ∧ Signs ∧ Valid
end AllLive.Tie
