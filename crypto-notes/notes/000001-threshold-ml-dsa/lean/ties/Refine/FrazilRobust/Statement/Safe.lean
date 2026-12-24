import Refine.FrazilRobust.Statement.Rules
import Refine.Frazil.Statement.Dense
import Refine.SeedEngine.Statement.Setup
/-! # No message makes a party or the coordinator panic

The scripts return in the states that calls reach, for the engine's own code, if AES and the placing of buffers are as their laws say, the streams of
the hash functions are dense, the key for claims gives signatures (Flows) and names of batches do not clash (Unclashed). -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open frazil_robust.party (Party Approval)
open frazil_robust.coordinator (Coordinator Choice)
open frazil.coordinator (Schedule)
open Refine.SeedEngineFirm (Board Pen IsSigner)

variable [X : Ext]
/-- The premises on what lies outside the crates. Each stream that gives a shift or chooses an audited set holds enough numbers.
The clause on audited sets is asked of all keys and inputs. By a heuristic count it has far less room than Dense. A random permutation fixes one
state on average, the stream from such a state repeats one block of 136 bytes, and at count 9 and size 8 a random block holds fewer than 8 of
the 9 numbers with chance about 2^-21. -/
def Outside (aes : Cipher) : Prop := Sound aes ∧ Batch.Aligns X.toFrazil.toSeedEngine ∧ Joined.Dense ∧ (∀ κ d i, (shiftOf κ d i).isSome) ∧
  ∀ key x size count, size < count → count ≤ 128 → size ≤ 8 → (audit' (prf key "frazil-robust/audited" x) count size).isSome
omit X in
/-- Among each 256 uses of the own key for claims, one gives a signature. -/
def Flows (s : seed_engine.firm.claims.Signer) : Prop := ∀ p, IsSigner s p → ∀ text n, n < 2 ^ 63 →
  ∃ m sig, m ≤ n + 256 ∧ Pen.Gives { p with uses := n } text m sig

/-! ## A party -/
/-- The calls on a party. A letter has under 2^40 bytes. -/
inductive Ask
  | answer (n : U64) (A : Option Approval) (b : Slice U8)
  | abandon (n : U64)
  | withdraw (n : U64)
  | forget (n : U64)
  | discard
omit X in
def Ask.Fair (x : Ask) : Prop := ∀ n A b, x = .answer n A b → b.val.length < 2 ^ 40
def Ask.call (P : Party) : Ask → Result (Res (alloc.vec.Vec U8) × Party × Option Approval)
  | .answer n A b => Party.answer P n A b
  | .abandon n => thenMap (Party.abandon P n) (.Ok (.new _), ·, none)
  | .withdraw n => thenMap (Party.withdraw P n) (.Ok (.new _), ·, none)
  | .forget n => thenMap (Party.forget P n) (.Ok (.new _), ·, none)
  | .discard => thenMap (Party.discard P) (.Ok (.new _), ·, none)
def Ask.move (aes : Cipher) (M : Memory) : Ask → Move Bytes Memory
  | .answer n A b => (answers aes n.val (bytes b.val)).run { M with word := A }
  | .abandon n => .ok (.ok [], { (if n.val < M.batches then M else M.abandon) with word := none })
  | .withdraw n => .ok (.ok [], { M.withdraw n.val with word := none })
  | .forget n => .ok (.ok [], { M.forget n.val with word := none })
  | .discard => .ok (.ok [], { M.discard with word := none })
/-- The states of the code and of the specification after new, which gives the signer s, and n fair calls. -/
inductive Reached (aes : Cipher) (s : seed_engine.firm.claims.Signer) : ℕ → Party → Memory → Prop
  | new {sh k claims fresh P} : ShareOn Robust sh → Fit k → Few (claims.2).claims.val → Party.new sh k claims fresh = .ok (.Ok P) →
      P.holder.signer = s → Reached aes s 0 P ⟨P.holder, none, none, [], [], 0, 0, 0, 0, (0, zeros 64, .error .Order, none), none⟩
  | call {n P M x y a} : Reached aes s n P M → Ask.Fair x → x.call P = .ok y → x.move aes M = .ok a → Reached aes s (n + 1) y.2.1 a.2
omit X in
/-- No held batch has the name of the batch in work and another source. -/
def Memory.Unclashed (M : Memory) : Prop := ∀ A ∈ M.work, ∀ h ∈ M.shelf, h.source.rid = A.source.rid → h.source = A.source
/-- **A party.** new returns. After it and under 2^32 fair calls, no call panics on any bytes, and its answer and next state are those of the step. -/
def PartyRuns : Prop := ∀ aes, Outside aes →
  (∀ sh k claims fresh, ShareOn Robust sh → Fit k → Few (claims.2).claims.val → ∃ r, Party.new sh k claims fresh = .ok r) ∧
  ∀ s n P M, Reached aes s n P M → n < 2 ^ 32 → IsParty P M.word M ∧ FitMemory M ∧ (Flows s → M.Unclashed → ∀ x : Ask, x.Fair →
    ∃ a, x.move aes M = .ok a ∧ x.call P ⦃ y => Matches (bytes ·.val = ·) y.1 a.1 ∧ IsParty y.2.1 y.2.2 a.2 ⦄)

/-- The digests and events of a call are those of the parts of a new letter, and else there are none. -/
def Ask.Logs (aes : Cipher) (M : Memory) (seen : List Bytes) : Ask → List Bytes → List Event → Prop
  | .answer n A b, seen', more =>
    ∃ K, Trail aes (if M.last.1 < n.val then (openUp (bytes b.val)).getD [] else []) ([], none) { M with word := A } seen seen' more K
  | _, seen', more => seen' = seen ∧ more = []
/-- **A new party has the empty history, and each call adds its own events,** which it fixes. So OneUse speaks of the letters that a party has read. -/
def Lives : Prop := ∀ aes, Sound aes → (∀ s P M, Reached aes s 0 P M → Lived aes M [] []) ∧ ∀ M seen (x : Ask),
  (∀ s more s' more', x.Logs aes M seen s more → x.Logs aes M seen s' more' → s = s' ∧ more = more') ∧
  ∀ log a, Lived aes M seen log → x.move aes M = .ok a → ∃ seen' more, x.Logs aes M seen seen' more ∧ Lived aes a.2 seen' (log ++ more)

/-! ## The coordinator -/
/-- The calls that change a coordinator. Answers have under 2^40 bytes in all. -/
inductive Call
  | round (l : Slice coordinator.Answer)
  | prepare (n : Usize) (short : Bool)
  | begin (ctx M : Slice U8)
  | resume
  | rest
  | reschedule (s : Schedule)
  | choose (c : Choice)
  | name (b : Slice U8)
  | relink (j : Usize)
  | discard
  | certificates
omit X in
def Call.Fair (x : Call) : Prop := ∀ l, x = .round l → (l.val.map (·.bytes.val.length + 1)).sum < 2 ^ 40
/-- The state after a call. -/
def Call.call (C : Coordinator) : Call → Result Coordinator
  | .round l => thenMap (Coordinator.round C l) (·.2)
  | .prepare n short => thenMap (Coordinator.prepare C n short) (·.2)
  | .begin ctx M => thenMap (Coordinator.begin C ctx M) (·.2)
  | .resume => thenMap (Coordinator.resume C) (·.2)
  | .rest => thenMap (Coordinator.rest C) (·.2)
  | .reschedule s => thenMap (Coordinator.reschedule C s) (·.2)
  | .choose c => thenMap (Coordinator.choose C c) (·.2)
  | .name b => thenMap (Coordinator.name C b) (·.2)
  | .relink j => thenMap (Coordinator.relink C j) (·.2)
  | .discard => Coordinator.discard C
  | .certificates => thenMap (Coordinator.impl.certificates C) (·.2)
omit X in
/-- No batch in stock has the name of the batch in work and another source, and its last digest is not zero at the stages Passed and Sums. -/
def Office.Unclashed (O : Office) : Prop := ∀ w, O.work = .batch w → (∀ b ∈ O.batches, b.1.source.rid = w.source.rid → b.1.source = w.source) ∧
  ((w.stage = .Passed ∨ ∃ v, w.stage = .Sums v) → bytes w.digest.val ≠ zeros 64)
/-- The states of the code after new and fair calls, each made in a state that has Room and is Unclashed. -/
inductive Served (g : Group) (t : Terms) (B : Board) : Coordinator → Prop
  | new {H s fresh C} : FirmGroup g → Valid t → Few H.claims.val → B = boardOf g H → Coordinator.new (g, t) H s fresh = .ok (.Ok C) → Served g t B C
  | call {C x C' O} : Served g t B C → IsOffice g t B C O → Room O → O.Unclashed → Call.Fair x → x.call C = .ok C' → Served g t B C'
/-- **The coordinator.** Each state of Served fits. While the counts have room, a round and the judge of a certificate have a value on all
bytes, so that by Rounds, Starts' and Tells no call panics where names do not clash. -/
def CoordinatorRuns : Prop := ∀ aes, Outside aes → ∀ g t B C, Served g t B C → ∃ O, IsOffice g t B C O ∧ FitOffice g t B O ∧
  (∀ b, (namedIn g t B b).isSome) ∧ (Room O → O.Unclashed → ∀ l, (Call.round l).Fair → ∃ x, (rounds g t B C.roster (l.val.map replyIn)).run O = .ok x)

/-- **All lists of a coordinator are on the message in work,** so that Verifies speaks of the states that calls reach. -/
def Tasks : Prop := ∀ aes, Outside aes → ∀ g t B C O, Served g t B C → IsOffice g t B C O → O.Tasked

/-- **The calls that start a set-up and a key generation return,** with a start or a refusal, and a judge returns on all bytes, on valid terms, keys on all
sets with no seal, a group in shape and lengths under the caps. The set-up takes the laws of the calls on ML-KEM. -/
def StartsReturn : Prop := ∀ aes, Outside aes → ∀ (H : holder.Holders) seed fresh, Few H.claims.val →
  (∀ (κ : Kem) t j kems kem, κ.Serves → Valid t → kems.val.length < 2 ^ 31 → (∀ k ∈ kems.val, k.val.length < 2 ^ 32) → ∃ r, holder.Holders.set_up H (t, j) kems (kem, seed) fresh = .ok r) ∧
  (∀ k, Fit k → ∃ r, holder.Holders.generate H k seed fresh = .ok r) ∧
  ∀ g t (b : Slice U8), FirmGroup g → Valid t → ∃ r, certificate.judge g t H b = .ok r

/-- **The engine takes the programs** of each batch and of each run on one attempt or more. -/
def Accepts : Prop := Words64 → ∀ g t s, FirmGroup g → Valid t → Serves t g.profile → IsSource g s →
  (∃ x, batch.Layout.new g.profile t s = .ok (.Ok x)) ∧ (0 < s.order.attempts.val → ∃ x, batch.Opening.new t s = .ok (.Ok x))

omit X in
/-- In each group, some 64 fresh bytes give a signer on this seed whose first draw is not all zero. A salt on zeros serves no request.
This is not proved of the hashes. -/
def Salted (seed : Bytes) : Prop := ∀ g j sk, ∃ fresh : Array U8 64#usize,
  NotZero g (bytes fresh.val) ∧ ∃ x ∈ (penOf g j seed (bytes fresh.val) sk).draw 1, x.val ≠ 0
/-- **The calls are entered.** If N seeds give different keys for claims, the coordinator has sent its request, and a party joins a batch if
the seeds give salts. -/
def Entered : Prop := ∀ aes, Outside aes → ∀ p, Robust p → ∀ seeds : List Bytes, seeds.length = p.n.val → (∀ s ∈ seeds, s.length = 32) →
  (∃ keys, seeds.mapM keyOf = some keys ∧ Apart keys) →
  ((∀ s ∈ seeds, Salted s) → ∃ s n P M, Reached aes s n P M ∧ M.holder.share.group.profile = p ∧ M.work.isSome ∧ M.Unclashed) ∧
  ∃ g t B C O w, g.profile = p ∧ Served g t B C ∧ IsOffice g t B C O ∧ O.work = .batch w ∧ Room O ∧ O.Unclashed

end Refine.FrazilRobust
