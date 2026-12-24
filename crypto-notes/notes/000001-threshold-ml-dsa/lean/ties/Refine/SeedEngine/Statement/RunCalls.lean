import Refine.SeedEngine.Statement.Runs
import Rust.SeedEngineProgram.Funs
/-! # The builder computes these functions, in batches and in runs

The functions of Build, Follow and Runs copy the code closely, on its own types. Least, Closes and Grown are the facts claimed on them.
May admits six rings (Served), so the refusal of mixed rings in section 10 is never reached, while that of loose places on slots is. The size under 2^31 counts lanes, 2^18
for each check, max(rows, cols) inner outer for each dot, and for each pick the lanes of its wires. The rounds of given, of_set,
given_public, picks, input, keep, open, sum and both dots, and the lanes of given, joined, picked and zero wires, need not add up over
calls (Call.adds), while bound and cost of a call stay under 2^31 together. A pick takes a list that the call picks returned. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (turnTo output ofSet givenPublic xor not and flip concat sum cut claim tie factors sumOf zeros note)

/-- **The calls of sections 2 and 9,** zeros of section 10 and output return on names that exist, with this result and this new program. -/
def FirstCalls : Prop := Words64 → ∀ c,
  (∀ s, May c (.first (.turnTo s)) → Program.turn_to c s = ok (turnTo s c)) ∧
  (∀ w, May c (.first (.output w)) → Program.output c w = ok (output w c)) ∧
  (∀ y r k, May c (.first (.source y r k)) → Program.source c y r k = ok (source y r k c)) ∧
  (∀ k, May c (.first (.paired k)) → Program.paired c k = ok (paired k c)) ∧
  (∀ r k t U, May c (.first (.given r k t U)) → Program.given c r k t U = ok (given r k t U c)) ∧
  (∀ U k t, May c (.first (.ofSet U k t)) → Program.of_set c U k t = ok (ofSet U k t c)) ∧
  (∀ k t, May c (.first (.givenPublic k t)) → Program.given_public c k t = ok (givenPublic k t c)) ∧
  (∀ a b, May c (.first (.xor a b)) → Program.xor c a b = ok (xor a b c)) ∧
  (∀ a, May c (.first (.not a)) → Program.not c a = ok (not a c)) ∧
  (∀ a p, May c (.first (.and a p)) → Program.and c a p = ok (and a p c)) ∧
  (∀ a p, May c (.first (.flip a p)) → Program.flip c a p = ok (flip a p c)) ∧
  (∀ l : Slice _, May c (.first (.concat l.val)) → Program.concat c l = ok (concat l.val c)) ∧
  (∀ j r k t, May c (.first (.input j r k t)) → Program.input c j r k t = ok (input j r k t c)) ∧
  (∀ f U t, May c (.first (.keep f U t)) → Program.keep c f U t = ok (keep f U t c)) ∧
  (∀ f U t, May c (.first (.open f U t)) → Program.open c f U t = ok («open» f U t c)) ∧
  (∀ r k v U t, May c (.first (.loose r k v U t)) → Program.loose c r k v U t = ok (loose r k v U t c)) ∧
  (∀ U k t, May c (.first (.sum U k t)) → Program.sum c U k t = ok (sum U k t c)) ∧
  (∀ U k x t, May c (.first (.cut U k x t)) → Program.cut c U k x t = ok (cut U k x t c)) ∧
  (∀ f, May c (.first (.claim f)) → Program.claim c f = ok (claim f c)) ∧
  (∀ w, May c (.first (.tie w)) → Program.tie c w = ok (tie w c)) ∧
  (∀ k t, May c (.first (.factors k t)) → Program.factors c k t = ok (factors k t c)) ∧
  (∀ j (l : Slice _) y, May c (.first (.numbers j l.val y)) → Program.numbers c j l y = ok (numbers j l.val y c)) ∧
  (∀ k, May c (.first (.sourceInAll k)) → Program.source_in_all_slots c k = ok (sourceInAll k c)) ∧
  (∀ (l : Slice _) b, May c (.first (.sumOf l.val b)) → Program.sum_of c l b = ok (sumOf l.val b c)) ∧
  (∀ k, May c (.first (.zeros k)) → Program.zeros c k = ok (zeros k c)) ∧
  ∀ j k t, May c (.first (.note j k t)) → Program.note c j k t = ok (note j k t c)

/-- **The other calls of section 10.** -/
def LaterCalls : Prop := Words64 → ∀ c,
  Program.follow c = ok (follow c) ∧ (∀ on, Program.pack c on = ok (pack on c)) ∧
  (∀ k t, May c (.picks k t) → Program.picks c k t = ok (picks k t c)) ∧
  (∀ (l : Slice _) y, May c (.pick l.val y) → Program.pick c l y = ok (pick l.val y c)) ∧
  (∀ f U t V, May c (.keepIn f U t V) → Program.keep_in c f U t V = ok (keepIn f U t V c)) ∧
  (∀ (l : Slice _) U t, May c (.openParts l.val U t) → Program.open_parts c l U t = ok (openParts l.val U t c)) ∧
  (∀ l : Slice _, May c (.tieParts l.val) → Program.tie_parts c l = ok (tieParts l.val c)) ∧
  (∀ d U t, May c (.keepDot d U t) → Program.keep_dot c d U t = ok (keepDot d U t c)) ∧
  ∀ d a U t, May c (.openDot d a U t) → Program.open_dot c d a U t = ok (openDot d a U t c)

/-- **The calls of section 11.** grow refuses with Order, or gives the plan so far. -/
def RunCalls : Prop := Words64 → (∀ t U fixed folds, Valid t → runs.Program.run t U fixed folds = ok (run t U fixed folds)) ∧ ∀ c,
  (∀ i π, May c (.named i π) → runs.Program.named c i π = ok (named i π c)) ∧
  (∀ r, May c (.tag r) → runs.Program.tag c r = ok (tag r c)) ∧
  (∀ L ψ μ r, May c (.early L ψ μ r) → runs.Program.early c L ψ μ r = ok (early L ψ μ r c)) ∧
  (∀ e r, May c (.late e r) → runs.Program.late c e r = ok (late e r c)) ∧
  (∀ r, May c (.check r) → runs.Program.check c r = ok (runCheck r c)) ∧
  (∀ k : Usize, k.val < c.plan.checks.val.length → runs.Program.verdict c k = ok c.plan.checks.val[k.val]!.verdict) ∧
  (May c .grow → runs.Program.grow c = ok ((grow c).1.elim (.Err .Order) .Ok, (grow c).2))

/-- **finish** returns on each program that calls have built. It refuses with Order, or gives this plan. Closes states its rules. -/
def Finishes : Prop := Words64 → ∀ c n, Built c n → Program.finish c = ok ((finish c).elim (.Err .Order) .Ok)

/-- **The counts of a ring with n whole products alone** lie between 2 and 8, their product exceeds n, and their number is that of section 11. -/
def Least : Prop := ∀ n l, 0 < n → (∀ b ∈ least n l, 2 ≤ b ∧ b ≤ 8) ∧ n < (least n l).prod ∧
  (least n l).length = max (Nat.clog 8 (n + 1)) (min l (Nat.clog 2 (n + 1)))

end Refine.SeedEngine.Batch.Full
