import Refine.SeedEngineFirm.Statement.Builder
import Refine.SeedEngine.Statement.Program
import Rust.SeedEngineProgram.Funs
/-! # Firm programs that callers build, and the claims on them

The size under 2^31 counts as in Runs, with 2^19 for each tally and four units for each position. grow asks that the words of all places
fit as well, and finish that 2^24 units are left for the link and the check. -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.audit (Taken)
open Build (vec head turnTo output ofSet givenPublic xor not and flip concat sum cut claim tie factors zeros note checkRing low)
open Full (room paired given input loose numbers sourceInAll follow pack picks pick tieParts named early)

/-! ## Programs -/
/-- The six rings of Follow and values modulo 2^n. -/
def Serves (r : Ring) : Prop := Full.Served r ∨ ∃ n, r = .Z n ∧ 1 ≤ n.val ∧ n.val ≤ 41
/-- w is a wire that a call has returned: no mask that a reply uses up, and no wire of a check. -/
def Has (c : Program) (w : ℕ) : Prop :=
  (Full.Has c w ∧ ∀ k ∈ tallies c.plan, w < k.wires.1.val ∨ k.wires.2.val ≤ w) ∧ ∀ n, (node c.plan w).ring ≠ .L n
def Named (c : Program) (f : Form) : Prop := formWires f ≠ [] ∧ ∀ w ∈ reads f, Has c w
def Sided (c : Program) (d : Dot) : Prop := Has c d.left.wire.val ∧ Has c d.right.wire.val
/-- The list t pairs wires and replies of P with given copies in c, which stand from the start. -/
structure Copied (P : Plan) (c : Program) (t : Taken) : Prop where
  wires : ∀ a ∈ t.wires.val, let x := node P a.1.val; let y := node c.plan a.2.val
    a.1.val < P.nodes.val.length ∧ (a.2.val < c.plan.nodes.val.length ∧ (c.refused = false → Has c a.2.val)) ∧
      y.ring = x.ring ∧ y.count = x.count ∧ y.slot = x.slot ∧ y.op = .Given ∧ y.ready.val = 0
  publics : ∀ a ∈ t.publics.val, a.1.val < P.publics.val.length ∧ a.2.val < c.plan.publics.val.length ∧
    shown c.plan a.2.val = { shown P a.1.val with ready := 0#usize, given := true }
inductive Call
  | old (x : Full.Call) | sourceIn (family : Family) (ring : Ring) (count : Usize) (slots : U32) | tieSum (side : Wire) (p : Place) (μ : Wire)
  | bare (w : Wire) (U : U32) (after : Usize) | append (round bytes : Usize) | tally (upto after : Usize) | copy (P : Plan) (i : Usize) (t : Taken)
namespace Call
/-- What a call names exists, and its ring is served. An audit copies lines with no star from a firm run on its terms. Left out are sources with
two forms, check, guard and seal, which refuse firm programs, and values modulo 2^n that are kept in further slots, which finish refuses. -/
def Ok (c : Program) : Call → Prop
  | old (.first (.output w)) | old (.first (.not w)) | old (.first (.tie w)) | old (.first (.low w)) | bare w .. => Has c w.val
  | old (.first (.source _ ring _)) | old (.first (.given ring ..)) | old (.first (.input _ ring ..)) | old (.first (.loose ring ..))
  | sourceIn _ ring .. => Serves ring
  | old (.first (.xor a b)) => Has c a.val ∧ Has c b.val
  | old (.first (.and a p)) | old (.first (.flip a p)) => Has c a.val ∧ p.val < c.plan.publics.val.length
  | old (.first (.concat l)) => ∀ x ∈ l, Has c x.1.val ∧ x.2.1.val < cap
  | old (.first (.keep f ..)) | old (.first (.open f ..)) | old (.first (.claim f)) => Named c f
  | old (.keepIn f _ _ also) => Named c f ∧ (also.val = 0 ∨ ¬ Build.Binary (head c f).ring)
  | old (.first (.keepUnder f _ _ w)) => Named c f ∧ Has c w.val
  | old (.first (.sumOf l _)) | old (.openParts l ..) => l ≠ [] ∧ ∀ x ∈ l, Has c x.val
  | old (.first (.numbers j bits by')) => (∀ b ∈ bits, Has c b.1.val) ∧ (Build.Call.numbers j [] by').Ok c
  | old (.first (.sourceUp _)) | old (.first (.sourceDown _)) | old (.first (.sourceSmall _)) | old (.first (.guard ..))
  | old (.first (.seal _)) | old (.check _) => False
  | old (.first x) => x.Ok c
  | old (.pick l by') => (∀ x ∈ l, Has c x.val) ∧ by'.val < c.plan.publics.val.length ∧ IsPicks (shown c.plan by'.val)
  | old (.tieParts l) => ∀ x ∈ l, Has c x.val
  | old (.keepDot d ..) => Sided c d
  | old (.openDot d a ..) => Sided c d ∧ ∀ w ∈ a, Has c w.val
  | old (.early L ψ μ _) => Has c L.wire.val ∧ Sided c ψ ∧ Has c μ.val
  | old x => x.Ok c
  | tieSum side p μ => Has c side.val ∧ p.val < c.plan.steps.val.length ∧ Has c μ.val
  | copy P i t => FirmOk P ∧ P.run ∧ P.terms = c.plan.terms ∧ IsAudit c.plan ∧ i.val < P.lines.val.length ∧
      (line P i.val).form.star = none ∧ Copied P c t
  | _ => True
/-- The part of the cost that adds up over calls. -/
def adds (c : Program) : Call → ℕ
  | old (.named _ position) => 4 * position.val + 4
  | old .grow => 4
  | old x@(.first (.keep f ..)) | old x@(.first (.open f ..)) => x.adds c + ((starWires f).map fun w => (node c.plan w).count.val).sum
  | old x => x.adds c
  | sourceIn _ ring count _ => 33 * (room ring count.val + 1)
  | bare w .. => 2 * (node c.plan w.val).count.val + 3
  | tally _ r => r.val + 2 ^ 19
  | copy P i _ => let L := line P i.val
    L.count.val + (readBy L).length + (L.dot.elim 0 fun d => (max d.rows.val d.cols.val + 1) * d.inner.val * d.outer.val) + 2
  | _ => 1
/-- What a call adds to the size of a program. The part beyond adds bounds the lanes, rounds and words that the call names. -/
def cost (c : Program) (x : Call) : ℕ := match x with
  | old .grow => (c.plan.steps.val.map fun s => wordCount (deg c.plan) s.ring s.count.val + 8).sum + 4
  | old (.named ..) | tally .. | tieSum .. => x.adds c
  | old y => y.cost c
  | sourceIn _ _ count _ => x.adds c + count.val
  | bare _ _ r => x.adds c + r.val
  | append round bytes => round.val + bytes.val + 1
  | copy P i t => x.adds c + ((readBy (line P i.val)).map fun w => (node P w).count.val).sum + t.wires.val.length + t.publics.val.length
/-- The program after a call. -/
def next (c : Program) : Call → Program
  | old (.first (.source family ring count)) => (Builder.source family ring count c).2
  | old (.first (.keep f U r)) => (Builder.keep f U r c).2
  | old (.first (.open f U r)) => (Builder.open f U r c).2
  | old (.first (.keepUnder f U r w)) => (Builder.keepUnder f U r w c).2
  | old (.keepIn f U r also) => (Builder.keepIn f U r also c).2
  | old (.openParts l U r) => (Builder.openParts l U r c).2
  | old (.keepDot d U r) => (Builder.keepDot d U r c).2
  | old (.openDot d a U r) => (Builder.openDot d a U r c).2
  | old (.tag rule) => Builder.tag rule c
  | old (.late e r) => (Builder.late e r c).2
  | old .grow => (Builder.grow c).2
  | old x => x.next c
  | sourceIn family ring count slots => (Builder.sourceIn family ring count slots c).2
  | tieSum side p μ => (Builder.tieSum side p μ c).2
  | bare w U r => (bareOpen w U r c).2
  | append round bytes => Builder.append round bytes c
  | tally upto r => (Builder.tally upto r c).2
  | copy P i t => (importLine P i.val (c, t)).2.1
end Call
/-- The programs that calls build from an empty batch, run or audit on valid terms, with a bound on their size under 2^31. -/
inductive Built : Program → ℕ → Prop
  | batch t U m : Valid t → 2 ^ 15 ≤ m → m < 2 ^ 31 → Built (batch t U) m
  | run t U m : Valid t → m < 2 ^ 31 → Built (run t U) m
  | audit t U m : Valid t → m < 2 ^ 31 → Built (audit t U) m
  | call {c n m} (x : Call) : Built c n → x.Ok c → n + x.cost c ≤ m → m < 2 ^ 31 → Built (x.next c) m
  | within {c n m} (x : Call) : Built c n → x.Ok c → n + x.cost c < 2 ^ 31 → x.cost c ≤ m → n + x.adds c ≤ m → m < 2 ^ 31 → Built (x.next c) m
/-- The call x may follow. -/
def May (c : Program) (x : Call) : Prop := ∃ n, Built c n ∧ x.Ok c ∧ n + x.cost c < 2 ^ 31
/-- The programs that calls build after grow has given the plan P, where no call marks a wire of P as an output or names the check ring. -/
inductive Since (P : Plan) : Program → ℕ → Prop
  | start {c n m} : Built c n → n + (Call.old .grow).cost c < 2 ^ 31 → Built (grow c).2 m → (grow c).1 = some P → Since P (grow c).2 m
  | call {c n m} (x : Call) : Since P c n → x.Ok c → (∀ w, x = .old (.first (.output w)) → P.nodes.val.length ≤ w.val) →
      (∀ b, x ≠ .old (.first (.checkRing b))) → n + x.cost c < 2 ^ 31 → Built (x.next c) m → Since P (x.next c) m

/-! ## The calls -/
/-- **The three starts.** -/
def Starts : Prop := Words64 → ∀ t U, Valid t → firm.Program.firm t U = ok (batch t U) ∧ firm.Program.firm_run t U = ok (run t U) ∧
  firm.Program.firm_audit t U = ok (audit t U)
/-- **The calls of sections 2 and 9 of specs/seed-engine.md,** zeros of its section 10, low and keep under of specs/serac.md, the check ring of specs/frazil.md
and output return on names that exist, with this result and this new program. -/
def FirstCalls : Prop := Words64 → ∀ c, let May (x : Build.Call) := May c (.old (.first x))
  (∀ s, May (.turnTo s) → Program.turn_to c s = ok (turnTo s c)) ∧ (∀ w, May (.output w) → Program.output c w = ok (output w c)) ∧
  (∀ y r k, May (.source y r k) → Program.source c y r k = ok (source y r k c)) ∧
  (∀ k, May (.paired k) → Program.paired c k = ok (paired k c)) ∧
  (∀ r k t U, May (.given r k t U) → Program.given c r k t U = ok (given r k t U c)) ∧
  (∀ U k t, May (.ofSet U k t) → Program.of_set c U k t = ok (ofSet U k t c)) ∧
  (∀ k t, May (.givenPublic k t) → Program.given_public c k t = ok (givenPublic k t c)) ∧
  (∀ a b, May (.xor a b) → Program.xor c a b = ok (xor a b c)) ∧ (∀ a, May (.not a) → Program.not c a = ok (not a c)) ∧
  (∀ a p, May (.and a p) → Program.and c a p = ok (and a p c)) ∧ (∀ a p, May (.flip a p) → Program.flip c a p = ok (flip a p c)) ∧
  (∀ l : Slice _, May (.concat l.val) → Program.concat c l = ok (concat l.val c)) ∧
  (∀ j r k t, May (.input j r k t) → Program.input c j r k t = ok (input j r k t c)) ∧
  (∀ f U t, May (.keep f U t) → Program.keep c f U t = ok (keep f U t c)) ∧
  (∀ f U t, May (.open f U t) → Program.open c f U t = ok («open» f U t c)) ∧
  (∀ r k v U t, May (.loose r k v U t) → Program.loose c r k v U t = ok (loose r k v U t c)) ∧
  (∀ U k t, May (.sum U k t) → Program.sum c U k t = ok (sum U k t c)) ∧
  (∀ U k x t, May (.cut U k x t) → Program.cut c U k x t = ok (cut U k x t c)) ∧
  (∀ f, May (.claim f) → Program.claim c f = ok (claim f c)) ∧ (∀ w, May (.tie w) → Program.tie c w = ok (tie w c)) ∧
  (∀ k t, May (.factors k t) → Program.factors c k t = ok (factors k t c)) ∧
  (∀ j (l : Slice _) y, May (.numbers j l.val y) → Program.numbers c j l y = ok (numbers j l.val y c)) ∧
  (∀ k, May (.sourceInAll k) → Program.source_in_all_slots c k = ok (sourceInAll k c)) ∧
  (∀ (l : Slice _) b, May (.sumOf l.val b) → Program.sum_of c l b = ok (Build.sumOf l.val b c)) ∧
  (∀ k, May (.zeros k) → Program.zeros c k = ok (zeros k c)) ∧ (∀ j k t, May (.note j k t) → Program.note c j k t = ok (note j k t c)) ∧
  (∀ b, May (.checkRing b) → Program.check_ring c b = ok (checkRing b c)) ∧ (∀ w, May (.low w) → Program.low c w = ok (low w c)) ∧
  ∀ f U t w, May (.keepUnder f U t w) → Program.keep_under c f U t w = ok (keepUnder f U t w c)
/-- **The other calls of sections 10 and 11, and tag,** but for follow and pack, which Getters claims, and check. grow refuses with Order, or gives the plan so far. -/
def LaterCalls : Prop := Words64 → ∀ c, let May (x : Full.Call) := May c (.old x)
  (∀ k t, May (.picks k t) → Program.picks c k t = ok (picks k t c)) ∧
  (∀ (l : Slice _) y, May (.pick l.val y) → Program.pick c l y = ok (pick l.val y c)) ∧
  (∀ f U t V, May (.keepIn f U t V) → Program.keep_in c f U t V = ok (keepIn f U t V c)) ∧
  (∀ (l : Slice _) U t, May (.openParts l.val U t) → Program.open_parts c l U t = ok (openParts l.val U t c)) ∧
  (∀ l : Slice _, May (.tieParts l.val) → Program.tie_parts c l = ok (tieParts l.val c)) ∧
  (∀ d U t, May (.keepDot d U t) → Program.keep_dot c d U t = ok (keepDot d U t c)) ∧
  (∀ d a U t, May (.openDot d a U t) → Program.open_dot c d a U t = ok (openDot d a U t c)) ∧
  (∀ i π, May (.named i π) → runs.Program.named c i π = ok (named i π c)) ∧ (∀ r, May (.tag r) → runs.Program.tag c r = ok (tag r c)) ∧
  (∀ L ψ μ r, May (.early L ψ μ r) → runs.Program.early c L ψ μ r = ok (early L ψ μ r c)) ∧
  (∀ e r, May (.late e r) → runs.Program.late c e r = ok (late e r c)) ∧
  (May .grow → runs.Program.grow c = ok ((grow c).1.elim (.Err .Order) .Ok, (grow c).2))
/-- **The calls of firm programs alone.** -/
def FirmCalls : Prop := Words64 → ∀ c,
  (∀ y r k V, May c (.sourceIn y r k V) → firm.Program.source_in c y r k V = ok (sourceIn y r k V c)) ∧
  (∀ a p μ, May c (.tieSum a p μ) → firm.Program.tie_sum c a p μ = ok (tieSum a p μ c)) ∧
  (∀ w U t, May c (.bare w U t) → firm.Program.bare c w U t = ok (bareOpen w U t c)) ∧
  (∀ r k, May c (.append r k) → firm.Program.append c r k = ok (append r k c)) ∧
  (∀ u r, May c (.tally u r) → runs.Program.tally c u r = ok (tally u r c)) ∧
  ∀ n (k : Usize), Built c n → firm.Program.reveal c k ⦃ r => r.val = ((tallies c.plan)[k.val]?).elim 0 (·.commit.val + 1) ⦄
/-- **import** adds the copy of a line to any program with room for it. -/
def Imports : Prop := Words64 → ∀ c P (i : Usize) (t : Taken), LinesOk P → (∀ x ∈ P.nodes.val, 0 < x.count.val ∧ RingOk x.ring) →
  i.val < P.lines.val.length → (∀ k ∈ [c.plan.nodes.val.length, c.plan.publics.val.length, c.plan.lines.val.length, t.wires.val.length,
    t.publics.val.length], k + (readBy (line P i.val)).length + 1 < cap) → audit.Program.import c P i t = ok (importLine P i.val (c, t)).2
/-- **finish** returns. It refuses with Order, or gives this plan. -/
def Finishes : Prop := Words64 → ∀ c n, Built c n → n + 2 ^ 24 < 2 ^ 31 → Program.finish c = ok ((finish c).elim (.Err .Order) .Ok)

/-! ## The plans -/
/-- No line lies under two checks, each place with a form has its row, but for an early place, and no line reads a last mask. -/
structure Binds (P : Plan) : Prop where
  once : ((List.range (tallies P).length).flatMap (under P)).Nodup
  rows : ∀ s ∈ P.steps.val, ∀ f ∈ s.form, s.inner = none →
    ∃ L ∈ P.lines.val, L.form = f ∧ L.dot = s.dot ∧ L.parts = s.parts ∧ Build.Rowed s L
  last : ∀ k ∈ tallies P, ∀ t ∈ k.tests.val, ∀ a ∈ t.lasts.val, ∀ L ∈ P.lines.val, a.mask.val ∉ rowWires L
/-- **The plan of a batch** keeps FirmOk and, of the program, the fields locks and summed and what Build.Keeps lists, and each line lies under its check. Not claimed: that no block
serves two wires, and that masks take all sets. BatchRules gives the degree of places. -/
def Closes : Prop := ∀ c n, Built c n → n + 2 ^ 24 < 2 ^ 31 → ∀ P ∈ finish c, FirmOk P ∧ P.run = false ∧ Binds P ∧ Build.Keeps c P ∧
  (∀ i < P.lines.val.length, i ∈ under P 0) ∧ locks P = locks c.plan ∧ summed P = summed c.plan
/-- **Each plan of a run** keeps FirmOk, the lines that tallies have taken lie under checks, and later plans leave it unchanged. This is
Extends before round 1. That new places and appended bytes lie after the rounds that are past, and that no new given wire, public vector or weight stands before the last reply, are duties of the caller. -/
def Grown : Prop := (∀ c, May c (.old .grow) → ∀ P ∈ (grow c).1, FirmOk P ∧ P.run = true ∧ Binds P ∧
    ∀ i < P.lines.val.length, (grow c).2.growth.covered.val[i]! = true ↔ ∃ k < (tallies P).length, i ∈ under P k) ∧
  ∀ P c n, Since P c n → n + (Call.old .grow).cost c < 2 ^ 31 → ∀ P' ∈ (grow c).1, Extends P' P 0
/-- **Each region of a run or an audit lies in the range of its position and class,** as in Full.Ranged. -/
def Ranged : Prop := Words64 → ∀ c, May c (.old .grow) → ∀ P ∈ (grow c).1, ∀ G ∈ P.regions.val, G.«name».2.val < 2 ^ 16 ∧
  2 ^ 32 * Full.rangeOf G ≤ G.start.val ∧ G.start.val + blocksOf G.unit G.len.val ≤ 2 ^ 32 * (Full.rangeOf G + 1)
/-- **Each call keeps** all wires, but for the mark of an output, the wires that calls have returned as such, all public vectors and places, the kind of the
program, a refusal and, but for check_ring, the named check ring. A copy keeps the list of copies true. -/
def Keeps : Prop := ∀ c x, May c x → let d := x.next c
  (d.plan.terms = c.plan.terms ∧ d.plan.parties = c.plan.parties ∧ d.plan.run = c.plan.run ∧ (IsAudit d.plan ↔ IsAudit c.plan) ∧
    span d.plan = span c.plan ∧ (c.refused = true → d.refused = true) ∧ ((∀ b, x ≠ .old (.first (.checkRing b))) → d.wide = c.wide)) ∧
  (∀ w < c.plan.nodes.val.length, w < d.plan.nodes.val.length ∧ node d.plan w = { node c.plan w with output := (node d.plan w).output } ∧
    (Has c w → Has d w)) ∧
  (c.plan.steps.val <+: d.plan.steps.val ∧ c.plan.publics.val <+: d.plan.publics.val) ∧
  ∀ P i t, x = .copy P i t → Copied P d (importLine P i.val (c, t)).2.2

end Refine.SeedEngineFirm.Builder
