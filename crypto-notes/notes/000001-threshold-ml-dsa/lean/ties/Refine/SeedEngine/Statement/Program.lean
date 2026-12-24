import Refine.SeedEngine.Statement.Build
import Refine.SeedEngine.Statement.Safe
import Rust.SeedEngineProgram.Funs
/-! # The builder computes these functions, and its plans keep the rules of a batch -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- Each call that May admits returns, with this result and this new program. -/
def CallsUnder (May : Program → Call → Prop) : Prop := Words64 → (∀ t p, Valid t → Program.new t p = ok (new t p)) ∧ ∀ c,
  (∀ s, May c (.turnTo s) → Program.turn_to c s = ok (turnTo s c)) ∧ (∀ w, May c (.output w) → Program.output c w = ok (output w c)) ∧
  (∀ y r k, May c (.source y r k) → Program.source c y r k = ok (source y r k c)) ∧
  (∀ k, May c (.paired k) → Program.paired c k = ok (paired k c)) ∧
  (∀ r k t U, May c (.given r k t U) → Program.given c r k t U = ok (given r k t U c)) ∧
  (∀ U k t, May c (.ofSet U k t) → Program.of_set c U k t = ok (ofSet U k t c)) ∧
  (∀ k t, May c (.givenPublic k t) → Program.given_public c k t = ok (givenPublic k t c)) ∧
  (∀ a b, May c (.xor a b) → Program.xor c a b = ok (xor a b c)) ∧ (∀ a, May c (.not a) → Program.not c a = ok (not a c)) ∧
  (∀ a p, May c (.and a p) → Program.and c a p = ok (and a p c)) ∧ (∀ a p, May c (.flip a p) → Program.flip c a p = ok (flip a p c)) ∧
  (∀ l : Slice _, May c (.concat l.val) → Program.concat c l = ok (concat l.val c)) ∧
  (∀ j r k t, May c (.input j r k t) → Program.input c j r k t = ok (input j r k t c)) ∧
  (∀ f U t, May c (.keep f U t) → Program.keep c f U t = ok (keep f U t c)) ∧
  (∀ f U t, May c (.open f U t) → Program.open c f U t = ok («open» f U t c)) ∧
  (∀ r k v U t, May c (.loose r k v U t) → Program.loose c r k v U t = ok (loose r k v U t c)) ∧
  (∀ U k t, May c (.sum U k t) → Program.sum c U k t = ok (sum U k t c)) ∧
  (∀ U k x t, May c (.cut U k x t) → Program.cut c U k x t = ok (cut U k x t c)) ∧
  (∀ f, May c (.claim f) → Program.claim c f = ok (claim f c)) ∧ (∀ w, May c (.tie w) → Program.tie c w = ok (tie w c)) ∧
  (∀ k t, May c (.factors k t) → Program.factors c k t = ok (factors k t c)) ∧
  (∀ j (l : Slice _) y, May c (.numbers j l.val y) → Program.numbers c j l y = ok (numbers j l.val y c)) ∧
  (∀ k, May c (.sourceInAll k) → Program.source_in_all_slots c k = ok (sourceInAll k c)) ∧
  (∀ (l : Slice _) b, May c (.sumOf l.val b) → Program.sum_of c l b = ok (sumOf l.val b c)) ∧
  (∀ k, May c (.zeros k) → Program.zeros c k = ok (zeros k c)) ∧ (∀ j k t, May c (.note j k t) → Program.note c j k t = ok (note j k t c)) ∧
  ((∀ b, May c (.checkRing b) → Program.check_ring c b = ok (checkRing b c)) ∧
    (∀ k, May c (.sourceUp k) → Program.source_up c k = ok (sourceUp k c)) ∧
    (∀ k, May c (.sourceDown k) → Program.source_down c k = ok (sourceDown k c)) ∧
    (∀ k, May c (.sourceSmall k) → Program.source_small c k = ok (sourceSmall k c)) ∧ (∀ a, May c (.low a) → Program.low c a = ok (low a c)) ∧
    ∀ f U t w, May c (.keepUnder f U t w) → Program.keep_under c f U t w = ok (keepUnder f U t w c)) ∧
  (∀ w : Wire, w.val < c.plan.nodes.val.length → Program.ready c w = ok (wire c w).ready ∧ Program.count c w = ok (wire c w).count) ∧
  ∀ p : Public, p.val < c.plan.publics.val.length → Program.ready_public c p = ok (shown c.plan p.val).ready

/-- **The calls** return on names that exist. -/
def Calls : Prop := CallsUnder May

/-- **guard and seal** return on all programs. -/
def Guards : Prop := ∀ c, (∀ U lean, sealed.Program.guard c U lean = ok (guard U lean c)) ∧ ∀ on, sealed.Program.seal c on = ok («seal» on c)

/-- **pack** returns on all programs. It changes no plan. -/
def Packs : Prop := ∀ c on, Program.pack c on = ok (packing on c)

/-- **Each call keeps what stood before it.** -/
def Grows : Prop := ∀ c x, May c x → Extends c (x.next c)

/-- The plan keeps the terms, parties, wires, places, public vectors, lines, ties, numbers and counts of factors that the caller has built, gives the places of
the link and the check new masks, wires and public vectors, and keeps of each region the stream and the family alone. Of the seals
it holds the guards and the word lean, and not the places that the program sealed. -/
structure Keeps (c : Program) (P : Plan) : Prop where
  fixed : P.terms = c.plan.terms ∧ P.parties = c.plan.parties ∧ P.own_wires.val = c.plan.nodes.val.length
  lists : c.plan.nodes.val <+: P.nodes.val ∧ c.plan.steps.val <+: P.steps.val ∧ c.plan.publics.val <+: P.publics.val ∧
    c.plan.lines.val <+: P.lines.val ∧ P.ties = c.plan.ties ∧ P.numbers = c.plan.numbers ∧ P.factors = c.plan.factors
  regions : c.plan.regions.val.length ≤ P.regions.val.length ∧ ∀ r < c.plan.regions.val.length,
    (region P r).stream = (region c.plan r).stream ∧ (region P r).family = (region c.plan r).family
  later : ∀ s ∈ P.steps.val.drop c.plan.steps.val.length, (∀ w ∈ s.mask.toList ++ s.out.toList, c.plan.nodes.val.length ≤ w.val) ∧
    ∀ u ∈ s.public.toList ++ s.voids.toList, c.plan.publics.val.length ≤ u.val
  link : P.link.map (·.after.val) = if c.plan.ties.val = [] then none else some (afterOf c.plan)
  seals : P.seals.map (fun S => (S.guards, S.lean)) = c.plan.seals.map fun S => (S.guards, S.lean)

/-- No row, place or number escapes the check: each line lies in a ring that is checked, each place with a form has its row, each vector
of numbers has one dealer, its owner, and no form reads a last mask. -/
structure Binds (P : Plan) : Prop where
  rings : ∀ L ∈ P.lines.val, ∃ f ∈ P.folds.val, match L.ring with
    | .Bit | .K => f.ring = .K
    | .Z n => ∃ b, f.ring = .L b ∧ n.val ≤ b.val
    | .P => f.ring = .Six
    | .Large => f.ring = .Large6
    | _ => f.ring = .F
  rows : ∀ s ∈ P.steps.val, ∀ f ∈ s.form, ∃ L ∈ P.lines.val, L.form = f ∧ Rowed s L
  dealers : ((dealers P).map (·.owner)).Nodup ∧ (∀ x ∈ P.numbers.val, ∃ d ∈ dealers P, d.owner = x.owner) ∧
    ∀ d ∈ dealers P, ∀ l, l ∈ nats d.numbers.val ↔ l < P.numbers.val.length ∧ (numbersAt P l).owner = d.owner
  last : ∀ f ∈ P.folds.val, ∀ a ∈ f.last, ∀ L ∈ P.lines.val, a.1.val ∉ reads L.form

/-- **finish** returns on each program that calls have built. It refuses with Order, or gives a plan with the rules of a batch (RunOk and FlowOk). The
plan lies on fields if all wires of the program do and it has no guards. Statement/Guarding speaks of plans with guards. -/
def Closes : Prop := Words64 → ∀ c n, Built c n →
  Program.finish c = ok ((finish c).elim (.Err .Order) .Ok) ∧ ∀ P ∈ finish c, RunOk P ∧ FlowOk P ∧ Binds P ∧ Keeps c P ∧ ((∀ n ∈ c.plan.nodes.val, PlainRing n.ring) → c.plan.seals = none → OnFields P)
/-- **outside** does the same for a program of sources, and its plan has all rules of a draw. -/
def Apart : Prop := Words64 → ∀ c n, Built c n →
  Program.outside c = ok ((outside c).elim (.Err .Order) .Ok) ∧ ∀ P ∈ outside c, Sourced P ∧ DrawOk P ∧ P.covered = false ∧ P.seals = c.plan.seals

end Refine.SeedEngine.Batch.Build
