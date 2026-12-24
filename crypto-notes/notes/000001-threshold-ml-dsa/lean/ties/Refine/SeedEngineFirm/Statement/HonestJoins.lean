import Refine.SeedEngineFirm.Statement.Filling
import Refine.SeedEngineFirm.Statement.HonestDesk
import Refine.SeedEngineFirm.Statement.HonestHands
import Refine.SeedEngineFirm.Statement.HonestRows
/-! # From runs to accounts

These claims lead from the machines, from new mirrors and from the filling of an audit to the premises of the claims on rows and accounts. -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open seed_engine.program.audit (Taken)
open Common (Bytes)

/-- **The coordinator holds what a party of a run or an audit has sent and read:** its messages, its replies and, after the first reply, its records. -/
def DeskMatches : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ k x D, Either k → Beside aes k x D none → x.plan.run →
  x.now ≠ .Stopped → let P := x.plan
  (∀ r, (D.log.getD r []).getD (rank x) [] = x.sent.getD r []) ∧
  (∀ s ∈ P.steps.val, s.round.val ≤ x.done → ∀ u ∈ s.public, D.publics u.val = x.mem.publics u.val) ∧
  (0 < x.done → ∀ d ≤ x.done, logAt P D.views D.publics d = logAt P x.views x.mem.publics d)

/-- **A prover with rows that are zero goes on.** On matching sheets with rows it can refuse only with Test, and only if the sheets have
levels. -/
def ProverSends : Prop := ∀ aes k kid case (own shadow : Page) s e, Clear own.book shadow.book → shapeOf own.book = some s →
  own.owner = ownerOf (some k) → own.j = k.me.val → shadow.j = own.j → shadow.owner = none → own.named = shadow.named → case.length ≤ 2 ^ 18 →
  (proved aes k kid case own shadow).run = some (.error e) → e = .Test ∧ 0 < s.levels

/-- v can be given as the points of wire w. -/
def Givable (P : Plan) (w : ℕ) (v : Vec) : Prop := w < P.nodes.val.length ∧ (node P w).op = .Given ∧ v.There ∧
  (∃ d, IsVec (deg P) (deg P) (node P w).ring (node P w).count.val d v) ∧ ∀ h l, v = .two h l → h = heldBits P w
/-- The mirror of a holder after public vector u is given, as lanes or as a factor. -/
def showing (g : Glass) (u : ℕ) (v : Vec) : Glass := g.setPublic (if ∃ l, v = .lanes l then u else u + g.plan.publics.val.length) v
/-- **New mirrors are split,** and stay so if both parts of a given wire add up and the holder is given the public vectors of the party. -/
def MirrorsSplit : Prop := Words64 → ∀ aes k x, Either k → Ran aes k x → let P := x.plan
  Split x (.holder P) (.onReplies P x.mem.publics) ∧ ∀ g h, Split x g h →
    (∀ w a b, Givable P w a → Givable P w b → a.add b = x.mem.points w → Split x (g.setPoint w a) (h.setPoint w b)) ∧
    ∀ u < P.publics.val.length, let v := x.mem.publics u
      (shown P u).ring = .Bit ∧ v.There ∨ (∃ l, v = .lanes l) → Split x (showing g u v) h
/-- **New mirrors of holders fit,** and go on to fit if given points fit and all are given the same public vectors. -/
def MirrorsFit : Prop := Words64 → ∀ P A, FirmOk P → P.run → A < 2 ^ P.terms.n.val →
  Mirroring P A (fun _ => .holder P) ∧ ∀ g, Mirroring P A g →
    (∀ w y, (∀ l ∈ members A, Givable P w (y l)) → Lie P.terms (node P w).ring (node P w).count.val A y → Mirroring P A fun l => (g l).setPoint w (y l)) ∧
    ∀ u < P.publics.val.length, ∀ d v, IsPublic (deg P) (shown P u) d v → (shown P u).ring = .Bit ∧ v.There ∨ (∃ l, v = .lanes l) →
      Mirroring P A fun l => showing (g l) u v

/-- The copies are given wires and given public vectors. -/
def GivenCopies (P : Plan) (t : Taken) : Prop :=
  (∀ a ∈ t.wires.val, (node P a.2.val).op = .Given) ∧ ∀ a ∈ t.publics.val, (shown P a.2.val).given
/-- The mirror g filled from the mirror u. -/
def filled (t : Taken) (u g : Glass) : Glass := { g with mem := pourInto t u.mem g.mem }
/-- **Copies read alike in mirrors, and those of a finished draft are given,** under the bound on sizes of Finished. -/
def CopiesFit : Prop := (∀ (u g : Glass) t, FirmOk u.plan → FirmOk g.plan → u.shadow = g.shadow → Alike u.plan g.plan t → Alike u.bent g.bent t) ∧
  ∀ d l n, Drafted d l n → let c := (Builder.tally 0#usize 0#usize d.program).2
    n + 2 ^ 19 + (Builder.Call.old .grow).cost c < 2 ^ 31 → ∀ P ∈ (Builder.grow c).1, ∀ t ∈ d.taken.val, GivenCopies P t
/-- **Filling keeps mirrors split and fit.** The party y and its mirrors u and s fill the party x of an audit and its mirrors g and h. -/
def FillsKeep : Prop := Words64 → (∀ x y z u s g h t, FirmOk x.plan → FirmOk y.plan → Alike y.plan x.plan t → GivenCopies x.plan t →
    Split y u s → Split x g h → x.pour t y.me y.mem = (.ok (), z) → Within x.mem z.mem → AllThere t u.mem → AllThere t s.mem →
    Split z (filled t u g) (filled t s h)) ∧
  ∀ P Q A u g t, FirmOk P → FirmOk Q → Q.terms = P.terms → Alike Q P t → Mirroring Q A u → Mirroring P A g →
    (∀ l ∈ members A, AllThere t (u l).mem) → Mirroring P A fun l => filled t (u l) (g l)

/-- The places of the levels and of Open of a check. -/
def checkPlaces (c : program.firm.Tallied) : List ℕ := c.tests.val.flatMap fun t => nats t.levels.val ++ t.lasts.val.map (·.place.val)
/-- **What firm plans give of Once and Rowed.** Each reply has one place, and a check takes each of its places once, so the field checks holds on
batches and audits. A run keeps Rowed, and a line modulo 2^n on the reply of a place has 17 bits. A finished draft has no line modulo 2^n.
No rule gives the field kept, the field checks across two checks of a run, or the field wide on other lines. -/
def RulesFollow : Prop := (∀ P, FirmOk P → (P.steps.val.filterMap (·.public)).Nodup ∧ (∀ c ∈ tallies P, (checkPlaces c).Nodup) ∧
    (P.run = false ∨ IsAudit P → ((tallies P).flatMap checkPlaces).Nodup) ∧
    (P.run → Rowed P ∧ ∀ L ∈ P.lines.val, ∀ n, L.ring = .Z n → (∃ s ∈ P.steps.val, s.public = L.public) → n.val = 17)) ∧
  ∀ d l n, Drafted d l n → let c := (Builder.tally 0#usize 0#usize d.program).2
    n + 2 ^ 19 + (Builder.Call.old .grow).cost c < 2 ^ 31 → ∀ P ∈ (Builder.grow c).1, ∀ L ∈ P.lines.val, ∀ n, L.ring ≠ .Z n

end Refine.SeedEngineFirm.Honest
