import Refine.SeedEngineFirm.Statement.Disputes
import Refine.SeedEngineFirm.Statement.Opening
/-! # A party in the search of a dead batch

Section 5 of specs/exact-robust.md: the calls claim and basic of run/dead.rs. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last Summed Tallied)
open seed_engine.firm.dispute hiding Next
namespace Dispute

/-- A party with its keys, the name kid of its crew, the digests as the code holds them, and what both sides see. -/
structure Dying where
  x : Member
  k : keys.Keys
  kid : Bytes
  views : Slice (Array U8 64#usize)
  b : Seen
/-- The batch is open, the keys are those of the party, it has sent its last message, and all public vectors are there. -/
def Dying.Searched (d : Dying) : Prop := d.x.asked.isSome ∧ d.x.now = .Dead ∧ d.x.On d.k ∧ d.x.sent.getD (rounds d.x.plan) [] ≠ [] ∧
  ∀ u < d.x.plan.publics.val.length, (d.x.mem.publics u).There
/-- The parts agree, the batch keeps the rules, and the party has kept its points and the weights of its link. -/
structure Dying.Ok (d : Dying) : Prop where
  seen : d.b.P = d.x.plan ∧ d.b.x = d.x.mem ∧ d.b.rid = d.x.rid ∧ d.views.val.map (bytes ·.val) = d.x.views ∧
    ∀ r < d.views.val.length, d.b.views r = Slots.view d.views r
  keys : Either d.k ∧ ∀ c ∈ d.x.crew, IsCrew d.k d.kid (preparers d.b.P) c
  rules : Rules d.b d.views.val.length ∧ ∀ w < d.b.P.nodes.val.length, (d.b.x.points ((maskOf d.b.P w).elim w (·.1))).There
  link : ∀ y ∈ d.x.link, GapNeeds d.b.P y d.b.x
variable {R T : Type} [CommRing R] (C : Dead R T) (aes : Cipher) (d : Dying)
/-- The view of test i, with the weights and the coins that its digests give. -/
def viewIn (b : Seen) (i : ℕ) : View R := let t := testAt b.P 0 i
  ⟨b, i, (Slots.weights C.toField b.P t (coinsOf (b.views t.weighed.val) 0 C.whole) 0).elim [] (·.1),
    fun l => (C.draw (coinsOf (b.views (t.weighed.val + (l + 1))) 0 C.whole) 1 0).elim 0 (·.1.getD 0 0)⟩
/-- The word of test i times the weight of the party, and all that it holds for this test. -/
def wordIn (i : ℕ) : R := C.weight d.b.P.terms (preparers d.b.P) d.x.me 0 * (C.values (d.x.words aes d.k (rounds d.b.P - 1))[i]!).getD 0 0
def ownIn (carried : ℕ → Option R) (i : ℕ) : Own R := let t := testAt d.b.P 0 i; let gap := C.values (d.x.gap 0 i)
  { me := d.x.me, setup := d.x.setup, pairs := fun l => d.x.crew.elim [] fun a => (keyList a.pairs)[l]!
    covers := d.x.crew.elim [] fun a => (nats a.sets.val).zip (keyList a.covers)
    replay := Slots.replay C.toField d.b.P t d.b.x (fun l => (Slots.after C.toField d.b.P t d.b.x d.views 0 false l).getD []) d.x.me gap
    word := wordIn C aes d i, gap := gap, carried := carried }
/-- The batch has passed the levels of each test in this ring, and the party has kept what they read. -/
def Passes : Prop := ∀ i < (ringsOf d.b.P 0).length, (ringsOf d.b.P 0)[i]! = C.whole → let t := testAt d.b.P 0 i
  Tested C (viewIn C d.b i) ∧ Kept (viewIn C d.b i) ∧ Slots.RowsThere d.b.P t d.b.x ∧ Slots.Passed C.toField t d.views 0 ∧
    (∀ l < t.levels.val.length, Slots.KeptThere d.b.P t d.b.x l) ∧
    ∀ l ≤ t.levels.val.length, (Slots.after C.toField d.b.P t d.b.x d.views 0 false l).isSome
/-- What the code keeps for the test in this ring, from the first question on. -/
def Works (w : Option (run.dead.Work T)) : Prop := ∀ a ∈ w, ∃ i < (ringsOf d.b.P 0).length, (ringsOf d.b.P 0)[i]! = C.whole ∧
  let o := ownIn C aes d (fun _ => none) i
  IsPublic C a.known (viewIn C d.b i) ∧ Slots.IsReplay C.toField a.replay o.replay ∧ C.Is a.word o.word ∧
    (C.Holds a.gap o.gap ∨ a.gap = .None ∧ o.gap = [])
def IsDead (s : run.dead.Dead) : Prop := let m := deg d.b.P
  IsCache s.cache d.b ∧ Works (deadK m) aes d s.k ∧ Works deadF aes d s.f ∧ Works deadP aes d s.p ∧ Works (deadL m) aes d s.l
/-- The carried points in the four rings. -/
structure Points where
  k : ℕ → Option K
  f : ℕ → Option F
  p : ℕ → Option P26
  l : ℕ → Option (Lam 22)
def HoldsAll {H : Type} (J : Held H) (held : H) (y : Points) : Prop := let m := deg d.b.P
  IsOuter J.OuterInst held d.b ∧ IsHeld (deadK m) d.b J held y.k ∧ IsHeld deadF d.b J held y.f ∧ IsHeld deadP d.b J held y.p ∧
    IsHeld (deadL m) d.b J held y.l
/-- The answer to a question of a kind other than 8, in the ring of its test. -/
def respond (y : Points) (q : Ask) : Option Bytes := let m := deg d.b.P; let i := q.test
  d.x.crew.bind fun _ => match (ringsOf d.b.P 0)[i]! with
  | .K => answer (deadK m) (viewIn (deadK m) d.b i) (ownIn (deadK m) aes d y.k i) q
  | .F => answer deadF (viewIn deadF d.b i) (ownIn deadF aes d y.f i) q
  | .L _ => answer (deadL m) (viewIn (deadL m) d.b i) (ownIn (deadL m) aes d y.l i) q
  | _ => answer deadP (viewIn deadP d.b i) (ownIn deadP aes d y.p i) q
/-- The spot of a question of kind 8 and the values of the key of its set there, if the party holds this key. -/
def sworn (q : Ask) : Option (Site × Bytes) := d.x.crew.bind fun a =>
  (quarrel d.b.P d.b.rid d.b.views (nats a.sets.val) q.n[0]! q.n[1]! q.n[2]!).bind fun s =>
    if InCrew d.k (preparers d.b.P) s.set then some (s, spotValue d.x.setup (setKey d.k d.kid s.set) s) else none

/-- **claim** returns on all bytes. Under Searched it counts each question on a test, also a refused one, and refuses all after the first 32. For a claim with a
signature some later use of the signer gives one, and this is asked of each question whose first three numbers name such a claim, of any kind. -/
def Claiming : Prop := ∀ (X : Ext) aes, Aes X aes → Words64 → ∀ (d : Dying) r (H : Type) (J : Held H) held y s p (kid : Array U8 64#usize)
    (question : Slice U8), let m := deg d.b.P
  Acts r d.x → (∀ a ∈ r.dead, IsDead aes d a ∧ a.asked.val < 2 ^ 63) → IsSigner s p → d.b.P = d.x.plan → FirmOk d.b.P →
  (d.Searched → d.Ok ∧ HoldsAll d J held y ∧ Passes (deadK m) d ∧ Passes deadF d ∧ Passes deadP d ∧ Passes (deadL m) d) →
  (∀ q ∈ Ask.decode (bytes question.val), ∀ a ∈ sworn d q, ∃ n sig,
    p.Gives (claimText (bytes kid.val) .Claim p.me (spotDigest d.x.setup a.1) a.2) n sig) →
  run.dead.Run.claim J r d.k (s, kid) held question ⦃ o r' s' => match Ask.decode (bytes question.val) with
    | none => o = .Err .Malformed ∧ r' = r ∧ s' = s
    | some q => if d.Searched ∧ q.test < (ringsOf d.b.P 0).length then
        let x := { d.x with asked := d.x.asked.map (· + 1) }
        Acts r' x ∧ (∀ a ∈ r'.dead, IsDead aes { d with x := x } a) ∧
        if 32 ≤ d.x.asked.getD 0 then o = .Err .Order ∧ s' = s
        else if q.kind = 8 then match sworn d q with
          | some a => ∃ out n sig, o = .Ok out ∧ p.Gives (claimText (bytes kid.val) .Claim p.me (spotDigest d.x.setup a.1) a.2) n sig ∧
              bytes out.val = a.2 ++ sig ∧ IsSigner s' { p with uses := n }
          | none => o = .Err .Order ∧ s' = s
        else Matches (fun v b => bytes v.val = b) o (orElse .Order (respond aes d y q)) ∧ s' = s
      else o = .Err .Order ∧ r' = r ∧ s' = s ⦄

/-- A carried point. Over 2^22 the higher bits of its words are free. -/
def IsLent (m : ℕ) (a : store.Data) (y : R) : Prop :=
  if C.Wide then ∃ l, a = .Wide l ∧ l.val.length = m ∧ C.ofCoords (nats l.val) = y else C.IsLane m C.small a y
/-- The own part of a basic row in one ring. -/
def BasicOn [Ext] {H : Type} (J : Held H) (held : H) (r : run.Run) (carried : ℕ → Option R) : Prop := let m := deg d.b.P
  (∀ i, (ringsOf d.b.P 0).findIdx? (· = C.whole) = some i →
    run.dead.Run.basic J r d.k held (.Word C.whole) ⦃ o => ∃ a, o = .Ok a ∧ C.Holds a [wordIn C aes d i] ⦄) ∧
  (∀ (w : Wire) (i : Usize), w.val < d.b.P.nodes.val.length → i.val < (node d.b.P w.val).count.val → Basic d.b.P w.val →
    classOf (node d.b.P w.val).ring = C.cls → run.dead.Run.basic J r d.k held (.Lane w i) ⦃ o =>
      ∃ a, o = .Ok a ∧ C.IsLane m (node d.b.P w.val).ring a (point C d.b w.val i.val) ⦄) ∧
  ∀ n : Usize, Carries C d.b n.val → run.dead.Run.basic J r d.k held (.Carried C.small n) ⦃ o =>
    Matches (IsLent C m) o (orElse .Order (carried n.val)) ⦄
/-- **basic.** The row of Join is the element of the reveal of Join. Other rows are given in an open batch alone, and a word or a lane that names
nothing is refused, as is a carried row in a whole ring. -/
def Basics : Prop := ∀ (X : Ext) aes, Aes X aes → Words64 → ∀ (d : Dying) r (H : Type) (J : Held H) held y, let m := deg d.b.P
  Acts r d.x → (∀ a ∈ r.dead, IsDead aes d a) → (d.Searched → d.Ok ∧ HoldsAll d J held y) →
  run.dead.Run.basic J r d.k held .Join ⦃ o => if d.x.plan.run = false ∧ d.x.On d.k ∧ (d.x.sent.getD 0 []).length = 64 then
    ∃ a, o = .Ok a ∧ fieldK.Holds a [kOf ((d.x.sent.getD 0 []).take 32)] else o = .Err .Order ⦄ ∧
  (d.Searched → BasicOn (deadK m) aes d J held r y.k ∧ BasicOn deadF aes d J held r y.f ∧ BasicOn deadP aes d J held r y.p ∧
    (firmBits d.b.P = 22 → BasicOn (deadL m) aes d J held r y.l)) ∧
  ∀ row, row ≠ .Join → (¬ d.Searched ∨ match row with
    | .Word ring => ring ∉ ringsOf d.b.P 0
    | .Lane w i => ¬ (w.val < d.b.P.nodes.val.length ∧ i.val < (node d.b.P w.val).count.val ∧ Basic d.b.P w.val)
    | .Carried ring _ => IsWhole ring
    | .Join => False) → run.dead.Run.basic J r d.k held row ⦃ o => o = .Err .Order ⦄

end Dispute
end Refine.SeedEngineFirm
