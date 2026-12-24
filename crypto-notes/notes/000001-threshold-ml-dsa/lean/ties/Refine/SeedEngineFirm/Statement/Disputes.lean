import Refine.SeedEngineFirm.Statement.Dead
import Refine.SeedEngineFirm.Statement.Tally
/-! # The calls of firm/dispute.rs and of the files under it -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last Summed Tallied)
namespace Dispute
open seed_engine.firm.dispute

/-! ## A preparer -/
/-- The calls in one ring. An answer is claimed for all questions on the test, whose numbers have four bytes. -/
def AnswersOn [Ext] {R T : Type} [CommRing R] (D : ℕ → Dead R T) (I : field.Whole T) : Prop :=
  (∀ u b cache (w : Wire) (i : Usize), let C := D (deg b.P); let ring := (node b.P w.val).ring
    Sees u b → Rules b u.views.val.length → Shown b → Stored u.store b → IsCache cache b → w.val < b.P.nodes.val.length →
    i.val < (node b.P w.val).count.val → classOf ring = C.cls → (do
      let base ← field.Base.of b.P.terms C.whole
      let y ← sums.point I u cache w i
      sums.Value.data I y base ring) ⦃ d => C.IsLane (deg b.P) ring d (point C b w.val i.val) ⦄) ∧
  ∀ u (v : View R), let C := D (deg v.P)
    Sees u v.toSeen → Rules v.toSeen u.views.val.length → Shown v.toSeen → Tested C v →
    (∀ k : Usize, k.val = v.test → asks.Public.new I u k ⦃ a => IsPublic C a v ⦄) ∧
    ∀ (H : Type) (J : Held H) h a o cache known (q : asks.Ask), Stored u.store v.toSeen → Kept v → IsOuter J.OuterInst h v.toSeen →
      IsHeld C v.toSeen J h o.carried → IsOwn C a v o → IsCache cache v.toSeen → IsPublic C known v → q.test.val = v.test →
      (∀ n ∈ q.n.val, n.val < 2 ^ 32) →
      answer.Own.answer I J a u cache h known q ⦃ r cache' known' =>
        r.map (bytes ·.val) = answer C v o (askOf q) ∧ IsCache cache' v.toSeen ∧ IsPublic C known' v ⦄
/-- **A preparer's claims,** in each ring, with the reader of questions, the spots of key disputes and the lists of places. -/
def Responds : Prop := ∀ (X : Ext) aes, Aes X aes → Words64 →
  (AnswersOn deadK k.K.Insts.Seed_engineFirmDisputeFieldWhole ∧ AnswersOn (fun _ => deadF) fq.F.Insts.Seed_engineFirmDisputeFieldWhole ∧
    AnswersOn (fun _ => deadP) fp.P.Insts.Seed_engineFirmDisputeFieldWhole ∧ AnswersOn deadL lam.Lam.Insts.Seed_engineFirmDisputeFieldWhole) ∧
  (∀ x : Slice U8, asks.Ask.decode x ⦃ r => r.map askOf = Ask.decode (bytes x.val) ⦄) ∧
  ∀ u b, Sees u b → Rules b u.views.val.length → Shown b → sums.Cache.new b.P ⦃ c => IsCache c b ⦄ ∧
    (∀ w : Wire, w.val < b.P.nodes.val.length → sums.basic b.P w ⦃ r => (r = true ↔ Basic b.P w.val) ⦄) ∧
    ∀ (covers : Slice U32) (a : Array Usize 3#usize), (∀ n ∈ a.val, n.val < 2 ^ 32) → answer.quarrel u covers a ⦃ r =>
      r.map siteIn = quarrel b.P b.rid b.views (nats covers.val) (nats a.val)[0]! (nats a.val)[1]! (nats a.val)[2]! ⦄

/-! ## The coordinator -/
/-- The view and the messages of a search, and those of a relay. -/
def viewOf (s : Search) : sums.View := ⟨s.plan, s.store, s.views.val[0]!, s.views.deref, s.without⟩
def logOf (l : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8))) (r j : ℕ) : Bytes :=
  ((l.val.map fun m => m.val.map (bytes ·.val)).getD r []).getD j []
/-- The log has one message for each round and preparer. -/
def Full (P : Plan) (l : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8))) : Prop :=
  l.val.length = rounds P + 1 ∧ (∀ m ∈ l.val, m.val.length = (members (preparers P)).card) ∧ Logged P (logOf l)
/-- The first ring of the last tally whose entries do not cancel. -/
def failed (P : Plan) (log : ℕ → ℕ → Bytes) : Option ℕ := let rings := ringsOf P 0; let r := rounds P
  firstOf rings.length fun i => ¬ ∃ e ∈ (List.range (members (preparers P)).card).mapM fun j => eachOf [rings[i]!]
    ((log r j).drop ((log r j).length - (tails P r).1 + eachBytes (rings.take i))), Cancel [rings[i]!] e
/-- s is at the state W after n questions, in the ring whose walks it holds under mk. -/
def IsSearch {R T : Type} [CommRing R] (C : Dead R T) (mk : walk.Walk T → Branch) (s : Search) (v : View R) (W : Walk R) (n : ℕ) : Prop :=
  Sees (viewOf s) v.toSeen ∧ IsCache s.cache v.toSeen ∧ s.asked.val = n ∧ n ≤ 32 ∧ W.Ok C v ∧ ∃ a, s.branch = mk a ∧ IsWalk C a v W
/-- The search in one ring: its first question, and each step on all answers under 2^56 bytes. It ends where it would pass 32 questions. -/
def SearchesOn [Ext] {R T : Type} [CommRing R] (D : ℕ → Dead R T) (mk : walk.Walk T → Branch) : Prop :=
  ∀ (v : View R) len, let C := D (deg v.P); Rules v.toSeen len → Shown v.toSeen → Tested C v →
  (∀ (y : relay.Relay) setup, y.desk.passed = some false → y.plan = v.P → y.desk.views.val.length = len → Full v.P y.desk.log →
    (∀ r < len, Slots.view y.desk.views.deref r = v.views r) → v.rid = v.views 0 → Shows v.P y.publics.val v.x.publics →
    failed v.P (logOf y.desk.log) = some v.test → Search.new y setup ⦃ s r => IsNext C (deg v.P) r (begin C v).1 ∧
      IsSearch C mk s v (begin C v).2 1 ∧ s.log = y.desk.log ∧ s.setup = setup ∧ s.views = y.desk.views ⦄) ∧
  ∀ (O : Type) (I : Outer O) o s W n roster board (U : U32) (answers : Slice (Option (alloc.vec.Vec U8))),
    let log := logOf s.log; let y := take C v W log board (bytes s.setup.val) U.val (answers.val.map (·.map (bytes ·.val)))
    let n' := n + if ∃ V q, y.1 = .ask V q then 1 else 0
    s.views.val.length = len → Full v.P s.log → IsOuter I o v.toSeen → IsRoster roster board → IsSearch C mk s v W n →
    (∀ a, some a ∈ answers.val → a.val.length < 2 ^ 56) →
    Search.take I s roster o U answers ⦃ r s' => s'.log = s.log ∧ s'.setup = s.setup ∧ s'.views = s.views ∧ s'.plan = s.plan ∧
      if 32 < n' then r = .End .Order ∧ s'.branch = .None else IsNext C (deg v.P) r y.1 ∧ IsSearch C mk s' v y.2 n' ⦄
/-- **The search.** After a Join that has failed it asks for accounts on the values of Join. With no failed tally of a batch, or with a
public vector missing, it has ended. -/
def Searches : Prop := ∀ (X : Ext) aes, Aes X aes → Words64 →
  (SearchesOn deadK .K ∧ SearchesOn (fun _ => deadF) .F ∧ SearchesOn (fun _ => deadP) .P ∧ SearchesOn deadL .L) ∧
  (∀ (y : relay.Relay) setup, Framed y.plan → (∀ L ∈ y.plan.lines.val, (∀ a ∈ L.wire, a.val < y.plan.nodes.val.length) ∧
      ∀ u ∈ L.public, u.val < y.plan.publics.val.length) →
    (y.desk.passed ≠ some false ∨ y.plan.run = true ∨ y.desk.log.val.length ≠ 1 ∧ .None ∈ y.publics.val →
      Search.new y setup ⦃ s r => r = .End .Order ∧ s.branch = .None ⦄) ∧
    ∀ m, y.desk.passed = some false → y.plan.run = false → y.desk.log.val = [m] → (∀ a ∈ m.val, 32 ≤ a.val.length) →
      Search.new y setup ⦃ s r => s.branch = .None ∧
        IsNext (deadK 2) 2 r (.accounts .join .K (m.val.map fun a => kOf ((bytes a.val).take 32))) ⦄) ∧
  (∀ s : Search, Search.view s ⦃ P g => P = s.plan ∧ g.val = s.views.val ⦄ ∧ ∀ (O : Type) (I : Outer O) o roster U answers,
    s.branch = .None → Search.take I s roster o U answers = .ok (.End .Order, s)) ∧
  ∀ k r b (request : Slice U8), Seeded k → IsRoster r b →
    key_point k r request ⦃ x => Matches (fun a y => bytes a.val = y.2) x (pointFor k b (bytes request.val)) ⦄

/-! ## Bounds -/
/-- A step names holders alone, asks in 22 bytes, and lists one claim for each preparer. -/
def Next.Within {R : Type} (P : Plan) : Next R → Prop
  | .ask U q => U < 2 ^ P.terms.n.val ∧ q.length = 22
  | .late U | .named U => U < 2 ^ P.terms.n.val
  | .key request => request.length < 2 ^ 40
  | .accounts _ _ y => y.length = (members (preparers P)).card
  | .order => True
def BoundsOn {R T : Type} [CommRing R] (D : ℕ → Dead R T) : Prop := ∀ (v : View R) len, let C := D (deg v.P)
  Rules v.toSeen len → Shown v.toSeen → Tested C v → (begin C v).1.Within v.P ∧ (∀ W a log board setup U answers, let y := take C v W log board setup U answers
    IsWalk C a v W → W.Ok C v → y.2.Ok C v → y.1.Within v.P) ∧
    ∀ a o q, IsOwn C a v o → ∀ x ∈ answer C v o q, x.length < 2 ^ 50
/-- **Steps and answers are bounded.** -/
def Bounds : Prop := Words64 → BoundsOn deadK ∧ BoundsOn (fun _ => deadF) ∧ BoundsOn (fun _ => deadP) ∧ BoundsOn deadL

end Dispute
end Refine.SeedEngineFirm
