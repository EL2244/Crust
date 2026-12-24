import Refine.GlazeLasting.Statement.SetupDesk
import Refine.GlazeLasting.Statement.SetupSteps
import Refine.GlazeLasting.Statement.SetupTransfers
/-! # The steps of a party in share.rs and rows.rs compute the text -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical
open Glaze (Runs Words64 text)
open MoulinUnaided (Elt Opens RowsOf Stores)
open MoulinUnaided.Wire (Holding)
open MoulinUnaided.Ring (big)
open Trees (IsProver IsVerifier)

/-- The keys are those toward all N parties. -/
def Seats (p : pairs.Pairs) (π : Pairs) (a : Ask) : Prop := PairsIs p π ∧ π.set = List.range a.N
def OwnIs (o : setup.rows.Own) (x : Own) : Prop := AreZ o.y.val x.y ∧ x.y.length = 12 ∧ IsTable o.rows x.rows ∧ x.rows.length = 686
def FirstIs (f : setup.rows.First) (x : First) : Prop := IsTable f.beta (x.beta.map fun b _ => b) ∧ x.beta.length = 685 ∧
  nats f.omega.val = x.omega ∧ x.omega.length = 12 * 8192 ∧ ∀ w ∈ x.omega, w ≤ 2 ^ 24
def SecondIs (a : Ask) (s : setup.rows.Second) (x : Second) : Prop := AreZ s.chi.val x.chi ∧ x.chi.length = 12 ∧
  (IsTable s.lanes x.lanes ∧ x.lanes.length = 683) ∧ (IsTable s.zero x.zero ∧ x.zero.length = 683) ∧ (IsTable s.masks x.masks ∧ x.masks.length = 1) ∧
  List.Forall₂ (fun (u : Std.Array zq.Zq 2#usize) v => AreZ u.val [v.1, v.2]) s.factors.val x.factors ∧ x.factors.length = a.N ∧
  List.Forall₂ Elt s.mac.val x.mac ∧ x.mac.length = 12
def ints (w : List I64) : List ℤ := w.map (·.val)

/-- The law that section 3 leaves to the set-up: a row from its values at the first twelve columns. -/
class Code.Row : Prop where
  extend : ∀ (x : Slice zq.Zq) v, AreZ x.val v → 12 ≤ v.length → code.extend_row x ⦃ r => IsCols r (Code.atCols (Code.through 13 12 v)) ⦄

/-- **The tests on incoming bytes**: sums of the deal, trees and differences, listed polynomials, tags and columns, the bound and the tie. -/
class Tests [Ext] (G : outParam Trees.Grown) (O : outParam Trees.Fns) : Prop where
  dealt : ∀ {s a v} (share : Slice zq.Zq) (b : Slice U8), ShapeIs s a → AreZ share.val v → v.length = 143360 →
    setup.share.dealt s share b ⦃ r => match dealt a v (bytes b.val) with
      | .ok x => r.1 = .Ok () ∧ AreZ r.2.val x | .error e => r.1 = .Err e ∧ r.2 = share ⦄
  hold : ∀ {s a} sid (ends : Std.Array Usize 2#usize) (choices strings m : Slice U8), ShapeIs s a → choices.length = 341 → strings.length = 32 * 341 →
    m.length = 25792 + 350889 → setup.rows.hold s sid ends choices strings m ⦃ r => Alike (fun v V => IsVerifier v V ∧ V.keys.length = 686) r
      (hold G O (bytes sid.val) ends.val[0]!.val ends.val[1]!.val (bytes choices.val) (bytes strings.val) (bytes m.val)) ⦄
  listed : ∀ {a : Ask} (b : Slice U8) (n count : Usize), n.val = a.N → a.N ≤ 32 → count.val ≤ 23 → b.length = a.N * ((132 * count.val + 7) / 8) →
    setup.rows.listed b n count ⦃ r => Alike (fun x y => List.Forall₂ (AreZ ·.val ·) x.val y ∧ y.length = a.N ∧ ∀ p ∈ y, p.length = count.val) r
      (listed a (bytes b.val) count.val) ⦄
  test : ∀ {a p π V R K} step dg (handed : Slice U8) (v : Slice columns.Verifier) (x : Slice (alloc.vec.Vec zq.Zq)) (k : Slice (Std.Array zq.Zq 31#usize)),
    a.Fits → Seats p π a → handed.length = 96 * (a.N - 1) → List.Forall₂ IsVerifier v.val V → V.length = a.N - 1 → List.Forall₂ (AreZ ·.val ·) x.val R →
    R.length = a.N → (∀ y ∈ R, 12 ≤ y.length) → List.Forall₂ IsCols k.val K → K.length = a.N - 1 →
    setup.rows.test p step dg handed v x k ⦃ r => outcome id r = test a π (bytes dg.val) step.val (bytes handed.val) V R K ⦄
  lanes : ∀ {s a} (x : Slice U64), ShapeIs s a → x.length = 36 → setup.rows.lanes s x ⦃ r => outcome (ints ·.val) r = lanes a (nats x.val) ⦄
  ties : ∀ {a s y R} (x : Slice (alloc.vec.Vec zq.Zq)) (w : Slice I64), SecondIs a s y → List.Forall₂ (AreZ ·.val ·) x.val R → (∀ y ∈ R, 23 ≤ y.length) →
    w.length = 12 → s.ties x w ⦃ r => outcome id r = y.ties R (ints w.val) ⦄

/-- **Steps 6 to 10 at the sender**: rows, commitments, weights, sums, claims, hashes and the element of the MAC check. -/
class Rows [Ext] (G : outParam Trees.Grown) (O : outParam Trees.Fns) : Prop where
  own : ∀ {s a p π d key v R first} {S : RowsOf 1 8204} dg (tied : Slice zq.Zq), ShapeIs s a → Seats p π a → DrawsIs d key → AreZ tied.val v →
    v.length = 8192 → Stores R first S → Runs (setup.rows.Own.new s p d dg tied R)
      (Own.new π key (bytes dg.val) v fun l => S.mask 0 (.ofNat _ (8192 + l))) OwnIs
  commit : ∀ {s a o x d key} sid (ends : Std.Array Usize 2#usize) (strings : Slice U8) (out : alloc.vec.Vec U8), ShapeIs s a → OwnIs o x → DrawsIs d key →
    strings.length = 64 * 341 → out.length < 2 ^ 20 → o.commit s sid d ends strings out ⦃ r =>
      let y := x.commit key G O (bytes sid.val) ends.val[0]!.val ends.val[1]!.val (bytes strings.val)
      IsProver r.1 y.1 ∧ y.1.tags.length = 686 ∧ text r.2 = text out ++ y.2 ∧ y.2.length = 25792 + 350889 ⦄
  first : ∀ {s a} dg total, ShapeIs s a → Runs (setup.rows.First.new s dg total) (First.new (bytes dg.val) (bytes total.val)) FirstIs
  firstSum : ∀ {f x t T}, FirstIs f x → IsTable t T → T.length = 686 → f.sum t ⦃ r => IsCols r (x.sum T) ⦄
  claims : ∀ {a f x p π u v} dg (tied y : Slice zq.Zq), FirstIs f x → Seats p π a → AreZ tied.val u → u.length = 8192 → AreZ y.val v → v.length = 12 →
    Runs (f.claims p dg tied y) (x.claims π (bytes dg.val) u v) fun r z => AreZ r.val z ∧ z.length = 12
  second : ∀ {s a f x} (set : Slice Usize) dg total, ShapeIs s a → FirstIs f x → nats set.val = List.range a.N →
    Runs (setup.rows.Second.new s f set dg total) (Second.new a (bytes dg.val) x (bytes total.val)) (SecondIs a)
  secondSum : ∀ {a s x t T} (j : Usize), SecondIs a s x → j.val < a.N → IsTable t T → T.length = 686 → s.sum j t ⦃ r => IsCols r (x.sum j.val T) ⦄
  element : ∀ {a s x f y R first} {S : RowsOf 1 8204} (w : Slice I64), SecondIs a s x → FirstIs f y → Stores R first S → w.length = 12 →
    s.element f R w ⦃ o => Opens o first S (fun _ => x.factor y) fun _ => x.constant (ints w.val) ⦄
  hashes : ∀ {a p π K} step dg (k : Slice (Std.Array zq.Zq 31#usize)), a.Fits → Seats p π a → List.Forall₂ IsCols k.val K → K.length = a.N - 1 →
    setup.rows.hashes p step dg k ⦃ r => text r = hashes a π (bytes dg.val) step.val K ⦄
  lasting : ∀ {s a P V} (p : Slice columns.Prover) (v : Slice columns.Verifier), ShapeIs s a → List.Forall₂ IsProver p.val P → List.Forall₂ IsVerifier v.val V →
    V.length = P.length → (∀ x ∈ P, x.tags.length = 686) → (∀ x ∈ V, x.keys.length = 686) → setup.rows.lasting s p v ⦃ r =>
      List.Forall₂ IsProver r.1.val (P.map fun x => { x with tags := x.tags.take 683 }) ∧
      List.Forall₂ IsVerifier r.2.val (V.map fun x => { x with keys := x.keys.take 683 }) ⦄

/-- **Steps 1 to 3.** -/
class Shares [Ext] : Prop where
  handOver : ∀ {s a p π d key v} dg (handed : alloc.vec.Vec (alloc.vec.Vec U64)), ShapeIs s a → Seats p π a → DrawsIs d key →
    List.Forall₂ (Holding ·.val ·) handed.val v → v.map List.length = (List.range a.N).map a.handed →
    Runs (setup.share.hand_over s p d dg handed) (handOver a π key (bytes dg.val) v) fun r y =>
      text r.1 = y.1 ∧ Holding r.2.val y.2 ∧ y.2.length = a.handed π.place
  ofPair : ∀ {s a d key v} (own j : Usize) (x : Slice U64), ShapeIs s a → DrawsIs d key → own.val < a.N → j.val ∈ a.others own.val → Holding x.val v →
    v.length = a.handed own.val → Runs (setup.share.of_pair s d own j x) (ofPair key own.val j.val v) fun r y => Holding r.wide.val y.1 ∧ Holding r.other.val y.2
  lift : ∀ {s a p π d key v} dg (x : alloc.vec.Vec U64), ShapeIs s a → Seats p π a → DrawsIs d key → Holding x.val v → v.length = 143360 →
    Runs (setup.share.raise s p d dg x) (lift a π key (bytes dg.val) v) fun r y => text r.1 = y.1 ∧ r.2.val.map big = y.2
  deal : ∀ {s a p π v} dg (o : Slice U64) (w : Slice moulin_mpc.ring.int192.I192), ShapeIs s a → Seats p π a → Holding o.val v → v.length = 143360 →
    w.length = (a.dealtBy π.place).length → Runs (setup.share.deal s p dg o w) (deal a π (bytes dg.val) v (w.val.map big)) fun r y =>
      text r.1 = y.1 ∧ AreZ r.2.val y.2 ∧ y.2.length = 143360

/-- Each class follows from the laws of the layers below it. -/
def Tests.Claim : Prop := ∀ [Ext], Words64 → ∀ G O [Arith.Laws] [Streams.Laws] [Code.Laws] [Code.Row] [Trees.Laws] [Trees.Expands O] [Trees.Grows G], Tests G O
def Rows.Claim : Prop := ∀ [Ext], Words64 → ∀ G O [Arith.Laws] [Streams.Laws] [Streams.Wide] [Code.Laws] [Trees.Laws] [Trees.Expands O] [Trees.Grows G] [Transfers.Laws G],
  Rows G O
def Shares.Claim : Prop := ∀ [Ext], Words64 → ∀ [Arith.Laws] [Streams.Laws] [Streams.Wide], Shares

end Refine.GlazeLasting.Setup
