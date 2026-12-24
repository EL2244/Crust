import Refine.SeedEngineFirm.Statement.BuiltRules
import Refine.SeedEngineFirm.Statement.HonestGap
/-! # The search does not stall

This claim reads no code. After a last tally that has failed, each step of the search asks, requests a key, lists false claims or names a
holder, and a path has at most 32 questions. All senders send any bytes, but for a set A of more than f preparers, whose claims keep three
facts on true points that no step tests. At each request for a key 2f + 1 points fit. -/
noncomputable section
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The public vector of each place is the reply of the coordinator to the messages. -/
def Replied (P : Plan) (x : Mem) (log : ℕ → ℕ → Bytes) : Prop := ∀ p < P.steps.val.length, let s := step P p; let r := s.round.val
  ∀ u ∈ s.public, ∀ y ∈ decode s.ring s.count.val (Desk.shownAt P ((List.range (members (preparers P)).card).map (log r)) r p), x.publics u.val = y
/-- Rules that FirmOk does not list. The low bit of a wire is a wire of the caller, and a sum place has more than f senders, which is a duty of
the caller. -/
structure Ordered (P : Plan) : Prop where
  built : OwnWires P ∧ LinesAt P ∧ ∃ l, P.lines.val = l ++ (dealers P).flatMap Builder.dealerRows ∧ ∀ L ∈ l, IsClaim L ∨ Builder.RowOf P L
  slotted : Honest.Slotted P
  low : ∀ w < P.nodes.val.length, ∀ a, (node P w).op = .Low a → w < P.own_wires.val
  sums : ∀ a ∈ summed P, P.terms.f.val < (members (step P a.place.val).senders.val).card
/-- A given wire reads lanes of basic or shown wires. The factor of a lane modulo 2^n clears the bits in which its points are not held. -/
def ReadsEnd (b : Seen) : Prop := ∀ w < b.P.own_wires.val, ∀ i, ∀ a ∈ (b.reads w i).1, ∀ u k, a.1 = .lane u k →
  (Basic b.P u ∨ (node b.P u).op = .Shown) ∧ ∀ n, (node b.P u).ring = .Z n → 2 ^ (22 - held b.P n.val) ∣ a.2

variable {R T : Type} [CommRing R] (C : Dead R T) (v : View R) (A : ℕ)
/-- Times e, the values y of the holders in A are points that share β in slot s with degree f. -/
def Share (s : ℕ) (e : R) (y : ℕ → R) (β : R) : Prop :=
  ∃ z, Batch.OnCurve C.point (C.slot v.P.terms s) A v.P.terms.f.val z β ∧ ∀ j ∈ members A, e * y j = e * z j
/-- Claim number k of holder j, among claims of one form. -/
def claimAt (answers : List (Option Bytes)) (whole : Prop) (k j : ℕ) : R :=
  (C.take whole (((answers[rank v.P j]!.getD []).drop (k * C.size whole)).take (C.size whole))).getD 0
/-- What true points give. The blinds of a tested wire share one value in all their slots. Y and Z are zero in a slot with no blind of the rows.
A lane of bits, of residues or modulo 2^n shares a number in the slot of its wire. Among points of a key from all who were asked, 2f + 1 fit. -/
def Sound (W : Walk R) (U : ℕ) (answers : List (Option Bytes)) : Prop := let c := claimAt C v answers
  match W.wait with
  | .start => ∀ i, ∃ β, ∀ b ∈ blinds v.t, b.tested = i → Share C v A b.slot 1 (c True b.place) β
  | .levels _ _ => ∀ s < v.P.terms.slots.val, v.t.rows.val.getD s none = none → ∀ j ∈ members A,
      c True (v.t.lasts.val.length + s) j = 0 ∧ ∀ a ∈ v.t.lasts.val.zipIdx, a.1.slot.val = s → c True a.2 j = 0
  | .term _ | .part _ => let L := line v.P W.ask.n[0]!
      ¬ IsWhole L.ring → ∀ a ∈ (reads v.P L W.ask.n[1]!).zipIdx, ∃ x : ℕ, Share C v A (node v.P a.1.1).slot.val (C.shift L.ring) (c False a.2) x
  | .key .. => (∀ x ∈ answers, ∃ y ∈ x, y.length = 32) → (openedKey v.P.terms U answers.reduceOption).isSome
  | _ => True
/-- The steps of a search, each with the count of its questions. Those who were asked answer a question, and any holders answer a request for a key. -/
inductive Path (log : ℕ → ℕ → Bytes) (board : Board) (setup : Bytes) : ℕ → Out R → Prop
  | first : Path log board setup 1 (begin C v)
  | next n y U answers z : Path log board setup n y → (∃ q, y.1 = .ask U q) ∨ (∃ q, y.1 = .key q) ∧ U < 2 ^ v.P.terms.n.val →
      answers.length = (members U).card → Sound C v A y.2 U answers → z = take C v y.2 log board setup U answers →
      Path log board setup (n + if ∃ V q, z.1 = .ask V q then 1 else 0) z
/-- The step asks somebody, requests a key, lists claims that do not cancel or do not fit, names somebody or counts somebody as late. -/
def Next.Goes : Next R → Prop
  | .ask U _ | .named U | .late U => U ≠ 0
  | .key _ => True
  | .accounts (.word _) _ y => y.sum ≠ 0
  | .accounts (.lane w i) _ y => ¬ FitsAt C v (.lane w i) y
  | .accounts _ _ y => ¬ Fits C v y
  | .order => False

def EndsOn {R T : Type} [CommRing R] (D : ℕ → Dead R T) : Prop := ∀ (v : View R) len log board setup A, let C := D (deg v.P)
  Rules v.toSeen len → Shown v.toSeen → Tested C v → Ordered v.P → ReadsEnd v.toSeen → Logged v.P log → Replied v.P v.x log →
  failed v.P log = some v.test → A &&& preparers v.P = A → v.P.terms.f.val < (members A).card →
  ∀ n y, Path C v A log board setup n y → n ≤ 32 ∧ y.1.Goes C v
/-- **The search does not stall,** in each ring. -/
def SearchEnds : Prop := Words64 → EndsOn deadK ∧ EndsOn (fun _ => deadF) ∧ EndsOn (fun _ => deadP) ∧ EndsOn deadL

end Refine.SeedEngineFirm.Dispute
