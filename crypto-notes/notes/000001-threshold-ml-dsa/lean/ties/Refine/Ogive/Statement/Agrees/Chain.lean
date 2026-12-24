import Refine.Ogive.Statement.Chain
import Refine.Ogive.Statement.Session
/-! # Two pairs on agreeing states (sections 9, 11 and 12)

These claims are on the specification alone, and no claim shows that a run sets up their premises or keeps them for the next stage. The places 0 and 1 form group 0, and the places 2 and 3 form group 1. -/
noncomputable section
namespace Refine.Ogive
open Classical Common
open Rust (le)
open Fips204 (part)
open AllLive (shift)
variable (φ : Fns)

/-- The link key of place p, which its mate makes under the key of the other group. -/
def linkKey (places : List ℕ) (G : ℕ → Link) (p : ℕ) : Bytes := (G (1 - p / 2)).H φ "link" [le 2 places[p]!] 32
/-- Four pools at the places of the coordinator c, where the partners of group g hold the key G g. -/
def Paired (c : Coordinator) (G : ℕ → Link) (x : ℕ → Pool) : Prop := c.g.τ.form ≠ .three ∧ ∀ p < 4,
  (x p).places = c.places ∧ (x p).p = p ∧ (x p).i = c.places[p]! ∧ (x p).links = [G (p / 2)]
/-- The chains of the four lists stand where the session s stands. -/
def Chained (c : Coordinator) (G : ℕ → Link) (l : ℕ → Listing) (s : Session) : Prop := 2 ≤ s.digests.length ∧ ∀ p < 4,
  (l p).chain.ch = s.digests[p / 2]! ∧ (l p).opened = (l 0).opened ∧
  (l p).chain.far = [linkKey φ c.places G (2 - 2 * (p / 2)), linkKey φ c.places G (3 - 2 * (p / 2))]
/-- The coin that the coordinator forms from the four replies to List. -/
def coinOfHalves (c : Coordinator) (G : ℕ → Link) (x : ℕ → Pool) (d1 : Bytes) : Bytes :=
  Session.coinOf (upTo 4 fun p => half φ (G (p / 2)) d1 (x p).i ++ across φ c.g.τ.form (linkKey φ c.places G p) d1) c.g.τ.form
/-- On this coin all four pass (L4), and the chain values that it forms from
the heads of their first replies to Flags are theirs. -/
def Begins : Prop := ∀ φ c G x (l : ℕ → Listing) (s : Session) (tail : ℕ → Bytes), Paired c G x → 2 ≤ s.digests.length →
  (∀ p < 4, (l p).d1 = s.d1) → s.coin = coinOfHalves φ c G x s.d1 →
  ∃ y : ℕ → Listing × Bytes, (∀ p < 4, openChain φ c.g (x p) (linkKey φ c.places G p) (l p) s.coin = .ok (y p) ∧ (y p).2.length = 64) ∧
    Chained φ c G (fun p => (y p).1) (s.began φ c (upTo 4 fun p => (y p).2 ++ tail p))

/-- The four lists stand before the stage of s, which takes their next n places. They find its picks and have its slots, the
coordinator holds their link strings, and partners have the same flags. -/
structure Staged (c : Coordinator) (x : ℕ → Pool) (l : ℕ → Listing) (s : Session) (n : ℕ) : Prop where
  picks : ∀ p < 4, ((List.range' (l p).done n).filterMap fun k => ((l p).pick φ c.g k).map (k, ·)) = s.stage.map fun y => (y.k, y.pick)
  same : ∀ p < 4, (l p).slots = s.plan.slots ∧ (x p).taken = s.link p ∧ ∀ b ∈ (l p).chain.places, b.k < (l p).done
  flags : ∀ g < 2, ∀ k e, flagAt c.g (x (2 * g + 1)) (l (2 * g + 1)) k e = flagAt c.g (x (2 * g)) (l (2 * g)) k e
section
variable (c : Coordinator) (x : ℕ → Pool) (l : ℕ → Listing) (s : Session)
/-- The flag of group g at place m of the stage, and the number of its passes below m. -/
def groupFlag (g m : ℕ) : Bool := flagAt c.g (x (2 * g)) (l (2 * g)) (s.stage[m]!).k (s.stage[m]!).pick.c
def passes (g m : ℕ) : ℕ := ((List.range m).filter (groupFlag c x l s g)).length
/-- No place below m passes in both groups. -/
def Apart (m : ℕ) : Prop := ∀ j < m, ¬ (groupFlag c x l s 0 j ∧ groupFlag c x l s 1 j)
/-- The values in the part of place p for place m of the stage. -/
def halfOf (m p : ℕ) : List ℕ :=
  part (respond (((l p).attempts[(s.stage[m]!).k]!).drawn[0]!).y (shift (s.stage[m]!).pick.c (x p).shares[0]!) 1) (640 * (p % 2)) 640
end
/-- The test of Call passes at the list l on the request id || k || shown. -/
def Listing.Takes (l : Listing) (k : ℕ) (shown : Bytes) : Prop :=
  ∃ y, l.chain.places.find? (·.k = k) = some y ∧ y.sent ∧ y.shown = shown ∧ y.flag
/-- The coordinator reads the true flags and keys from the bodies of Flags. At the first joint pass it forms for each place the showing
that Call accepts. It sends them, but in the form slots it hands them with the true parts to Session.finish, which may close the list. With
no joint pass it ends the list when a group has filled its slots, or goes on from the chain values that the parties keep. The claim admits
both where a group fills its slots at the end of the stage. -/
def Follows : Prop := ∀ φ c G x l s n (head : ℕ → Bytes) a, Paired c G x → Chained φ c G l s → Staged φ c x l s n →
  (∀ p < 4, (head p).length = a) →
  let y (p : ℕ) := bodies φ c.g (x p) (linkKey φ c.places G p) (l p) n
  let next := Session.walk φ c (upTo 4 fun p => head p ++ (y p).2) a (List.range s.stage.length) s fun _ => 0
  (∃ m < s.stage.length, ∃ d, ∃ shown : ℕ → Bytes, Apart c x l s m ∧ groupFlag c x l s 0 m ∧ groupFlag c x l s 1 m ∧
    (∀ p < 4, (y p).1.Takes (s.stage[m]!).k (shown p)) ∧
    let out := upTo 4 fun p => s.id ++ le 1 (s.stage[m]!).k ++ shown p
    next = .ok (if s.plan.slots = 0 then (c, .call { s with digests := d, called := m, awaits := .call } out)
      else { s with digests := d, called := m }.finish c (upTo 4 (halfOf x l s m)) out)) ∨
  (∃ m ≤ s.stage.length, ∃ g < 2, Apart c x l s m ∧ 0 < s.plan.slots ∧ passes c x l s g m = s.plan.slots ∧ next = .ok (c, .spent s.id)) ∨
  ∃ d, Apart c x l s s.stage.length ∧ Chained φ c G (fun p => (y p).1) { s with digests := d } ∧
    next = { s with digests := d }.test φ c (List.replicate 4 [])
/-- The premises of both claims hold in both forms at a row of the table, on a stage of one place, made by hand, that passes in both
groups. -/
def ChainMet : Prop := ∀ f ∈ [Form.pairs, .slots], ∃ φ c G x l s, c.g.τ.form = f ∧ c.g.τ.row ∈ rows ∧ Paired c G x ∧
  Chained φ c G l s ∧ Staged φ c x l s 1 ∧ s.plan.slots = (if f = .slots then 1 else 0) ∧ s.stage.length = 1 ∧ groupFlag c x l s 0 0 ∧
  groupFlag c x l s 1 0 ∧ (∀ p < 4, (l p).d1 = s.d1) ∧ s.coin = coinOfHalves φ c G x s.d1
end Refine.Ogive
