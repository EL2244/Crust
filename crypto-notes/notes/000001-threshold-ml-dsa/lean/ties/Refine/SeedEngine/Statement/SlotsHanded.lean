import Refine.SeedEngine.Statement.CheckSlots
import Refine.SeedEngine.Statement.Run
/-! # A target in checks that fold on slots

Section 1 of specs/moulin-on-coverings.md, for the calls of a target on a ring with claims by slot. Claims are numbered by k, and s
is the slot of claim k. Statement/OnSlots puts these calls into a machine, and Statement/Spreads shows SlotsOk of the builder's plans. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
deriving instance Inhabited for Alone

/-- K, F or the ring over 2^n. -/
def SlotRing (ring : Ring) : Prop := ring = .K ∨ ring = .F ∨ ∃ n, ring = .L n ∧ 1 ≤ n.val ∧ n.val ≤ 41
/-- The target is a holder, with its field and the powers of z. -/
structure Sited (r : run.Run) (ring : Ring) : Prop where
  kind : SlotRing ring
  terms : Valid r.plan.terms
  small : IsSmall r.small (deg r.plan)
  me : r.me.val < r.plan.terms.n.val
  powers : ∀ n, ring = .L n → ArePowersL (deg r.plan) n.val r.z.val
/-- L_{j,s} / L_{j,0} in these rings. -/
def ratio (t : keys.Terms) (panel j s : ℕ) : Weights :=
  let a := weightsAt t panel j s
  let b := weightsAt t panel j 0
  { a with k := a.k * Ring.inverse b.k, q := a.q * Ring.inverse b.q, l := fun n => a.l n * Ring.inverse (b.l n) }
/-- Claim number k, and its slot. -/
def alone (f : Folds) (k : ℕ) : Alone := f.by_slot.val[k]!
def slotOf (P : Plan) (f : Folds) (k : ℕ) : ℕ := (step P (alone f k).opens.val).slot.val
/-- The places and blinds of a ring with claims by slot. -/
structure SlotsOk (P : Plan) (f : Folds) : Prop where
  panels : preparers P < 2 ^ P.terms.n.val ∧ P.parties.wide.val < 2 ^ P.terms.n.val
  count : f.by_slot.val ≠ [] ∧ f.by_slot.val.length ≤ 32 ∧ f.tested.val = 1 ∧ f.further.val = []
  opens : ∀ a ∈ f.by_slot.val, a.opens.val < P.steps.val.length ∧ (step P a.opens.val).ring = f.ring ∧ (step P a.opens.val).count.val = 1 ∧
    (step P a.opens.val).slot.val < P.terms.slots.val ∧ P.weighed.val + f.blocks.val.length < (step P a.opens.val).round.val
  blinds : ∀ a ∈ f.by_slot.val, IsWire P a.blinds.val f.ring (allTargets P).length ∧ IsWire P a.common.val f.ring (allTargets P).length
  levels : f.levels.val.length = f.blocks.val.length ∧ ∀ l < f.blocks.val.length, let p := (nats f.levels.val)[l]!
    1 ≤ Check.blocks f l ∧ Check.blocks f l < cap ∧ p < P.steps.val.length ∧ (step P p).ring = f.ring ∧ (step P p).count.val = 2 * Check.blocks f l - 2

variable (P : Plan) (f : Folds) (j : ℕ)
/-- The sum over the slots s of L_{j,s} / L_{j,0} times G_s, over the wide panel. -/
def overSlots (l : ℕ) (G : ℕ → Vec) : Vec := (List.range f.by_slot.val.length).foldl (init := .zero f.ring (2 * Check.blocks f l - 2))
  fun sum k => sum.add ((G k).scale (ratio P.terms P.parties.wide.val j (slotOf P f k)))
/-- The place of Open of claim k lies in the next round, and j sends. -/
def Due (done k : ℕ) : Prop := (step P (alone f k).opens.val).round.val = done + 1 ∧ Sends (step P (alone f k).opens.val) j
/-- The wide panel hands in this sum at a level, and the senders of each Open the point X_s. -/
def handIn (done : ℕ) (G X : ℕ → Vec) (h : ℕ → Vec) : ℕ → Vec :=
  let l := done - P.weighed.val
  (List.range f.by_slot.val.length).foldl (fun h k => if Due P f j done k then update h (alone f k).opens.val (X k) else h)
    (if l < f.levels.val.length ∧ P.parties.wide.val.testBit j then update h (nats f.levels.val)[l]! (overSlots P f j l G) else h)
/-- The sum over the slots s of L_{j,s} (b_{v,s} t_{2k} + b_v t_{2k+1}), for the target v with this rank. The tested points
are t_{2k} = X_s - x_s and t_{2k+1} = x_s Y_s - Z_s. -/
def blinded (x : ℕ → Vec) (t : Vec) (rank : ℕ) : Vec :=
  let sum {R : Type} [CommRing R] (read : Vec → List R) (weight : Weights → R) : List R :=
    [∑ k ∈ Finset.range f.by_slot.val.length, weight (weightsAt P.terms (preparers P) j (slotOf P f k)) *
      ((read (x (alone f k).blinds.val)).getD rank 0 * (read t).getD (2 * k) 0 +
        (read (x (alone f k).common.val)).getD rank 0 * (read t).getD (2 * k + 1) 0)]
  match f.ring with
  | .K => .k (sum Vec.ks (·.k))
  | .L n => .two n.val (sum (Vec.ls n.val) (·.l n.val))
  | _ => .f (sum Vec.fs fun w => inF w.q)
/-- d holds count elements v of the ring. -/
def Holds (ring : Ring) (count : ℕ) (v : Vec) (d : store.Data) : Prop := IsVec (deg P) 1 ring count d v ∧ v.There

/-- **A weighted vector is added.** The weight is L_{j,s} over the panel, or L_{j,s} / L_{j,0} if div is set. -/
def AddsAt : Prop := ∀ r ring, Sited r ring → (∀ c, run.spread.Run.zeros ring c ⦃ Holds r.plan ring c.val (.zero ring c.val) ⦄) ∧
  ∀ c sum x a b (panel : U32) (s : Usize) (div : Bool), panel.val < 2 ^ r.plan.terms.n.val → s.val < r.plan.terms.slots.val →
    Holds r.plan ring c a sum → Holds r.plan ring c b x → run.spread.Run.add_at r sum x (panel, s) div ring ⦃ Holds r.plan ring c
      (a.add (b.scale ((if div then ratio else weightsAt) r.plan.terms panel.val r.me.val s.val))) ⦄

/-- **What a target hands in,** on the points G_s and X_s that the claims of the slots give. Nothing else changes. -/
def HandsIn : Prop := Words64 → ∀ r x (i : Usize) f c G X, r.plan.folds.val[i.val]? = some f → r.claims.val[i.val]? = some c →
  Sited r f.ring → SlotsOk r.plan f → Stands r.plan r.store x → r.plan.weighed.val ≤ r.done.val → r.done.val < cap →
  (∀ l k : Usize, l.val = r.done.val - r.plan.weighed.val → l.val < f.levels.val.length → k.val < f.by_slot.val.length →
    check.Claim.values_in c k r.plan f r.store l ⦃ Holds r.plan f.ring (2 * Check.blocks f l.val - 2) (G k.val) ⦄) →
  (∀ k : Usize, k.val < f.by_slot.val.length → Due r.plan f r.me.val r.done.val k.val →
    check.Claim.left_in c k ⦃ Holds r.plan f.ring 1 (X k.val) ⦄) →
  run.spread.Run.hand_slots r i ⦃ r' => r' = { r with store := r'.store } ∧
    Stands r.plan r'.store { x with handed := handIn r.plan f r.me.val r.done.val G X x.handed } ⦄

/-- **The term of Verdict.** With no link the tested points are those of the claims, with no weight, and blinded gives this sum. -/
def Blinds : Prop := Words64 → ∀ r f, Sited r f.ring → SlotsOk r.plan f →
  (∀ (i : Usize) c d, r.plan.folds.val[i.val]? = some f → r.claims.val[i.val]? = some c → r.link = none →
    check.Claim.tested c r.plan f r.store = .ok d → run.Run.weighed r i = .ok d) ∧
  ∀ x t d (rank : Usize) w, Stands r.plan r.store x → (∀ a ∈ f.by_slot.val, (x.points a.blinds.val).There ∧ (x.points a.common.val).There) →
    Holds r.plan f.ring (2 * f.by_slot.val.length) t d → rank.val < (allTargets r.plan).length →
    run.Run.blinded r f d rank w ⦃ p => IsPart f.ring 1 p (blinded r.plan f r.me.val x.points t rank.val) ⦄

/-- **The same on the claims of Statement/CheckSlots,** after the levels up to the last round. -/
def OnClaims : Prop := Words64 → ∀ r x (i : Usize) f c all, let P := r.plan; let l := r.done.val - P.weighed.val
  P.folds.val[i.val]? = some f → r.claims.val[i.val]? = some c → Sited r f.ring → SlotsOk P f → Check.Slots.SpreadOk P f → Stands P r.store x →
  P.weighed.val ≤ r.done.val → r.done.val < cap → Check.Slots.Holds P f (min l f.blocks.val.length) c all →
  ((∀ a ∈ f.by_slot.val, Check.GroupsThere P (Check.Slots.held P f a) x l) → run.spread.Run.hand_slots r i ⦃ r' =>
    r' = { r with store := r'.store } ∧ Stands P r'.store { x with handed := (handIn P f r.me.val r.done.val
      (fun k => all[k]?.elim .none (Check.values P f x l)) (fun k => all[k]?.elim .none (Check.left P x)) x.handed) } ⦄) ∧
  (f.blocks.val.length ≤ l → r.link = none → ∀ (rank : Usize) w, rank.val < (allTargets P).length → (∀ a ∈ f.by_slot.val,
    Check.OpenThere P (Check.Slots.ofSlot f a) x ∧ (x.points a.blinds.val).There ∧ (x.points a.common.val).There) →
    (do let d ← run.Run.weighed r i; run.Run.blinded r f d rank w) ⦃ p =>
      IsPart f.ring 1 p (blinded P f r.me.val x.points (Check.Slots.tested P f x all) rank.val) ⦄)

/-- **The division is exact.** The weight at slot 0 times the ratio is the weight at slot s. -/
def Divides : Prop := ∀ t U j s, Valid t → U < 2 ^ t.n.val → j < t.n.val → let a := weightsAt t U j 0; let b := ratio t U j s
  a.k * b.k = weightE t U j s ∧ a.q * b.q = weightQ U j s ∧ ∀ n, 1 ≤ n → a.l n * b.l n = weightZ t n U j s

/-- A target, a ring with two slots (K in the proof) and a memory with all blinds meet Sited and SlotsOk. The plan is written by hand, and the target
holds no claim. -/
def Met : Prop := Words64 → ∃ (r : run.Run) (f : Folds) (x : Mem), r.plan.folds.val[0]? = some f ∧ Sited r f.ring ∧ SlotsOk r.plan f ∧
  f.by_slot.val.length = 2 ∧ slotOf r.plan f 1 = 1 ∧ Due r.plan f r.me.val 2 1 ∧ Stands r.plan r.store x ∧
  ∀ a ∈ f.by_slot.val, (x.points a.blinds.val).There ∧ (x.points a.common.val).There

end Refine.SeedEngine.Batch.Slots
