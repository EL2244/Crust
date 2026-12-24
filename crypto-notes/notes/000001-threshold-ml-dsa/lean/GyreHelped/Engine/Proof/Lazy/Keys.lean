import GyreHelped.Engine.Proof.Lazy.Trim
import GyreHelped.Engine.Proof.Lazy.Batch
import GyreHelped.Engine.Proof.Lazy.Moves
import GyreHelped.Engine.Proof.Key.Counts
import GyreHelped.Engine.Proof.Carry.Step.Local
/-! # Key generation reads its run's cell alone

A process of key generation, and every key that the game or the simulator reads from key generation, read the table only at the
near places of that run's dealing, at its holders' keys and at its helpers' blinds. What a helper keeps agrees up to the levels
above `M`, which no step reads. -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common Polynomial
variable {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type}

/-- Key generation on tapes that agree below `2^24`. -/
theorem keyOn_near {S : Type} [AddCommGroup S] [Module Fq S] (sl : Key.Slots L) (N M h : ℕ) (levels : List ℕ) (expandA : Rho → Mat)
    (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F : Key.Forms S N M L.ℓ sl.d) {a b c d a' b' c' d' : ℕ → S} (ha : ∀ u < 2 ^ 24, a u = a' u)
    (hb : ∀ u < 2 ^ 24, b u = b' u) (hc : ∀ u < 2 ^ 24, c u = c' u) (hd : ∀ u < 2 ^ 24, d u = d' u) :
    Key.plan sl N M h levels expandA pub F a b c d = Key.plan sl N M h levels expandA pub F a' b' c' d' := by
  have e1 := batch_near (Key.geo M h) pub Key.tapeLen Key.showLen ha hb fun hn =>
    Key.counts.2.1 pub a a' fun i hi => ha i (by omega)
  have e2 (base : Fin 256 → Fin sl.d → S) := batch_near (Key.geo M h) pub (N * 256 * sl.d) (N * 256 * sl.d) hc hd fun hn =>
    Key.counts.2.2.2 pub L sl N F.key base c c' fun i hi => hc i (by omega)
  have e3 : Key.rest sl N M h levels expandA pub F c d = Key.rest sl N M h levels expandA pub F c' d' := by
    funext o
    cases o with
    | none => rfl
    | some o => simp only [Key.rest, e2]
  rw [Key.plan, Key.plan, e1, e3]

namespace NearKey
variable {r : Run p} {ω ω' : Table p L} (h : NearKey r ω ω')
include h
theorem deal {κ : ℕ} {x : Proc p κ} (hx : x.run = r) : NearDeal x.run (.inr ()) ω ω' := hx ▸ h.streams
theorem tape {κ : ℕ} {x : Proc p κ} (hx : x.run = r) (V : List (Input κ)) (k : ℕ) :
    ∀ u < 2 ^ 24, (x.held ω (.inr ()) V k).1 u = (x.held ω' (.inr ()) V k).1 u :=
  fun _ hu => held_tape_near (h.deal hx).low V k (by omega)
theorem keyBatch1_near (x : Proc p 1) (hx : x.run = r) : keyBatch1 ω x = keyBatch1 ω' x := by
  funext j V
  exact batch_near (Key.geo p.M p.h) _ _ _ (h.tape hx V 1) (h.tape hx V 2) fun hn =>
    Key.counts.2.1 _ _ _ fun i hi => h.tape hx V 1 i (by omega)
theorem batch1Out_near (s : State p L) (j : Fin p.M) : batch1Out ω s j r = batch1Out ω' s j r := by
  unfold batch1Out
  exact Option.bind_congr fun x hx => by rw [h.keyBatch1_near x (keyProc_run hx)]
theorem planting_near (g : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (s : State p L) : planting g pk ω s r = planting g pk ω' s r := by
  funext V j v
  unfold planting
  simp only [h.batch1Out_near s]
variable (expandA : Rho → Mat) (sl : Key.Slots L) (hp : p.Ok) (hs : L.ℓ * sl.d ≤ 3124)
include hp hs
theorem keyPlan_near (x : Proc p 1) (hx : x.run = r) (V : List (Input 1)) :
    (x.keyPlan expandA sl ω V).map id trim = (x.keyPlan expandA sl ω' V).map id trim := by
  unfold Proc.keyPlan
  split
  · simp only [Plan.map]
    rw [Key.plan_trim sl _ _ _ _ (levels_le hp), Key.plan_trim sl _ _ _ _ (levels_le hp), h.forms_near sl hp hs x hx,
      keyOn_near sl _ _ _ _ _ _ _ (h.tape hx V 1) (h.tape hx V 2) (h.tape hx V 3) (h.tape hx V 4)]
  · rfl
theorem keyAt_near (x : Proc p 1) (hx : x.run = r) (V : List (Input 1)) :
    (x.keyAt expandA sl ω V).map id trim = (x.keyAt expandA sl ω' V).map id trim := by
  unfold Proc.keyAt
  rw [← Plan.run_map, ← Plan.run_map, h.keyPlan_near expandA sl hp hs x hx]
theorem helperKey_near (s : State p L) (j : Fin p.M) :
    (helperKey expandA sl ω s j r).map trim = (helperKey expandA sl ω' s j r).map trim := by
  unfold helperKey
  refine bind_map_congr fun x hx => ?_
  simp only [firstPass_map, h.keyAt_near expandA sl hp hs x (keyProc_run hx)]
theorem helperHeld_near (s : State p L) (j : Fin p.M) :
    (helperHeld expandA sl ω s j r).map trim = (helperHeld expandA sl ω' s j r).map trim := by
  unfold helperHeld
  refine bind_map_congr fun x hx => ?_
  simp only [lastOut_map, h.keyAt_near expandA sl hp hs x (keyProc_run hx)]
omit h hp hs in
/-- A reading that ignores the high levels is equal on values that agree up to them. -/
theorem map_of_trim {β : Type} {o o' : Option (KeyOut p L sl)} (e : o.map trim = o'.map trim) (f : KeyOut p L sl → β)
    (hf : ∀ y, f (trim y) = f y) : o.map f = o'.map f := by
  have : ∀ u : Option (KeyOut p L sl), u.map f = (u.map trim).map f := fun u => by cases u <;> simp [hf]
  rw [this o, this o', e]
theorem heldKey_near (s : State p L) {l : ℕ} (hl : l ≤ p.M) : heldKey expandA sl ω s r l = heldKey expandA sl ω' s r l := by
  funext i x
  unfold heldKey
  refine congrArg (through _ x) (funext fun b => ?_)
  rw [map_of_trim sl (h.helperHeld_near expandA sl hp hs s b) _ fun y => by simp only [Key.Held.trim, if_pos hl]]
theorem ownSecret_near (s : State p L) : ownSecret expandA sl ω s r = ownSecret expandA sl ω' s r := by
  unfold ownSecret
  simp only [h.batch1Out_near s]
  refine congrArg (Prod.mk _) (congrArg (through _ 0) (funext fun b => ?_))
  rw [map_of_trim sl (h.helperHeld_near expandA sl hp hs s b) _ fun y => rfl]
theorem holderKey_near (s : State p L) (i : Fin p.N) : holderKey expandA sl ω s i r = holderKey expandA sl ω' s i r := by
  have hc := heldCount_lt hp sl hs
  unfold holderKey
  dsimp only
  split_ifs
  · exact map_of_trim sl (h.helperKey_near expandA sl hp hs s _) _ fun y => rfl
  · rfl
  refine Option.bind_congr fun y _ => ?_
  have kept (a : Fin p.M) {β : Type} (f f' : Proc p 1 × KeyOut p L sl → β)
      (hf : ∀ x o o', x.run = r → trim o = trim o' → f (x, o) = f' (x, o')) :
      ((s.keyProc (.inl a) r).bind fun x => match x.keyAt expandA sl ω y.2.2.view with
        | .echo (.pass o) => some (x, o) | _ => none).map f =
      ((s.keyProc (.inl a) r).bind fun x => match x.keyAt expandA sl ω' y.2.2.view with
        | .echo (.pass o) => some (x, o) | _ => none).map f' := by
    refine bind_map_congr fun x hx => ?_
    have e := h.keyAt_near expandA sl hp hs x (keyProc_run hx) y.2.2.view
    generalize x.keyAt expandA sl ω y.2.2.view = c at e
    generalize x.keyAt expandA sl ω' y.2.2.view = c' at e
    cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at e <;> try rfl
    rename_i k k'
    cases k <;> cases k' <;> simp only [Plan.map, Plan.echo.injEq, reduceCtorEq, Plan.pass.injEq] at e <;> try rfl
    exact congrArg some (hf _ _ _ (keyProc_run hx) e)
  have e : ∀ (yv yv' mv mv' : Fin p.M → ℕ → Fq) (k k' : Option (Proc p 1 × KeyOut p L sl)),
      (∀ v < heldCount p.N sl.d, ∀ a, yv a v = yv' a v ∧ mv a v = mv' a v) →
      (k.map fun z => (z.2.rho, z.2.t)) = (k'.map fun z => (z.2.rho, z.2.t)) →
      (k.map fun z => (((fun v => Deal.holderShare yv mv v.val, fun i' c => sl.elt fun d =>
        Deal.holderShare yv mv (5 * 256 + (i'.val * 256 + c.val) * sl.d + d.val)) : Layer.KeyShare L p.N), z.2.rho, z.2.t)) =
      k'.map fun z => (((fun v => Deal.holderShare yv' mv' v.val, fun i' c => sl.elt fun d =>
        Deal.holderShare yv' mv' (5 * 256 + (i'.val * 256 + c.val) * sl.d + d.val)) : Layer.KeyShare L p.N), z.2.rho, z.2.t) := by
    intro yv yv' mv mv' k k' hv hk
    have hw : ∀ v < heldCount p.N sl.d, Deal.holderShare yv mv v = Deal.holderShare yv' mv' v := fun v h => by
      unfold Deal.holderShare
      exact sum_congr rfl fun a _ => by rw [(hv v h a).1, (hv v h a).2]
    have e1 : (fun v : Fin (5 * 256) => Deal.holderShare yv mv v.val) = fun v => Deal.holderShare yv' mv' v.val :=
      funext fun v => hw _ (by have := v.2; unfold heldCount; omega)
    have e2 : (fun (i' : Fin p.N) (c : Fin 256) => sl.elt fun d =>
        Deal.holderShare yv mv (5 * 256 + (i'.val * 256 + c.val) * sl.d + d.val)) = fun i' c => sl.elt fun d =>
          Deal.holderShare yv' mv' (5 * 256 + (i'.val * 256 + c.val) * sl.d + d.val) := by
      funext i' c
      congr 1
      funext d
      refine hw _ ?_
      have : (i'.val * 256 + c.val) * sl.d + d.val < p.N * 256 * sl.d := by nlinarith [i'.2, c.2, d.2]
      unfold heldCount
      omega
    rw [e1, e2]
    cases k <;> cases k' <;> simp_all
  refine e _ _ _ _ _ _ (fun v hv a => ⟨?_, ?_⟩) ?_
  · split_ifs
    · rfl
    · have := kept a (fun z => Deal.masked (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω) (heldValues z.2) v)
        (fun z => Deal.masked (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω') (heldValues z.2) v) fun x o o' hx ho => by
          rw [← heldValues_trim (m := p.M) o, ← heldValues_trim (m := p.M) o', show o.trim p.M = o'.trim p.M from ho]
          exact Deal.masked_congr fun j => (h.mask_near x hx j (by omega)).1
      revert this
      generalize (s.keyProc (.inl a) r).bind _ = k
      generalize (s.keyProc (.inl a) r).bind _ = k'
      cases k <;> cases k' <;> simp
  · split_ifs
    · rfl
    · have := kept a (fun z => Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω) i
          (Deal.maskSent (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω) (heldCount p.N sl.d) i) v)
        (fun z => Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω') i
          (Deal.maskSent (Deal.maskSeeds p.N p.T a.val) (z.1.maskStreams ω') (heldCount p.N sl.d) i) v) fun x o o' hx _ => by
          dsimp only
          rw [h.maskSent_near sl hp hs x hx]
          exact Deal.maskTaken_congr (h.mask_near x hx i (by omega)).1 (h.mask_near x hx i (by omega)).2
      revert this
      generalize (s.keyProc (.inl a) r).bind _ = k
      generalize (s.keyProc (.inl a) r).bind _ = k'
      cases k <;> cases k' <;> simp
  · exact bind_map_congr fun a _ => kept a _ _ fun x o o' _ ho =>
      Prod.ext (congrArg Key.Held.rho ho :) (congrArg Key.Held.t ho :)
/-- **A move of a process of key generation** reads its run's cell alone, and the planting in its run. -/
theorem procStep_key_near {plant plant' : Plant p L} (mv : Move p L) {n : ℕ} {s : State p L} {x : Proc p 1}
    (hx : s.keys[n]? = some x) (hr : x.run = r) (few : Few x) (hpl : ∀ s₀, plant s₀ r = plant' s₀ r) :
    procStep (Q := Q) (R := R) expandA sl plant ω mv (.inr n) s = procStep expandA sl plant' ω' mv (.inr n) s := by
  cases hq : x.party with
  | inl j =>
    have e0 := h.keyAt_near expandA sl hp hs x hr x.view
    have fit := fit_keyPlan expandA sl ω' x x.view
    have e1 : keyPre sl mv (x.keyAt expandA sl ω x.view) x j s = keyPre sl mv (x.keyAt expandA sl ω' x.view) x j s := by
      rw [← keyPre_map trim, e0, keyPre_map]
    have e2 : keyLast sl ω mv (x.keyAt expandA sl ω x.view) x = keyLast sl ω' mv (x.keyAt expandA sl ω' x.view) x := by
      rw [← keyLast_trim, e0, keyLast_trim]
      unfold keyLast
      rw [h.toHolders_near sl hp hs x hr]
    have e3 (s₀) : plant s₀ x.run = plant' s₀ x.run := hr ▸ hpl s₀
    rw [procStep_key expandA sl plant ω mv hx hq, procStep_key expandA sl plant' ω' mv hx hq, e1, e2, e3,
      ← stepPlan_map trim, e0, stepPlan_map]
    refine congrArg _ (stepPlan_reads _ _ _ _ _ _ (fun v k hc i hi => ?_) fun a b k hc nm => ?_)
    · have := fit.shows hc
      exact held_covers_near (h.deal hr).low few _ _ (by omega)
    · obtain ⟨ha, hb⟩ := fit.deals hc
      unfold keySent
      dsimp only
      rw [h.formsSent_near sl hp hs { x with dealNamed := x.dealNamed ++ [nm] } hr]
      split
      · rfl
      · exact congrArg (List.map · _) (sent_near (h.deal hr).low 1 _ _ ha hb j)
  | inr i =>
    have e : ∀ nm, formsSent sl ω { x with dealNamed := nm } = formsSent sl ω' { x with dealNamed := nm } :=
      fun nm => h.formsSent_near sl hp hs _ hr
    unfold procStep
    simp only [hx]
    split
    · rename_i j hj; cases hq.symm.trans hj
    · simp only [e]
end NearKey

/-- **What the simulator reads of a run's key generation** is the same on two tables that agree on the run's cell. -/
theorem keyFacts {expandA : Rho → Mat} {sl : Key.Slots L} {r : Run p} {ω ω' : Table p L} (hp : p.Ok) (hs : L.ℓ * sl.d ≤ 3124)
    (h : NearKey r ω ω') : KeyFacts expandA sl r ω ω' where
  key := h.key
  plant := h.planting_near
  helper s j := NearKey.map_of_trim sl (h.helperKey_near expandA sl hp hs s j) _ fun y => by
    refine Prod.ext rfl (Prod.ext rfl (funext fun l => ?_))
    simp only [seen, Key.Held.trim]
    split <;> rfl
  held s _ hl := h.heldKey_near expandA sl hp hs s hl
  secret := h.ownSecret_near expandA sl hp hs
  holder := h.holderKey_near expandA sl hp hs
  step _ _ _ _ mv _ _ _ hx hr few hpl := h.procStep_key_near expandA sl hp hs mv hx hr few hpl
end GyreHelped.Engine.Lazy
