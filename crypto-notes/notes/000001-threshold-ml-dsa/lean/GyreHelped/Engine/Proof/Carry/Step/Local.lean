import GyreHelped.Engine.Proof.Carry.KeyTheta
import GyreHelped.Engine.Proof.Carry.SignTheta
import GyreHelped.Engine.Proof.Carry.Step.Frame
/-! # What a process reads of the table, dealing by dealing

A process of a signing batch reads the table only at the streams of its batch's dealing (`BatchAgree`), and it reads no planting.
A process of key generation, and every key that the game or the simulator reads from key generation, read the table only at that
run's dealing of key generation, its holders' keys and its helpers' blinds (`KeyAgree`). -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type}

/-! ## One dealing -/

section Dealing
variable {κ : ℕ} {ω ω' : Table p L} {r : Run p} {d : Dealing p}
theorem streams_of_slots (h : ∀ (k : Fin 8) (a b : Role p) (y : Fin p.len), ω.1 (r, d, k, a, b, y) = ω'.1 (r, d, k, a, b, y)) :
    ω.streams r d = ω'.streams r d := by
  funext k a b x
  unfold Table.streams
  split
  · exact h _ _ _ _
  · rfl
variable (h : ω.streams r d = ω'.streams r d) (x : Proc p κ) (hx : x.run = r)
include h hx
theorem stream_of_streams : x.stream ω d = x.stream ω' d := by
  funext k a b
  unfold Proc.stream
  rw [hx, h]
theorem procStreams_of_streams : x.streams ω d = x.streams ω' d := by
  funext k i j
  unfold Proc.streams
  rw [stream_of_streams h x hx]
theorem held_of_streams : x.held ω d = x.held ω' d := by
  funext V k
  unfold Proc.held
  rw [procStreams_of_streams h x hx]
end Dealing

/-! ## A signing batch -/

namespace BatchAgree
variable {ω ω' : Table p L} {x : Proc p p.κ} {ns : Fin p.M → Nonce p} (h : BatchAgree ⟨x.run, x.task, ns⟩ ω ω')
include h
theorem streams_eq : ω.streams x.run (.inl (x.task, ns)) = ω'.streams x.run (.inl (x.task, ns)) := streams_of_slots h.streams
theorem held_eq : x.held ω (.inl (x.task, ns)) = x.held ω' (.inl (x.task, ns)) := held_of_streams h.streams_eq x rfl
variable (expandA : Rho → Mat) (hn : x.nonces = some ns)
include hn
theorem signPlan_eq : x.signPlan expandA ω = x.signPlan expandA ω' := by
  funext V
  unfold Proc.signPlan
  split
  · rename_i j ns' _ h2
    obtain rfl := Option.some.inj (hn.symm.trans h2)
    rw [h.held_eq]
  · rfl
theorem signAt_eq : x.signAt expandA ω = x.signAt expandA ω' := by
  funext V
  unfold Proc.signAt
  rw [h.signPlan_eq expandA hn]
/-- **A move of a batch process** reads the streams of its batch's dealing alone, and no planting. -/
theorem procStep_eq (sl : Key.Slots L) (plant plant' : Plant p L) (mv : Move p L) {n : ℕ} {s : State p L}
    (hx : s.batches[n]? = some x) :
    procStep (Q := Q) (R := R) expandA sl plant ω mv (.inl n) s = procStep expandA sl plant' ω' mv (.inl n) s := by
  have e : ∀ nm, Proc.streams ω { x with dealNamed := x.dealNamed ++ [nm] } (.inl (x.task, ns)) =
      Proc.streams ω' { x with dealNamed := x.dealNamed ++ [nm] } (.inl (x.task, ns)) :=
    fun nm => procStreams_of_streams h.streams_eq _ rfl
  unfold procStep
  simp only [hx]
  split
  · rename_i j ns' _ h2
    obtain rfl := Option.some.inj (hn.symm.trans h2)
    simp only [e, h.held_eq, h.signAt_eq expandA hn]
  · rfl
end BatchAgree
/-- A batch process that has joined no list of nonces does nothing, on any table. -/
theorem procStep_unjoined (expandA : Rho → Mat) (sl : Key.Slots L) (plant : Plant p L) (ω : Table p L) (mv : Move p L) {n : ℕ}
    {s : State p L} {x : Proc p p.κ} (hx : s.batches[n]? = some x) (hn : x.nonces = none) :
    procStep (Q := Q) (R := R) expandA sl plant ω mv (.inl n) s = pure ([], s) := by
  unfold procStep
  simp only [hx]
  split
  · rename_i j ns _ h2; cases hn.symm.trans h2
  · rfl

/-! ## Key generation -/

theorem bind_map_congr {α β γ : Type} {o : Option α} {f f' : α → Option β} {g g' : β → γ}
    (h : ∀ a, o = some a → (f a).map g = (f' a).map g') : (o.bind f).map g = (o.bind f').map g' := by
  cases o with
  | none => rfl
  | some a => exact h a rfl

namespace KeyAgree
variable {r : Run p} {ω ω' : Table p L} (h : KeyAgree r ω ω')
include h
theorem streams_eq : ω.streams r (.inr ()) = ω'.streams r (.inr ()) := streams_of_slots h.streams
theorem key_eq : ω.key r = ω'.key r := by funext i e; exact h.keys i e
theorem blind_eq : ω.blind r = ω'.blind r := by funext a e; exact h.blinds a e
theorem stream_eq {κ : ℕ} (x : Proc p κ) (hx : x.run = r) : x.stream ω (.inr ()) = x.stream ω' (.inr ()) :=
  stream_of_streams h.streams_eq x hx
theorem procStreams_eq {κ : ℕ} (x : Proc p κ) (hx : x.run = r) : x.streams ω (.inr ()) = x.streams ω' (.inr ()) :=
  procStreams_of_streams h.streams_eq x hx
theorem held_eq {κ : ℕ} (x : Proc p κ) (hx : x.run = r) : x.held ω (.inr ()) = x.held ω' (.inr ()) :=
  held_of_streams h.streams_eq x hx
theorem maskStreams_eq (x : Proc p 1) (hx : x.run = r) : x.maskStreams ω = x.maskStreams ω' := by
  unfold Proc.maskStreams
  rw [h.stream_eq x hx]
theorem keyBatch1_eq (x : Proc p 1) (hx : x.run = r) : keyBatch1 ω x = keyBatch1 ω' x := by
  funext j V
  unfold keyBatch1
  rw [h.held_eq x hx]
theorem batch1Out_eq (s : State p L) (j : Fin p.M) : batch1Out ω s j r = batch1Out ω' s j r := by
  unfold batch1Out
  exact Option.bind_congr fun x hx => by rw [h.keyBatch1_eq x (keyProc_run hx)]
/-- The planting in run `r` reads that run's key generation alone. -/
theorem planting_eq (g : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) (s : State p L) : planting g pk ω s r = planting g pk ω' s r := by
  funext V j v
  unfold planting
  simp only [h.batch1Out_eq s]
variable (expandA : Rho → Mat) (sl : Key.Slots L)
theorem keyOf_eq (s : State p L) : keyOf expandA ω s r = keyOf expandA ω' s r := by
  unfold keyOf
  simp only [h.batch1Out_eq s]
theorem dealtValues_eq : dealtValues sl ω r = dealtValues sl ω' r := by
  funext a
  unfold dealtValues keyValues
  rw [h.key_eq, h.blind_eq]
theorem forms_eq (x : Proc p 1) (hx : x.run = r) : x.forms sl ω = x.forms sl ω' := by
  funext V
  unfold Proc.forms
  rw [h.stream_eq x hx, hx, h.dealtValues_eq sl]
theorem formsSent_eq (x : Proc p 1) (hx : x.run = r) : formsSent sl ω x = formsSent sl ω' x := by
  funext b
  unfold formsSent
  rw [h.stream_eq x hx, hx, h.dealtValues_eq sl]
theorem toHolders_eq (x : Proc p 1) (hx : x.run = r) : x.toHolders sl ω = x.toHolders sl ω' := by
  funext o
  unfold Proc.toHolders
  rw [h.maskStreams_eq x hx]
theorem keyPlan_eq (x : Proc p 1) (hx : x.run = r) : x.keyPlan expandA sl ω = x.keyPlan expandA sl ω' := by
  funext V
  unfold Proc.keyPlan
  rw [h.forms_eq sl x hx, h.held_eq x hx]
theorem keyAt_eq (x : Proc p 1) (hx : x.run = r) : x.keyAt expandA sl ω = x.keyAt expandA sl ω' := by
  funext V
  unfold Proc.keyAt
  rw [h.keyPlan_eq expandA sl x hx]
theorem helperKey_eq (s : State p L) (j : Fin p.M) : helperKey expandA sl ω s j r = helperKey expandA sl ω' s j r := by
  unfold helperKey
  exact Option.bind_congr fun x hx => by rw [h.keyAt_eq expandA sl x (keyProc_run hx)]
theorem helperHeld_eq (s : State p L) (j : Fin p.M) : helperHeld expandA sl ω s j r = helperHeld expandA sl ω' s j r := by
  unfold helperHeld
  exact Option.bind_congr fun x hx => by rw [h.keyAt_eq expandA sl x (keyProc_run hx)]
theorem heldKey_eq (s : State p L) : heldKey expandA sl ω s r = heldKey expandA sl ω' s r := by
  funext l i x
  unfold heldKey
  simp only [h.helperHeld_eq expandA sl s]
theorem ownSecret_eq (s : State p L) : ownSecret expandA sl ω s r = ownSecret expandA sl ω' s r := by
  unfold ownSecret
  simp only [h.helperHeld_eq expandA sl s, h.batch1Out_eq s]
theorem holderKey_eq (s : State p L) (i : Fin p.N) : holderKey expandA sl ω s i r = holderKey expandA sl ω' s i r := by
  unfold holderKey
  dsimp only
  split_ifs
  · rw [h.helperKey_eq expandA sl s]
  · rfl
  refine Option.bind_congr fun y _ => ?_
  have e : ∀ (yv yv' mv mv' : Fin p.M → ℕ → Fq) (k k' : Option (Proc p 1 × KeyOut p L sl)), yv = yv' → mv = mv' → k = k' →
      (k.map fun z => (((fun v => Deal.holderShare yv mv v.val, fun i' c => sl.elt fun d =>
        Deal.holderShare yv mv (5 * 256 + (i'.val * 256 + c.val) * sl.d + d.val)) : Layer.KeyShare L p.N), z.2.rho, z.2.t)) =
      k'.map fun z => (((fun v => Deal.holderShare yv' mv' v.val, fun i' c => sl.elt fun d =>
        Deal.holderShare yv' mv' (5 * 256 + (i'.val * 256 + c.val) * sl.d + d.val)) : Layer.KeyShare L p.N), z.2.rho, z.2.t) := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  refine e _ _ _ _ _ _ (funext fun a => ?_) (funext fun a => ?_) (Option.bind_congr fun a _ => Option.bind_congr fun x hx => ?_)
  · split_ifs
    · rfl
    · refine congrArg (Option.getD · 0) (bind_map_congr fun x hx => ?_)
      rw [h.keyAt_eq expandA sl x (keyProc_run hx)]
      generalize x.keyAt expandA sl ω' y.2.2.view = c
      split <;> simp only [Option.map_some, Option.map_none, h.maskStreams_eq x (keyProc_run hx)]
  · split_ifs
    · rfl
    · refine congrArg (Option.getD · 0) (bind_map_congr fun x hx => ?_)
      rw [h.keyAt_eq expandA sl x (keyProc_run hx)]
      generalize x.keyAt expandA sl ω' y.2.2.view = c
      split <;> simp only [Option.map_some, Option.map_none, h.maskStreams_eq x (keyProc_run hx)]
  · rw [h.keyAt_eq expandA sl x (keyProc_run hx)]
/-- **A move of a process of key generation** reads its run's key generation alone, and the planting in its run at the state before
the step of its plan (`keyPre`: the run counts there once the helper sends a sealed list). -/
theorem procStep_eq' {plant plant' : Plant p L} (mv : Move p L) {n : ℕ} {s : State p L} {x : Proc p 1}
    (hx : s.keys[n]? = some x) (hr : x.run = r)
    (hpl : ∀ j, x.party = .inl j → plant (keyPre sl mv (x.keyAt expandA sl ω' x.view) x j s) r =
      plant' (keyPre sl mv (x.keyAt expandA sl ω' x.view) x j s) r) :
    procStep (Q := Q) (R := R) expandA sl plant ω mv (.inr n) s = procStep expandA sl plant' ω' mv (.inr n) s := by
  cases hp : x.party with
  | inl j =>
    have e1 : ∀ c, keyLast sl ω mv c x = keyLast sl ω' mv c x := fun c => by
      unfold keyLast
      rw [h.toHolders_eq sl x hr]
    have e2 : keySent sl ω x j = keySent sl ω' x j := by
      funext k nm cnt
      unfold keySent
      dsimp only
      rw [h.formsSent_eq sl { x with dealNamed := x.dealNamed ++ [nm] } hr,
        h.procStreams_eq { x with dealNamed := x.dealNamed ++ [nm] } hr]
    have e3 := hpl j hp
    rw [← hr] at e3
    rw [procStep_key expandA sl plant ω mv hx hp, procStep_key expandA sl plant' ω' mv hx hp, e1, e2,
      h.keyAt_eq expandA sl x hr, h.held_eq x hr, e3]
  | inr i =>
    have e : ∀ nm, formsSent sl ω { x with dealNamed := nm } = formsSent sl ω' { x with dealNamed := nm } :=
      fun nm => h.formsSent_eq sl _ hr
    unfold procStep
    simp only [hx]
    split
    · rename_i j hj; cases hp.symm.trans hj
    · simp only [e]
/-- The same, for plantings that agree in the run at every state (as `planting` does on two such tables, `planting_eq`). -/
theorem procStep_eq {plant plant' : Plant p L} (mv : Move p L) {n : ℕ} {s : State p L} {x : Proc p 1}
    (hx : s.keys[n]? = some x) (hr : x.run = r) (hpl : ∀ s₀, plant s₀ r = plant' s₀ r) :
    procStep (Q := Q) (R := R) expandA sl plant ω mv (.inr n) s = procStep expandA sl plant' ω' mv (.inr n) s :=
  h.procStep_eq' expandA sl mv hx hr fun _ _ => hpl _
end KeyAgree

/-- Agreement at a run's places is agreement at its key generation and at each of its batches. -/
theorem Table.Agree.keyAgree {r : Run p} {ω ω' : Table p L} (h : Table.Agree r ω ω') : KeyAgree r ω ω' :=
  ⟨h.streams _, h.keys, h.blinds⟩
theorem Table.Agree.batchAgree {rid : Rid p} {ω ω' : Table p L} (h : Table.Agree rid.run ω ω') : BatchAgree rid ω ω' :=
  ⟨h.streams _⟩
end GyreHelped.Engine
