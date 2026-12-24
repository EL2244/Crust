import Pingo.Seeds.Statement.Lock

/-! # Pingo: responses under masks and locks

In the step Answer an active signer sends its response under one mask for each other active signer, and a keeper adds its lock.
**Lemma 6 (e)** is stated as two environments. In `real` honest signers send their responses. In `simulated` each response is
uniform. Once all honest active signers have answered under a view, the locks of honest keepers may be shown. The
simulator shows uniform locks, apart from the last one, which it sets from the sum of the honest values. It reads the
values through this sum alone.

**Model.** `V` holds the views and `Γ` the vectors modulo `q` (any finite abelian group). The program stands for the adversary and
the rest of the game, with all nonces and shares, so it chooses each value `y + c · share` itself. It names a view once, with
a `Crew`: the active signers, the corrupt places, the keepers and the masks of pairs with a cheater.

**Premises.** Masks of honest pairs and locks of honest keepers are uniform and independent, as in the lemma of `proofs/pingo.md`. In the
protocol each coefficient is 80 bits reduced modulo `q`, which that file prices by a Rényi divergence (`VectorMoment`) and not by a
distance. One keeper is honest, since there are `f + 1` of them. A signer answers once under a view (Lemma 6 (a)). The call `lock`
reads no check value and no idle signer, so it gives more than a release does. The file on the whole step ties the locks to the keys. Corruption is static and calls are classical, as in the file on keys. -/
noncomputable section
namespace Pingo.Seeds
open Finset Function Classical Common

/-- What the active signer `i` sends for the value `y`: the masks of its pairs in `A`, and its lock if it is a keeper. -/
def response {T : ℕ} {Γ : Type} [AddCommGroup Γ] (A keepers : Finset (Fin T)) (mask : Fin T → Fin T → Γ) (lock y : Γ)
    (i : Fin T) : Γ := y + pads A mask i + if i ∈ keepers then lock else 0

namespace Responses
variable {V Γ : Type} {T : ℕ} [AddCommGroup Γ]

/-- What a view fixes, beside the streams of honest pairs and the locks. -/
structure Crew (T : ℕ) (Γ : Type) where
  active : Finset (Fin T)
  corrupt : Finset (Fin T)
  keepers : Finset (Fin T)
  keepers_active : keepers ⊆ active
  one_honest : (keepers \ corrupt).Nonempty
  /-- Masks, read at pairs with a cheater only. -/
  mask : Fin T → Fin T → Γ

/-- The honest active signers. -/
def Crew.honest (c : Crew T Γ) : Finset (Fin T) := c.active \ c.corrupt
/-- The honest keepers. -/
def Crew.locked (c : Crew T Γ) : Finset (Fin T) := c.keepers \ c.corrupt
/-- The known masks: those of the honest active signers with the cheaters. -/
def Crew.term (c : Crew T Γ) : Γ := ∑ i ∈ c.honest, pads (c.active ∩ c.corrupt) c.mask i

/-- The calls: name a view, have signer `i` respond with the value `y`, or show the lock of the keeper `i`. -/
inductive Call (V : Type) (T : ℕ) (Γ : Type)
  | name (v : V) (c : Crew T Γ)
  | respond (v : V) (i : Fin T) (y : Γ)
  | lock (v : V) (i : Fin T)

/-- For each view, a mask for each pair and a lock for each signer. -/
abbrev Tape (V : Type) (T : ℕ) (Γ : Type) := (V → Fin T → Fin T → Γ) × (V → Fin T → Γ)

/-- The record of the protocol: the crew of each named view, and who has responded under it. -/
structure Record (V : Type) (T : ℕ) (Γ : Type) where
  crew : V → Option (Crew T Γ)
  sent : V → Finset (Fin T)

/-- The answer of the protocol to a call and the next record, on the masks and locks `t`. -/
def step (t : Tape V T Γ) (r : Record V T Γ) : Call V T Γ → Option Γ × Record V T Γ
  | .name v c => (none, if r.crew v = none then { r with crew := update r.crew v (some c) } else r)
  | .respond v i y => (r.crew v).elim (none, r) fun c =>
      if i ∈ c.honest ∧ i ∉ r.sent v then
        (some (response c.active c.keepers (mixPairs c.corrupt c.mask (t.1 v)) (t.2 v i) y i),
          { r with sent := update r.sent v (insert i (r.sent v)) })
      else (none, r)
  | .lock v i => ((r.crew v).bind fun c => if i ∈ c.locked ∧ c.honest ⊆ r.sent v then some (t.2 v i) else none, r)

/-- **The protocol**, with uniform masks and locks. -/
def real (V : Type) (T : ℕ) (Γ : Type) [Fintype V] [AddCommGroup Γ] [Fintype Γ] : Env (Call V T Γ) fun _ => Option Γ where
  σ := Tape V T Γ × Record V T Γ
  start := (unif (Tape V T Γ)).map fun t => (t, ⟨fun _ => none, fun _ => ∅⟩)
  answer x u := .pure ((step u.1 u.2 x).1, u.1, (step u.1 u.2 x).2)

/-- The record of the simulator. -/
structure Book (V : Type) (T : ℕ) (Γ : Type) where
  crew : V → Option (Crew T Γ)
  sent : V → Finset (Fin T)
  /-- The sum of the responses so far. -/
  responses : V → Γ
  /-- The sum of the values so far. -/
  values : V → Γ
  locks : V → Fin T → Option Γ

/-- The book after the lock `a` of the keeper `i` is shown. -/
def Book.shown (b : Book V T Γ) (v : V) (i : Fin T) (a : Γ) : Book V T Γ :=
  { b with locks := update b.locks v (update (b.locks v) i (some a)) }

/-- The last lock: the responses less the known masks, the values and the other locks. -/
def Book.last (b : Book V T Γ) (v : V) (c : Crew T Γ) : Γ :=
  b.responses v - c.term - b.values v - ∑ l, (b.locks v l).getD 0

/-- The answer of the simulator. -/
def simulate [Fintype Γ] : Call V T Γ → Book V T Γ → PMF (Option Γ × Book V T Γ)
  | .name v c, b => .pure (none, if b.crew v = none then { b with crew := update b.crew v (some c) } else b)
  | .respond v i y, b => (b.crew v).elim (.pure (none, b)) fun c =>
      if i ∈ c.honest ∧ i ∉ b.sent v then
        (unif Γ).map fun a => (some a, { b with
          sent := update b.sent v (insert i (b.sent v))
          responses := update b.responses v (b.responses v + a)
          values := update b.values v (b.values v + y) })
      else .pure (none, b)
  | .lock v i, b => (b.crew v).elim (.pure (none, b)) fun c =>
      if i ∈ c.locked ∧ c.honest ⊆ b.sent v then
        ((b.locks v i).elim (if ∀ l ∈ c.locked, l ≠ i → b.locks v l ≠ none then .pure (b.last v c) else unif Γ) .pure).map
          fun a => (some a, b.shown v i a)
      else .pure (none, b)

/-- **The simulator.** -/
def simulated (V : Type) (T : ℕ) (Γ : Type) [AddCommGroup Γ] [Fintype Γ] : Env (Call V T Γ) fun _ => Option Γ where
  σ := Book V T Γ
  start := .pure ⟨fun _ => none, fun _ => ∅, 0, 0, fun _ _ => none⟩
  answer := simulate

/-- **Lemma 6 (e).** Every program that chooses views, signers and values after all that it has seen gets one distribution of
results from the protocol and from the simulator. -/
def Exact : Prop := ∀ (V Γ α : Type) (T : ℕ) [Fintype V] [AddCommGroup Γ] [Fintype Γ]
  (A : Prog (Call V T Γ) (fun _ => Option Γ) α), (real V T Γ).law A = (simulated V T Γ).law A
end Responses

end Pingo.Seeds
