import Pingo.Seeds.Statement.Responses

/-! # Pingo: the step Answer as a whole

Parts (d) and (e) of Lemma 6 of proofs/pingo.md and the stop at a key, joined in one game. In `realOn` an honest signer answers under a view with its
parts for all keepers and, if it is active, its response. An honest keeper takes its lock from the hash `lock` at its true key,
and anyone may call this hash at any key. `apart` is the same game with the locks at the true keys of honest keepers drawn
apart from the other values of the hash (`Split`). The simulator joins the two simulators of `Lock` and `Responses`. It sends
uniform parts and responses. It draws the key of an honest keeper only at the last honest answer under a view with `Δ = 0`.
It answers a call at a key that it has drawn with a lock from the simulator of responses, and each other call from a table
of its own (`Apart`, `Near`). A false check releases nothing (`Shut`).

**Model.** As in `Lock` and `Responses`. The program stands for the adversary and the rest of the game. It names a view once,
with a `View`. Masks of honest pairs are uniform.

**Premises.** Those of `Lock` and `Responses`. A call under `lock` on a view that has not been named is refused. The program names a
view at the call that gives it, and by fact P2 of the proof no honest signer ever holds a digest that a call held before
the call that gave it, so the program can answer such calls itself. Masks and locks have 80 bits for each coefficient. Game 6 of proofs/pingo.md makes the masks
of honest pairs and the locks of honest keepers uniform, at the price of `VectorMoment` for each, and
leaves all other values of the hash as they are. This step is not claimed here. The proof takes it after the stop at a key, so
it is not a step to `apart`, which has true keys and no stop, and in which a right guess reads a lock that no count covers.
The call `lock` returns the vector alone, and a program can draw the string of 80 bits given the vector.

**Not claimed.** That a view with `Δ = 0` shows nothing while an honest signer withholds its answer, and that a release shows the
sum of the values alone, are read off the simulator. -/
noncomputable section
namespace Pingo.Seeds.Answer
open Finset Function Classical Common

variable {V F Γ : Type} {T f : ℕ} [Field F] [AddCommGroup Γ] {π : Places T F}

/-- What a view fixes, beside the streams of honest groups: the crew, the points of the check value, and for each keeper
the pieces and pads whose seed has a corrupt holder. -/
structure View (π : Places T F) (f : ℕ) (Γ : Type) where
  crew : Responses.Crew T Γ
  few : #crew.corrupt ≤ f
  keepers_le : #crew.keepers ≤ f + 1
  check : Fin T → F
  delta : F
  shared : π.Shares univ f check delta
  key : Fin T → Sets T f → F
  blind : Fin T → Sets T f → F
  pad : Fin T → Fin T → Fin T → F

/-- The scene of a view toward the keeper `i`. -/
def View.scene (s : View π f Γ) (i : Fin T) : Lock.Scene π f :=
  ⟨s.crew.corrupt, s.few, i, s.check, s.delta, s.shared, s.key i, s.blind i, s.pad i⟩

/-- The calls: name a view, have signer `j` answer with the value `y` under its masks, or call the hash `lock` on a view, a
keeper and a key. -/
inductive Call (V : Type) (π : Places T F) (f : ℕ) (Γ : Type)
  | name (v : V) (s : View π f Γ)
  | answer (v : V) (j : Fin T) (y : Γ)
  | lock (v : V) (i : Fin T) (x : F)

/-- An answer holds one part for each keeper and a response, with zeros where a signer sends nothing. -/
def Call.Reply : Call V π f Γ → Type
  | .name .. => Unit
  | .answer .. => Option ((Fin T → F) × Γ)
  | .lock .. => Option Γ

/-- The answers of honest signers. -/
def Call.answers : Call V π f Γ → Bool
  | .answer .. => true
  | _ => false

/-- The calls under `lock`, apart from those by which a keeper makes its own lock. -/
def Call.locks : Call V π f Γ → Bool
  | .lock .. => true
  | _ => false

/-- The record of the protocol: each named view, and who has answered under it. -/
structure Record (V : Type) (π : Places T F) (f : ℕ) (Γ : Type) where
  view : V → Option (View π f Γ)
  sent : V → Finset (Fin T)

/-- The masks of pairs under each view. -/
abbrev Masks (V : Type) (T : ℕ) (Γ : Type) := V → Fin T → Fin T → Γ
/-- The hash `lock`, as a table. -/
abbrev Table (V : Type) (T : ℕ) (F Γ : Type) := V → Fin T → F → Γ

/-- The answer of the protocol to a call and the next record, on the streams `t`, the masks `m` and the function `L`. -/
def step (t : Lock.Cell (V × Fin T) T f → F) (m : Masks V T Γ) (L : Table V T F Γ) (r : Record V π f Γ) :
    (x : Call V π f Γ) → x.Reply × Record V π f Γ
  | .name v s => ((), if r.view v = none then { r with view := update r.view v (some s) } else r)
  | .answer v j y => (r.view v).elim (none, r) fun s =>
      if j ∉ s.crew.corrupt ∧ j ∉ r.sent v then
        (some (fun i => if i ∈ s.crew.keepers then (s.scene i).sends t (v, i) j else 0,
            if j ∈ s.crew.active then response s.crew.active s.crew.keepers (mixPairs s.crew.corrupt s.crew.mask (m v))
              (L v j ((s.scene j).secret t (v, j))) y j else 0),
          { r with sent := update r.sent v (insert j (r.sent v)) })
      else (none, r)
  | .lock v i x => ((r.view v).map fun _ => L v i x, r)

/-- **The protocol.** Pieces and pads of honest groups are read by `fe` from uniform strings, masks are uniform, and the hash `lock`
has the distribution `table`. -/
def realOn [Fintype V] [Fintype Γ] {B : Type} [Fintype B] [Nonempty B] (π : Places T F) (f : ℕ) (fe : B → F)
    (table : PMF (Table V T F Γ)) : Env (Call V π f Γ) Call.Reply where
  σ := ((Lock.Cell (V × Fin T) T f → F) × Masks V T Γ × Table V T F Γ) × Record V π f Γ
  start := (unif (Lock.Cell (V × Fin T) T f → B)).bind fun s => (unif (Masks V T Γ)).bind fun m =>
    table.map fun L => ((fe ∘ s, m, L), ⟨fun _ => none, fun _ => ∅⟩)
  answer x u := .pure ((step u.1.1 u.1.2.1 u.1.2.2 u.2 x).1, u.1, (step u.1.1 u.1.2.1 u.1.2.2 u.2 x).2)

/-- The table `G` with the locks `Λ` at the true keys of the honest keepers of named views. -/
def patched (t : Lock.Cell (V × Fin T) T f → F) (r : Record V π f Γ) (Λ : V → Fin T → Γ) (G : Table V T F Γ) : Table V T F Γ :=
  fun v i x => (r.view v).elim (G v i x) fun s =>
    if i ∈ s.crew.locked ∧ (s.scene i).secret t (v, i) = x then Λ v i else G v i x

/-- **The protocol with the locks drawn apart**, from `locks`, and all other values of the hash from `table`. -/
def apart [Fintype V] [Fintype Γ] {B : Type} [Fintype B] [Nonempty B] (π : Places T F) (f : ℕ) (fe : B → F)
    (locks : PMF (V → Fin T → Γ)) (table : PMF (Table V T F Γ)) : Env (Call V π f Γ) Call.Reply where
  σ := ((Lock.Cell (V × Fin T) T f → F) × Masks V T Γ × (V → Fin T → Γ) × Table V T F Γ) × Record V π f Γ
  start := (unif (Lock.Cell (V × Fin T) T f → B)).bind fun s => (unif (Masks V T Γ)).bind fun m => locks.bind fun Λ =>
    table.map fun G => ((fe ∘ s, m, Λ, G), ⟨fun _ => none, fun _ => ∅⟩)
  answer x u := .pure ((step u.1.1 u.1.2.1 (patched u.1.1 u.2 u.1.2.2.1 u.1.2.2.2) u.2 x).1, u.1,
    (step u.1.1 u.1.2.1 (patched u.1.1 u.2 u.1.2.2.1 u.1.2.2.2) u.2 x).2)

/-- Names the labels of a view for the keepers of a list. -/
def names (v : V) (s : View π f Γ) : List (Fin T) → Prog (Lock.Call (V × Fin T) π f) (fun _ => Option F) Unit
  | [] => .ret ()
  | i :: l => .ask (.name (v, i) (s.scene i)) fun _ => names v s l

/-- Asks for the parts of signer `j` toward the keepers of a list. -/
def parts (π : Places T F) (f : ℕ) (v : V) (j : Fin T) :
    List (Fin T) → Prog (Lock.Call (V × Fin T) π f) (fun _ => Option F) (Fin T → F)
  | [] => .ret 0
  | i :: l => .ask (.part (v, i) j) fun a => (parts π f v j l).bind fun g => .ret (update g i (a.getD 0))

/-- The record of the simulator: the books of the two simulators, and who has answered. -/
structure Book (V : Type) (T : ℕ) (F Γ : Type) where
  keys : Lock.Book (V × Fin T) T F
  locks : Responses.Book V T Γ
  sent : V → Finset (Fin T)

/-- The answer of the simulator, with the function `G` for calls at other keys than those drawn. -/
def simulate [Fintype F] [Fintype Γ] (G : Table V T F Γ) : (x : Call V π f Γ) → Book V T F Γ → PMF (x.Reply × Book V T F Γ)
  | .name v s, b =>
      if b.locks.crew v = none then
        (lawWith Lock.simulate (names v s s.crew.keepers.toList) b.keys).bind fun p =>
          (Responses.simulate (.name v s.crew) b.locks).map fun q => ((), ⟨p.2, q.2, b.sent⟩)
      else .pure ((), b)
  | .answer v j y, b => (b.locks.crew v).elim (.pure (none, b)) fun c =>
      if j ∉ c.corrupt ∧ j ∉ b.sent v then
        (lawWith Lock.simulate (parts π f v j c.keepers.toList) b.keys).bind fun p =>
          (Responses.simulate (.respond v j y) b.locks).map fun q =>
            (some (p.1, q.1.getD 0), ⟨p.2, q.2, update b.sent v (insert j (b.sent v))⟩)
      else .pure (none, b)
  | .lock v i x, b => (b.locks.crew v).elim (.pure (none, b)) fun c =>
      if i ∈ c.locked ∧ b.keys.keys (v, i) = some x then
        (Responses.simulate (.lock v i) b.locks).map fun q => (q.1, { b with locks := q.2 })
      else .pure (some (G v i x), b)

/-- **The simulator**, whose table has the distribution `table`. -/
def simulated [Fintype F] [Fintype Γ] (π : Places T F) (f : ℕ) (table : PMF (Table V T F Γ)) :
    Env (Call V π f Γ) Call.Reply where
  σ := Table V T F Γ × Book V T F Γ
  start := table.map fun G => (G, ⟨⟨fun _ => none, fun _ _ => none, fun _ => none⟩,
    ⟨fun _ => none, fun _ => ∅, 0, 0, fun _ _ => none⟩, fun _ => ∅⟩)
  answer x u := (simulate u.1 x u.2).map fun q => (q.1, u.1, q.2)

/-- **The locks may be drawn apart.** Let each value of the hash be read by `vec` from a uniform string of its own. Then each program
gets one distribution of results from the protocol and from the game in which the locks are read from further strings. -/
def Split : Prop := ∀ (V F Γ B S α : Type) (T f : ℕ) [Fintype V] [Field F] [Fintype F] [AddCommGroup Γ] [Fintype Γ]
  [Fintype B] [Nonempty B] [Fintype S] [Nonempty S] (π : Places T F) (fe : B → F) (vec : S → Γ)
  (A : Prog (Call V π f Γ) Call.Reply α),
  (realOn π f fe ((unif (Table V T F S)).map fun g v i x => vec (g v i x))).law A =
    (apart π f fe ((unif (V → Fin T → S)).map fun g v i => vec (g v i))
      ((unif (Table V T F S)).map fun g v i x => vec (g v i x))).law A

/-- **The step is simulated.** Let a piece be within `δ` of uniform, with no mass above `γ`, let `T ≥ 2 f + 1`, let the locks be
uniform and let the other values of the hash have any distribution. A program that asks for at most `n` answers and makes at
most `m` calls under `lock` gets results from the protocol and from the simulator within the distance `n (f + 1) δ + m γ`. -/
def Apart : Prop := ∀ (V F Γ B α : Type) (T f : ℕ) [Fintype V] [Field F] [Fintype F] [AddCommGroup Γ] [Fintype Γ]
  [Fintype B] [Nonempty B] (π : Places T F) (fe : B → F) (table : PMF (Table V T F Γ)) (δ γ : ℝ)
  (A : Prog (Call V π f Γ) Call.Reply α) (n m : ℕ),
  2 * f + 1 ≤ T → statDist (piece fe) (unif F) ≤ δ → (∀ x, (piece fe x).toReal ≤ γ) →
  Law.Calls Call.answers A n → Law.Calls Call.locks A m →
  statDist ((apart π f fe (unif _) table).law A) ((simulated π f table).law A) ≤ n * (f + 1) * δ + m * γ

/-- **At the prime of the check:** `19 · 2⁻²⁵⁵` for each field value sent, and `2⁻²⁵⁴` for each call under `lock`. -/
def ApartPrime : Prop := ∀ (V Γ α : Type) (T f : ℕ) [Fintype V] [AddCommGroup Γ] [Fintype Γ] (π : Places T (ZMod prime))
  (table : PMF (Table V T (ZMod prime) Γ)) (A : Prog (Call V π f Γ) Call.Reply α) (n m : ℕ), 2 * f + 1 ≤ T →
  Law.Calls Call.answers A n → Law.Calls Call.locks A m →
  statDist ((apart π f reduced (unif _) table).law A) ((simulated π f table).law A) ≤
    n * (f + 1) * (19 / 2 ^ 255) + m / 2 ^ 254

/-- **The two joined, for a hash with uniform values.** -/
def Near : Prop := ∀ (V F Γ B α : Type) (T f : ℕ) [Fintype V] [Field F] [Fintype F] [AddCommGroup Γ] [Fintype Γ]
  [Fintype B] [Nonempty B] (π : Places T F) (fe : B → F) (δ γ : ℝ) (A : Prog (Call V π f Γ) Call.Reply α) (n m : ℕ),
  2 * f + 1 ≤ T → statDist (piece fe) (unif F) ≤ δ → (∀ x, (piece fe x).toReal ≤ γ) →
  Law.Calls Call.answers A n → Law.Calls Call.locks A m →
  statDist ((realOn π f fe (unif _)).law A) ((simulated π f (unif _)).law A) ≤ n * (f + 1) * δ + m * γ

/-- Passes each call on, with the value zero in answers under views that were named with `Δ ≠ 0`. The state holds for each
named view whether its check fails. -/
def mute : (x : Call V π f Γ) → (V → Option Prop) → Prog (Call V π f Γ) Call.Reply (x.Reply × (V → Option Prop))
  | .name v s, z => .ask (.name v s) fun a => .ret (a, if z v = none then update z v (some (s.delta ≠ 0)) else z)
  | .answer v j y, z => .ask (.answer v j (if z v = some True then 0 else y)) fun a => .ret (a, z)
  | .lock v i x, z => .ask (.lock v i x) fun a => .ret (a, z)

/-- **A false check releases nothing.** If the values of all answers under views with `Δ ≠ 0` are replaced by zero, the results of
a program against the protocol with uniform locks move by at most twice the distance above. -/
def Shut : Prop := ∀ (V F Γ B α : Type) (T f : ℕ) [Fintype V] [Field F] [Fintype F] [AddCommGroup Γ] [Fintype Γ]
  [Fintype B] [Nonempty B] (π : Places T F) (fe : B → F) (table : PMF (Table V T F Γ)) (δ γ : ℝ)
  (A : Prog (Call V π f Γ) Call.Reply α) (n m : ℕ),
  2 * f + 1 ≤ T → statDist (piece fe) (unif F) ≤ δ → (∀ x, (piece fe x).toReal ≤ γ) →
  Law.Calls Call.answers A n → Law.Calls Call.locks A m →
  statDist ((apart π f fe (unif _) table).law A)
    ((apart π f fe (unif _) table).law (Prod.fst <$> A.serve mute fun _ => none)) ≤ 2 * (n * (f + 1) * δ + m * γ)

end Pingo.Seeds.Answer
