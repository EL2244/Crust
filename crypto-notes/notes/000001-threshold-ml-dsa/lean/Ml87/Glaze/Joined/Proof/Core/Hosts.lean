import Ml87.Glaze.Joined.Statement.Core
import Ml87.Glaze.Centred.JointTest.Proof.Steering
-- A copy of `Glaze.Joined.Proof.Core.Hosts` at the constants of ML-DSA-87.
/-! # One block as a unit, under a fixed function in place of the hash on commitment hashes -/
noncomputable section
namespace Glaze.Game.Joined.Test
open Common Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable (T : Test) (κ : T.Known) (k : Key) (ball : Dig → Out)

/-- The 1,024 challenges under the fixed function. -/
def chals (y : Fin 1024 → Out) : Fin 1024 → Chal := fun j => sampleInBall (ball (seedOf (y j)))
/-- The pick, with its commitment hash. -/
def picked (A : T.Team) (p : Public) (x : Pad 11) (y : Fin 1024 → Out) : Option (Dig × Chal) :=
  ((T.rules A).pick p x (chals ball y)).map fun j => (seedOf (y j), chals ball y j)
/-- The values that a steered attempt writes over the hash. -/
def writes (A : T.Team) (p : Public) (msg : Bytes) (x : Pad 11) (y : Fin 1024 → Out) : Writes := [(msg, List.ofFn fun j => ((T.rules A).high p x j, y j))]
/-- The nonces of a release, and its mark. -/
abbrev Aside := (T.Member → Pair) × Prop
/-- A reply with the values written, and the same with what a release shows aside. -/
abbrev Shows (α : Type) := α × Writes
abbrev Full (α : Type) := Shows α × T.Aside
variable {T} in
abbrev Act.Full (x : T.Act) := T.Full (Option x.Ans)
/-- The values `f` on the attempts of a block, and `d` beyond them. -/
def pad {σ : Type} {K : ℕ} (d : σ) (f : Fin K → σ) (n : ℕ) : σ := if h : n < K then f ⟨n, h⟩ else d
/-- A block with the states of its attempts. -/
abbrev Blk (σ : Type) := T.Head × (ℕ → σ)
variable {T} in
/-- The head after a call. -/
def Head.after (p : T.Head) (x : T.Act) : T.Head := { p with released := p.released ∨ x.isRelease }
/-- A unit: no state before `start`, and then the allowed calls. It does not read the number of the block. -/
def unit {σ : Type} {F : Type → Type} (pub : Public) (shot : σ → T.Shot) (bare : {α : Type} → α → F α) (start : T.Team → T.Entries → PMF (T.Toss × (ℕ → σ)))
    (run : T.Head → ℕ → (x : T.Act) → σ → PMF (F (Option x.Ans) × σ)) : (x : T.Call) → Option (T.Blk σ) → PMF (F x.Reply × Option (T.Blk σ))
  | .key, s => pure (bare pub, s)
  | .start _ A e, none => (start A e).map fun r => (bare (some r.1), some (⟨A, e, r.1, False⟩, r.2))
  | .start .., some z => pure (bare none, some z)
  | .act .., none => pure (bare none, none)
  | .act _ n x, some z => if n < T.size z.1.team ∧ z.1.Allows n (shot (z.2 n)) x then
      (run z.1 n x (z.2 n)).map fun r => (r.1, some (z.1.after x, update z.2 n r.2)) else pure (bare none, some z)
def bareShows {α : Type} (r : α) : Shows α := (r, [])
def bareFull {α : Type} (r : α) : T.Full α := ((r, []), 0, False)
variable {T} in
/-- What a release shows aside, for the mark `mk`. -/
def Slot.aside (A : T.Team) (mk : T.Slot → Prop) (z : T.Slot) : T.Aside := (fun j => if j ∈ T.crew A then (z.drawn j).elim 0 (·.2.2) else 0, mk z)

/-- One allowed call in the game on fresh values. -/
def realStep (A : T.Team) (mk : T.Slot → Prop) : (x : T.Act) → T.Slot → PMF (x.Full × T.Slot)
  | .draw i tw, z => (T.draw κ k A i tw).map fun d => (T.bareFull (some (image k.1.2 d.2)), z.opened k.1.2 i tw d)
  | .last i tw msg shift, z => (T.draw κ k A i tw).bind fun d => (Common.unif (Fin 1024 → Out)).map fun y =>
      let x := cells (image k.1.2 d.2) + shift
      (((some (image k.1.2 d.2), T.writes A k.pub msg x y), 0, False), { z.opened k.1.2 i tw d with
        closed := some ((T.picked ball A k.pub x y).map (·.2), T.Others A i (z.images · ≠ none)) })
  | .score i c, z => match z.drawn i with
    | none => pure (T.bareFull none, z)
    | some d => (T.score κ k A i d.2.1 c).bind fun n =>
      let z' := { z with scored := update z.scored i (some c), scores := update z.scores i (some n) }
      if T.Others A i (z.scored · ≠ none) then (T.coin A).map fun E =>
        let v := E.1 + ∑ j ∈ T.crew A, (z'.scores j).elim 0 (·.1)
        (T.bareFull (some v), { z' with shown := some v, plain := E.2 })
      else pure (T.bareFull none, z')
  | .release _, z => pure (((some (∑ j ∈ T.crew A, (z.drawn j).elim 0 (·.2.2) + shifted ((z.closed.bind (·.1)).getD 0) k.2), []), z.aside A mk), z)
/-- An image and 1,024 values, given their pick. -/
def givenPick (A : T.Team) (p : Public) (shift : Pad 11) (c : Dig × Chal) : PMF (Common.Vec 8 Fq × (Fin 1024 → Out)) :=
  given (inside.bind fun w => (Common.unif (Fin 1024 → Out)).map (w, ·)) fun r => T.picked ball A p (cells r.1 + shift) r.2 = some c
/-- One allowed call in the simulator. -/
def fakeStep (L : ℕ) (A : T.Team) (x : T.Act) (z : T.Plan) : PMF (Shows (Option x.Ans) × T.Plan) := fixed ball (T.fake (T.seen κ) L k.pub A x z)
/-- One allowed call in the middle host. It differs from the simulator at a steered attempt that is not void and at a release. -/
def midStep (A : T.Team) : (x : T.Act) → T.Plan → PMF (x.Full × T.Plan)
  | .draw i _, z => inside.map fun w => (T.bareFull (some w), { z with images := update z.images i (some w) })
  | .last i _ msg shift, z =>
    (z.pick.elim (inside.map (·, z.values)) (T.givenPick ball A k.pub shift)).map fun r =>
      (((some r.1, T.writes A k.pub msg (cells r.1 + shift) r.2), 0, False),
        { z with images := update z.images i (some r.1), closed := some (z.pick.map (·.2), T.Others A i (z.images · ≠ none)) })
  | .score i c, z =>
    let z' := { z with scored := update z.scored i (some c) }
    pure (if T.Others A i (z.scored · ≠ none) then (T.bareFull (some z.v), { z' with shown := some z.v }) else (T.bareFull none, z'))
  | .release _, z => let c := (z.closed.bind (·.1)).getD 0
    (T.onCosets κ k A c fun i => (z.images i).getD 0).map fun y =>
      (((some (∑ i, y i + shifted c k.2), []), fun j => if h : j ∈ T.crew A then y ⟨j, h⟩ else 0, False), z)
/-- Marks for the attempts of a block. They do not read whether the block has released. -/
abbrev Marks := T.Team → T.Entries → T.Toss → ℕ → T.Slot → Prop
def realUnit (mk : T.Marks) := T.unit (F := T.Full) k.pub (·.toShot) T.bareFull (fun A _ => (T.toss A).map (·, fun _ => ({} : T.Slot)))
  fun p n => T.realStep κ k ball p.team (mk p.team p.entries p.tossed n)
def midUnit := T.unit (F := T.Full) k.pub (·.toShot) T.bareFull (fun A e => fixed ball (T.planning k.pub A e)) fun p _ => T.midStep κ k ball p.team
def fakeUnit (L : ℕ) := T.unit (F := Shows) k.pub (·.toShot) bareShows (fun A e => fixed ball (T.planning k.pub A e)) fun p _ => T.fakeStep κ k ball L p.team
/-- A unit without the parts aside of its replies. -/
def shows {σ : Type} (h : (x : T.Call) → σ → PMF (T.Full x.Reply × σ)) (x : T.Call) (s : σ) : PMF (Shows x.Reply × σ) := (h x s).map fun r => (r.1.1, r.2)
variable {T} in
/-- The reply is a release. -/
def Call.Released : (x : T.Call) → Shows x.Reply → Prop | .act _ _ (.release _), r => r.1 ≠ none | _, _ => False
variable {T} in
/-- The charge for a reply: `K` for each attempt of a block that starts, and `M` for a release. -/
def Call.charge (K M : ℝ≥0∞) : (x : T.Call) → Shows x.Reply → ℝ≥0∞
  | .start _ A _, r => if r.1 = none then 1 else K ^ T.size A
  | x, r => if x.Released r then M else 1
variable {T} in
/-- The attempts of a block that has started. -/
def started {σ : Type} (s : Option (T.Blk σ)) : ℝ≥0∞ := s.elim 0 fun z => T.size z.1.team
/-- What the router keeps: the unit of each block, and the counts of attempts and releases. A block takes the unit with the number of its first attempt. -/
abbrev Names (N : Counts) := (ℕ → Option (Fin N.a)) × ℕ × ℕ
def router (N : Counts) (pub : Public) : (x : T.Call) → Names N → Prog (Σ _ : Fin N.a, T.Call) (fun y => Shows y.2.Reply) (Shows x.Reply × Names N)
  | .key, ρ => pure ((pub, []), ρ)
  | .start b A e, ρ => if h : ρ.2.1 < N.a ∧ ρ.1 b = none ∧ ρ.2.1 + T.size A ≤ N.a then
      (·, update ρ.1 b (some ⟨ρ.2.1, h.1⟩), ρ.2.1 + T.size A, ρ.2.2) <$> call (R := fun y : Σ _ : Fin N.a, T.Call => Shows y.2.Reply) ⟨⟨ρ.2.1, h.1⟩, .start b A e⟩
    else pure ((none, []), ρ)
  | .act b n x, ρ => (ρ.1 b).elim (pure ((none, []), ρ)) fun o => if x.isRelease → ρ.2.2 < N.s then
      (fun r => (r, ρ.1, ρ.2.1, if Call.Released (.act b n x) r then ρ.2.2 + 1 else ρ.2.2)) <$> call (R := fun y : Σ _ : Fin N.a, T.Call => Shows y.2.Reply) ⟨o, .act b n x⟩
    else pure ((none, []), ρ)
/-- The router over units with full replies. -/
def fullRouter (N : Counts) (pub : Public) (x : T.Call) (ρ : Names N) : Prog (Σ _ : Fin N.a, T.Call) (fun y => T.Full y.2.Reply) (Shows x.Reply × Names N) :=
  (T.router N pub x ρ).via fun y => Prod.fst <$> call (R := fun y : Σ _ : Fin N.a, T.Call => T.Full y.2.Reply) y
end Glaze.Game.Joined.Test
