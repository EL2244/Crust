import Graupel.Adaptive.Keygen.Proof.RoundsBack.Plan
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Base
import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Falls
import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Stores
import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Own
import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Others
/-! # The layer over the code of h, above a host below: the relation and shared tools

An order reads oracles and tables alone, but for the change at the first store, which is its last call. So both games record this
change here, and the host below gets it after the order. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide.Veil
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View Draw Padded Halves Public honest handed)
open Graupel.Keygen.Links (Tools Seat Order Steps Peer Hosting used)
open Graupel.Keygen.Links.Trim (Near Calm)
open Back.Gather (Low low known)
open MoulinUnaided (shareBits)
variable {Λ : Tools} (T N : ℕ) (h : Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)

/-- The draws of the engine, the halves, the offset, and the desk before the order. -/
structure Ctx (Λ : Tools) where (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded) (desk : Desk Λ)
abbrev Lone := Bool × (Party × Party → Key) × Solo × Finset Party × Option Tamper.Change
abbrev Mid (Λ : Tools) := Desk Λ × Finset Party × Option Tamper.Change
variable (c : Ctx Λ) (f₀ : Draw) (e : Spare) (P : Stand)
/-- The change for the view v, the shares x, the keys and the handle. -/
def Ctx.change (v : View) (x : Party → RQ) (K : Party × Party → Key) (g : Digest) : Tamper.Change :=
  Back.settle c.d.made c.b v (Back.totalOf c.d v) x K (some g)
/-- The code of h answers the calls of an order, and the tables stay open. -/
def lifted : (x : (Solo.Call T N F ⊕ Names) ⊕ Note Λ) → Lone →
    Base Λ (Two (Tamper.Named (Solo.Call.Ans T N F) Names) (Note.Ans Λ) x × Lone)
  | .inl (.inr _), b => pure ((), b)
  | .inl (.inl (.move (.oracle z))), b => (·, b) <$> call (R := Two Ask.Ans (Note.Ans Λ)) (.inl (.inl z))
  | .inl (.inl (.move x)), b => pure (refusal T N F x, b)
  | .inl (.inl (.stream z)), b => (·, b) <$> call (R := Two Ask.Ans (Note.Ans Λ)) (.inl (.inr z))
  | .inl (.inl (.reply r)), (n, K, z, g, l) => (fun y => (y.1.map (Back.Gather.shifted c.o y.2.round), n, K, y.2, g, l)) <$>
      onOver Λ (z.step T N h g r)
  | .inl (.inl (.list i)), b => pure (b.2.2.1.list i, b)
  | .inl (.inl (.point i)), b => pure (if i ∈ b.2.2.2.1 then some (b.2.2.1.point i) else none, b)
  | .inl (.inl (.change d)), (n, K, z, g, l) => (fun x => ((), if z.Ready N h then (n, K, { z with changed := true }, g,
      some (c.change z.view (fun j => coefficientElement (z.point j).1 + x j) d.keys d.handle)) else (n, K, z, g, l))) <$>
      RoundsBack.spread T N call c.desk (· ≠ h) d.shares
  | .inr n, b => (·, b) <$> note n
/-- The rest of an order in the game with true secrets. -/
def midTail (k : Desk Λ) (g : Finset Party) (l : Option Tamper.Change) (i : Party) (r : Settled Λ) :
    Base Λ (Option Keygen.Links.Message × Mid Λ) :=
  let a := k.seats i; let k' := r.2.2; let b := k'.seats i
  match r.1, r.2.1 with
  | some m, some p => if k.handle.isSome then pure (some m, k', g, l) else do
      let keys ← k.keys N h e call; let v := a.view
      let x ← RoundsBack.spread T N call k (· ≠ h) fun j => coefficientElement fun n => v.opened (.ok n) + (k.seats j).points.1 n
      pure (some m, { k' with handle := p.handle }, g, some (c.change v (fun j => x j + if j ∈ honest N k.fallen then 0 else
        coefficientElement (Keygen.Whole.through T N h (k.seats h).draw.dealt k.vault.given j).1) keys p.handle))
  | some m, none => if i ≠ h then pure (some m, k', g, l) else do
    let u := RoundsBack.exacted T f₀ b m
    let x ← if a.round = 30 then searched N h b else pure k'.commits
    if a.round = 30 then opening h b (a.view.check a.held + k'.vault.pad)
    pure (some (if b.round = 23 then { u.2 with padded := u.2.padded + used 23 c.o } else u.2),
      { k' with seats := update k'.seats h u.1, commits := x, dealt := k'.dealt || b.round = 24 }, g, l)
  | none, _ => pure (none, k', g, l)
/-- An order in the game with true secrets. -/
def midOrder (i : Party) (o : Order Λ) : Mid Λ → Base Λ (Option Keygen.Links.Message × Mid Λ) := fun (k, g, l) =>
  if i ∉ honest N k.fallen then pure (none, k, g, l) else
    ((k.seats i).step T N loads o).serve (guarded N h call k.fallen e P) k.vault >>= fun r => midTail T N h c f₀ e k g l i (settle N h k i o r)
variable {T N F} in
/-- The oracles through the host below, and the tables. -/
def tables (U : Back.Under T N F) (Pb : Public) : Hosting (Two Ask.Ans (Note.Ans Λ)) (Low U × Notes Λ) :=
  Keygen.Links.both (fun z => lawWith (low U) (relay T N F Pb z))
    fun x t => (lawWith (ro dist) (noting Λ x t : Keygen.Code _) fun _ => none).map Prod.fst
/-- The state of h in the two games, and the cell of G that opens its commitment. -/
structure Sync (k : Desk Λ) (z : Solo) (n : Notes Λ) : Prop where
  draw : z.draw = f₀
  held : z.held = (k.seats h).held
  lift : z.lift = 0
  fresh : k.named = false → z.sent = (fun _ => none) ∧ (k.seats h).view = .start
  changed : z.changed = k.handle.isSome
  masks : (k.seats h).round = 23 → (k.seats h).draw = { f₀ with e := 0 }
  errors : 24 ≤ (k.seats h).round → (k.seats h).draw = f₀
  round : (k.seats h).round ≠ 0 → (k.seats h).round ≠ 32 → z.round = (k.seats h).round
  view : (k.seats h).round ≠ 0 → (k.seats h).round ≤ 30 → z.view = (k.seats h).view
  list : ∀ y, k.said h 28 = some y → z.sent 28 = some y.2
  last : ∀ y, k.said h 31 = some y → z.round = 31 ∧ z.sent 31 = some { y.2 with commits := update k.commits h k.vault.pad } ∧
    n (.inl (Λ.sid y.1.1, h, (k.seats h).opening)) =
      some ((k.seats h).vow.1, (k.seats h).vow.2 - shareBits (y.2.check (k.seats h).held + k.vault.pad))
  poly : k.dealt → z.given = Keygen.Whole.through T N h f₀.dealt z.given ∧ (k.seats h).draw = f₀
/-- The fallen parties, and the last messages before a store. -/
structure Games (k : Desk Λ) (g g' : Finset Party) : Prop where
  log : g' = g
  after : ∀ d, k.handle = some d → ∀ j ∈ honest N k.fallen, (k.said j 31).isSome
/-- **The relation.** -/
structure Tied (a : Mid Λ) (k : Desk Λ) (b : Lone) (n : Notes Λ) : Prop where
  safe : h ∉ a.1.fallen
  fallen : a.1.fallen = a.2.1
  named : b.1 = a.1.named
  record : b.2.2.2.2 = a.2.2
  order : Orderly N h a.1
  cover : ∃ x y L, k = veiled h a.1 x y L ∧ Points N h P a.1 b.2.2.1 x L
  sync : Sync T N h f₀ a.1 b.2.2.1 n
  games : Games N a.1 a.2.1 b.2.2.2.1
variable {F} in
def Alike (U : Back.Under T N F) (P : Stand) (f₀ : Draw) {α : Type} (r : (α × Mid Λ) × Low U × Notes Λ) (r' : ((α × Desk Λ) × Lone) × Low U × Notes Λ) : Prop :=
  r.1.1 = r'.1.1.1 ∧ r.2 = r'.2 ∧ Tied T N h f₀ P r.1.2 r'.1.1.2 r'.1.2 r.2.2
/-- The order keeps the relation, from states in which the desk meets Q. -/
def Keeps (Q : Desk Λ → Prop) (i : Party) (o : Order Λ) : Prop := ∀ (U : Back.Under T N F) Pb d b o' a k u t, RoundsBack.Retains U → o'.2.2.2 = 0 →
  Tied T N h f₀ P a k u t.2 → Q a.1 → Coupled (Alike T N h U P f₀) 1 0
    (lawWith (tables U Pb) (midOrder T N h loads ⟨d, b, o', k⟩ f₀ e P i o a) t)
    (lawWith (tables U Pb) ((serving Λ T N h loads F e false (.inl (.order i o)) k).serve (lifted T N h F ⟨d, b, o', k⟩) u) t)
def All (p : ∀ (Λ : Tools) (_ _ : ℕ) (_ : Party) (_ : Table → Prop) (E : Evaluator) (_ : Primitives E) (_ : Draw) (_ : Spare) (_ : Stand), Prop) : Prop :=
  ∀ Λ T N h loads E F f₀ e P, Plays.Fit T N h → P.keep → P.point = none → p Λ T N h loads E F f₀ e P
def Others : Prop := All fun Λ T N h loads _ F f₀ e P => ∀ i (o : Order Λ), i ≠ h → Keeps T N h loads F f₀ e P (fun k => (k.seats i).round ≠ 31) i o
def Own : Prop := All fun Λ T N h loads _ F f₀ e P => ∀ o : Order Λ, Keeps T N h loads F f₀ e P (fun k => (k.seats h).round ≠ 31) h o
def Stores : Prop := All fun Λ T N h loads _ F f₀ e P => ∀ i (o : Order Λ), Keeps T N h loads F f₀ e P (fun k => (k.seats i).round = 31) i o
end Graupel.Adaptive.Keygen.Wire.Hide.Veil
