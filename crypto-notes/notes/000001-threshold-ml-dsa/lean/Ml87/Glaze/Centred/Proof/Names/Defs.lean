import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Game.Proof.Argument.Argues.Tools
import Ml87.Glaze.Centred.Statement.Offered
-- A copy of `Glaze.Centred.Proof.Names.Defs` at the constants of ML-DSA-87.
/-! # Names: tables, files and the relation of the two games -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {O σ : Type} {RO : O → Type}

/-! ## Tables -/
abbrev Table₇ := Tab Ora₇.Ans
/-- The oracles of names beside a host of other oracles. -/
def beside (H : (z : O) → σ → PMF (RO z × σ)) : (z : O ⊕ Ora₇) → Table₇ × σ → PMF (Two RO Ora₇.Ans z × Table₇ × σ)
  | .inl z, u => (H z u.2).map fun r => (r.1, u.1, r.2)
  | .inr z, u => (ro Ora₇.law z u.1).map fun r => (r.1, r.2, u.2)
/-- The digest at a point under basis or steer-name. -/
def digestAt : (z : Ora₇) → z.Ans → Option Dig | .basis .., v | .name .., v => some v | _, _ => none
def Collides (T : Table₇) : Prop :=
  ∃ z z' v v' d, z ≠ z' ∧ T z = some v ∧ T z' = some v' ∧ digestAt z v = some d ∧ digestAt z' v' = some d
def marked : O ⊕ Ora₇ → Bool | .inr (.basis ..) | .inr (.name ..) => true | _ => false
def Grows (T T' : Table₇) : Prop := ∀ z v, T z = some v → T' z = some v
/-- The table leads from the file to the name. -/
def Filed (Γ : Setting) (T : Table₇) (a : Rho × Mat) (x : Sn) (f : Bytes) : Prop :=
  ∃ bd pd, T (.basis a.1 f) = some bd ∧ T (.name (Γ.row x.1) bd pd) = some x.2
/-- The file of the order is that of its name. -/
def Known (T : Table₇) (a : Rho × Mat) (B : Order Γ) : Prop := B.sn.elim (B.file = []) fun x => Filed Γ T a x B.file
def Shelved (Γ : Setting) (T : Table₇) (a : Rho × Mat) (s : Shelf) : Prop := ∀ x f, s.files x = some f → Filed Γ T a x f
section
variable {T T' : Table₇} {a : Rho × Mat}
theorem Collides.grow (h : Collides T) (g : Grows T T') : Collides T' :=
  let ⟨z, z', v, v', d, n, e, e', k⟩ := h; ⟨z, z', v, v', d, n, g _ _ e, g _ _ e', k⟩
theorem Filed.grow {x f} (h : Filed Γ T a x f) (g : Grows T T') : Filed Γ T' a x f := let ⟨b, p, e, e'⟩ := h; ⟨b, p, g _ _ e, g _ _ e'⟩
theorem Known.grow {B : Order Γ} (h : Known T a B) (g : Grows T T') : Known T' a B := by
  unfold Known at *; cases e : B.sn <;> rw [e] at h; exacts [h, Filed.grow h g]
theorem Shelved.grow {s} (h : Shelved Γ T a s) (g : Grows T T') : Shelved Γ T' a s := fun x f e => (h x f e).grow g
theorem Filed.unique (c : ¬ Collides T) {x f f'} (h : Filed Γ T a x f) (h' : Filed Γ T a x f') : f = f' := by
  obtain ⟨b, p, e, k⟩ := h; obtain ⟨b', p', e', k'⟩ := h'
  by_contra n
  by_cases m : b = b'
  · exact c ⟨.basis a.1 f, .basis a.1 f', b, b', b, fun j => n (by injection j), e, e', rfl, m ▸ rfl⟩
  · exact c ⟨.name (Γ.row x.1) b p, .name (Γ.row x.1) b' p', x.2, x.2, x.2, fun j => m (by injection j), k, k', rfl, rfl⟩
theorem Known.unique (c : ¬ Collides T) {B B' : Order Γ} (h : Known T a B) (h' : Known T a B') (e : bare B = bare B') : B = B' := by
  obtain ⟨b, r, n, f⟩ := B; obtain ⟨b', r', n', f'⟩ := B'
  obtain ⟨rfl, rfl, rfl, -⟩ := Order.mk.inj e
  cases n
  · exact congrArg _ (h.trans h'.symm)
  · exact congrArg _ (Filed.unique c h h')
theorem beside_grows (H : (z : O) → σ → PMF (RO z × σ)) {α : Type} (p : Prog (O ⊕ Ora₇) (Two RO Ora₇.Ans) α) (u) :
    ∀ r ∈ (lawWith (beside H) p u).support, Grows u.1 r.2.1 := by
  refine lawWith_inv (Inv := fun v : Table₇ × σ => Grows u.1 v.1) (fun x v i r hr => ?_) p fun _ _ => id
  rcases x with x | x <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  · exact i
  · intro z w e
    have := mem_ro _ hy
    show y.2 z = some w
    rw [this.1]
    by_cases c : z = x
    · subst c; rw [update_self, this.2 w (i z w e)]
    · rw [update_of_ne c]; exact i z w e
end

/-! ## Coins that a corrupt member takes first -/
/-- The shares that the network named for `i`. -/
def namedPart (p : Coins Γ) (i : Party Γ.ρ) (n : ℕ) : Coin := if n < p.order.size then p.named n i else 0
def put (z : Ideal Γ) (id : B32) (p : Coins Γ) : Ideal Γ := { z with coins := update z.coins id (some p) }
/-- A corrupt member that takes coins with no drawn value gets its named shares, and nothing is drawn. -/
def undrawn : (x : Move (scheme₇ D)) → Config (scheme₇ D) → Option (x.Reply × Config (scheme₇ D))
  | .ideal (some i) ⟨.take id S B, _⟩, g => (g.shared.coins id).bind fun p =>
      if g.log.Corrupt i ∧ (p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.taken) ∧ p.shares = none ∧ i ≠ p.last then
        some (some (some (namedPart p i)), { g with shared := put g.shared id { p with taken := insert i p.taken } }) else none
  | _, _ => none
def late (M : Model (scheme₇ D)) (x : Move (scheme₇ D)) (g : Config (scheme₇ D)) : Prog (Hash₇ Γ) (Hashes₇ Γ) (x.Reply × Config (scheme₇ D)) :=
  (undrawn x g).elim (M.answer x g) pure

/-! ## The logs -/
def joins (w : Log D.scheme) : List (B32 × Order Γ) :=
  w.events.filterMap fun | .step _ _ (.inr (.pool1 id _ B, _)) _ _ => some (id, B) | _ => none
def answered (w : Log D.scheme) : List (B32 × ℕ) :=
  w.events.filterMap fun | .step _ _ (.inr (.answer id b _, _)) (.inner (.response _), _) _ => some (id, b) | _ => none
structure Logs (C : Finset (Party Γ.ρ)) (T : Table₇) (a : Rho × Mat) (w : Log (scheme₇ D)) (w' : Log D.scheme) : Prop where
  pub : w'.pub = w.pub
  bad : w.Corrupt = (· ∈ C)
  bad' : w'.Corrupt = (· ∈ C)
  started : ∀ i run t, w'.Started i run t ↔ w.Started i run t
  noted : ∀ i run y, ¬ w.Noted i run y
  noted' : ∀ i run y, ¬ w'.Noted i run y
  count : (joins w').length ≤ (requests w).length
  joined : ∀ x ∈ joins w', Known T a x.2 ∧ (x.1, x.2.blocks, some x.2.row, x.2.sn) ∈ requests w
  answered : ∀ x ∈ answered w', x ∈ answers w

end Glaze.Game.Named
