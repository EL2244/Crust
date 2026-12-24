import Ml87.Glaze.Centred.Game.Proof.Fixed.FactorCoins
-- A copy of `Glaze.Centred.Game.Proof.Fixed.FactorUnits` at the constants of ML-DSA-87.
/-! # The units, and what the store of a party says of them -/
noncomputable section
namespace Glaze.Game.Fixed.Factor
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
variable {Γ : Setting} (D : Draws Γ.Δ Γ.R) (A : Mat)

abbrev Cells := Slot Γ → St D.Fixed D.Latent
abbrev Units := ℕ × Cells D
def joined : (y : Σ _ : Slot Γ, Use Γ.R) → Cells D → PMF (y.2.Ans × Cells D) :=
  Ladder.joint (Q := fun _ : Slot Γ => Use Γ.R) (σ := fun _ => St (kit D A).F (kit D A).L) (R := fun _ => Use.Ans) fun _ => (kit D A).unit Γ.Δ
def units : (y : Σ _ : Slot Γ, Use Γ.R) → Units D → PMF (y.2.Ans × Units D) := under (joined D A) cap
variable {D A} {u : Units D} {y : Slot Γ} {x : Rest} {κ : Fin 128 → ℤ}
theorem units_call {β : Type} {v : Use Γ.R} {m : ℕ} {l : PMF β} {f : β → v.Ans × St D.Fixed D.Latent} {s}
    (hc : cap ⟨y, v⟩ u.1 = (·, m) <$> call (R := fun y : Σ _ : Slot Γ, Use Γ.R => y.2.Ans) ⟨y, v⟩) (e : u.2 y = s)
    (hl : (kit D A).unit Γ.Δ v s = l.map f) : units D A ⟨y, v⟩ u = l.map fun b => ((f b).1, m, update u.2 y (f b).2) := by
  have : joined D A ⟨y, v⟩ u.2 = l.map fun b => ((f b).1, update u.2 y (f b).2) := by
    subst e
    refine Eq.trans ?_ ((congrArg (PMF.map fun r : v.Ans × St D.Fixed D.Latent => (r.1, update u.2 y r.2)) hl).trans (PMF.map_comp ..))
    exact congrArg (PMF.map · ((kit D A).unit Γ.Δ v (u.2 y))) (funext fun r => congrArg (r.1, ·) (by congr; exact Subsingleton.elim ..))
  rw [units, under, hc, lawWith_map, lawWith_call, this, PMF.map_comp, PMF.map_comp]; rfl
theorem units_list (m : u.1 ≠ 0) (e : u.2 y = .fresh) (ok : Γ.Δ.Uses x.1 ∧ (Γ.row x.1).Passes x.2 κ) :
    units D A ⟨y, .list x κ⟩ u = (D.listed x.1 κ).map fun p => (some p.1, u.1 - 1, update u.2 y (.listed x κ p)) :=
  units_call (v := .list x κ) (f := fun p : Entry × D.Fixed => (some p.1, .listed x κ p)) (if_neg m) e (if_pos ok)
theorem units_commit {p w} (e : u.2 y = .listed x κ p) : units D A ⟨y, .commit w⟩ u =
    (D.committed x.1 A x.2 p w).map fun d => (some (d.1.1, d.2), u.1, update u.2 y (.drawn x p.1.κ d.1.2)) :=
  units_call (v := .commit w) (f := fun d : (ℤ × D.Latent) × Pair => (some (d.1.1, d.2), .drawn x p.1.κ d.1.2)) rfl e rfl
theorem units_score {l c} (e : u.2 y = .drawn x κ l) (ok : Fit c) :
    units D A ⟨y, .score c⟩ u = (D.scored x.1 x.2 κ l c).map fun n => (some n, u.1, update u.2 y .done) :=
  units_call (v := .score c) (f := fun n => (some n, .done)) rfl e (if_pos ok)

/-- The shown part of a store. -/
def see (t : D.Store) : Seen := ⟨fun x => (t.listed x).map (·.1), fun x => (t.drawn x).map fun d => (d.1.1, d.2)⟩
theorem slot_inj {i : Party Γ.ρ} {id id' : B32} {n n' : ℕ} (h : n < 2 ^ 16) (h' : n' < 2 ^ 16) (e : slot i id n = slot i id' n') :
    id = id' ∧ n = n' := by
  have := congrArg (·.2.2.val) e
  simp only [slot, Fin.val_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at this
  exact ⟨congrArg (·.2.1) e, this⟩

/-- Claims on attempts: pool, number, signer set with the number of its row, and whether radius and nonce are drawn. -/
abbrev Claims (Γ : Setting) := B32 → ℕ → Finset (Party Γ.ρ) × ℕ → Bool → Prop
variable (C : Finset (Party Γ.ρ)) (J : Finset (B32 × Order Γ)) (Qa : ℕ)
def Ready : Op Γ → Claims Γ → Prop
  | .join id S B, _ => (id, B) ∈ J ∧ ∑ p ∈ J, p.2.size ≤ Qa ∧ Γ.Δ.listed S B.row
  | .commit id S B b, G => ∀ n : Fin B.K, G id (B.number b n) (S, B.row) false
  | .score id S B n c, G => G id n (S, B.row) true ∧ Fit c
  | _, _ => True
def after : (x : Op Γ) → x.Ans → Claims Γ → Claims Γ
  | .join id S B, ok, G => fun id' n S' w => if id' = id then ok = true ∧ n < B.size ∧ S' = (S, B.row) ∧ w = false else G id' n S' w
  | .commit id S B b, _, G => fun id' n S' w => if id' = id ∧ ∃ k : Fin B.K, n = B.number b k then S' = (S, B.row) ∧ w = true else G id' n S' w
  | .score id _ _ n _, _, G => fun id' n' S' w => ¬ (id' = id ∧ n' = n) ∧ G id' n' S' w
  | _, _, G => G
/-- A unit is fresh while its party has not taken the coins, and the count of starts lasts. -/
structure Base (z : Ideal Γ) (u : Units D) : Prop where
  sized : Sized z
  fresh : ∀ y : Slot Γ, (∀ B, ¬ Took z (y.2.1, B) y.1) → u.2 y = .fresh
  left : Qa * honest C ≤ u.1 + used C J z
variable (i : Party Γ.ρ) (key : Deal Γ.ρ)
/-- The unit holds the draws of the store. -/
def Cell (t : D.Store) (c : Cells D) (id : B32) (n : ℕ) (S : Finset (Party Γ.ρ) × ℕ) (w : Bool) : Prop :=
  n < 2 ^ 16 ∧ ∀ p, t.listed (id, n) = some p → (w = false → ∃ κ, c (slot i id n) = .listed (S.2, Γ.Δ.rest key S.1 i) κ p) ∧
    (w = true → ∀ d, t.drawn (id, n) = some d → c (slot i id n) = .drawn (S.2, Γ.Δ.rest key S.1 i) p.1.κ d.1.2)
def Holds (G : Claims Γ) (t : D.Store) (c : Cells D) : Prop := ∀ id n S w, G id n S w → Cell i key t c id n S w
def Keyed : Prop := ∀ S r, #S = (Γ.row r).T' → Γ.Δ.listed S r → i ∈ S → (Γ.row r).Passes (Γ.Δ.rest key S i) (Γ.Δ.shape r (Γ.Δ.rest key S i))
/-- What holds within a step of party `i` that began with the units `c₀`. -/
structure Inv (c₀ : Cells D) (G : Claims Γ) (t : D.Store) (z : Ideal Γ) (u : Units D) : Prop where
  base : Base C J Qa z u
  holds : Holds i key G t u.2
  others : ∀ y : Slot Γ, y.1 ≠ i → u.2 y = c₀ y
variable {C J Qa i key} {z z' : Ideal Γ} {c₀ c c' : Cells D} {G G' : Claims Γ} {t t' : D.Store} {id n S w}
theorem Base.grows {J'} (h : Base C J Qa z u) (g : Grows z z') (s : J ⊆ J') : Base C J' Qa z' u :=
  ⟨g.sized h.sized, fun y n => h.fresh y fun B t => n B (g.took _ _ t), h.left.trans (Nat.add_le_add_left (used_mono g s) _)⟩
theorem Base.put {s} (h : Base C J Qa z u) (e : u.2 y ≠ .fresh) : Base C J Qa z (u.1, update u.2 y s) :=
  ⟨h.sized, fun y' n => (update_of_ne (fun m : y' = y => e (m ▸ h.fresh y' n)) s u.2).trans (h.fresh y' n), h.left⟩
theorem Inv.grows (h : Inv C J Qa i key c₀ G t z u) (g : Grows z z') : Inv C J Qa i key c₀ G t z' u :=
  ⟨h.base.grows g Subset.rfl, h.holds, h.others⟩
theorem Cell.congr (h : Cell i key t c id n S w) (l : t'.listed (id, n) = t.listed (id, n)) (d : t'.drawn (id, n) = t.drawn (id, n))
    (e : c' (slot i id n) = c (slot i id n)) : Cell i key t' c' id n S w := by
  unfold Cell; rwa [l, d, e]

end Glaze.Game.Fixed.Factor
