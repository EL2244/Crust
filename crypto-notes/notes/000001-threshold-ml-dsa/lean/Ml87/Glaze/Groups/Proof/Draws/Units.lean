import Ml87.Glaze.Groups.Proof.Draws.Env
-- A copy of `Ml87.Glaze.Joined.Proof.Draws.Units` for keys on small groups.
/-! # The units, and what the store of a party says of them -/
noncomputable section
namespace Glaze.Game.Joined.Redraw
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Argument.Host (Tied Only Wp)
open Glaze.Game.Fixed.Factor (drawing Sim wp_only wp_call wp_map wp_via)
variable {Γ : Setting} (D : Draws Γ.R) (A : Mat)

abbrev Cells := Slot Γ → St D.Fixed D.Latent
abbrev Units := ℕ × Cells D
def joined : (y : Σ _ : Slot Γ, Use Γ.R) → Cells D → PMF (y.2.Ans × Cells D) :=
  Ladder.joint (Q := fun _ : Slot Γ => Use Γ.R) (σ := fun _ => St (kit D A).F (kit D A).L) (R := fun _ => Use.Ans) fun _ => (kit D A).unit (Serves Γ)
def units : (y : Σ _ : Slot Γ, Use Γ.R) → Units D → PMF (y.2.Ans × Units D) := under (joined D A) cap
variable {D A} {u : Units D} {y : Slot Γ} {x : Rest} {κ : Fin 128 → ℤ}
theorem units_call {β : Type} {v : Use Γ.R} {m : ℕ} {l : PMF β} {f : β → v.Ans × St D.Fixed D.Latent} {s}
    (hc : cap ⟨y, v⟩ u.1 = (·, m) <$> call (R := fun y : Σ _ : Slot Γ, Use Γ.R => y.2.Ans) ⟨y, v⟩) (e : u.2 y = s)
    (hl : (kit D A).unit (Serves Γ) v s = l.map f) : units D A ⟨y, v⟩ u = l.map fun b => ((f b).1, m, update u.2 y (f b).2) := by
  have : joined D A ⟨y, v⟩ u.2 = l.map fun b => ((f b).1, update u.2 y (f b).2) := by
    subst e
    refine Eq.trans ?_ ((congrArg (PMF.map fun r : v.Ans × St D.Fixed D.Latent => (r.1, update u.2 y r.2)) hl).trans (PMF.map_comp ..))
    exact congrArg (PMF.map · ((kit D A).unit (Serves Γ) v (u.2 y))) (funext fun r => congrArg (r.1, ·) (by congr; exact Subsingleton.elim ..))
  rw [units, under, hc, lawWith_map, lawWith_call, this, PMF.map_comp, PMF.map_comp]; rfl
theorem units_list (m : u.1 ≠ 0) (e : u.2 y = .fresh) (ok : Serves Γ x κ) :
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
theorem slot_inj {i : Party Γ.ρ} {id id' : Sid} {n n' : ℕ} (h : n < 2 ^ 17) (h' : n' < 2 ^ 17) (e : slot i id n = slot i id' n') : id = id' ∧ n = n' := by
  have := congrArg (·.2.2.val) e
  simp only [slot, Fin.val_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at this
  exact ⟨congrArg (·.2.1) e, this⟩

/-- Claims on attempts: pool, number, signer set with the number of its row, and whether radius and nonce are drawn. -/
abbrev Claims (Γ : Setting) := Sid → ℕ → Finset (Party Γ.ρ) × ℕ → Bool → Prop
/-- The orders of the pools that a party joined, and their attempts. -/
abbrev Orders (Γ : Setting) := Sid → Option (Order Γ)
def used (U : Finset Sid) (o : Orders Γ) : ℕ := ∑ id ∈ U, (o id).elim 0 (·.size)
theorem used_update {U : Finset Sid} (hU : ∀ id, id ∈ U) {o : Orders Γ} {id B} (e : o id = none) : used U (update o id (some B)) = used U o + B.size := by
  simp only [used]
  rw [← add_sum_erase _ _ (hU id), ← add_sum_erase _ _ (hU id), update_self, e, sum_congr rfl fun x hx => by rw [update_of_ne (ne_of_mem_erase hx)]]
  simp only [Option.elim]; omega
variable (U : Finset Sid) (N : ℕ) (i : Party Γ.ρ) (key : Deal Γ.ρ)
/-- `N` is the count of starts that the other parties leave. -/
def Ready : Op Γ → Claims Γ × Orders Γ → Prop
  | .join id S B, G => G.2 id = none ∧ used U G.2 + B.size ≤ N ∧ Γ.Δ.listed S B.row ∧ #S = B.line.T' ∧ B.size < 2 ^ 17 ∧ i ∈ S
  | .commit id S B b, G => ∀ n : Fin B.K, G.1 id (B.number b n) (S, B.row) false
  | .score id S B n c, G => G.1 id n (S, B.row) true ∧ Fit c
  | _, _ => True
def after : (x : Op Γ) → x.Ans → Claims Γ × Orders Γ → Claims Γ × Orders Γ
  | .join id S B, ok, G => (fun id' n S' w => if id' = id then ok = true ∧ n < B.size ∧ S' = (S, B.row) ∧ w = false else G.1 id' n S' w,
      if ok = true then update G.2 id (some B) else G.2)
  | .commit id S B b, _, G => (fun id' n S' w => if id' = id ∧ ∃ k : Fin B.K, n = B.number b k then S' = (S, B.row) ∧ w = true else G.1 id' n S' w, G.2)
  | .score id _ _ n _, _, G => (fun id' n' S' w => ¬ (id' = id ∧ n' = n) ∧ G.1 id' n' S' w, G.2)
  | _, _, G => G
/-- A unit of the party is fresh until it joins the pool. -/
def Fresh (o : Orders Γ) (c : Cells D) : Prop := ∀ y : Slot Γ, y.1 = i → o y.2.1 = none → c y = .fresh
/-- The unit holds the draws of the store. -/
def Cell (t : D.Store) (c : Cells D) (id : Sid) (n : ℕ) (S : Finset (Party Γ.ρ) × ℕ) (w : Bool) : Prop :=
  n < 2 ^ 17 ∧ ∀ p, t.listed (id, n) = some p → (w = false → ∃ κ, c (slot i id n) = .listed (S.2, Γ.Δ.rest key S.1 i) κ p) ∧
    (w = true → ∀ d, t.drawn (id, n) = some d → c (slot i id n) = .drawn (S.2, Γ.Δ.rest key S.1 i) p.1.κ d.1.2)
def Holds (G : Claims Γ) (t : D.Store) (c : Cells D) : Prop := ∀ id n S w, G id n S w → Cell i key t c id n S w
def Keyed : Prop := ∀ S r, #S = (Γ.line r).T' → Γ.Δ.listed S r → i ∈ S → (Γ.line r).Passes (Γ.Δ.rest key S i) (Γ.Δ.shape r (Γ.Δ.rest key S i))
/-- What holds within a step of party `i` that began with the units `c₀`. -/
structure Inv (c₀ : Cells D) (G : Claims Γ × Orders Γ) (t : D.Store) (u : Units D) : Prop where
  fresh : Fresh i G.2 u.2
  left : N ≤ u.1 + used U G.2
  holds : Holds i key G.1 t u.2
  others : ∀ y : Slot Γ, y.1 ≠ i → u.2 y = c₀ y
variable {U N i key} {c c' : Cells D} {t t' : D.Store} {id n S w}
theorem Fresh.put {o s} (h : Fresh i o c) (e : c y ≠ .fresh) : Fresh i o (update c y s) :=
  fun y' m n => (update_of_ne (fun q : y' = y => e (q ▸ h y' m n)) s c).trans (h y' m n)
theorem Cell.congr (h : Cell i key t c id n S w) (l : t'.listed (id, n) = t.listed (id, n)) (d : t'.drawn (id, n) = t.drawn (id, n))
    (e : c' (slot i id n) = c (slot i id n)) : Cell i key t' c' id n S w := by
  unfold Cell; rwa [l, d, e]

end Glaze.Game.Joined.Redraw
