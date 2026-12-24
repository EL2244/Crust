import LargeFew.Proof.Plan
import LargeFew.Proof.Code
import LargeTables.Proof.Signer.Flat
import LargeTables.Proof.Signer.Use.Strong

/-! # Later names: Ω is near uniform, and the number of later names is bounded -/
noncomputable section
namespace LargeFew.Ideal
open Common Common.KeyOnly Function Classical
open Finset hiding image
open MoulinCores (Good smoothFactor)
open MoulinTables (Name)
open LargeTables (Split)
open LargeTables.Signer
open scoped ENNReal
variable {p : Profile} {key : Key}

theorem image_eq (A : Mat) (y : Pair) (μ : Vec 5 Fq) : modq y.2 + A.app μ + A.app (modq y.1 - μ) = image A y := by
  rw [app_sub, image]; abel
/-- The summed image of the honest noise has masses of at most e_s times the uniform ones. -/
theorem later_ratio (ok : p.makers.Ok) (g : Good key.1.2) {a D} {split : Split p.makers} (hD : #D ≤ p.f) (hs : split.Sums D a) (X : Name → Pair)
    (φ : Vec 6 Fq → ℝ≥0∞) :
    mean (each p.T₂ fun t => if t ∈ D then pure 0 else split.noise a X t) (fun y => φ (image key.1.2 (∑ t, y t))) ≤
      .ofReal smoothFactor * mean (unif (Vec 6 Fq)) φ := by
  have r := (Flat.commit_large (key := key) ok g ({}, { nonces := X }) ⟨hD, hs⟩ (Using.wide ok hD split a)).mean_le fun r => φ (r.1.2 + key.1.2.app r.1.1)
  simp only [Flat.midAnswer, flatAnswer, Flat.draws, mean_bind, mean_map, mean_bind', mean_pure', image_eq, sub_add_cancel, mean_const] at r
  exact r

/-- The number of later names that can still come, where S holds the attempts with a name. -/
def room (Q : ℕ) (S : Finset Name) (u : Used p) : ℕ := (Q - u.tries) * (p.N - 1) + ∑ a ∈ S, (p.N - (u.names a).length)
theorem room_first {Q S} {u : Used p} {x a D s r} (new : a ∉ S) (e : u.names a = []) (lt : u.tries < Q) :
    room Q (insert a S) (u.note (.commit x a D s) r) = room Q S u := by
  have : ∑ b ∈ S, (p.N - (update u.names a (x :: u.names a) b).length) = ∑ b ∈ S, (p.N - (u.names b).length) :=
    sum_congr rfl fun b hb => by rw [update_of_ne (by rintro rfl; exact new hb)]
  simp only [room, Used.note, sum_insert new, update_self, this]
  simp only [e, if_true, List.length_singleton]
  rw [show Q - u.tries = Q - (u.tries + 1) + 1 by omega, add_mul]; omega
theorem room_later {Q S} {u : Used p} {x a D s r} (old : a ∈ S) (e : u.names a ≠ []) (lt : (u.names a).length < p.N) :
    room Q S (u.note (.commit x a D s) r) + 1 = room Q S u := by
  have : ∑ b ∈ S.erase a, (p.N - (update u.names a (x :: u.names a) b).length) = ∑ b ∈ S.erase a, (p.N - (u.names b).length) :=
    sum_congr rfl fun b hb => by rw [update_of_ne (ne_of_mem_erase hb)]
  simp only [room, Used.note, ← add_sum_erase S _ old, update_self, this, if_neg e, List.length_cons]
  omega

theorem code_inj {n n' : Coin p} (h : n.1.code n.2 = n'.1.code n'.2) : n = n' := code_injective h

end LargeFew.Ideal
