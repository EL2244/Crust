import Pingo.Game.Honest.Acts
import Pingo.Relation.Main
import Pingo.Squares.Main
import Pingo.Folding.Main

/-! # Pingo, an honest run: the check value of an honest proof, and the sum of the parts -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common
open Relation (Shared Sent masks)
variable {Γ : Family}

section Coins
open Folding
variable {S : Shape} {K : Type} (g : (c : Call S K) → Ans S K c)
def levelsOf : (r l : ℕ) → S.Digest → (Fin r → K × K) → (Fin (r + 1) → S.Digest) × (Fin r → K)
  | 0, _, h, _ => (fun _ => h, Fin.elim0)
  | r + 1, l, h, v => let a : S.Digest × K := g (.level l h (v 0)); let t := levelsOf r (l + 1) a.1 (Fin.tail v)
    (Fin.cons h t.1, Fin.cons a.2 t.2)
/-- The coins of a proof at a table. -/
def coinsOf (π : Folding.Proof S K) : Folding.Coins S K :=
  let a : S.Digest × (Fin S.m → K) := g (.first π.y); let t := levelsOf g S.n 0 a.1 π.v
  ⟨t.1, a.2, t.2, g (.last (t.1 (Fin.last _)) π.x)⟩
theorem gives_levels (r l : ℕ) (h : S.Digest) (v : Fin r → K × K) : Gives (fix g) (Folding.levels r l h v) () (levelsOf g r l h v) := by
  induction r generalizing l h with
  | zero => exact .pure _
  | succ r ih => exact (Gives.call _).bind ((ih _ _ _).bind (.pure _))
theorem gives_coins (π : Folding.Proof S K) : Gives (fix g) (coins π) () (coinsOf g π) :=
  (Gives.call _).bind ((gives_levels g _ _ _ _).bind ((Gives.call _).bind (.pure _)))
variable {g} [CommRing K]
theorem fold_coins {n l : ℕ} {X Y : ℕ → K} {μ : Fin n → K × K} {h : S.Digest} {t : Shown K n} {s : ℕ × S.Digest}
    (c : Can (fix g) ((fold n X Y μ).serve (chain (S := S)) (l, h)) () (t, s) ()) : (levelsOf g n l h t.v).2 = t.s := by
  induction n generalizing l X Y h s with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [Folding.fold, serve_seq, serve_call, serve_pure] at c
    replace c := ((Gives.call _).map _).seq.1 c
    obtain ⟨⟨t', s'⟩, _, c', e⟩ := can_bind.1 c
    obtain ⟨rfl, -⟩ := Prod.mk.inj (can_pure.1 e).1
    exact congrArg (Fin.cons (α := fun _ => K) _) (ih c')
end Coins
theorem Can.leaves {Q α σ : Type} {R : Q → Type} {H : Rel Q R σ} {P : α → Prop} {p : Prog Q R α} {s t : σ} {a : α}
    (c : Can H p s a t) (h : Leaves P p) : P a := by
  induction p generalizing s with
  | ret b => exact (can_pure.1 c).1 ▸ h
  | draw p k ih => obtain ⟨b, -, c⟩ := can_draw.1 (show Can H (sample p >>= k) s a t from c); exact ih b c (h b)
  | ask x k ih => obtain ⟨r, u, -, c⟩ := can_bind.1 (show Can H (call x >>= k) s a t from c); exact ih r c (h r)

theorem two_ne : (2 : F) ≠ 0 := fun e => by
  have := (ZMod.natCast_eq_zero_iff 2 prime).1 (by exact_mod_cast e)
  exact absurd (Nat.le_of_dvd two_pos this) (by norm_num [prime])
theorem claim_holds {P : Relation.Public} {s : Shared ℤ} (h : Relation.Holds Γ.row P s) (x : F) (w : Fin 37 → F) :
    (claim (Γ := Γ) P (s.map Int.cast) x w).Holds (2 ^ 9) := by
  have b := Relation.batch.2 F Γ.row P (s.map Int.cast) (fun ρ => w (.ofNat _ ρ.index)) x
  have z : ∀ ρ, Relation.residue Γ.row P (s.map (Int.cast : ℤ → F)) ρ = 0 := fun ρ => by
    obtain ⟨l, r⟩ := (Relation.maps ℤ F (Int.castRingHom F) Γ.row P s 0 0).1 ρ
    exact sub_eq_zero.2 (l.trans ((congrArg _ (h ρ)).trans r.symm))
  simp only [z, mul_zero, sum_const_zero, sub_eq_zero] at b
  rw [Folding.Triple.Holds, Folding.dot, ← Fin.sum_univ_eq_sum_range]
  exact (sum_congr rfl fun p _ => by simp only [claim, seq]; rw [dif_pos (show p.val < 512 from p.2), dif_pos (show p.val < 512 from p.2)]; rfl).trans b
variable {g : Table Γ} {L : Layout Γ} {T : Tapes Γ}
/-- The item that a checker forms of a proof. -/
def itemOf (g : Table Γ) (n : Name Γ) (P : Relation.Public) (p : Place Γ) (κ : Fin 128 → ℤ) (π : Proof) : Item Γ :=
  ⟨n, P, p, κ, π, coinsOf g ⟨⟨n, P.sent, π.leaf, π.later⟩, π.pairs, π.last⟩⟩
theorem Proved.checks {j : Place Γ} {x : Part} {n : Name Γ} {P : Relation.Public} {a : Secret Γ} {π : Proof}
    (h : Proved g L j T x n P a π) (dev : Relation.dev Γ.row ≤ 0.17)
    (fair : ∀ ϱ ∈ (Γ.draws.radius a.held).support, (secrets x a ϱ (masks j (masksAt T L n j))).Honest Γ.row P) :
    let y := itemOf g n P j (fun t => x.kappa t + (masks j (masksAt T L n j)).kappa t) π
    (⟨y.κ, π.leaf, π.later⟩ : Sent).Lengths Γ.row ∧
    π.leaf = (fun e => a.leaf e - e.centre + (masks j (masksAt T L n j)).leaf e) ∧
    Relation.Holds Γ.row P (y.values T L) ∧ (y.values T L).score P = a.score ∧ y.delta T L = 0 := by
  obtain ⟨ϱ, hϱ, pass, len, -, e₁, e₂, t, s, c, e₃, e₄⟩ := h
  intro y
  have m := Squares.meets Γ.row P _ dev (fair ϱ hϱ) pass
  have e : (⟨y.κ, π.leaf, π.later⟩ : Sent) = ((secrets x a ϱ (masks j (masksAt T L n j))).filled Γ.row P).masked
    (masks j (masksAt T L n j)) := Sent.ext rfl e₁ e₂
  have v : y.values T L = (secrets x a ϱ (masks j (masksAt T L n j))).filled Γ.row P :=
    (congrArg (Relation.values j (masksAt T L n j)) e).trans (Relation.undone _ _ _ _ _ rfl)
  refine ⟨e ▸ len, e₁.trans (funext fun e => by cases e <;> rfl), v ▸ m.1, v ▸ m.2, ?_⟩
  have z := (can_serve.1 c).leaves (Folding.complete' two_ne 9 _ _ (claim_holds m.1 _ _))
  have f := fold_coins c
  rw [← e₁, ← e₂, ← e₃] at f
  have f' : y.coins.s = t.s := f
  rw [← e₁, ← e₂, ← e₃, ← e₄, ← f'] at z
  rw [Item.delta, v]
  exact z _
theorem points_share (y : Item Γ) : Γ.places.Shares univ Γ.row.f (y.pointAt T L) (y.delta T L) := by
  have k (m) := (Seeds.knownTo _ _ F Γ.places y.p (foldsAt T L y.name m)).1
  obtain ⟨c, c'⟩ := Relation.carries _ F Γ.places univ Γ.row.f Γ.row y.P _ _ (fun ρ => y.coins.w (.ofNat _ ρ.index)) _ _
    (Relation.pointsShare _ _ F Γ.places y.p (masksAt T L y.name y.p) ⟨y.κ, y.π.leaf, y.π.later⟩) (k none)
  refine Folding.affine' Γ.places univ Γ.row.f 9 _ _ _ _ _ _ _ _ (fun i h => ?_) (fun i h => ?_) c' fun l => ⟨k _, k _⟩
  · simp only [claim, seq, dif_pos (show i < 512 from h)]; exact (c _).1
  · simp only [claim, seq, dif_pos (show i < 512 from h)]; exact (c _).2
theorem parts_sum (h : 2 * Γ.row.f + 1 ≤ Γ.row.T) (s : Scene Γ) (z : ∀ p, (s.item p).delta T L = 0) (vw : Dig) (i : Place Γ) :
    ∑ j, s.partAt T L vw i j = keyAt T L vw i := by
  have := Seeds.partsSum _ _ F Γ.places i (cellsAt T L (.elem (.key vw (L.S i)))) (cellsAt T L (.elem (.blind vw (L.S i))))
    (pairAt T L (.elem (.pad vw (L.S i)))) _ _ h
    (Folding.affineTotal' Γ.places univ Γ.row.f _ s.γ _ (fun j p => (s.item p).pointAt T L j) fun p => points_share (s.item p))
  exact this.trans (by simp only [z, Folding.total, mul_zero, sum_const_zero, add_zero]; rfl)
end Pingo.Honest
