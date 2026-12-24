import KeyMoves.Proof.EnginePlan
import SeedEngine.Proof.Sharing

/-! # Points from a shift and pieces are the points that the key and the points of `C⁺` fix, up to upper digits -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical SeedEngine
open MoulinTables.Run (Joined Frame)
open MoulinTables.Run.Frame (coefficient)

section Points
variable {H R : Type} [CommRing R] (P : Points H R) {f : ℕ} {a : R}
theorem fill_add (B : Finset H) (v u : R) (y : H → R) (j : H) : P.fill a B (v + u) y j = P.fill a B v y j + P.fill a B u 0 j := by
  simp only [Points.fill, Pi.zero_apply, zero_mul, sum_const_zero]; ring
theorem fill_mul (B : Finset H) (c v : R) (y : H → R) (j : H) : P.fill a B (c * v) (fun i => c * y i) j = c * P.fill a B v y j := by
  simp only [Points.fill, mul_add, mul_sum, mul_assoc]
/-- A point from a shift and pieces lies on the polynomial through the sum and the points of `B`, which do not read the piece of `B`. -/
theorem point_fill [Fintype H] (h : P.Slot a) (B : Sets H f) (c : R) {p p' q : Sets H f → R} {j : H} (e : ∀ U, j ∉ U.1 → p U = q U)
    (e' : ∀ U, U ≠ B → p' U = q U) : c + P.point a p j = P.fill a B.1 (c + ∑ U, q U) (fun i => c + P.point a p' i) j := by
  obtain ⟨g, g₁, g₂, g₃⟩ := SeedEngine.Proof.onePolynomial H R P f a h q
  have sh : P.Shares a Set.univ #B.1 (fun i => c + P.point a q i) (c + ∑ U, q U) :=
    ⟨Polynomial.C c + g, by rw [B.2]; exact (Polynomial.natDegree_add_le _ _).trans (by simpa using g₁), by simp [g₂], fun i hi => by simp [g₃ i hi]⟩
  rw [(SeedEngine.Proof.readsOwn H R P f a j p q e).1, (SeedEngine.Proof.fills H R P a h B.1 _ _).2.2 _ (Set.subset_univ _) sh j trivial]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  simp only [(SeedEngine.Proof.readsOwn H R P f a i p' q fun U hU => e' U fun d => hU (d ▸ hi)).1]
end Points

variable {T : Sorts} {D : Design T} {g : ℕ} (π : Plan D g) (t : Team) (key : KeyOnly.Key) (Δ : T.V) (pc : t.G.Sets → T.V)
/-- All pieces, where the piece of `C⁺` makes the sum the key. -/
def Plan.full (U : t.G.Sets) : T.V := if U = t.C' then π.forms.of key.2 - Δ - ∑ X with X ≠ t.C', pc X else pc U
theorem Plan.full_sum : Δ + ∑ U, π.full t key Δ pc U = π.forms.of key.2 := by
  rw [← add_sum_erase _ _ (mem_univ t.C'), Plan.full, if_pos rfl,
    sum_congr (s₁ := univ.erase t.C') (f := π.full t key Δ pc) (g := pc) rfl fun U hU => if_neg (ne_of_mem_erase hU), ← filter_ne']
  abel
theorem Plan.full_map {M : Type} [AddCommGroup M] {ι : Type} (φ : T.V →+ ι → M) (i : ι) :
    φ Δ i + ∑ U, φ (π.full t key Δ pc U) i = φ (π.forms.of key.2) i := by
  rw [← π.full_sum t key Δ pc, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
/-- The sum of all least lifts is the coefficient plus upper digits. -/
theorem Plan.carry_eq (e : Frame.Entry) : ((π.forms.lift Δ e + ∑ U, π.forms.lift (π.full t key Δ pc U) e : ℕ) : ℤ) =
    coefficient key e + 2 ^ e.elim (fun _ => 17) (fun _ => 16) * π.carry key t Δ pc e := by
  have : (2 : ℤ) ^ e.elim (fun _ => 17) (fun _ => 16) ∣ ((π.forms.lift Δ e + ∑ U, π.forms.lift (π.full t key Δ pc U) e : ℕ) : ℤ) - coefficient key e := by
    rcases e with i | i
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd (((π.forms.lift Δ (.inl i) + ∑ U, π.forms.lift (π.full t key Δ pc U) (.inl i) : ℕ) : ℤ) -
        coefficient key (.inl i)) (2 ^ 17)).1 (by
          have h := π.full_map t key Δ pc π.forms.wide i
          rw [(π.forms.true _).1] at h
          simp only [Forms.lift, coefficient, Sum.elim_inl, Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_sum]
          exact sub_eq_zero.2 h)
      exact_mod_cast this
    · have := (ZMod.intCast_zmod_eq_zero_iff_dvd (((π.forms.lift Δ (.inr i) + ∑ U, π.forms.lift (π.full t key Δ pc U) (.inr i) : ℕ) : ℤ) -
        coefficient key (.inr i)) (2 ^ 16)).1 (by
          have h := π.full_map t key Δ pc π.forms.narrow i
          rw [(π.forms.true _).2.1] at h
          simp only [Forms.lift, coefficient, Sum.elim_inr, Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_sum, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_sum]
          exact sub_eq_zero.2 h)
      exact_mod_cast this
  rw [Plan.carry, ← sub_eq_iff_eq_add']
  exact (Int.mul_ediv_cancel' this).symm
/-- The points of `C⁺` that shift and pieces give. -/
def Plan.namedBy : t.Named := let at' := π.forms.share t Δ pc
  ({ s₁ := fun i j => (at' j).s₁ i, gram := fun i j => (at' j).gram i }, fun l j => (at' j).ring l)
theorem share_true {k : ℕ} {ε : ℝ} (J : Joined t.X k ε) (ϱ : t.G.Sets → T.V) (j : t.p.Party)
    (e : ∀ U, j ∉ U.1 → ϱ U = if U = t.C' then π.forms.of key.2 - Δ - ∑ X with X ≠ t.C', pc X else pc U) :
    (π.forms.share t Δ ϱ j).s₁ = (t.filled key (π.namedBy t Δ pc) j).s₁ ∧ (π.forms.share t Δ ϱ j).gram = (t.filled key (π.namedBy t Δ pc) j).gram ∧
    ∀ l, (π.forms.share t Δ ϱ j).ring l = (t.filled key (π.namedBy t Δ pc) j).ring l + t.F.words.pts.fill (t.F.words.slot l.1) t.C'.1
      (2 ^ l.2.elim (fun _ => 17) (fun _ => 16) * (π.carry key t Δ pc l.2 : ℤ)) 0 j := by
  have a {M : Type} (φ : T.V → M) (U) (hU : j ∉ U.1) : φ (ϱ U) = φ (π.full t key Δ pc U) := congrArg φ (e U hU)
  have b {M : Type} (φ : T.V → M) (U) (hU : U ≠ t.C') : φ (pc U) = φ (π.full t key Δ pc U) := congrArg φ (if_neg hU).symm
  refine ⟨funext fun s => funext fun l => ?_, funext fun i => ?_, fun l => ?_⟩
  · refine (point_fill _ (J.rings.lanes s) t.C' _ (a (π.forms.residue · l)) (b (π.forms.residue · l))).trans ?_
    rw [π.full_map t key Δ pc, (π.forms.true _).2.2.1]; rfl
  · refine (congrArg _ (point_fill _ J.rings.zero.2.1 t.C' _ (a fun v => t.F.R.up (π.forms.gram v i)) (b fun v => t.F.R.up (π.forms.gram v i)))).trans ?_
    rw [← map_sum, ← map_add, π.full_map t key Δ pc, (π.forms.true _).2.2.2]
    exact (fill_mul ..).symm.trans (by rw [← map_mul]; rfl)
  · refine (point_fill _ (t.F.words.isSlot l.1) t.C' _ (a fun v => (π.forms.lift v l.2 : t.F.words.R)) (b fun v => (π.forms.lift v l.2 : t.F.words.R))).trans ?_
    have := congrArg (Int.cast (R := t.F.words.R)) (π.carry_eq t key Δ pc l.2)
    simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum] at this
    rw [this, fill_add]; rfl
theorem upper_eq (j : t.p.Party) (c : Frame.Entry → ℤ) (n : t.F.R.Slot × Frame.Entry → t.p.Party → t.F.words.R) (l) :
    t.upper (fun o => o.elim (fun l i => if i = j then (c l.2 : t.F.words.R) else 0) fun _ => n) l = 2 ^ l.2.elim (fun _ => 17) (fun _ => 16) * (c l.2 : t.F.words.R) := by
  simp only [Team.upper, Option.elim, sum_ite_eq', mem_univ, if_true]
  rw [← map_intCast t.F.words.alg, t.F.words.pr_alg]

end KeyMoves.OnEngine
