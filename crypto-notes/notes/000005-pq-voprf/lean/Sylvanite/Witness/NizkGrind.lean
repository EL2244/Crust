import Sylvanite.Witness.NizkForge
/-!
A prover for false statements of tail B. It adds to each `Q_j` a multiple of a polynomial that
vanishes at `dq` positions, so that the sums come out right, and looks for a nonce whose positions
all lie among those.
-/
set_option linter.unusedSectionVars false
open ENNReal Polynomial
namespace Sylvanite.Witness.Cheat
open Nizk Privacy Final

section Positions
variable {X : Type} [Fintype X] [Nonempty X] {grind : X → Bool} {pos : X → Option (List ℕ)}
  {logN l g : ℕ}

/-- The nonce passes the grinding test and all its positions lie in `S`. -/
def inside (grind : X → Bool) (pos : X → Option (List ℕ)) (S : Finset ℕ) (x : X) : Bool :=
  grind x && (pos x).any fun p => p.all (· ∈ S)

theorem inside_spec {S x} (h : inside grind pos S x = true) :
    grind x = true ∧ ∃ p, pos x = some p ∧ ∀ i ∈ p, i ∈ S := by
  simp only [inside, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

/-- The upper bound on each set of positions gives a lower bound on those inside `S`. -/
theorem inside_ge (h : PosOk grind pos logN l g) {S : Finset ℕ} (hS : S ⊆ Finset.range (2 ^ logN))
    (hl : l ≤ 2 ^ logN) {φ : ℝ≥0∞} (hg : Pr (U X) (fun x => grind x = true) = (2 ^ g)⁻¹)
    (hn : Pr (U X) (fun x => grind x = true ∧ pos x = none) ≤ φ) :
    (S.card.choose l : ℝ≥0∞) / (2 ^ g * (2 ^ logN).choose l : ℕ) ≤
      Pr (U X) (fun x => inside grind pos S x = true) + φ := by
  classical
  set u : ℝ≥0∞ := ((2 ^ g * (2 ^ logN).choose l : ℕ) : ℝ≥0∞)⁻¹
  let A := (Finset.range (2 ^ logN)).powersetCard l \ S.powersetCard l
  have sub : S.powersetCard l ⊆ (Finset.range (2 ^ logN)).powersetCard l := Finset.powersetCard_mono hS
  have hA : A.card + S.card.choose l = (2 ^ logN).choose l := by
    rw [← Finset.card_powersetCard, Finset.card_sdiff_add_card_eq_card sub, Finset.card_powersetCard,
      Finset.card_range]
  have pos0 : 0 < (2 ^ logN).choose l := Nat.choose_pos hl
  have hu : u ≠ ⊤ := ENNReal.inv_ne_top.2 (by positivity)
  have all : (A.card : ℝ≥0∞) * u + S.card.choose l * u = (2 ^ g)⁻¹ := by
    rw [← add_mul, ← Nat.cast_add, hA]
    simp only [u, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
      ENNReal.mul_inv_cancel (by exact_mod_cast pos0.ne') (by simp), mul_one]
  have out : Pr (U X) (fun x => ∃ T ∈ A, grind x = true ∧ pos x = some (T.sort (· ≤ ·))) ≤ A.card * u :=
    Pr_exists_mem_le_card _ _ _ fun T _ => h.unif _
  have cover : Pr (U X) (fun x => grind x = true) ≤ A.card * u +
      (Pr (U X) (fun x => inside grind pos S x = true) + φ) := by
    refine (Pr_mono' _ (F := fun x => (∃ T ∈ A, grind x = true ∧ pos x = some (T.sort (· ≤ ·))) ∨
      (inside grind pos S x = true ∨ (grind x = true ∧ pos x = none))) fun x hx => ?_).trans
      ((Pr_or ..).trans (add_le_add out ((Pr_or ..).trans (add_le_add le_rfl hn))))
    rcases e : pos x with _ | p
    · exact .inr (.inr ⟨hx, rfl⟩)
    by_cases hp : ∀ i ∈ p, i ∈ S
    · exact .inr (.inl (by simpa [inside, hx, e] using hp))
    obtain ⟨hl, hs, hlt⟩ := h.shape x p e
    have hn : p.Nodup := hs.imp Nat.ne_of_lt
    refine .inl ⟨p.toFinset, Finset.mem_sdiff.2 ⟨Finset.mem_powersetCard.2
      ⟨fun i hi => Finset.mem_range.2 (hlt i (List.mem_toFinset.1 hi)), ?_⟩, fun m =>
      hp fun i hi => (Finset.mem_powersetCard.1 m).1 (List.mem_toFinset.2 hi)⟩, hx, ?_⟩
    · rw [List.toFinset_card_of_nodup hn, hl]
    · rw [(List.toFinset_sort _ hn).2 (hs.imp Nat.le_of_lt)]
  rw [hg, ← all] at cover
  rw [div_eq_mul_inv]
  exact (ENNReal.add_le_add_iff_left (by finiteness)).1 cover

theorem miss_le {p : X → Bool} {a : ℝ≥0∞} {n : ℕ} (h : a ≤ Pr (U X) fun x => p x = true)
    (hn : n * a ≤ 1) : Pr (U X) (fun x => p x = false) ^ n ≤ 1 - n * a / 2 := by
  have e : Pr (U X) (fun x => p x = false) ≤ 1 - a := by
    have := Pr_add_not (U X) fun x => p x = true
    simp only [Bool.not_eq_true] at this
    exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top one_ne_top (h.trans (Pr_le_one ..)))
      ((add_le_add h le_rfl).trans this.le)
  refine (pow_le_pow_left' e n).trans ?_
  have a1 : a ≤ 1 := h.trans (Pr_le_one ..)
  lift a to NNReal using ne_top_of_le_ne_top one_ne_top a1
  have a1' : (a : ℝ) ≤ 1 := by exact_mod_cast a1
  have hn' : (n : ℝ) * a ≤ 1 := by exact_mod_cast hn
  have a0 : (0 : ℝ) ≤ a := a.2
  have b : (1 + (n : ℝ) * a) * (1 - a) ^ n ≤ 1 := by
    calc _ ≤ (1 + (a : ℝ)) ^ n * (1 - a) ^ n := by
          gcongr; exact one_add_mul_le_pow (by linarith) n
      _ = (1 - (a : ℝ) ^ 2) ^ n := by rw [← mul_pow]; ring_nf
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have c : (1 - (a : ℝ)) ^ n ≤ 1 - n * a / 2 := by
    have : 0 ≤ (1 - (a : ℝ)) ^ n := pow_nonneg (by linarith) _
    have na : 0 ≤ (n : ℝ) * a := by positivity
    nlinarith [mul_nonneg na (sub_nonneg.2 hn')]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le a1 one_ne_top, ENNReal.toReal_sub_of_le
      ((ENNReal.half_le_self).trans hn) one_ne_top]
  simpa using c
end Positions

section TailB
variable {F St X Con Grp : Type} [Field F] [Fintype F] [DecidableEq F] [Inhabited X] [Fintype X]
  [Fintype Con] [DecidableEq Con] [Fintype Grp] {m k l η nz ρ nb dq g : ℕ}
  (T : TailB F St X Con Grp m k l η nz ρ nb dq)

/-- `Z` has degree at most `dq`, vanishes on `S` and has a nonzero sum over `Ω`. -/
structure Patch (S : Finset ℕ) (Z : F[X]) : Prop where
  deg : Z.natDegree ≤ dq
  zero : ∀ i ∈ S, Z.eval (T.pt i) = 0
  sum : T.sumΩ Z ≠ 0

/-- The Lagrange polynomials of `dq + 1` points add up to 1, so one of them has a nonzero sum. -/
theorem exists_patch (wf : T.Wf g) (hd : dq < 2 ^ T.logN) :
    ∃ S Z, S ⊆ Finset.range (2 ^ T.logN) ∧ S.card = dq ∧ Patch T S Z := by
  let s := Finset.range (dq + 1)
  have sub : s ⊆ Finset.range (2 ^ T.logN) := Finset.range_mono hd
  have inj : Set.InjOn T.pt s := wf.pt_inj.mono sub
  obtain ⟨j, hj, e⟩ : ∃ j ∈ s, T.sumΩ (Lagrange.basis s T.pt j) ≠ 0 := by
    by_contra! h
    have : T.sumΩ (∑ j ∈ s, Lagrange.basis s T.pt j) = 0 := by
      rw [← Finset.sum_eq_zero h]
      simp only [TailB.sumΩ, eval_finsetSum]; exact Finset.sum_comm
    rw [Lagrange.sum_basis inj ⟨0, by simp [s]⟩] at this
    exact wf.k_ne (by simpa [TailB.sumΩ] using this)
  refine ⟨s.erase j, _, (Finset.erase_subset ..).trans sub, by simp [Finset.card_erase_of_mem hj, s],
    by rw [Lagrange.natDegree_basis inj hj]; simp [s], fun i hi => ?_, e⟩
  exact Lagrange.eval_basis_of_ne (Finset.ne_of_mem_erase hi).symm (Finset.mem_of_mem_erase hi)

/-- The honest messages, with each `Q_j` moved to the sum that the verifier expects. -/
noncomputable def repair (Z : F[X]) (st : St) (W : Fin m → Fin k → F) (c : TailB.Coins F m k l η ρ nb)
    (xs : List X) : TailB.Msg F (k + l) η nz ρ dq :=
  match T.msg st W c xs with
  | .q Q => .q fun j => toFn _ (ofFn _ (Q j) + C ((T.formT st (xs.getD 1 default) (T.chalβ xs j)
      (T.front.proj st (xs.getD 1 default) W) - T.sumΩ (ofFn _ (Q j))) / T.sumΩ Z) * Z)
  | a => a

variable {T} {S : Finset ℕ} {Z : F[X]} (wf : T.Wf g) (hZ : Patch T S Z)
include wf hZ

theorem repair_works (st W) : Passes T.iop (repair T Z) (inside T.grind T.pos S) st W ∧
    Opens T.iop (repair T Z) (inside T.grind T.pos S) st W := by
  have key : ∀ c x₀ x₁ x₂, ∃ (Q : Fin ρ → F[X]) (γ : Fin ρ → F),
      (aim T.iop (repair T Z) (inside T.grind T.pos S)).transcript st W c [x₀, x₁, x₂] =
        [.c (degMsg (T.chalΓ [x₀, x₁, x₂]) (T.rows W c) c.M), .z (T.front.proj st x₁ W),
          .q fun j => toFn _ (Q j + C (γ j) * Z)] ∧
      ∀ j, ofFn _ (toFn (dq + 1) (Q j + C (γ j) * Z)) = Q j + C (γ j) * Z ∧
        Q j = T.rowA c j + T.shifted (TailB.rowB c j) +
          T.body st x₁ (T.chalβ [x₀, x₁, x₂] j) (T.rowW W c.r) ∧
        γ j * T.sumΩ Z = T.formT st x₁ (T.chalβ [x₀, x₁, x₂] j) (T.front.proj st x₁ W) - T.sumΩ (Q j) := by
    intro c x₀ x₁ x₂
    refine ⟨_, _, rfl, fun j => ⟨?_, ?_, div_mul_cancel₀ _ hZ.sum⟩⟩
    · exact ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le ((natDegree_add_le _ _).trans
        (max_le (TailB.natDegree_ofFn_le _ _) ((natDegree_C_mul_le _ _).trans hZ.deg))))
    refine ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le ?_)
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact (T.natDegree_rows wf.ω_inj W c (.inr j)).trans (by have := wf.deg_lin; omega)
    · exact T.natDegree_shifted wf.shift_le fun s => TailB.natDegree_ofFn_le _ _
    · exact T.natDegree_body wf.ω_inj wf.deg_lin wf.deg_quad _ _ _
        fun i => T.natDegree_rowW wf.ω_inj _ _ _
  refine ⟨⟨fun x h => (inside_spec h).1, fun c xs hx _ => ?_⟩, fun c xs hx _ x p hg hp i hi => ?_⟩
  all_goals
    obtain ⟨x₀, x₁, x₂, rfl⟩ := List.length_eq_three.1 hx
    obtain ⟨Q, γ, ht, h⟩ := key c x₀ x₁ x₂
    rw [ht]
  · simp only [TailB.iop, TailB.final, decide_eq_true_eq]
    intro j
    change T.sumΩ (ofFn _ (toFn _ _)) = T.formT st x₁ (T.chalβ [x₀, x₁, x₂] j) (T.front.proj st x₁ W)
    have : T.sumΩ (C (γ j) * Z) = γ j * T.sumΩ Z := by simp [TailB.sumΩ, Finset.mul_sum]
    rw [(h j).1, TailB.sumΩ_add, this, (h j).2.2]; ring
  · obtain ⟨-, p', hp', hS⟩ := inside_spec hg
    obtain rfl : p' = p := Option.some.inj (hp'.symm.trans hp)
    change fillLeaf _ (degMsg _ (T.rows W c) c.M) (T.pt i) _ = leafAt (T.rows W c) c.M (T.pt i)
    rw [← fillLeaf_degMsg (Γ := T.chalΓ [x₀, x₁, x₂]) (T.natDegree_rows wf.ω_inj W c)]
    congr 1
    funext r
    rcases r with r | j
    · rfl
    · change (ofFn _ (toFn _ _)).eval _ - _ - T.bodyAt st x₁ (T.chalβ [x₀, x₁, x₂] j) _ _ = _
      rw [(h j).1, (h j).2.1]
      simp only [eval_add, eval_mul, hZ.zero i (hS i hi), TailB.eval_shifted, TailB.eval_body,
        TailB.iop, leafAt, TailB.rows]
      ring

omit hZ in
/-- The prover restarts if no nonce has its positions in `S`, and otherwise almost never. -/
theorem repair_fails [DecidableEq (Q St (TailB.Msg F (k + l) η nz ρ dq) (Leaf F (TailB.Row m ρ nb) η) Digest)]
    {φΓ φβ : ℝ≥0∞} (hΓ : Pr (U X) (fun x => T.decΓ x = none) ≤ φΓ)
    (hβ : Pr (U X) (fun x => T.decβ x = none) ≤ φβ) {st W}
    (hz : ∀ x, T.front.zok st (T.front.proj st x W) = true) (L) (hL : L.length ≤ 0) :
    Pr ((forger (aim T.iop (repair T Z) (inside T.grind T.pos S)) st W).run (ro (unif _)) L)
      (fun o => o.1 = none) ≤ (φΓ + φβ) +
      Pr (U X) (fun x => inside T.grind T.pos S x = false) ^ T.maxNonce +
      (((Fintype.card F : ℝ≥0∞) ^ η)⁻¹ + (Fintype.card Digest : ℝ≥0∞)⁻¹) := by
  have : Inhabited (TailB.Msg F (k + l) η nz ρ dq) := ⟨.z 0⟩
  have : Inhabited F := ⟨0⟩
  let φ : ℕ → ℝ≥0∞
    | 0 => φΓ
    | 1 => 0
    | _ => φβ
  refine (aim_fails (φ := φ) (φp := 0) (TailB.hvzk wf).fresh (fun c xs hx => ?_)
    ((Pr_eq_zero _ fun x h => ?_).trans_le zero_le) L hL).trans (le_of_eq ?_)
  · match xs, hx with
    | [], _ => exact (Pr_isSome_false _).trans_le hΓ
    | [_], _ => exact (Pr_eq_zero _ fun x h => by cases (hz x).symm.trans h).le
    | [_, _], _ => exact (Pr_isSome_false _).trans_le hβ
    | _ :: _ :: _ :: _, hx => exact absurd (show _ < 3 from hx) (by simp)
  · obtain ⟨-, p, hp, -⟩ := inside_spec h.1
    cases hp.symm.trans h.2
  · change ∑ i ∈ Finset.range 3, φ i + _ + _ = _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, φ]
    simp only [zero_add, add_zero, Nat.cast_one, one_mul]
    rfl

end TailB
end Sylvanite.Witness.Cheat
