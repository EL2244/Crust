import LowerBounds.Aggregate.Quantum.Statement.Hedged
import LowerBounds.Aggregate.Quantum.Proof.Size
import LowerBounds.Aggregate.Proof.World
import Quantum.Lift.Proof.Layers
/-! # From hedged nonces to private nonces, and the numbers of ML-DSA-65

Start from the game with private nonces, draw `rnd` and a nonce seed for each signer, and write seeds and nonces into the two
tables. The game does not read these draws, so its mean weight on the written places is small. -/
noncomputable section
namespace LowerBounds.Aggregate.Quantum
open Classical Function Finset _root_.Quantum
open _root_.Quantum.Textbook (pr ind pr_eq avg_ne_top)
open Common (Two Prog fixed)
set_option exponentiation.threshold 7000

section Tables
variable {X C Z α β γ : Type} {V : Z → Type} {R : X → Type} {S : Regs}
/-- The challenge hash and the further oracles as one. -/
def both (H : X → C) (g : (z : Z) → V z) : (x : X ⊕ Z) → Two (fun _ => C) V x
  | .inl x => H x
  | .inr z => g z
theorem fixed_fixSide (H : X → C) (g : (z : Z) → V z) (p : Prog (X ⊕ Z) (Two (fun _ => C) V) α) :
    fixed H (fixSide g p) = fixed (both H g) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask x k ih => rcases x with x | z <;> exact ih _
theorem law_fixSide (H : X → C) (g : (z : Z) → V z) (t : Tree S (X ⊕ Z) (Two (fun _ => C) V) α) (ψ) :
    law H (t.fixSide g) ψ = law (both H g) t ψ := by rw [law, shadow_fixSide, fixed_fixSide, law]
theorem fix_andThen (g : (z : Z) → V z) (t : Tree S (X ⊕ Z) (Two R V) α) (k : α → Tree S (X ⊕ Z) (Two R V) β) :
    (andThen t k).fixSide g = andThen (t.fixSide g) fun a => (k a).fixSide g := by
  induction t with
  | ret a => rfl
  | draw p f ih => exact congrArg (Tree.draw p) (funext ih)
  | ask x f ih =>
    rcases x with x | z
    exacts [congrArg (Tree.ask x) (funext ih), ih _]
  | act m op f ih => exact congrArg (Tree.act m op) (funext ih)
  | layer l f t ih => exact congrArg (Tree.layer l _) ih
theorem andThen_ret (t : Tree S X R α) (f : α → β) (k : β → Tree S X R γ) :
    andThen (andThen t fun a => .ret (f a)) k = andThen t fun a => k (f a) := by
  induction t with
  | ret a => rfl
  | draw p f ih => exact congrArg (Tree.draw p) (funext ih)
  | ask x f ih => exact congrArg (Tree.ask x) (funext ih)
  | act m op f ih => exact congrArg (Tree.act m op) (funext ih)
  | layer l f t ih => exact congrArg (Tree.layer l _) ih
theorem fits_fixSide (g : (z : Z) → V z) {t : Tree S (X ⊕ Z) (Two R V) α} {q d h} (c : Fits t q d h) : Fits (t.fixSide g) q d h :=
  Lifting.caps_fixSide (fun _ => rfl) g (fun f u => Lifting.plain_fixSide g (by
    rwa [show (Sum.elim (fun _ => true) fun _ => true : X ⊕ Z → Bool) = fun _ => true from funext fun x => by cases x <;> rfl])) c
theorem pr_not (p : PMF α) (E : α → Prop) : (pr p fun a => ¬ E a) = 1 - pr p E := by
  rw [eq_sub_iff_add_eq, pr_eq, pr_eq, ← ENNReal.toReal_add (avg_ne_top _ _) (avg_ne_top _ _), Common.avg, Common.avg,
    ← Reset.wsum_add, tsum_congr (g := fun a => p a * 1) fun a => by by_cases e : E a <;> simp [ind, e], Reset.psum_const]
  rfl

variable {U B V Y Ω I : Type} {N : ℕ} (P : Parties3 X C U B V Y Ω I N)
theorem run_tabled (H H' : X → C) (ω σ) :
    (tabled P).run H H' ω σ = P.run (both H (side ω.2)) (both H' (side ω.2)) ω.1 σ := by
  simp only [Parties.run, tabled, andThen_ret, ← law_fixSide, fix_andThen, Tree.fixSide]
theorem counts_tabled {Q q d h} (c : P.Counts Q q d h) : (tabled P).Counts Q q d h := by
  obtain ⟨n, n', h1, h2, h3⟩ := c.all
  refine ⟨c.unit, ⟨c.ver.1, fun st a => fits_fixSide _ (c.ver.2 _ _)⟩, n, n', h1, fun ω => ?_, fun p σ => ?_⟩
  · obtain ⟨a, b, l, f⟩ := h2 ω.1
    exact ⟨a, b, l, fits_andThen (q' := 0) (d' := 0) (h' := 0) (fits_fixSide _ f) fun _ => trivial⟩
  · obtain ⟨a, b, l, f⟩ := h3 p.1 σ
    exact ⟨a, b, l, fits_fixSide _ f⟩
end Tables

section Means
variable {Z T : Type} [Fintype Z] [Fintype T] {N : ℕ}
theorem Ex_le_of_leftInv (Φ Ψ : Z → Z) (E : Z → Prop) (hinv : ∀ z, E z → Ψ (Φ z) = z) {f : Z → ℝ} (hf : ∀ z, 0 ≤ f z) :
    (Ex fun z => if E z then f (Φ z) else 0) ≤ Ex f := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← sum_filter, ← sum_image (f := f) fun a ha b hb e => by
    rw [← hinv a (mem_filter.1 (mem_coe.1 ha)).2, e, hinv b (mem_filter.1 (mem_coe.1 hb)).2]]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hf z
theorem Ex_one_sub [Nonempty Z] (f : Z → ℝ) : (Ex fun z => 1 - f z) = 1 - Ex f := by
  rw [eq_sub_iff_add_eq, ← Ex_add]; simp only [sub_add_cancel, Ex_const]
variable [Nonempty Z] [Nonempty T] (l : Lens Z (Fin N → T))
theorem Pr_names (t : T) : (Pr fun z => ∃ j, t = l.get z j) ≤ N * (1 / Fintype.card T) :=
  (Pr_exists_fin _).trans ((sum_le_sum fun j _ => ((l.comp (Lens.at j)).Pr_get (t = ·)).trans_le
    (Pr_le_inv fun _ _ ha hb => ha.symm.trans hb)).trans (by simp))
theorem Pr_twice : (Pr fun z => ¬ Injective (l.get z)) ≤ N * N * (1 / Fintype.card T) := by
  refine (Pr_mono (F := fun z => ∃ j, l.get z j ∈ (univ.erase j).image (l.get z)) fun z hz => ?_).trans
    ((Pr_exists_fin _).trans ((sum_le_sum fun j _ => (l.comp (Lens.at j)).Pr_hit (fun z => (univ.erase j).image (l.get z))
      (fun z t => ?_) (n := N) fun z => ?_).trans (by simp [div_eq_mul_inv, mul_assoc])))
  · obtain ⟨i, j, h1, h2⟩ := not_injective_iff.1 hz
    exact ⟨j, mem_image.2 ⟨i, mem_erase.2 ⟨h2, mem_univ _⟩, h1⟩⟩
  · simp only [Lens.comp, Lens.at, l.get_set]
    exact image_congr fun i hi => update_of_ne (ne_of_mem_erase (mem_coe.1 hi)) _ _
  · exact_mod_cast card_image_le.trans (card_erase_le.trans (by simp))
end Means

section Transfer
variable {K Pk Y W C S M D F Ks Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Ks] [Fintype Rn] [Fintype B]
  [Nonempty Y] [Nonempty B] (A : Hedged K Y W C S M D Ks Rn B N L)
  {P : Parties3 (D × W) C (Ks × Rn × D) B (B × Fin L) Y A.Ω (Fin N → Option S) N}
/-- The calls that name a value `rnd` or a nonce seed of some signer. -/
def Names (y : (Fin N → Rn) × (Fin N → B)) : (D × W) ⊕ (Ks × Rn × D) ⊕ B × Fin L → Prop
  | .inl _ => False
  | .inr (.inl u) => ∃ j, u.2.1 = y.1 j
  | .inr (.inr v) => ∃ j, v.1 = y.2 j
variable [Fintype W] [Fintype C] [Fintype F] [Nonempty Rn] [Nonempty C] [Nonempty F] {n n' q d h : ℕ} (c : P.Limits n n' q d h)
include c
/-- An event of a run is at most `ζ` likelier with private nonces. -/
theorem transfer (dg : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → Fin N → D) (hd : ∀ z T ys, dg (A.withT z T ys) = dg z)
    (H' : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → D × W → C) (σ : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → _)
    (E : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → Outcome N → Prop) (hH : ∀ z T, H' (A.withT z T z.ys) = H' z)
    (hσ : ∀ z T, σ (A.withT z T z.ys) = σ z) (hE : ∀ z T, E (A.withT z T z.ys) = E z) :
    let g := fun z => pr ((tabled P).run z.H (H' z) z.ω (σ z)) (E z)
    let k : ℝ := 1 / Fintype.card Rn + 1 / Fintype.card B
    Ex g ≤ (Ex fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) => g (A.derive p.1 p.2 (dg p.1))) +
      (N * N * k + 2 * (n + n' + (q + h) : ℕ) * √(N * k)) := by
  intro g k
  have hg (z) : g z = P.chance (both z.H (side z.ω.2)) (both (H' z) (side z.ω.2)) (both z.H (side z.ω.2)) z.ω.1 (σ z) (E z) :=
    (congrArg (pr · _) (run_tabled P ..)).trans (Parties.pr_run c ..)
  have g0 (z) : 0 ≤ g z := ENNReal.toReal_nonneg
  have g1 (z) : g z ≤ 1 := (hg z).trans_le (Parties.chance_le_one c ..)
  let Z := Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) × (Fin N → B)
  let π : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L → (Fin N → Rn) → Fin N → Ks × Rn × D := fun z rnd j =>
    (A.stored z.ω.1 j, rnd j, dg z j)
  let τ : (Fin N → B) → Fin N × Fin L → B × Fin L := fun b x => (b x.1, x.2)
  let T : Z → _ := fun w => (extend (π w.1 w.2.1) w.2.2 w.1.ω.2.1, extend (τ w.2.2) (fun x => w.1.ys x.1 x.2) w.1.ω.2.2)
  let Φ : Z → Z := fun w => (A.withT w.1 (T w) fun j i => w.1.ω.2.2 (τ w.2.2 (j, i)), w.2.1, fun j => w.1.ω.2.1 (π w.1 w.2.1 j))
  let Ψ : Z → Z := fun w =>
    let b := fun j => w.1.ω.2.1 (π w.1 w.2.1 j)
    (A.withT w.1 (extend (π w.1 w.2.1) w.2.2 w.1.ω.2.1, extend (τ b) (fun x => w.1.ys x.1 x.2) w.1.ω.2.2)
      fun j i => w.1.ω.2.2 (τ b (j, i)), w.2.1, b)
  let Ok : (Fin N → Rn) × (Fin N → B) → Prop := fun y => Injective y.1 ∧ Injective y.2
  have i1 (z) {rnd b} (o : Ok (rnd, b)) : Injective (π z rnd) := fun i j e => o.1 (congrArg (·.2.1) e)
  have i2 {rnd b} (o : Ok (rnd, b)) : Injective (τ b) := fun x y e =>
    Prod.ext (o.2 (congrArg Prod.fst e)) (congrArg (fun p : B × Fin L => p.2) e)
  have main : (Ex fun w : Z => if Ok w.2 then g (A.withT w.1 (T w) w.1.ys) else 0) ≤
      Ex fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) => g (A.derive p.1 p.2 (dg p.1)) := by
    refine le_trans (le_of_eq (congrArg Ex (funext ?_))) ((Ex_le_of_leftInv Φ Ψ (fun w => Ok w.2) ?_
      (f := fun w => g (A.derive w.1 w.2.1 (dg w.1))) fun w => g0 _).trans (le_of_eq ?_))
    · rintro ⟨z, rnd, b⟩
      by_cases o : Ok (rnd, b)
      · rw [if_pos o, if_pos o]
        refine congrArg g ?_
        simp only [Φ, T, Hedged.derive, hd]
        simp only [Hedged.withT]
        congr 1
        funext j i
        rw [show (A.stored z.ω.1 j, rnd j, dg z j) = π z rnd j from rfl, (i1 z o).extend_apply,
          show (b j, i) = τ b (j, i) from rfl, (i2 o).extend_apply]
      · rw [if_neg o, if_neg o]
    · rintro ⟨z, rnd, b⟩ o
      have e1 : π (Φ (z, rnd, b)).1 rnd = π z rnd := by funext j; simp only [π, Φ, hd]; rfl
      have e2 : (fun j => extend (π z rnd) b z.ω.2.1 (π z rnd j)) = b := funext fun j => (i1 z o).extend_apply _ _ _
      show Ψ (Φ (z, rnd, b)) = (z, rnd, b)
      simp only [Ψ, show (Φ (z, rnd, b)).2.1 = rnd from rfl, e1]
      simp only [Φ, T, Hedged.withT, e2, extend_back (i1 z o), (i2 o).extend_apply]
      rw [show (fun x : Fin N × Fin L => z.ω.2.2 (τ b (x.1, x.2))) = fun x => z.ω.2.2 (τ b x) from rfl, extend_back (i2 o)]
      rfl
    · rw [Ex_prod, Ex_prod]
      refine congrArg Ex (funext fun z => ?_)
      rw [Ex_prod]; simp only [Ex_const]
  have k1 : (0 : ℝ) ≤ 1 / Fintype.card Rn := by positivity
  have k2 : (0 : ℝ) ≤ 1 / Fintype.card B := by positivity
  have bad : (Pr fun y => ¬ Ok y) ≤ N * N * k := (Pr_mono fun y hy => not_and_or.1 hy).trans ((Pr_or _ _).trans
    ((add_le_add (Pr_twice Lens.fst) (Pr_twice Lens.snd)).trans (mul_add ..).ge))
  have few (x : (D × W) ⊕ (Ks × Rn × D) ⊕ B × Fin L) : (Pr fun y : (Fin N → Rn) × (Fin N → B) => Names y x) ≤ N * k := by
    rcases x with x | u | v
    · exact Pr_false.trans_le (by positivity)
    · exact (Pr_names Lens.fst u.2.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right k2) (Nat.cast_nonneg N))
    · exact (Pr_names Lens.snd v.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left k1) (Nat.cast_nonneg N))
  have agree (w : Z) (H : D × W → C) (x) (hx : x ∉ {x | Names w.2 x}) : both H (side (T w)) x = both H (side w.1.ω.2) x := by
    rcases x with x | u | v
    · rfl
    · exact extend_apply' _ _ _ fun ⟨j, e⟩ => hx ⟨j, (congrArg (·.2.1) e).symm⟩
    · exact extend_apply' (f := τ w.2.2) (fun x => w.1.ys x.1 x.2) w.1.ω.2.2 v fun ⟨y, e⟩ => hx ⟨y.1, (congrArg Prod.fst e).symm⟩
  have near : (Ex fun w : Z => if Ok w.2 then g w.1 else 0) ≤ _ + 2 * (n + n' + (q + h) : ℕ) * √(N * k) :=
    le_root (Ex_le_of_le fun w => by split_ifs; exacts [g1 _, zero_le_one]) (Ex_nonneg fun p => g0 _) (by positivity) fun r h0 h1 => by
    let a := fun z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L => P.w₁ (both z.H (side z.ω.2)) z.ω.1
    let a' := fun z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L =>
      P.w₂ (both z.H (side z.ω.2)) (both (H' z) (side z.ω.2)) (both z.H (side z.ω.2)) z.ω.1 (σ z)
    refine (Ex_mono (h := fun w : Z => (if Ok w.2 then g (A.withT w.1 (T w) w.1.ys) else 0) + ((n + n' + (q + h) : ℕ) * r +
      1 / r * (within (Names w.2) (a w.1) + within (Names w.2) (a' w.1)))) fun w => ?_).trans ?_
    · split_ifs
      · rw [hg, hg, hH, hσ, hE]
        exact Parties.chance_change c (agree w _) (agree w _) (agree w _) _ _ _ h0 h1
      · exact add_nonneg le_rfl (add_nonneg (by positivity) (mul_nonneg (by positivity) (add_nonneg
          (within_nonneg _ fun _ => ENNReal.toReal_nonneg) (within_nonneg _ fun _ => ENNReal.toReal_nonneg))))
    · rw [Ex_add, Ex_add, Ex_const, Ex_const_mul]
      refine add_le_add main (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
      rw [Ex_prod]
      refine Ex_le_of_le fun z => ?_
      rw [Ex_add, add_assoc n, Nat.cast_add n, mul_add (N * k)]
      exact add_le_add ((Ex_hit Names (f := a z) (fun _ => ENNReal.toReal_nonneg) few).trans
        (mul_le_mul_of_nonneg_left (Parties.w₁_total c ..) (by positivity)))
        ((Ex_hit Names (f := a' z) (fun _ => ENNReal.toReal_nonneg) few).trans
          (mul_le_mul_of_nonneg_left (Parties.w₂_total c ..) (by positivity)))
  have split : Ex g ≤ (Ex fun w : Z => if Ok w.2 then g w.1 else 0) + Pr fun y => ¬ Ok y := by
    rw [← (Lens.fst (B := Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L) (X := (Fin N → Rn) × (Fin N → B))).Ex_get g,
      ← (Lens.snd (X := Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L)).Pr_get fun y => ¬ Ok y, Pr_eq_Ex, ← Ex_add]
    refine Ex_mono fun w => ?_
    by_cases o : Ok w.2
    · exact (if_pos o).ge.trans (le_add_of_nonneg_right (by split_ifs <;> norm_num))
    · exact (g1 _).trans ((if_pos o).ge.trans (le_add_of_nonneg_left (if_neg o).ge))
  linarith
end Transfer

theorem hedging_holds : Hedging := by
  intro K Pk Y W C S M D F Ks Rn B _ _ _ _ _ _ _ _ _ _ _ _ _ N L G A P pick T Q q d h len δ ε hC hS k ζ
  obtain ⟨n, n', hQ, c⟩ := hC.limits
  have up : N * N * k + 2 * (n + n' + (q + h) : ℕ) * √(N * k) ≤ ζ := add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hQ) zero_le_two) (Real.sqrt_nonneg _)) _
  refine ⟨counts_tabled P hC, ?_, fun j => ?_⟩
  · have t := (transfer A c (F := F) (fun z => A.scheme.mu z.ω) (fun _ _ _ => rfl) (fun z => z.H) (A.scheme.sigs G)
      (fun z o => ¬ Good T len (A.scheme.sigs G z) o) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl).trans (add_le_add_right up _)
    simp only [pr_not, Ex_one_sub] at t
    have h1 : 1 - δ ≤ Ex fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) =>
      succeeds G A.scheme (tabled P) T len (A.derive p.1 p.2 (A.scheme.mu p.1.ω)) := hS.complete
    show _ ≤ Ex fun z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L => succeeds G A.scheme (tabled P) T len z
    have t' : 1 - (Ex fun z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L => succeeds G A.scheme (tabled P) T len z) ≤
      1 - (Ex fun p : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L × (Fin N → Rn) =>
        succeeds G A.scheme (tabled P) T len (A.derive p.1 p.2 (A.scheme.mu p.1.ω))) + ζ := t
    linarith
  · let o := fun z : Coins A.scheme.Ω (D × W) C A.scheme.R Y F N L => A.scheme.sigOn G z j (A.scheme.digest z.ω j (pick z.f))
    have t := transfer A c (fun z => update (A.scheme.mu z.ω) j (A.digest z.ω.1 j (pick z.f))) (fun _ _ _ => rfl)
      (fun z => (o z).elim z.H fun s => update z.H (A.scheme.mu z.ω j, G.point (G.pub (A.scheme.key z.ω j)) s) (G.hash s))
      (fun z => update (A.scheme.sigs G z) j (o z))
      (fun z r => (o z).isSome ∧ pick z.f ≠ A.scheme.msg z.ω j ∧ r.accepted = true ∧ j ∈ r.named)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
    have fr (z) : frames G A.scheme (tabled P) pick j z = pr ((tabled P).run z.H ((o z).elim z.H fun s =>
        update z.H (A.scheme.mu z.ω j, G.point (G.pub (A.scheme.key z.ω j)) s) (G.hash s)) z.ω (update (A.scheme.sigs G z) j (o z)))
        fun r => (o z).isSome ∧ pick z.f ≠ A.scheme.msg z.ω j ∧ r.accepted = true ∧ j ∈ r.named := by
      unfold frames
      simp only [o]
      cases A.scheme.sigOn G z j (A.scheme.digest z.ω j (pick z.f)) with
      | none => simp [pr]
      | some s => simp only [Option.elim, Option.isSome_some, true_and]; rfl
    simp only [← fr] at t
    exact t.trans (add_le_add (hS.unframed j) up)

open Common MLDSA in
theorem size65_holds : Size65 := by
  intro M Ω₀ _ _ N L A e P pick T Q q d h len δ ε hT hL hN hQ hp hS hC hSound p hp0
  obtain ⟨hC', hH⟩ := hedging_holds signer A P pick T Q q d h len δ ε hC hSound
  simp only [card_Rho, card_Dig] at hH
  have key := size_holds signer A.scheme (tabled P) pick L T Q q d h len _ _ _ _ _ _ _ _ hT (by positivity) (by positivity) hC' hH
    (digests A e hS hp) (spread A e hS) (returns A e hS)
  have e1 : Real.logb 2 (1 / (1 / 2 ^ 6140)) = 6140 := by
    rw [one_div_one_div, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [e1] at key
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hN
  have q1 : (Q : ℝ) ≤ 2 ^ 80 := by exact_mod_cast hQ
  have l1 : (L : ℝ) ≤ 13107 := by exact_mod_cast hL
  have a1 : √((N : ℝ) * (1 / 2 ^ 256 + 1 / 2 ^ 512)) ≤ 17 / 2 ^ 122 := Real.sqrt_le_iff.2 ⟨by positivity,
    (mul_le_mul_of_nonneg_right n1 (by positivity)).trans (by norm_num)⟩
  have a2 : √((L : ℝ) * (1 / 2 ^ 6000) + 1 / 2 ^ 255) ≤ 1 / 2 ^ 127 := Real.sqrt_le_iff.2 ⟨by positivity,
    (add_le_add_left (mul_le_mul_of_nonneg_right l1 (by positivity)) _).trans (by norm_num)⟩
  have b1 : (N : ℝ) * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) + 2 * Q * √((N : ℝ) * (1 / 2 ^ 256 + 1 / 2 ^ 512)) ≤ 18 / 2 ^ 41 :=
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul n1 n1 n0 (by positivity)) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left q1 zero_le_two) a1 (Real.sqrt_nonneg _) (by positivity))).trans (by norm_num)
  have b2 : (L : ℝ) * (1 / 2 ^ 295) + (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290) + N * (1 / 2 ^ 255) +
      8 * Q * √((L : ℝ) * (1 / 2 ^ 6000) + 1 / 2 ^ 255) ≤ 1 / 2 ^ 43 :=
    (add_le_add (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_right l1 (by positivity)) _)
      (mul_le_mul_of_nonneg_right n1 (by positivity)))
      (mul_le_mul (mul_le_mul_of_nonneg_left q1 (by norm_num)) a2 (Real.sqrt_nonneg _) (by positivity))).trans (by norm_num)
  have b3 : (N : ℝ) * N / 2 ^ 255 ≤ 1 / 2 ^ 200 :=
    (div_le_div_of_nonneg_right (mul_le_mul n1 n1 n0 (by positivity)) (by positivity)).trans (by norm_num)
  have b4 := (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left b1 zero_le_four) b2) n0).trans
    (mul_le_mul_of_nonneg_right n1 (by positivity))
  generalize (N : ℝ) * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) + 2 * Q * √((N : ℝ) * (1 / 2 ^ 256 + 1 / 2 ^ 512)) = ζ at *
  generalize 8 * (Q : ℝ) * √((L : ℝ) * (1 / 2 ^ 6000) + 1 / 2 ^ 255) = x at *
  generalize (L : ℝ) * (1 / 2 ^ 295) = y at *
  generalize (1 : ℝ) / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290 = u at *
  generalize (N : ℝ) * (1 / 2 ^ 255) = v at *
  generalize (N : ℝ) * N / 2 ^ 255 = w at *
  have hle : p ≤ 1 - 4 * (δ + ζ) - w - N * (4 * (ε + ζ) + y + u + v + x) := by
    have : 4 * (18 / 2 ^ 41) + 1 / 2 ^ 200 + (2 : ℝ) ^ 20 * (4 * (18 / 2 ^ 41) + 1 / 2 ^ 43) ≤ 1 / 2 ^ 14 := by norm_num
    simp only [p]
    linarith
  have hl := Long.mono (key (hp0.trans_le hle)).1 hp0 hle
  have sq {QV} (hV : q + h ≤ QV) := le_square hC.ver.1 hV
  refine ⟨hl, fun h8 => ⟨fun hq => le_trans (by omega) (bytes (k := 132) hl hT h8 (by norm_num) ((sq hq).trans ?_)),
    fun hq => ⟨fun h1 => le_trans (by omega) (bytes (k := 14) hl hT h8 (by norm_num) ((sq hq).trans (by nlinarith))),
      fun h1 => le_trans (by omega) (bytes (k := 4) hl hT h8 (by norm_num) (by nlinarith))⟩⟩⟩
  exact le_trans (by norm_num) (Nat.le_mul_of_pos_right _ hT)
end LowerBounds.Aggregate.Quantum
