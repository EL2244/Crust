import LowerBounds.Aggregate.Quantum.Statement.Seeded
import LowerBounds.Aggregate.Quantum.Proof.Hedged
import LowerBounds.Aggregate.Sharp.Proof.Size
/-! # From seeds to private nonces in superposition, and past a cap

The exchange of written and overwritten values is the classical one. The game with private nonces does not read the drawn
seeds, so its mean weight on the written places is small. Past a cap, both games change only where a signer fails `L` times. -/
noncomputable section
namespace LowerBounds.Aggregate.Quantum
open Classical Function Finset _root_.Quantum
open _root_.Quantum.Textbook (pr ind pr_eq avg_ne_top)
open Common (Two Prog fixed)
set_option exponentiation.threshold 7000

theorem Pr_twice_half {X T : Type} [Fintype X] [Fintype T] [Nonempty X] [Nonempty T] {N : ℕ} (l : Lens X (Fin N → T)) :
    (Pr fun z => ¬ Injective (l.get z)) ≤ N * N / 2 * (1 / Fintype.card T) := by
  refine (Pr_mono (F := fun z => ∃ j, l.get z j ∈ (Iio j).image (l.get z)) fun z (hz : ¬ Injective (l.get z)) =>
    by_contra fun h => hz (injective_of_earlier _ fun j e => h ⟨j, e⟩)).trans ((Pr_exists_fin _).trans
      ((sum_le_sum fun j _ => (l.comp (Lens.at j)).Pr_hit (fun z => (Iio j).image (l.get z)) (fun z t => ?_) (n := j)
        fun z => ?_).trans ?_))
  · simp only [Lens.comp, Lens.at, l.get_set]
    exact image_congr fun i hi => update_of_ne (mem_Iio.1 (mem_coe.1 hi)).ne _ _
  · exact_mod_cast card_image_le.trans (by simp)
  · have := sum_two_mul_le N
    rw [← mul_sum] at this
    rw [← sum_div, mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- Key seeds, stored seeds with a spare value, and the answers at the nonce seeds' places. -/
abbrev Draw (N : ℕ) (Kp Z B : Type) := (Fin N → Z) × (Fin N → Z × B) × (Fin N → (Kp × Z) × B)

section Transfer
variable {K Pk Y W C S M D F Kp Z Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Kp] [Fintype Z] [Fintype Rn]
  [Fintype B] [Nonempty Y] [Nonempty Kp] [Nonempty Z] [Nonempty B] (A : Seeded K Y W C S M D Kp Z Rn B N L)
  {P : Parties3 (D × W) C (Z ⊕ Z × Rn × D) ((Kp × Z) × B) (B × Fin L) Y ((Fin N → Kp) × A.Ω) (Fin N → Option S) N}
/-- The calls that name a key seed, a stored seed or a nonce seed of some signer. -/
def Finds (y : Draw N Kp Z B) : (D × W) ⊕ (Z ⊕ Z × Rn × D) ⊕ B × Fin L → Prop
  | .inl _ => False
  | .inr (.inl (.inl ξ)) => ∃ j, ξ = y.1 j
  | .inr (.inl (.inr u)) => ∃ j, u.1 = (y.2.1 j).1
  | .inr (.inr v) => ∃ j, v.1 = (y.2.2 j).2
variable [Fintype W] [Fintype C] [Fintype F] [Nonempty C] [Nonempty F] {n n' q d h : ℕ} (c : P.Limits n n' q d h)
include c
/-- An event of a run is at most `ζ` likelier with uniform key parts and private nonces. -/
theorem transferS (dg : A.Game F → Fin N → D) (hd : ∀ z T ys, dg (A.withT z T ys) = dg z) (H' : A.Game F → D × W → C)
    (σ : A.Game F → _) (E : A.Game F → Outcome N → Prop) (hH : ∀ z T, H' (A.withT z T z.ys) = H' z)
    (hσ : ∀ z T, σ (A.withT z T z.ys) = σ z) (hE : ∀ z T, E (A.withT z T z.ys) = E z) :
    let g := fun z : A.Game F => pr ((tabled P).run z.H (H' z) z.ω (σ z)) (E z)
    let k : ℝ := 1 / Fintype.card Z + 1 / Fintype.card B
    Ex g ≤ (Ex fun p : A.Game F × (Fin N → Z) => g (A.derive (A.keyed p.1 p.2) p.2 (dg (A.keyed p.1 p.2)))) +
      (N * N * k + 2 * (n + n' + (q + h) : ℕ) * √(N * k)) := by
  intro g k
  have hg (z) : g z = P.chance (both z.H (side z.ω.2)) (both (H' z) (side z.ω.2)) (both z.H (side z.ω.2)) z.ω.1 (σ z) (E z) :=
    (congrArg (pr · _) (run_tabled P ..)).trans (Parties.pr_run c ..)
  have g0 (z) : 0 ≤ g z := ENNReal.toReal_nonneg
  have g1 (z) : g z ≤ 1 := (hg z).trans_le (Parties.chance_le_one c ..)
  let X := A.Game F × Draw N Kp Z B
  let wide : X → A.Wide F := fun w => ((w.1, w.2.1), w.2.2)
  let flat : A.Wide F → X := fun v => (v.1.1, v.1.2, v.2)
  let T : X → _ := fun w => (A.fwd dg (wide w)).1.1.ω.2
  let Ok : Draw N Kp Z B → Prop := fun y => Injective y.1 ∧ Injective (fun j => (y.2.1 j).1) ∧ Injective fun j => (y.2.2 j).2
  have main : (Ex fun w : X => if Ok w.2 then g (A.withT w.1 (T w) w.1.ys) else 0) ≤
      Ex fun p : A.Game F × (Fin N → Z) => g (A.derive (A.keyed p.1 p.2) p.2 (dg (A.keyed p.1 p.2))) := by
    refine le_trans (le_of_eq (congrArg Ex (funext fun w => ?_))) ((Ex_le_of_leftInv (fun w => flat (A.fwd dg (wide w)))
      (fun w => flat (A.back dg (wide w))) (fun w => Ok w.2)
      (fun w o => congrArg flat (A.fwd_spec hd (wide w) o.1 o.2.1 o.2.2).1)
      (f := fun w => g (A.derive (A.keyed w.1 w.2.1) w.2.1 (dg (A.keyed w.1 w.2.1)))) fun w => g0 _).trans (le_of_eq ?_))
    · by_cases o : Ok w.2
      · rw [if_pos o, if_pos o]
        exact congrArg g (A.fwd_spec hd (wide w) o.1 o.2.1 o.2.2).2.symm
      · rw [if_neg o, if_neg o]
    · rw [Ex_prod, Ex_prod]
      refine congrArg Ex (funext fun z => ?_)
      rw [Ex_prod]; simp only [Ex_const]
  have k1 : (0 : ℝ) ≤ 1 / Fintype.card Z := by positivity
  have k2 : (0 : ℝ) ≤ 1 / Fintype.card B := by positivity
  let lK : Lens (Draw N Kp Z B) (Fin N → Z) := ⟨fun y j => (y.2.1 j).1, fun y t => (y.1, fun j => (t j, (y.2.1 j).2), y.2.2),
    fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  let lB : Lens (Draw N Kp Z B) (Fin N → B) := ⟨fun y j => (y.2.2 j).2, fun y t => (y.1, y.2.1, fun j => ((y.2.2 j).1, t j)),
    fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  have bad : (Pr fun y => ¬ Ok y) ≤ N * N * k :=
    (Pr_mono fun y hy => (not_and_or.1 hy).imp_right not_and_or.1).trans ((Pr_or _ _).trans ((add_le_add
      (Pr_twice_half Lens.fst) ((Pr_or _ _).trans (add_le_add (Pr_twice_half lK) (Pr_twice lB)))).trans
        (le_of_eq (by simp only [k]; ring))))
  have few (x : (D × W) ⊕ (Z ⊕ Z × Rn × D) ⊕ B × Fin L) : (Pr fun y : Draw N Kp Z B => Finds y x) ≤ N * k := by
    rcases x with x | (ξ | u) | v
    · exact Pr_false.trans_le (by positivity)
    · exact (Pr_names Lens.fst ξ).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right k2) (Nat.cast_nonneg N))
    · exact (Pr_names lK u.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right k2) (Nat.cast_nonneg N))
    · exact (Pr_names lB v.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left k1) (Nat.cast_nonneg N))
  have agree (w : X) (H : D × W → C) (x) (hx : x ∉ {x | Finds w.2 x}) : both H (side (T w)) x = both H (side w.1.ω.2) x := by
    rcases x with x | u | v
    · rfl
    · refine extend_apply' (f := A.spot w.1 w.2.1 (fun j => (w.2.2.1 j).1) (dg w.1)) _ w.1.ω.2.1 u ?_
      rintro ⟨j | j, rfl⟩ <;> exact hx ⟨j, rfl⟩
    · exact extend_apply' (f := Seeded.slot fun j => (w.2.2.2 j).2) (fun x => w.1.ys x.1 x.2) w.1.ω.2.2 v
        fun ⟨y, e⟩ => hx ⟨y.1, (congrArg Prod.fst e).symm⟩
  have near : (Ex fun w : X => if Ok w.2 then g w.1 else 0) ≤ _ + 2 * (n + n' + (q + h) : ℕ) * √(N * k) :=
    le_root (Ex_le_of_le fun w => by split_ifs; exacts [g1 _, zero_le_one]) (Ex_nonneg fun p => g0 _) (by positivity) fun r h0 h1 => by
    let a := fun z : A.Game F => P.w₁ (both z.H (side z.ω.2)) z.ω.1
    let a' := fun z : A.Game F =>
      P.w₂ (both z.H (side z.ω.2)) (both (H' z) (side z.ω.2)) (both z.H (side z.ω.2)) z.ω.1 (σ z)
    refine (Ex_mono (h := fun w : X => (if Ok w.2 then g (A.withT w.1 (T w) w.1.ys) else 0) + ((n + n' + (q + h) : ℕ) * r +
      1 / r * (within (Finds w.2) (a w.1) + within (Finds w.2) (a' w.1)))) fun w => ?_).trans ?_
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
      exact add_le_add ((Ex_hit Finds (f := a z) (fun _ => ENNReal.toReal_nonneg) few).trans
        (mul_le_mul_of_nonneg_left (Parties.w₁_total c ..) (by positivity)))
        ((Ex_hit Finds (f := a' z) (fun _ => ENNReal.toReal_nonneg) few).trans
          (mul_le_mul_of_nonneg_left (Parties.w₂_total c ..) (by positivity)))
  have split : Ex g ≤ (Ex fun w : X => if Ok w.2 then g w.1 else 0) + Pr fun y => ¬ Ok y := by
    rw [← (Lens.fst (B := A.Game F) (X := Draw N Kp Z B)).Ex_get g,
      ← (Lens.snd (X := A.Game F)).Pr_get fun y => ¬ Ok y, Pr_eq_Ex, ← Ex_add]
    refine Ex_mono fun w => ?_
    by_cases o : Ok w.2
    · exact (if_pos o).ge.trans (le_add_of_nonneg_right (by split_ifs <;> norm_num))
    · exact (g1 _).trans ((if_pos o).ge.trans (le_add_of_nonneg_left (if_neg o).ge))
  linarith
end Transfer

theorem seeding_holds : Seeding := by
  intro K Pk Y W C S M D F Kp Z Rn B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N L G A P pick T Q q d h len δ ε hC hS k ζ
  obtain ⟨n, n', hQ, c⟩ := hC.limits
  have up : N * N * k + 2 * (n + n' + (q + h) : ℕ) * √(N * k) ≤ ζ := add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hQ) zero_le_two) (Real.sqrt_nonneg _)) _
  refine ⟨counts_tabled P hC, ?_, fun j => ?_⟩
  · have t := (transferS A c (F := F) (fun z => A.scheme.mu z.ω) (fun _ _ _ => rfl) (fun z => z.H) (A.scheme.sigs G)
      (fun z o => ¬ Good T len (A.scheme.sigs G z) o) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl).trans (add_le_add_right up _)
    simp only [pr_not, Ex_one_sub] at t
    have h1 : 1 - δ ≤ Ex fun p : A.Game F × (Fin N → Z) =>
      succeeds G A.scheme (tabled P) T len (A.honest p) := hS.complete
    show _ ≤ Ex fun z : A.Game F => succeeds G A.scheme (tabled P) T len z
    have t' : 1 - (Ex fun z : A.Game F => succeeds G A.scheme (tabled P) T len z) ≤
      1 - (Ex fun p : A.Game F × (Fin N → Z) =>
        succeeds G A.scheme (tabled P) T len (A.honest p)) + ζ := t
    linarith
  · let o := fun z : A.Game F => A.scheme.sigOn G z j (A.scheme.digest z.ω j (pick z.f))
    have t := transferS A c (fun z => update (A.scheme.mu z.ω) j (A.scheme.digest z.ω j (pick z.f))) (fun _ _ _ => rfl)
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
/-- The numbers of `Size65`, for any scheme with private nonces whose coins hold a world. -/
theorem numbers {M : Type} [Fintype M] {N L : ℕ} {A : Scheme Key W1 Seed Signature M Dig N} {w : Lens A.Ω (World N M)}
    (hw : Holds A w) {P : Parties (Dig × W1) (fun _ => Seed) A.Ω (Fin N → Option Signature) N} {pick : Rho → M}
    {T Q q d h len : ℕ} {δ ε p : ℝ} (hT : 0 < T) (hL : L ≤ 13107) (hN : N ≤ 2 ^ 20) (hQ : Q ≤ 2 ^ 80) (hp : Injective pick)
    (hC : P.Counts Q q d h)
    (hH : Sound signer A P pick L T len (δ + (N * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) + 2 * Q * √(N * (1 / 2 ^ 256 + 1 / 2 ^ 512))))
      (ε + (N * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) + 2 * Q * √(N * (1 / 2 ^ 256 + 1 / 2 ^ 512)))))
    (e : p ≤ 1 - 4 * δ - 4 * N * ε - 1 / 2 ^ 14) (hp0 : 0 < p) :
    Long T (16 * d * q + 4 * h) len 6140 p ∧ (1 / 8 ≤ p → (q + h ≤ 2 ^ 64 → 8 * 750 * T ≤ len) ∧
      (q + h ≤ T → (T ≤ 1024 → 8 * 765 * T ≤ len) ∧ (d ≤ 1 → 8 * 766 * T ≤ len))) := by
  have key := size_holds signer A P pick L T Q q d h len _ _ _ _ _ _ _ _ hT (by positivity) (by positivity) hC hH
    (hw.digests hp) hw.spread hw.returns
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
    linarith
  have hl := Long.mono (key (hp0.trans_le hle)).1 hp0 hle
  have sq {QV} (hV : q + h ≤ QV) := le_square hC.ver.1 hV
  refine ⟨hl, fun h8 => ⟨fun hq => le_trans (by omega) (bytes (k := 132) hl hT h8 (by norm_num) ((sq hq).trans ?_)),
    fun hq => ⟨fun h1 => le_trans (by omega) (bytes (k := 14) hl hT h8 (by norm_num) ((sq hq).trans (by nlinarith))),
      fun h1 => le_trans (by omega) (bytes (k := 4) hl hT h8 (by norm_num) (by nlinarith))⟩⟩⟩
  exact le_trans (by norm_num) (Nat.le_mul_of_pos_right _ hT)

theorem pr_le_one {α : Type} (p : PMF α) (E : α → Prop) : pr p E ≤ 1 := by
  have h : 0 ≤ pr p fun a => ¬ E a := ENNReal.toReal_nonneg
  rw [pr_not] at h; linarith

open Common MLDSA in
theorem size65_seeded_capped_holds : Size65SeededCapped := by
  intro M Ω₀ _ N L A e P pick T Q q d h len δ ε hT hL hN hQ hp hS hC hSound p hp0
  obtain ⟨hC', hH⟩ := seeding_holds signer A P pick T Q q d h len _ _ hC hSound
  simp only [card_Rho, card_Dig] at hH
  exact numbers (hS.holds A e) hT hL hN hQ hp hC' hH le_rfl hp0

open Common MLDSA in
theorem fails_fifteen {M : Type} {N L : ℕ} {A : Scheme Key W1 Seed Signature M Dig N} {w : Lens A.Ω (World N M)}
    (h : Holds A w) (g : A.Ω → Rho → Dig) (j : Fin N) : (Pr fun z : Coins A.Ω (Dig × W1) Seed A.R Nonce Rho N L =>
      ¬ (A.sigOn signer z j (g z.ω z.f)).isSome) ≤ 1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290 + (14 / 15) ^ L := by
  have h4 := Holds.late (A := A) (L := L) g j (α := 1 / 15) (by norm_num)
  rw [show (1 : ℝ) - 1 / 15 = 14 / 15 by norm_num] at h4
  exact (Pr_mono fun z hz => or_iff_not_imp_left.2 fun g => ⟨Sharp.rate_ge_15 (not_not.1 g), hz⟩).trans
    ((Pr_or _ _).trans (add_le_add (h.bad g j) h4))

open Common MLDSA in
theorem size65_seeded_holds : Size65Seeded := by
  intro M Ω₀ _ N L A e P pick more T Q q d h len δ ε hT hL hN hQ hp hS hC hSound p hp0
  let η : ℝ := N * (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290 + (14 / 15) ^ L) + N * N * (1 / 2 ^ 256 + 1 / 2 ^ 512)
  have late : ∀ g : A.scheme.Ω → Rho → Fin N → Dig, (∀ ω T f, g (ω.1, T) f = g ω f) → (Pr fun p : A.Game Rho × (Fin N → Rho) =>
      ∃ i, ¬ (A.scheme.sigOn signer (A.derive (A.keyed p.1 p.2) p.2 (g (A.keyed p.1 p.2).ω p.1.f)) i
        (g (A.keyed p.1 p.2).ω p.1.f i)).isSome) ≤ η := fun g hg => by
    have t := A.transfer (F := Rho) (fun z => g z.ω z.f) (fun z T _ => hg z.ω T z.f)
      (fun z => ¬ ∃ i, ¬ (A.scheme.sigOn signer z i (g z.ω z.f i)).isSome) (fun _ => []) (Q := 0) (fun _ => le_rfl)
      fun z T _ hz => by
        have : g (A.withT z T z.ys).ω (A.withT z T z.ys).f = g z.ω z.f := hg z.ω T z.f
        rw [this]; exact hz
    rw [Pr_not, Pr_not, card_Rho, card_Dig, Nat.cast_zero, add_zero] at t
    have a : (Pr fun z : A.Game Rho => ∃ i, ¬ (A.scheme.sigOn signer z i (g z.ω z.f i)).isSome) ≤
        N * (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290 + (14 / 15) ^ L) :=
      (Pr_exists_fin _).trans ((sum_le_sum fun i _ => fails_fifteen (hS.holds A e) (fun ω f => g ω f i) i).trans
        (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))
    exact sub_le_sub_iff_left 1 |>.1 (le_trans (by simp only [η]; linarith) (sub_le_iff_le_add.2 t))
  have capped : SeededSound signer A P pick T len (δ + η) (ε + η) := by
    refine ⟨?_, fun j => ?_⟩
    · have l := late (fun ω _ => A.scheme.mu ω) fun _ _ _ => rfl
      rw [Pr_eq_Ex] at l
      have u := hSound.complete
      refine le_trans (by linarith) (sub_le_iff_le_add.2 ((u.trans (Ex_mono fun p => ?_)).trans
        ((Ex_add _ _).trans_le (add_le_add_right l _))))
      split_ifs with a
      · exact (pr_le_one _ _).trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
      · have : (fun j => (A.scheme.sigs signer (A.honest p) j).or (more p j (A.scheme.mu (A.honest p).ω j))) =
            A.scheme.sigs signer (A.honest p) := funext fun j => Option.or_of_isSome (not_not.1 (not_exists.1 a j))
        simp only [this, add_zero]
        exact le_rfl
    · have l := late (fun ω f => update (A.scheme.mu ω) j (A.scheme.digest ω j (pick f))) fun _ _ _ => rfl
      rw [Pr_eq_Ex] at l
      refine (Ex_mono fun p => ?_).trans ((Ex_add _ _).trans_le (add_le_add (hSound.unframed j) l))
      split_ifs with a
      · refine le_trans ?_ (le_add_of_nonneg_left ?_)
        · unfold frames; split
          exacts [zero_le_one, pr_le_one _ _]
        · simp only [framesOn]; split
          exacts [le_rfl, ENNReal.toReal_nonneg]
      · have all := fun i => not_not.1 (not_exists.1 a i)
        have hj := all j
        rw [update_self] at hj
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hj
        have hs' : A.scheme.sigOn signer (A.framing pick j p) j
          (A.scheme.digest (A.framing pick j p).ω j (pick (A.framing pick j p).f)) = some s := hs
        have e2 : update (fun i => (A.scheme.sigs signer (A.framing pick j p) i).or
            (more p i (A.scheme.mu (A.framing pick j p).ω i))) j (some s) =
            update (A.scheme.sigs signer (A.framing pick j p)) j (some s) := by
          funext i
          by_cases hi : i = j
          · subst hi; simp only [update_self]
          · have := all i
            rw [update_of_ne hi] at this
            rw [update_of_ne hi, update_of_ne hi]
            exact Option.or_of_isSome this
        simp only [frames, framesOn, hs', Option.some_or, e2, add_zero]
        exact le_rfl
  obtain ⟨hC', hH⟩ := seeding_holds signer A P pick T Q q d h len _ _ hC capped
  simp only [card_Rho, card_Dig] at hH
  refine numbers (hS.holds A e) hT hL hN hQ hp hC' hH ?_ hp0
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have n1 : (N : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hN
  have a : (N : ℝ) * (1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290) + N * N * (1 / 2 ^ 256 + 1 / 2 ^ 512) ≤ 1 / 2 ^ 34 :=
    (add_le_add (mul_le_mul_of_nonneg_right n1 (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul n1 n1 n0 (by positivity)) (by positivity))).trans (by norm_num)
  have b := mul_le_mul (add_le_add_left n1 1) a (by positivity) (by positivity)
  have c : ((2 : ℝ) ^ 20 + 1) * (1 / 2 ^ 34) * 4 + 1 / 2 ^ 14 ≤ 1 / 2 ^ 11 := by norm_num
  simp only [p, η]
  generalize ((14 : ℝ) / 15) ^ L = x at *
  generalize (1 : ℝ) / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290 = u at *
  generalize (1 : ℝ) / 2 ^ 256 + 1 / 2 ^ 512 = v at *
  linarith
end LowerBounds.Aggregate.Quantum
