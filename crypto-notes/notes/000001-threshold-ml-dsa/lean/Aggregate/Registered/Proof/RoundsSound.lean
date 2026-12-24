import Aggregate.Outer.Proof.WordReading.Pins
import Aggregate.Registered.Proof.RoundsDigest
open Compressed

/-! # The rounds over the two primes are sound, and take their steps -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Registered
open Classical Finset Polynomial Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Iop.StreamProof Aggregate.Iop.OpFrame Aggregate.Flat Aggregate.Flat.DigestRing
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)

variable {F G : Type} [Field F] [Field G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] {A : Flat.Ext F} {B : Flat.Ext G}
  {P : Pub} {L : Keys} {z : ℕ → ℕ → W} {κ : ℚ}

theorem digits_from (hB : B.Ok p 2) (hκ : 2 * B.ε ≤ κ) {Tr} (h : Fits (fun _ => after) Tr) (lo : ℕ) :
    ∀ k st, st.1 ≠ Tr (lo + k) st.2 →
      Doomed (ENNReal.ofReal κ) (fun o => o.1 = Tr lo o.2) (digitRounds B (List.range' lo k).reverse st)
  | 0, _, hc => hc
  | k + 1, st, hc => by
    rw [List.range'_concat, List.reverse_append, one_mul]
    exact fun m => doomed_draw_of _ ((h.bad hB.2.2.2.2 (B.read m.1) (B.read m.2) hc).trans hκ)
      fun x hx => digits_from hB hκ h lo k _ hx

/-- A sum of draws with weights that are not all zero vanishes rarely. -/
theorem batch_miss {Ω : Type} [Fintype Ω] [Nonempty Ω] {d : Ω → F} {ε : ℚ} (hd : ∀ v, chance {ω | d ω = v} ≤ ε) {n : ℕ}
    (a b : ℕ → F) (h : ¬ ∀ k < n, a k = b k) :
    chance {ω : Fin n → Ω | ∑ k ∈ range n, point (d ∘ ω) k * a k = ∑ k ∈ range n, point (d ∘ ω) k * b k} ≤ ε := by
  let Φ : MvPolynomial (Fin n) F := ∑ k : Fin n, MvPolynomial.X k * MvPolynomial.C (a k - b k)
  have ev (x : Fin n → F) : MvPolynomial.eval x Φ = ∑ k, x k * (a k - b k) := by simp [Φ]
  have ne : Φ ≠ 0 := fun e => h fun k hk => by
    have := ev (Pi.single ⟨k, hk⟩ 1)
    rw [e, map_zero, sum_eq_single ⟨k, hk⟩ (fun j _ ne => by simp [ne]) (by simp)] at this
    exact sub_eq_zero.1 (by simpa using this.symm)
  have deg : Φ.totalDegree ≤ 1 := MvPolynomial.totalDegree_finsetSum_le fun k _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  refine le_trans (chance_mono fun ω hω => ?_) ((chance_zero_mass d hd n Φ ne).trans
    (mul_le_of_le_one_left ((chance_nonneg _).trans (hd 0)) (by exact_mod_cast deg)))
  rw [Set.mem_setOf_eq, ← sub_eq_zero, ← sum_sub_distrib, sum_range] at hω
  rw [Set.mem_setOf_eq, ev, ← hω]
  exact sum_congr rfl fun k _ => by simp [point, mul_sub]

/-- With the true values for the keys, the target of the records is the true one exactly if the ring claim is. -/
theorem target_iff (hA : A.Ok 8380417 7) (dA : A.d = 9) (hP : P.Ok) (o : Mid F G) {key : ℕ → F} {cl : F}
    (hk : ∀ k < 7, key k = keyOf A P L o.ρ o.xs o.xu k)
    (hw : o.weight = fun k => if k < 6 then key k else if k < 12 then -(∑ i ∈ range 256, onPlace o.ρ o.xu i) *
      algebraMap (ZMod 8380417) F 32⁻¹ * A.x ^ (k - 6) else -(∑ i ∈ range 256, onPlace o.ρ o.xu i) * A.x ^ 6)
    (hv : o.cv = cl + 524091 * (∑ j ∈ range P.s, eqR P.n o.xs j) * ∑ k ∈ range 5, key k -
      (∑ j ∈ range P.s, eqR P.n o.xs j) * ∑ k ∈ range 6, o.weight (6 + k) - A.x ^ 6 * eqR 8 o.xu 0 * key 6) :
    o.cv = 1 * ∑ y ∈ range (2 ^ (P.n + 2)), eqR (P.n + 2) (cat 4 (fun k => o.xu (4 + k)) o.xs) y * A.of (sums A B P L z o y) ↔
    cl = lastR A P L z o.ρ o.xs o.xu := by
  have w (k : ℕ) (h : k < 12) : (whole P L).weight A o.ρ o.xs o.xu k = o.weight k := by
    rw [hw]
    by_cases a : k < 6
    · simp only [if_pos a, hk k (by omega), keyOf_eq A P L _ _ _ a]
    · simp only [Digested.weight, if_neg a, if_pos h, dif_neg (show ¬ k < 5 by omega), if_neg (show ¬ k = 5 by omega)]; rfl
  have w5 : ∑ k ∈ range 5, (whole P L).weight A o.ρ o.xs o.xu k = ∑ k ∈ range 5, key k := sum_congr rfl fun k h => by
    have := mem_range.1 h
    rw [w k (by omega), hw]; exact if_pos (by omega)
  rw [hv, one_mul, sums_left L z hA dA hP, lastR, last, w5, sum_congr (s₁ := range 12) (f := fun m => Digested.weight A _ _ _ _ m * _) rfl fun k h => by
      rw [w k (mem_range.1 h)],
    sum_congr (s₁ := range 6) rfl fun k h => w (6 + k) (by have := mem_range.1 h; omega), ← hk 6 (by norm_num),
    show o.weight 12 = -(∑ i ∈ range 256, onPlace o.ρ o.xu i) * A.x ^ 6 by rw [hw]; rfl]
  show _ ↔ _ = _ - _ * (∑ j ∈ range P.s, eqR P.n o.xs j) * _ + (∑ j ∈ range P.s, eqR P.n o.xs j) * _ + _ * (eqR 8 o.xu 0 * _ - _)
  constructor <;> intro h <;> linear_combination h

theorem first_sound (hA : A.Ok 8380417 7) (hB : B.Ok p 4) (dA : A.d = 9) (hP : P.Ok) (l₁ : 2 * A.ε ≤ κ) (l₂ : 2 * B.ε ≤ κ)
    {g : Option ℕ} (hg : ∀ a ∈ g, a ≤ 56) (l₃ : (P.n + 8) * A.ε * passing g ≤ κ) (l₄ : 4095 * B.ε * passing g ≤ κ)
    (h : ¬ P.Holds L z) : Doomed (ENNReal.ofReal κ) (P.True A B L z) (P.first A B g) := by
  have hA' : A.Ok 8380417 6 := ⟨(by norm_num : 6 ≤ 7).trans hA.1, hA.2⟩
  have hB' : B.Ok p 2 := ⟨(by norm_num : 2 ≤ 4).trans hB.1, hB.2⟩
  have a0 : 0 ≤ A.ε := (chance_nonneg _).trans (hA.2.2.2.2 0)
  have b0 : 0 ≤ B.ε := (chance_nonneg _).trans (hB.2.2.2.2 0)
  have k0 : 0 ≤ κ := le_trans (by positivity) l₁
  have l₁' : 2 * A.ε * passing none ≤ κ := by simpa [passing] using l₁
  have hs := (sizes hP).2.2.2.2.2.2
  unfold Pub.first
  rcases not_and_or.1 h with h | h
  · obtain ⟨j, hj, hbad⟩ : ∃ j < P.s, ¬ ∀ i, rowsR A P L z j i = 0 := by
      by_contra hn
      exact h fun j hj => (rowsR_zero L z hA hj).1 (by_contra fun a => hn ⟨j, hj, a⟩)
    obtain ⟨i₀, hi⟩ := not_forall.1 hbad
    let f (tf : Fin P.n → Fin A.draws → Word) (i : ℕ) : F := if h : i < 256 then
      ∑ j ∈ range (2 ^ P.n), eqZ P.n (point (A.draw ∘ tf)) j * rowsR A P L z j ⟨i, h⟩ else 0
    have joint := chance_fst_or_snd_le _ (fun tf => {d : (Fin 8 → Fin A.draws → Word) × (Fin B.draws → Word) |
      d.1 ∈ {ρ | ∑ i ∈ range (2 ^ 8), eqZ 8 (point (A.draw ∘ ρ)) i * f tf i = 0}})
      (chance_ext hA.2.2.2.2 (fun j => rowsR A P L z j i₀) (hj.trans_le hs) hi) (by positivity : 0 ≤ 8 * A.ε)
      fun tf htf => (chance_fst {ρ : Fin 8 → Fin A.draws → Word |
        ∑ i ∈ range (2 ^ 8), eqZ 8 (point (A.draw ∘ ρ)) i * f tf i = 0}).trans_le ((chance_ext hA.2.2.2.2 (n := 8) (f tf) i₀.2
          (by simp only [f, dif_pos i₀.2]; exact htf)).trans_eq (by norm_num))
    refine doomed_drawn hg _ joint (by rwa [← add_mul]) fun d hd => ?_
    have hΦ : Deg 2 fun xs => cube (lastR A P L z (point (A.draw ∘ d.2.1)) xs) 8 0 :=
      Deg.sum _ fun u _ => deg_lastR_xs A P L z _ _
    refine Doomed.bind (fun a ha => Doomed.bind (fun b hb => Doomed.bind (fun c _ m => ?_) (doomed_of_false _ _))
      (both_left hA' (by simp) l₁' (fits_plain (deg_lastR_xu A P L z (point (A.draw ∘ d.2.1)) a.1.2)) 8 _ fun e => ha ?_))
      (both_left hA' (by simp) l₁' (fits_slots hΦ _) P.n _ fun e => hd (.inr ?_))
    · rw [cube_zero] at hb
      by_cases hk : ∀ k < 7, point (A.read ∘ m.1) k = keyOf A P L (point (A.draw ∘ d.2.1)) a.1.2 b.1.2 k
      · refine doomed_draw_of ∅ (chance_empty.trans_le k0) fun φ _ => Doomed.bind (fun o _ => ?_) (doomed_of_false _ _)
        refine Doomed.map (doomed_of_false _ _) fun t ht => hb ?_
        have := ((true_iff hP _).1 ht).1.2
        have fwd (o : Mid F G) h := fun key cl a b c => (target_iff (B := B) (z := z) (L := L) (key := key) (cl := cl) hA dA hP o a b c).1 h
        have := fwd _ this _ b.1.1 hk rfl rfl
        exact this
      · refine doomed_draw_of _ ((batch_miss hA.2.2.2.2 _ _ hk).trans (by linarith)) fun φ hφ =>
          Doomed.bind (fun o _ => ?_) (doomed_of_false _ _)
        exact Doomed.map (both_left hA' (by simp) l₁' (fits_plain (deg_onColumns A P L (point (A.draw ∘ d.2.1)) a.1.2 b.1.2 (point (A.draw ∘ φ)))) 2 _
          fun e => hφ (e.trans (cube_onColumns A P L _ _ _ _))) fun t ht => ht.1.1.trans (cube_zero _ _).symm
    · rw [cube_zero, both, prod_range_zero, one_mul]
      exact e
    · show ∑ i ∈ range (2 ^ 8), _ = 0
      rw [show 2 ^ 8 = 256 from rfl, sum_range, show (0 : F) = _ from e]
      simp only [f, Fin.is_lt, dif_pos, mul_sum, cube, both_mix]
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [← mul_sum, ← cube, lastR_bool A L z _ hP (mem_range.1 hj), mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  · let δ (v : ℕ) : G := ∑ ci ∈ range (2 ^ P.cut.lc), B.x ^ (2 * ci) *
      (algebraMap _ G (gap P L z ci 0 v) + B.x * algebraMap _ G (gap P L z ci 1 v))
    let Φ : G[X] := ∑ v ∈ range 4096, monomial v (δ v)
    have ne : Φ ≠ 0 := fun e => h ((opens_iff P L z).2 fun ci hc k v hv => by
      have key (N : ℕ) (a : ℕ → G) (e : ∑ v ∈ range N, monomial v (a v) = 0) (hv : v < N) : a v = 0 := by
        simpa [finsetSum_coeff, coeff_monomial, hv] using congrArg (coeff · v) e
      have c : δ v = 0 := key _ _ e hv
      have le : 2 ^ P.cut.lc ≤ 2 := (Nat.pow_le_pow_right two_pos (cut_facts P).1).trans_eq rfl
      have := indep hB (fun t => if t / 2 < 2 ^ P.cut.lc then gap P L z (t / 2) (.ofNat 2 t) v else 0) (by
        rw [← c, show 4 = 2 * 2 from rfl, sum_split, ← sum_subset (range_subset_range.2 le) fun i _ hi =>
          sum_eq_zero fun l hl => by
            rw [if_neg (by rw [mem_range] at hi hl; omega), map_zero, zero_mul]]
        refine sum_congr rfl fun i hi => ?_
        simp [sum_range_succ, mem_range.1 hi, show (1 + 2 * i) / 2 = i by omega, Fin.ofNat]
        ring) (k + 2 * ci) (by have := k.2; omega)
      have e1 : (k.val + 2 * ci) / 2 = ci := by have := k.2; omega
      rwa [e1, if_pos hc, show Fin.ofNat 2 (k + 2 * ci) = k from Fin.ext (by have := k.2; simp; omega)] at this)
    have deg : Φ.natDegree ≤ 4095 := natDegree_sum_le_of_forall_le _ _ fun v hv =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (mem_range.1 hv))
    have roots := (chance_roots_mass B.draw hB.2.2.2.2 Φ ne).trans
      (mul_le_mul_of_nonneg_right (show (Φ.natDegree : ℚ) ≤ 4095 by exact_mod_cast deg) b0)
    refine doomed_drawn hg _ (chance_snd_le (fun _ => _) (by positivity) fun _ =>
      chance_snd_le (fun _ => _) (by positivity) fun _ => roots) l₄ fun d hd => ?_
    have start := start_eq B L z (B.draw d.2.2) hP
    dsimp only
    generalize (∑ ci ∈ range (2 ^ P.cut.lc), B.x ^ (2 * ci) * ∑ v ∈ range 4096, B.draw d.2.2 ^ v *
      (algebraMap _ G (P.shown ci 0 v) + B.x * algebraMap _ G (P.shown ci 1 v))) = c₀ at start ⊢
    refine Doomed.bind (fun a ha => Doomed.bind (fun b hb => Doomed.bind (fun c hc m => ?_)
      (digits_doomed hB' l₂ (fits_plain ((deg_yg (n := P.n) (d := 4 + P.cut.lc) (T := factor B P L (B.draw d.2.2)) a.2.2 b.2.2).mul
        (deg_yg (n := P.n) (d := 4 + P.cut.lc) (T := digits P z) a.2.2 b.2.2))) _ _ fun e => hb (by rw [cube_zero]; exact e)))
      (both_right hB' (by simp) l₂ _ (fits_plain (deg_onDigits (n := P.n) (d := 4 + P.cut.lc) (T := factor B P L (B.draw d.2.2)) (T' := digits P z) a.2.2)) 8 _
        fun e => ha (by rw [cube_zero]; exact e)))
      (both_right (A := A) (g := none) hB' (by simp) l₂ _ (fits_plain (deg_onPlaces (n := P.n) (d := 4 + P.cut.lc) (T := factor B P L (B.draw d.2.2)) (T' := digits P z))) P.n
        (((0 : F), 0), c₀, 0) fun e => hd ?_)
    · rw [cube_zero] at hc
      refine doomed_draw_of ∅ (chance_empty.trans_le k0) fun φ _ => ?_
      by_cases hk : B.read m.2 = matOf B P L (B.draw d.2.2) a.2.2 b.2.2 c.2
      · refine Doomed.bind (fun o _ => Doomed.map (doomed_of_false _ _) fun t ht => hc ?_) (doomed_of_false _ _)
        have := ((true_iff hP _).1 ht).2.2
        rw [sums_right L z hB hP] at this
        rw [factor_ext B L _ hP, ← hk]
        exact this
      · have fit := fits_plain (deg_onHalves B P L (B.draw d.2.2) a.2.2 b.2.2 c.2)
        exact Doomed.bind (fun o ho => Doomed.map (both_right hB' (by simp) l₂ _ fit 2 _ ho)
          fun t ht => ht.2.1.trans (cube_zero _ _).symm)
          (digits_from hB' l₂ fit 2 4 _ fun e => hk (e.trans (cube_onHalves B P L _ _ _ _)))
    · show Φ.eval _ = 0
      rw [sub_eq_zero.2 e] at start
      rw [start, eval_finsetSum]
      exact sum_congr rfl fun v _ => by rw [eval_monomial, mul_comm]

theorem roundsSound : RoundsSound := fun _ _ _ _ _ _ hA hB dA dB xA xB hP l₁ l₂ =>
  ⟨fun _ hg l₃ l₄ h => first_sound hA hB dA hP l₁ l₂ hg l₃ l₄ h,
    fun _ _ _ _ hg l₃ hL h => second_sound hA hB dA dB xA xB hP l₁ l₂ hg l₃ hL h⟩

/-! ## The steps, and what the trees ask of their input -/

section
variable {F G : Type} [CommRing F] [CommRing G] [Algebra (ZMod 8380417) F] [Algebra (ZMod p) G] (A : Flat.Ext F) (B : Flat.Ext G) (P : Pub)
theorem follows_first (g) : Follows (P.first A B g) (P.firstSteps A B g) := by
  have w (n) := pi_uniform n word_uniform
  refine follows_drawn (pair_uniform (pi_uniform _ (w _)) (pair_uniform (pi_uniform _ (w _)) (w _))) fun _ =>
    follows_bind (fun _ => follows_bind (fun _ => follows_bind (fun _ => follows_send
      (Keeps.surjective (pair_uniform (pi_uniform _ (w _)) (w _))) fun _ => follows_draw (pi_uniform _ (w _)) fun _ =>
      follows_bind (fun _ => follows_map (follows_both A B none _ _ _ (by simp)) _) (follows_digits B _ _ (by simp)))
      (follows_digits B _ _ (by simp))) (follows_both A B none _ _ _ (by simp))) (follows_both A B none _ _ _ (by simp))
theorem queryDec_uniform : (P.queryDec A B).Uniform :=
  pair_uniform (pi_uniform _ word_uniform) (pair_uniform (pi_uniform _ word_uniform) (pi_uniform _ word_uniform))
theorem follows_second (o d rows) : Follows (P.second A B o d rows) (P.secondSteps A B) :=
  follows_bind (fun _ => follows_send (Keeps.surjective (pair_uniform (pi_uniform _ (pi_uniform _ word_uniform))
    (pi_uniform _ word_uniform))) fun _ => follows_check (follows_check (follows_ret _))) (follows_both A B none _ _ _ (by simp))
end

theorem rows_ok (hA : A.Ok 8380417 7) (hB : B.Ok p 4) (hP : P.Ok) (u : Out F G) : (P.rows A B u).Ok := by
  obtain ⟨h1, -, -, -, h2, -⟩ := sizes hP
  refine ⟨show 3 ≤ P.r by omega, show 4 ≤ P.e - 4 by omega, fun x t => ⟨(hA.2.1 _ _).trans (by norm_num), fun d => ?_⟩⟩
  simp only [Pub.rows, if_neg (show ¬ 1 + d = 0 by omega)]
  exact (hB.2.1 _ _).trans (by norm_num)
theorem node_lt (hA : A.Ok 8380417 7) (hB : B.Ok p 4) (u : Out F G) (c xh y t) : (P.rows A B u).node z c 0 xh y t < 2 ^ 64 := by
  have one (l : ℕ) (hl : l < 16384) : P.onSlots A B u.toMid l t ≤ 2 ^ 49 := by
    have small : ∀ π < 256, ∀ a ∈ (if π < 252 then part π else some (12, 2 ^ (π - 252))), a.2 ≤ 2 ^ 23 := by decide +kernel
    have bd : 0 < P.cut.bd ∧ P.cut.bd ≤ 7 := by unfold Pub.cut cutOf; split_ifs <;> decide
    unfold Pub.onSlots
    dsimp only
    by_cases h : t < 9
    · simp only [if_pos h]
      generalize e : (if l % 4 + 4 * (l / 256) < 252 then part (l % 4 + 4 * (l / 256))
        else some (12, 2 ^ (l % 4 + 4 * (l / 256) - 252))) = a
      split_ifs
      · cases a with
        | none => exact Nat.zero_le _
        | some a => exact (Nat.mul_le_mul (small _ (by omega) a e) (hA.2.1 _ _).le).trans (by norm_num)
      · exact Nat.zero_le _
    · simp only [if_neg h]
      split_ifs
      · cases (List.range 108).find? fun i => planeAt i = l % 4 + 4 * (l / 256) with
        | none => exact Nat.zero_le _
        | some i => exact (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos ((Nat.mod_lt i bd.1).le.trans bd.2))
            (hB.2.1 _ _).le).trans (by norm_num)
      · exact Nat.zero_le _
  refine lt_of_le_of_lt (sum_le_card_nsmul _ _ (64 * 2 ^ 49) fun j hj => (sum_le_card_nsmul _ _ (2 ^ 49) fun l hl => ?_).trans
    (by simp)) (by simp)
  have := mem_range.1 hj
  have := mem_range.1 hl
  split_ifs
  · exact one (64 * j + l) (by omega)
  · exact Nat.zero_le _

end Aggregate.Registered
