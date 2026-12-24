import Selection.Proof.Sdith.Fits
import Selection.Proof.Sdith.Labels
import Selection.Proof.Sdith.Mean
/-! The bounds for an ideal cipher, as numbers. -/
namespace Selection.Sdith
open Faest Seeds Ratio
open Faest.Prog hiding pure bind
variable {P : Params} {H : Hashes P}

/-- The terms in `q_p`, divided by `q_p`, at `q_p = 2 ^ 64`. -/
def perSession (lam' τ D m r : Nat) : Rat :=
  let c : Rat := τ * (2 * D + m)
  (9 * r + τ * (D + (m * (m - 1) / 2 : Nat))) / 2 ^ 128 + 2 ^ 64 * c ^ 2 / 2 ^ (128 + lam') +
    2 * (2 ^ 64) ^ 4 * c ^ 5 / (120 * 2 ^ (lam' * 4))

theorem bound_le {lam' τ D m r qp : Nat} {qE q' ε : Rat} (hq : qp ≤ 2 ^ 64) (hc : τ * (2 * D + m) ≤ 2 ^ 64)
    (h0 : 0 ≤ q') (hE : qE ≤ q' + qp * r) (hε : perSession lam' τ D m r ≤ ε) :
    bound 128 lam' τ D m 1 4 qp qE ≤ 9 * q' / 2 ^ 128 + qp * ε := by
  have hx : (qp : Rat) ≤ 2 ^ 64 := by exact_mod_cast hq
  have hx0 : (0 : Rat) ≤ qp := Rat.natCast_nonneg
  have hc' : (τ * (2 * D + m) : Rat) ≤ 2 ^ 64 := by exact_mod_cast hc
  have hc0 : (0 : Rat) ≤ τ * (2 * D + m) := by exact_mod_cast Nat.zero_le _
  have hr : (0 : Rat) ≤ qp * r := Rat.mul_nonneg hx0 Rat.natCast_nonneg
  have hε' := Rat.mul_le_mul_of_nonneg_left hε hx0
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 hε')
  simp only [bound, perSession, Rat.mul_assoc (qp : Rat) τ, Rat.div_def, show factorial (4 + 1) = 120 from rfl]
  generalize (τ * (2 * D + m) : Rat) = c at *
  generalize (τ * (D + (m * (m - 1) / 2 : Nat)) : Rat) = e
  generalize (qp : Rat) = x at *
  have hu : (0 : Rat) ≤ (2 ^ (128 + lam'))⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 (two_pow_pos _))
  have hv : (0 : Rat) ≤ (((120 : Nat) : Rat) * 2 ^ (lam' * 4))⁻¹ :=
    Rat.le_of_lt (Rat.inv_pos.2 (Rat.mul_pos (by decide) (two_pow_pos _)))
  have hv' : ((120 : Nat) : Rat) = 120 := rfl
  rw [hv'] at hv ⊢
  generalize ((2 : Rat) ^ (128 + lam'))⁻¹ = u at *
  generalize ((120 : Rat) * 2 ^ (lam' * 4))⁻¹ = v at *
  have hM0 := Rat.mul_nonneg hx0 hc0
  have hM : x * c ≤ 2 ^ 64 * 2 ^ 64 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx hc0) (Rat.mul_le_mul_of_nonneg_left hc' (by decide +kernel))
  have ht0 : (0 : Rat) ≤ ((2 : Rat) ^ 128)⁻¹ := by decide +kernel
  have ht : (2 : Rat) ^ 64 * 2 ^ 64 * ((2 : Rat) ^ 128)⁻¹ = 1 := by decide +kernel
  have h8 : (((1 + 1) * 4 : Nat) : Rat) = 8 := rfl
  have h1' : ((1 : Nat) : Rat) - 1 = 0 := by decide +kernel
  rw [h8, h1']
  generalize ((2 : Rat) ^ 128)⁻¹ = t at *
  generalize (2 : Rat) ^ 64 = N at *
  have hB0 := Rat.mul_nonneg hM0 ht0
  have hB := Rat.mul_le_mul_of_nonneg_right hM ht0
  have hA0 : 0 ≤ 8 + x * c * t := by grind
  have hA : 8 + x * c * t ≤ 9 := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hE hA0)
    (Rat.mul_le_mul_of_nonneg_right hA (Rat.add_nonneg h0 hr))) ht0
  have h2 := Rat.mul_le_mul_of_nonneg_right hx (Rat.mul_nonneg (Rat.mul_nonneg hx0 (Rat.pow_nonneg (n := 2) hc0)) hu)
  have h3 := Rat.mul_le_mul_of_nonneg_right (pow_le_pow hx0 hx 4)
    (Rat.mul_nonneg (Rat.mul_nonneg hx0 (Rat.pow_nonneg (n := 5) hc0)) hv)
  generalize 8 + x * c * t = A at *
  clear hq hc hε hε' hB hB0 ht hM
  grind

def selBudget (P : Params) : Nat := if P.cipher then 2 ^ 14 else 0

theorem mul_inv_pow (x : Rat) (n : Nat) : x * (1 / 2 ^ n) = x / 2 ^ n := by simp [Rat.div_def]

/-- `Budget`, where calls that repeat those of `sel` are free. -/
def Spent (hashes : Prog Sig.empty (Hashes P)) (qp : Nat) (D : (scheme P).Distinguisher) (q' : Rat) : Prop :=
  qp ≤ 2 ^ 64 ∧ (∃ q : Nat, (∀ H, Spends H qp D q) ∧ q + genCalls hashes ≤ q') ∧ (P.cipher → hashes.expect selCalls ≤ 2 ^ 14)

theorem Budget.spent {hashes qp D q'} (h : Budget (P := P) hashes qp D q') : Spent hashes qp D q' :=
  ⟨h.1, h.2.1.imp fun _ h => ⟨fun _ => spends_of h.1, h.2⟩, h.2.2⟩

/-- From the bound for each choice of the hash functions to the numbers. -/
theorem averaged {hashes qp D q'} (h : Spent (P := P) hashes qp D q') {lam' τ d m t n : Nat} {x e : Hashes P → Rat}
    (hx : ∀ H, Within (x H) (bound 128 lam' τ d m 1 4 qp (e H)))
    (he : ∀ (q : Nat) H, Spends H qp D q → e H ≤ q + meanCalls (cipherIn H) gen + qp * (selCalls H + t))
    (hc : τ * (2 * d + m) ≤ 2 ^ 64) (hε : perSession lam' τ d m (selBudget P + t) ≤ 1 / 2 ^ n) :
    Within (hashes.expect x) (9 * q' / 2 ^ 128 + qp / 2 ^ n) := by
  obtain ⟨hqp, ⟨q, hD, hq⟩, hs⟩ := h
  have h0 : 0 ≤ genCalls hashes :=
    expect_nonneg _ fun _ => expect_nonneg _ fun _ => expect_nonneg _ fun _ => Rat.natCast_nonneg
  have h1 : hashes.expect selCalls ≤ selBudget P := by
    unfold selBudget; split
    · exact_mod_cast hs (by assumption)
    · exact expect_le _ fun _ => selCalls_hash (Bool.eq_false_iff.2 (by assumption))
  have h2 : (0 : Rat) ≤ q := Rat.natCast_nonneg
  have h3 : hashes.expect e ≤ q + genCalls hashes + qp * (hashes.expect selCalls + t) := by
    refine Rat.le_trans (expect_mono _ fun H => he q H (hD H)) (le_of_eq' ?_)
    simp only [expect_add, expect_mul_left, expect_const, genCalls]
  have hb (y : Rat) : bound 128 lam' τ d m 1 4 qp y =
      (bound 128 lam' τ d m 1 4 qp 1 - bound 128 lam' τ d m 1 4 qp 0) * y + bound 128 lam' τ d m 1 4 qp 0 := by
    simp only [bound, Rat.div_def]; grind
  have h4 : (hashes.expect fun H => bound 128 lam' τ d m 1 4 qp (e H)) ≤ 9 * q' / 2 ^ 128 + qp / 2 ^ n := by
    have : (hashes.expect fun H => bound 128 lam' τ d m 1 4 qp (e H)) = bound 128 lam' τ d m 1 4 qp (hashes.expect e) := by
      rw [hb (hashes.expect e)]; simp only [fun H => hb (e H), expect_add, expect_mul_left, expect_const]
    rw [this, ← mul_inv_pow qp]
    have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.natCast_nonneg (a := qp))
    clear hs hb
    generalize genCalls hashes = g at *
    generalize hashes.expect selCalls = s at *
    exact bound_le hqp hc (by grind) (by push_cast; grind) hε
  refine ⟨Rat.le_trans (expect_mono _ fun H => (hx H).1) h4, Rat.le_trans (le_of_eq' ?_)
    (Rat.le_trans (expect_mono _ fun H => (hx H).2) h4)⟩
  have := expect_mul_left hashes (-1) x
  simp only [Rat.neg_mul, Rat.one_mul] at this
  exact this.symm

theorem numbers (P : Params) :
    (P.tau * (2 * P.depth + 11) ≤ 2 ^ 64 ∧ P.tau * (2 * 0 + 2) ≤ 2 ^ 64 ∧ P.tau * (2 * 0 + 11) ≤ 2 ^ 64) ∧
    perSession P.saltBits P.tau P.depth 11 (selBudget P + (P.treeCalls + 0)) ≤ 1 / 2 ^ P.level ∧
    perSession P.saltBits P.tau 0 2 (selBudget P + (P.treeCalls + (P.tau * P.depth * 2 + P.tau * 11))) ≤ 1 / 2 ^ P.level ∧
    perSession P.saltBits P.tau 0 11 (selBudget P + (P.treeCalls + 0)) ≤ 1 / 2 ^ P.level := by
  cases P <;> decide +kernel

theorem idealBound' {hashes qp D q'} (h : Spent (P := P) hashes qp D q') :
    Within (mean hashes fun f => (scheme P).advZk f sim qp D) (9 * q' / 2 ^ 128 + qp / 2 ^ P.level) :=
  averaged h (fun H => have ⟨a, b, c, d, e⟩ := labelsFit P H
    zkIdeal _ _ _ _ (tree P) (cipherIn H) sim _ _ P.saltBits P.tau P.depth 1 4 qp D
      (fun _ _ => (treeFits P).1 _) (treeFits P).2 a b c d (by omega) (by omega) e)
    (fun _ _ hD => mean_ideal (sg := (tree P).signer) qp hD cheap_signer) (numbers P).1.1 (numbers P).2.1

theorem idealBound : IdealBound := fun _ _ _ _ _ h => idealBound' h.spent

theorem Apart.sublist {l l' : List (List Block)} {n} (h : Apart l' n) (s : l.Sublist l') : Apart l n :=
  ⟨fun x hx => h.1 x (s.subset hx), fun x => Nat.le_trans s.countP_le (h.2 x)⟩

theorem uniform_world {m : Nat} (x : List Nat) : Costs (prfWorld (O := O P) (lam := 128) (s := 128) (m := m) .uniform x) 0 ∧
    All (PrfFits x) (prfWorld (O := O P) (lam := 128) (s := 128) (m := m) .uniform x) :=
  ⟨prfWorld_calls (b := 0) (fun _ _ _ => atMost_blocks _) (Nat.le_refl _), prfWorld_fits _ _⟩

theorem prfOfIdeal : PrfOfIdeal := by
  intro P hashes qp D q' h B ε
  have e := (labelsFit P fun _ _ => 0).2.2.2.2
  have hs := shape P
  have hB : B.Names qp fun t => ∃ i : Indices P, t = i.paths := treeAdv_names (tree P) qp D fun i => ⟨i, rfl⟩
  have hl : P.saltBits ≤ 128 := by cases P <;> decide
  refine ⟨fun j => averaged h.spent (fun H => prfIdeal _ _ _ _ _ _ _ _ P.tau 1 4 qp _ (labelsFit P H).1 (labelsFit P H).2.2.1 hl
      (by omega) (by omega) (names_via hB _ ?_))
      (fun _ _ hD => mean_via (c := P.tau * P.depth * 2 + P.tau * 11) qp hD uniform_world ?_)
      (numbers P).1.2.1 (numbers P).2.2.1,
    averaged h.spent (fun H => prfIdeal _ _ _ _ _ _ _ _ P.tau 1 4 qp _ (labelsFit P H).2.1 (labelsFit P H).2.2.2.1 hl
      (by omega) (by omega) (names_via hB _ ?_))
      (fun _ _ hD => mean_via (c := 0) qp hD uniform_world ?_) (numbers P).1.2.2 (numbers P).2.2.2⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨(hs i).2.1 j, fun salt => Apart.sublist (e i salt)
      (((level_sublist j _).map _).trans (List.sublist_append_left ..))⟩
  · rintro i ⟨salt, cs⟩ -
    refine ⟨((resume_calls (a := 2) (b := 11) (fun _ _ _ => encAll_calls _ _) (fun _ _ _ => encAll_calls _ _)
      salt j _ cs).map _).mono ?_, (resume_format salt j _ cs).bind fun _ h => h⟩
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (inner_le (hs i).1 (hs i).2.1)) (Nat.mul_le_mul_right _ (hs i).2.2.1)
  · rintro _ ⟨i, rfl⟩
    exact ⟨(hs i).2.2.1, fun salt => Apart.sublist (e i salt) (List.sublist_append_right ..)⟩
  · rintro i ⟨salt, outs⟩ hf
    refine ⟨((atMost_mapList (n := 0) fun _ _ => (atMost_bits _ 0).map _).map _).mono (by omega),
      (all_tags _).bind fun _ h => ⟨h, List.map_fst_zip (Nat.le_of_eq (Eq.symm hf))⟩⟩

end Selection.Sdith
