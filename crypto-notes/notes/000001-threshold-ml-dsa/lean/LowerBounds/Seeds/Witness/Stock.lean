import LowerBounds.Seeds.Main
/-! # A stock of entropy: witnesses and controls

All schemes have four parties, `f = 1` and values in the field of five elements, so a blind guess is right with
chance `1/5 ≤ 2^{-2}` and the bound reads `m/2` bits. -/
namespace LowerBounds.Seeds.Stock
open Finset Function LowerBounds.Entropy
open scoped Classical

abbrev F5 := ZMod 5
def xi (i : Fin 4) : F5 := (i : ℕ) + 1

/-- One round and one point. The set-up deals shares of `a` and a common coin. If the coin is zero, three parties read
the point, which is then wide, and the seed is `a` plus its answer. Otherwise the seed is `a`. -/
noncomputable def Ei : Scheme (Fin 4) Unit F5 (F5 × F5 × F5) (F5 × F5) (F5 × F5) Unit F5 Unit 1 where
  f := 1
  hf := by simp
  late := {3}
  card_late := rfl
  coin := fun _ => 1 / 125
  hcoin := ⟨fun _ => by norm_num, by simp [ZMod.card]⟩
  μ := fun _ _ => 1 / 5
  hμ := ⟨fun _ _ => by norm_num, fun _ => by simp [ZMod.card]⟩
  setup := fun r => .leaf fun i => (r.1 + r.2.1 * xi i, r.2.2)
  reader := fun _ i s _ => if s.2 = 0 ∧ i ≠ 3 then .node () fun y => .leaf (s.1, y) else .leaf (s.1, 0)
  value := fun _ _ A v =>
    if 0 ∈ A then 3 * ((v 1).getD 0).1 - 2 * ((v 2).getD 0).1 + ((v 1).getD 0).2
    else if 1 ∈ A then 3 * (3 * ((v 0).getD 0).1 - ((v 2).getD 0).1) + ((v 0).getD 0).2
    else 2 * ((v 0).getD 0).1 - ((v 1).getD 0).1 + ((v 0).getD 0).2
  pub := fun _ _ _ => ()
  seen := fun _ _ _ _ => ()

theorem Ei_vw (ω : Ei.Run) (i : Fin 4) : Ei.view ω 0 i = (ω.1.1.1 + ω.1.1.2.1 * xi i,
    if ω.1.1.2.2 = 0 ∧ i ≠ 3 then ω.2 0 () else 0) := by
  simp only [Scheme.view, Scheme.views, Scheme.state, Scheme.table, Ei, Tree.eval]
  split_ifs <;> simp_all [Tree.eval]

theorem Ei_out (ω : Ei.Run) (A : Finset (Fin 4)) (hA : A.card = 1) :
    Ei.out ω 0 A = ω.1.1.1 + if ω.1.1.2.2 = 0 then ω.2 0 () else 0 := by
  obtain ⟨i, rfl⟩ := card_eq_one.1 hA
  have h := Ei_vw ω
  change Ei.value 0 _ {i} (mask {i} (Ei.view ω 0)) = _
  generalize Ei.view ω 0 = v at h
  obtain ⟨⟨⟨a, b, c⟩, F⟩, H⟩ := ω
  simp only at h ⊢
  generalize H 0 () = y at h ⊢
  have k1 : ∀ a b : F5, 3 * (a + b * xi 1) - 2 * (a + b * xi 2) = a := by decide
  have k2 : ∀ a b : F5, 3 * (3 * (a + b * xi 0) - (a + b * xi 2)) = a := by decide
  have k3 : ∀ a b : F5, 2 * (a + b * xi 0) - (a + b * xi 1) = a := by decide
  fin_cases i <;> simp [Ei, mask, h, k1, k2, k3]

theorem Ei_rd (ω : Ei.Run) (i : Fin 4) : Ei.points ω 0 i = if ω.1.1.2.2 = 0 ∧ i ≠ 3 then {()} else ∅ := by
  simp only [Scheme.points, Scheme.state, Ei, Tree.eval]
  split_ifs <;> simp_all [Tree.reads]

theorem marg {Bs P Y : Type} [Fintype Bs] [Fintype P] [DecidableEq P] [Fintype Y] {m : ℕ} (wB : Bs → ℝ) (μ : P → Y → ℝ)
    (hμ : IsProd (X := fun _ => Y) μ) (g : Bs → ℝ) : ∑ ω : Bs × (Fin m → P → Y), wt wB μ ω * g ω.1 = ∑ b, wB b * g b := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  have := prod_univ_sum (fun _ : Fin m => (univ : Finset (P → Y))) (fun _ h => pw (X := fun _ => Y) μ h)
  rw [Fintype.piFinset_univ] at this
  simp only [wt, mul_right_comm _ _ (g b), ← mul_sum]
  rw [← this]; simp [pw_sum hμ]

theorem Ei_wide : ∑ ω, Ei.w ω * Ei.wide 0 ω = 1 / 5 := by
  have h : ∀ ω : Ei.Run, Ei.wide 0 ω = (fun b : (F5 × F5 × F5) × {F : Finset (Fin 4) // F.card = Ei.f} =>
      if b.1.2.2 = 0 then (1 : ℝ) else 0) ω.1 := fun ω => by
    simp only [Scheme.wide, Scheme.readers, Ei_rd, Fintype.sum_unique, ind]
    by_cases hc : ω.1.1.2.2 = 0
    · have : (univ.filter fun i : Fin 4 => () ∈ (if ω.1.1.2.2 = 0 ∧ i ≠ 3 then ({()} : Finset Unit) else ∅)) = {0, 1, 2} := by
        ext i; fin_cases i <;> simp [hc]
      rw [this]; simp [hc, Ei]
    · simp [hc]
  simp only [h]
  change ∑ ω, wt (fun b : (F5 × F5 × F5) × {F : Finset (Fin 4) // F.card = Ei.f} => Ei.coin b.1 / (Fintype.card (Fin 4)).choose Ei.f) Ei.μ ω * _ = _
  rw [marg _ _ Ei.hμ (fun b : (F5 × F5 × F5) × {F : Finset (Fin 4) // F.card = Ei.f} =>
    if b.1.2.2 = 0 then (1 : ℝ) else 0), Fintype.sum_prod_type]
  have hc : (univ : Finset {F : Finset (Fin 4) // F.card = Ei.f}).card = 4 := by
    rw [card_univ, Fintype.card_finset_len]; simp [Ei]
  simp [Ei, Fintype.sum_prod_type, ZMod.card] at hc ⊢; norm_num
  erw [hc]; norm_num

/-- Shift the secret along the line through F's share. -/
def sh (t : F5) (ω : Ei.Run) : Ei.Run := (((ω.1.1.1 + t * ∑ i ∈ ω.1.2.1, xi i, ω.1.1.2.1 - t, ω.1.1.2.2), ω.1.2), ω.2)

theorem Ei_guess (g : _ × (Unit → Option F5) → F5) : ∑ ω, Ei.w ω * ind (Ei.seed 0 ω = g (Ei.past 0 ω, Ei.probe 0 ω)) ≤ 1 / 5 := by
  set G : Ei.Run → ℝ := fun ω => ind (Ei.seed 0 ω = g (Ei.past 0 ω, Ei.probe 0 ω))
  have hbij : ∀ t, Bijective (sh t) := fun t => (Finite.injective_iff_bijective).1 fun ω ω' e => by
    obtain ⟨⟨⟨a, b, c⟩, F⟩, H⟩ := ω; obtain ⟨⟨⟨a', b', c'⟩, F'⟩, H'⟩ := ω'
    simp only [sh, Prod.mk.injEq] at e
    obtain ⟨⟨⟨h1, h2, h3⟩, rfl⟩, rfl⟩ := e
    simp only [add_left_inj, sub_left_inj] at h1 h2
    rw [h1, h2, h3]
  have h1 : ∀ t, ∑ ω, Ei.w ω * G ω = ∑ ω, Ei.w ω * G (sh t ω) := fun t =>
    ((hbij t).sum_comp fun ω => Ei.w ω * G ω).symm
  have h2 : ∀ ω, ∑ t, G (sh t ω) ≤ 1 := fun ω => by
    obtain ⟨i, hi⟩ := card_eq_one.1 ω.1.2.2
    have hV : ∀ t, Ei.past 0 (sh t ω) = Ei.past 0 ω := fun t => by
      simp only [Scheme.past, sh, Scheme.state, Ei, Tree.eval, hi, sum_singleton, mem_singleton]
      congr 2; funext a; split_ifs with ha
      · subst ha; congr 2; ring
      · rfl
    have hL : ∀ t, Ei.probe 0 (sh t ω) = Ei.probe 0 ω := fun t => by
      funext p; simp only [Scheme.probe, Ei_rd]; rfl
    have hz : ∀ t, Ei.seed 0 (sh t ω) = Ei.seed 0 ω + t * xi i := fun t => by
      simp only [Scheme.seed]; rw [Ei_out _ _ rfl, Ei_out _ _ rfl]; simp only [sh, hi, sum_singleton]; ring
    simp only [G, hV, hL, hz]
    generalize Ei.seed 0 ω = u
    generalize g _ = v
    have key : ∀ (i : Fin 4) (u v : F5), (univ.filter fun t : F5 => u + t * xi i = v).card ≤ 1 := by decide
    have e : ∑ t : F5, ind (u + t * xi i = v) = ((univ.filter fun t : F5 => u + t * xi i = v).card : ℝ) := by
      rw [card_filter]; push_cast; exact sum_congr rfl fun t _ => by unfold ind; split_ifs <;> rfl
    rw [e]; exact_mod_cast key i u v
  have h3 : ∑ t : F5, ∑ ω, Ei.w ω * G (sh t ω) ≤ 1 := by
    rw [sum_comm, ← Ei.w_mass.sum_one]
    refine sum_le_sum fun ω _ => ?_
    rw [← mul_sum]; exact mul_le_of_le_one_right (Ei.w_mass.nonneg ω) (h2 ω)
  rw [← sum_congr rfl fun t _ => h1 t, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h3
  push_cast at h3; linarith

theorem fifth_le : (1 / 5 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℝ) := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num

/-- **Witness at the threshold of wide points.** The mean number of wide points is `1/5 = C(4, 1)/(10 C(2, 1))`. -/
theorem stock_witness_wide : Ei.Agrees 1 ∧ Ei.FewWide ∧ Ei.Hidden 2 ∧ ∑ ω, Ei.w ω * Ei.wide 0 ω = 1 / 5 := by
  have b : ∑ ω, Ei.w ω * ind (Ei.Disagree 0 ω) = 0 := sum_eq_zero fun ω _ => by
    have : ¬ Ei.Disagree 0 ω := fun h => h fun A hA => by rw [Ei_out ω A hA, Ei_out ω _ rfl]
    simp [ind, this]
  refine ⟨⟨fun j ω => (card_le_univ _).trans (by simp), fun j hj => ?_⟩, fun j hj => ?_, fun j hj g => ?_, Ei_wide⟩ <;>
    obtain rfl : j = 0 := by omega
  · rw [b]; norm_num
  · rw [Ei_wide]; simp [Ei]; norm_num
  · exact (Ei_guess g).trans fifth_le

section
variable {M P Y R S0 W Pb Ms : Type} [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P] [Fintype Y] [Inhabited Y]
  [Fintype R] {m : ℕ}

/-- If shifts of the run keep its chance and the coalition's knowledge, and move the seed to five different values,
a guess is right with chance at most `1/5`. -/
theorem hidden_of_shift (E : Scheme M P Y R S0 W Pb F5 Ms m) (φ : ℕ → F5 → E.Run → E.Run)
    (hφ : ∀ j t, Injective (φ j t)) (hw : ∀ j t ω, E.w (φ j t ω) = E.w ω)
    (hk : ∀ j < m, ∀ t ω, E.past j (φ j t ω) = E.past j ω ∧ E.probe j (φ j t ω) = E.probe j ω)
    (hz : ∀ j < m, ∀ ω, Injective fun t => E.seed j (φ j t ω)) : E.Hidden 2 := by
  intro j hj g
  refine le_trans ?_ fifth_le
  set G : E.Run → ℝ := fun ω => ind (E.seed j ω = g (E.past j ω, E.probe j ω))
  have h1 : ∀ t, ∑ ω, E.w ω * G ω = ∑ ω, E.w ω * G (φ j t ω) := fun t => by
    rw [← (Finite.injective_iff_bijective.1 (hφ j t)).sum_comp fun ω => E.w ω * G ω]; simp only [hw]
  have h2 : ∀ ω, ∑ t, G (φ j t ω) ≤ 1 := fun ω => by
    simp only [G, (hk j hj _ ω).1, (hk j hj _ ω).2, ind, sum_boole]
    refine Nat.cast_le_one.2 (card_le_one.2 fun a ha b hb => hz j hj ω ?_)
    exact Eq.trans (mem_filter.1 ha).2 (Eq.symm (mem_filter.1 hb).2)
  have h3 : ∑ t : F5, ∑ ω, E.w ω * G (φ j t ω) ≤ 1 := by
    rw [sum_comm, ← E.w_mass.sum_one]
    refine sum_le_sum fun ω _ => ?_
    rw [← mul_sum]; exact mul_le_of_le_one_right (E.w_mass.nonneg ω) (h2 ω)
  rw [← sum_congr rfl fun t _ => h1 t, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h3
  push_cast at h3; linarith

theorem agrees_of (E : Scheme M P Y R S0 W Pb F5 Ms m) (z : ℕ → E.Run → F5)
    (h : ∀ j ω A, A.card = E.f → E.out ω j A = z j ω) : E.Agrees (Fintype.card P) := by
  refine ⟨fun j ω => card_le_univ _, fun j _ => ?_⟩
  rw [sum_eq_zero fun ω _ => by
    have : ¬ E.Disagree j ω := fun hd => hd fun A hA => by rw [h j ω A hA, h j ω _ E.card_late]
    simp [ind, this]]
  simp
end

/-- The value of a line at zero from the points of three parties. -/
def lineAt (A : Finset (Fin 4)) (v : Fin 4 → Option F5) : F5 :=
  if 0 ∈ A then 3 * (v 1).getD 0 - 2 * (v 2).getD 0 else if 1 ∈ A then 3 * (3 * (v 0).getD 0 - (v 2).getD 0)
  else 2 * (v 0).getD 0 - (v 1).getD 0

/-- A dealt stock: the set-up deals one line for each of `m` rounds, each round opens one, and all shares of a round
are seen after it. Nobody reads the oracle. -/
noncomputable def dealt (m : ℕ) : Scheme (Fin 4) Unit F5 (Fin m → F5 × F5) (Fin m → F5) F5 Unit F5 (Fin 4 → F5) m where
  f := 1
  hf := by simp
  late := {3}
  card_late := rfl
  coin _ := 1 / Fintype.card (Fin m → F5 × F5)
  hcoin := ⟨fun _ => by positivity, by simp⟩
  μ _ _ := 1 / 5
  hμ := ⟨fun _ _ => by norm_num, fun _ => by simp [ZMod.card]⟩
  setup r := .leaf fun i j => (r j).1 + (r j).2 * xi i
  reader j _ s _ := .leaf (if h : j < m then s ⟨j, h⟩ else 0)
  value _ _ := lineAt
  pub _ _ _ := ()
  seen _ _ _ v := v

theorem dealt_view {m : ℕ} (ω : (dealt m).Run) (j : ℕ) (i : Fin 4) : (dealt m).view ω j i =
    if h : j < m then (ω.1.1 ⟨j, h⟩).1 + (ω.1.1 ⟨j, h⟩).2 * xi i else 0 := rfl

theorem dealt_out {m : ℕ} (j : ℕ) (ω : (dealt m).Run) (A : Finset (Fin 4)) (hA : A.card = 1) :
    (dealt m).out ω j A = if h : j < m then (ω.1.1 ⟨j, h⟩).1 else 0 := by
  obtain ⟨i, rfl⟩ := card_eq_one.1 hA
  have k1 : ∀ a b : F5, 3 * (a + b * xi 1) - 2 * (a + b * xi 2) = a := by decide
  have k2 : ∀ a b : F5, 3 * (3 * (a + b * xi 0) - (a + b * xi 2)) = a := by decide
  have k3 : ∀ a b : F5, 2 * (a + b * xi 0) - (a + b * xi 1) = a := by decide
  change lineAt {i} (mask {i} ((dealt m).view ω j)) = _
  by_cases h : j < m <;> fin_cases i <;> simp [lineAt, mask, dealt_view, h, k1, k2, k3]

/-- **Witness with many rounds.** The dealt stock meets all premises for any number of rounds, and the theorem gives
`m/2` bits. -/
theorem stock_witness (m : ℕ) : (dealt m).Agrees 1 ∧ (dealt m).FewWide ∧ (dealt m).Hidden 2 ∧
    (m : ℝ) / 2 ≤ H (dealt m).w (dealt m).σ / Real.log 2 := by
  have a : (dealt m).Agrees 1 := agrees_of (dealt m) _ dealt_out
  have b : (dealt m).FewWide := fun j _ => by
    simp [Scheme.wide, Scheme.readers, Scheme.points, dealt, Tree.reads, ind]
  have c : (dealt m).Hidden 2 := by
    let φ : ℕ → F5 → (dealt m).Run → (dealt m).Run := fun j t ω =>
      ((fun u => ω.1.1 u + if (u : ℕ) = j then (t * ∑ i ∈ ω.1.2.1, xi i, -t) else 0, ω.1.2), ω.2)
    have hp : ∀ j t ω u, (dealt m).probe u (φ j t ω) = (dealt m).probe u ω := fun j t ω u => by
      funext p; simp [Scheme.probe, Scheme.points, dealt, Tree.reads]
    refine hidden_of_shift _ φ (fun j t ω ω' e => ?_) (fun _ _ _ => rfl) (fun j _ t ω => ⟨?_, hp j t ω j⟩) fun j hj ω => ?_
    · simp only [φ, Prod.mk.injEq] at e
      refine Prod.ext (Prod.ext (funext fun u => ?_) e.1.2) e.2
      have := congrFun e.1.1 u
      rw [e.1.2] at this
      exact add_right_cancel this
    · have : ∀ u ≤ j, (dealt m).past u (φ j t ω) = (dealt m).past u ω := by
        intro u hu
        induction u with
        | zero =>
          obtain ⟨i, hi⟩ := card_eq_one.1 ω.1.2.2
          simp only [Scheme.past, φ, hi, mem_singleton, sum_singleton]
          congr 2; funext a; split_ifs with ha
          · subst ha; congr 1; funext v
            simp only [Scheme.state, dealt, Tree.eval]
            split_ifs <;> simp; ring
          · rfl
        | succ u ih =>
          have hv : (dealt m).view (φ j t ω) u = (dealt m).view ω u := by
            funext i; simp [dealt_view, φ, show u ≠ j by omega]
          simp only [Scheme.past, ih (by omega), hp, Scheme.seed, Scheme.out, hv]
          rfl
      exact this j le_rfl
    · obtain ⟨i, hi⟩ := card_eq_one.1 ω.1.2.2
      intro t t' e
      simp only [Scheme.seed, dealt_out j _ _ (dealt m).card_late, dif_pos hj, φ, if_true, hi, sum_singleton,
        Prod.fst_add, add_right_inj] at e
      revert i t t'
      exact fun i _ => (by decide : ∀ (i : Fin 4) (t t' : F5), t * xi i = t' * xi i → t = t') i
  refine ⟨a, b, c, ?_⟩
  have := stock _ _ _ _ _ _ _ _ _ m (dealt m) 1 2 (by norm_num) a (.inl b) c
  linarith

/-- Replicated points: in each round there is one point for each party, read by the three others, and the seed is
the sum of the four answers. The set-up leaves nothing. -/
noncomputable def replicated (m : ℕ) : Scheme (Fin 4) (Fin 4) F5 Unit Unit (Fin 4 → F5) Unit F5 (Fin 4 → Fin 4 → F5) m where
  f := 1
  hf := by simp
  late := {3}
  card_late := rfl
  coin _ := 1
  hcoin := ⟨fun _ => by norm_num, by simp⟩
  μ _ _ := 1 / 5
  hμ := ⟨fun _ _ => by norm_num, fun _ => by simp [ZMod.card]⟩
  setup _ := .leaf fun _ => ()
  reader _ i _ _ := .node (i + 1) fun a => .node (i + 2) fun b => .node (i + 3) fun c =>
    .leaf fun p => if p = i + 1 then a else if p = i + 2 then b else if p = i + 3 then c else 0
  value _ _ A v := ∑ p, (v (if p + 1 ∈ A then p + 2 else p + 1)).getD 0 p
  pub _ _ _ := ()
  seen _ _ _ v := v

theorem replicated_view {m : ℕ} (ω : (replicated m).Run) (j : ℕ) (i p : Fin 4) :
    (replicated m).view ω j i p = if p = i then 0 else (replicated m).table ω j p := by
  simp only [Scheme.view, Scheme.views, replicated, Tree.eval]
  fin_cases i <;> fin_cases p <;> simp

theorem replicated_points {m : ℕ} (ω : (replicated m).Run) (j : ℕ) (i p : Fin 4) :
    p ∈ (replicated m).points ω j i ↔ p ≠ i := by
  simp only [Scheme.points, replicated, Tree.reads]
  fin_cases i <;> fin_cases p <;> simp

theorem replicated_out {m : ℕ} (j : ℕ) (ω : (replicated m).Run) (A : Finset (Fin 4)) (hA : A.card = 1) :
    (replicated m).out ω j A = ∑ p, (replicated m).table ω j p := by
  obtain ⟨i, rfl⟩ := card_eq_one.1 hA
  change ∑ p, (mask {i} ((replicated m).view ω j) (if p + 1 ∈ ({i} : Finset (Fin 4)) then p + 2 else p + 1)).getD 0 p = _
  refine sum_congr rfl fun p _ => ?_
  fin_cases i <;> fin_cases p <;> simp [mask, replicated_view]

/-- **Control for the wide points.** With four wide points a round, quorums agree and the seed is hidden for any
number of rounds, while the set-up has no entropy. -/
theorem stock_control (m : ℕ) : (replicated m).Agrees 4 ∧ (replicated m).Hidden 2 ∧
    H (replicated m).w (replicated m).σ = 0 := by
  refine ⟨agrees_of (replicated m) _ replicated_out, ?_, ?_⟩
  · let φ : ℕ → F5 → (replicated m).Run → (replicated m).Run := fun j t ω =>
      (ω.1, fun u p => ω.2 u p + if (u : ℕ) = j ∧ p ∈ ω.1.2.1 then t else 0)
    have ht : ∀ j t ω u p, (replicated m).table (φ j t ω) u p =
        (replicated m).table ω u p + if u < m ∧ u = j ∧ p ∈ ω.1.2.1 then t else 0 := fun j t ω u p => by
      simp only [Scheme.table, φ]
      by_cases h : u < m <;> simp [h]
    have hp : ∀ j t ω u, (replicated m).probe u (φ j t ω) = (replicated m).probe u ω := fun j t ω u => by
      obtain ⟨i, hi⟩ := card_eq_one.1 ω.1.2.2
      funext p
      simp only [Scheme.probe, replicated_points, ht]
      simp only [φ, hi, mem_singleton, exists_eq_left]
      by_cases h : p = i <;> simp [h]
    refine hidden_of_shift _ φ (fun j t ω ω' e => ?_) (fun _ _ _ => by simp [Scheme.w, pw, replicated, φ])
      (fun j _ t ω => ⟨?_, hp j t ω j⟩) fun j hj ω => ?_
    · simp only [φ, Prod.mk.injEq] at e
      refine Prod.ext e.1 (funext fun u => funext fun p => ?_)
      have := congrFun (congrFun e.2 u) p
      rw [e.1] at this
      exact add_right_cancel this
    · have : ∀ u ≤ j, (replicated m).past u (φ j t ω) = (replicated m).past u ω := by
        intro u hu
        induction u with
        | zero => rfl
        | succ u ih =>
          have hv : (replicated m).view (φ j t ω) u = (replicated m).view ω u := by
            funext i p; simp [replicated_view, ht, show u ≠ j by omega]
          simp only [Scheme.past, ih (by omega), hp, Scheme.seed, Scheme.out, hv]
          rfl
      exact this j le_rfl
    · obtain ⟨i, hi⟩ := card_eq_one.1 ω.1.2.2
      intro t t' e
      simpa [Scheme.seed, replicated_out j _ _ (replicated m).card_late, ht, hj, hi, sum_add_distrib] using e
  · rw [← H_const (replicated m).w_mass ()]
    exact H_congr (replicated m).w_mass (fun _ _ _ => by simp [Scheme.σ, Scheme.state, replicated, Tree.reads, Tree.eval])
      fun _ _ _ => rfl

end LowerBounds.Seeds.Stock
