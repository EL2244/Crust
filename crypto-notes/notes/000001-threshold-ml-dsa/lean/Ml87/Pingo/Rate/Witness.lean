import Ml87.Pingo.Rate.Main
import Ml87.Pingo.Rate.Proof.Base.Common.Tools.GaussMass
/-! # The lists have content, and controls

The rate claims give the finite `R` themselves. With no listed set `Passing` holds at `R = 1`, so the lists are shown to have sets that can be active (`seats` is in `Proof/Planes`). No witness shows a hidden key or a win under
this rule, or a deal of stock pieces that fails. No control reads the losses that `InBits` lists for parts (b) and (c). -/
set_option exponentiation.threshold 600
noncomputable section
namespace Ml87.Pingo.Rate.Witness
open Classical Finset Real _root_.Pingo Common Common.Spectrum Coin Ramp
open JointTest (Passes)
open Rime.Turns.Covers (four fano affine)

/-- Lists that pass (V1), each with a listed set: seven triples and two pairs among 25, and three pairs with a triangle among nine. -/
theorem listsLive : (Lists.TeamsPass (N := 25) (f := 8) 9 (fun u => {i | i.val % 9 = u}) ∧
      ∃ A : Finset (Fin 25), #A = 9 ∧ ∀ u : Fin 9, (A ∩ ({i | i.val % 9 = u} : Finset (Fin 25))).Nonempty) ∧
    Lists.PairsPass (N := 9) (f := 4) ![{0, 1}, {2, 3}, {4, 5}] {6, 7, 8} ∧
      ∃ A : Finset (Fin 9), #A = 5 ∧ ∀ u ∈ Lists.sides (f := 4) ![{0, 1}, {2, 3}, {4, 5}] {6, 7, 8}, (A ∩ u).Nonempty := by
  refine ⟨⟨?_, ({i | i.val < 9} : Finset (Fin 25)), ?_, ?_⟩, ?_, {0, 2, 4, 6, 7}, ?_, ?_⟩ <;> (try unfold Lists.TeamsPass) <;> (try unfold Lists.PairsPass) <;> decide +kernel

/-- Four sets and the two planes list 6, 28 and 72 sets, and each list of teams, or of pairs with a triangle at `f ≥ 1`, that passes (V1) lists a set. -/
theorem setsListed : (#(seats (four.image compl)) = 6 ∧ #(seats (fano.image compl)) = 28 ∧ #(seats (affine.image compl)) = 72) ∧
    (∀ (N f g : ℕ) (team : Fin (f + 1) → Finset (Fin N)), Lists.TeamsPass g team → ∃ A : Finset (Fin N), #A = f + 1 ∧ ∀ u ∈ univ.image team, (A ∩ u).Nonempty) ∧
    ∀ (N f : ℕ) (pair : Fin (f - 1) → Finset (Fin N)) tri, 1 ≤ f → Lists.PairsPass pair tri → ∃ A : Finset (Fin N), #A = f + 1 ∧ ∀ u ∈ Lists.sides pair tri, (A ∩ u).Nonempty := by
  have of {N f : ℕ} {H : Finset (Finset (Fin N))} {m : ℚ} {A} (h : A ∈ Rime.Turns.Covers.workers f (Lists.blocks H) m) : #A = f + 1 ∧ ∀ u ∈ H, (A ∩ u).Nonempty := by
    obtain ⟨c, out, -⟩ := mem_filter.1 h
    refine ⟨(mem_powersetCard.1 c).2, fun u hu => ?_⟩
    obtain ⟨i, hi, n⟩ := not_subset.1 (out _ (mem_image_of_mem _ hu))
    exact ⟨i, mem_inter.2 ⟨hi, by simpa using n⟩⟩
  refine ⟨by decide +kernel, fun N f g team ok => ?_, fun N f pair tri f1 ok => ⟨_, of ((Lists.Proof.pairs N f pair tri f1 ok).2.2.2.2.1 0)⟩⟩
  obtain ⟨A, hA⟩ := (Lists.Proof.teams N f g team ok).2.2.2.1
  exact ⟨A, of hA⟩

/-- The premise of `ListLinked` holds on each listed set of the three kinds of list. -/
theorem fewHolders {N f g : ℕ} (A : Finset (Fin N)) : (#A = 3 → ∀ u, #(A ∩ u) ≤ 3) ∧
    (∀ (pair : Fin (f - 1) → Finset (Fin N)) tri, Lists.PairsPass pair tri → ∀ u ∈ Lists.sides pair tri, #(A ∩ u) ≤ 3) ∧
    ∀ team : Fin (f + 1) → Finset (Fin N), Lists.TeamsPass g team → #A = f + 1 → (∀ u ∈ univ.image team, (A ∩ u).Nonempty) → ∀ u ∈ univ.image team, #(A ∩ u) ≤ 3 := by
  refine ⟨fun h u => (card_le_card inter_subset_left).trans_eq h, fun pair tri ok u hu => (card_le_card inter_subset_right).trans ?_, fun team ok c meet u hu => ?_⟩
  · rcases mem_union.1 hu with h | h
    · obtain ⟨k, -, rfl⟩ := mem_image.1 h; rw [ok.1 k]; norm_num
    · rw [(mem_powersetCard.1 h).2]; norm_num
  · obtain ⟨k, -, rfl⟩ := mem_image.1 hu
    obtain ⟨-, iff, all, -⟩ := Lists.Proof.teams _ _ g team ok
    rw [(iff A).1 (all A c (apart_of meet)) k]; norm_num

/-- **A rated claim with a small right side.** On nine teams among 25, each player within the counts of `capped` forges with a chance of at most `2⁻⁹³` if the two advantages of its solvers sum to at most `2⁻⁹⁶`. -/
theorem teamsSmall [Nonempty Scores.KeptWords] (g : ℕ) (team : Fin 9 → Finset (Fin 25)) (ok : Lists.TeamsPass (f := 8) g team) (C : Finset (Fin 25)) (few : #C ≤ 8) :
    let Γ := design rows[9].1 rows[9].2 Unit; let H := univ.image team; let K : Pieces 25 := ⟨H, (·.1), rule rows[9] 6⟩
    let listed (A : Team Γ) := ∀ u ∈ H, (A.1 ∩ u).Nonempty; let o := ownParts Γ C; let T := test Γ C o listed; let N : Test.Counts := ⟨2 ^ 72, 2 ^ 64, 2 ^ 18⟩
    ∃ x : H, Disjoint x.1 C ∧ ∀ A : T.Player (Bytes × Sig), A.Calls (2 ^ 128) (2 ^ 80) → let B := T.forger N A
      World.rom.mlwe87 (planting K C x (JointTest.accepting B)) + World.rom.stmsis87 (JointTest.solving (K.deal.map fun d => o.seen d.1) B) ≤ 2⁻¹ ^ 96 →
      T.forgery N (given K.deal (ListedPass listed)) A ≤ 2⁻¹ ^ 93 := by
  intro Γ H K listed o T N
  obtain ⟨⟨x, apart⟩, rated⟩ := (Main.teamsRated rows[9] (by simp) g team ok).2 C few
  refine ⟨x, apart, fun A calls => ?_⟩
  intro B small
  refine (rated x apart _ _ _ _ (2 ^ 15) A le_rfl (by norm_num) (by norm_num) calls).trans ?_
  have e := (JointTest.Proof.ends _ B).1 (K.deal.map fun d => (o.seen d.1, d.2))
  replace e := e.trans_eq (congrArg₂ (· + ·) (Proof.pieces_same (ρ := rows[9].1) (b := rows[9].2) K C x apart _) rfl)
  rw [PMF.map_comp] at e
  have a := Main.inBits.1 rows[9] (List.getElem_mem _)
  have b := (Main.inBits.2.1 _ _ (ENNReal.toReal_nonneg.trans e) small (by norm_num)).1 rows[9].1 1.57 (by norm_num) (by norm_num)
  have c : (2 : ℝ) ^ (-94.8 : ℝ) ≤ 2⁻¹ ^ 94 := Proof.rpow_le_of_pow 5 (by norm_num) (-474) (by positivity) (by norm_num) (by norm_num)
  have d : (2 : ℝ) ^ (1.2 : ℝ) ≤ 4 := Proof.rpow_le_of_pow 5 (by norm_num) 6 (by norm_num) (by norm_num) (by norm_num)
  refine (sub_le_iff_le_add.1 b).trans ((add_le_add (mul_le_mul_of_nonneg_right d (by positivity)) ((a _).trans c)).trans (by norm_num))

/-- The same in part (c), on each of the 17 rows on a ramp, with `2⁻⁹²`. -/
theorem rampSmall [Nonempty Scores.KeptWords] (ρ : Row) (b : ℕ) (ϱ : ℚ × ℚ) (R : ℚ) (C U : Finset (Fin ρ.N)) (hz : (((ρ, b), ϱ), R) ∈ rated) (sub : C ⊆ U) (cU : #U = ρ.f) :
    let K := rampAt ρ ϱ; let deal := K.deal ρ (rampRule (ρ, b)); let o := handed b K (rampRule (ρ, b)) U C
    let T := test (design ρ b Pair) C o (fun _ => True); let N : Test.Counts := ⟨2 ^ 72, 2 ^ 64, 2 ^ 18⟩
    ∀ A : T.Player (Bytes × Sig), A.Calls (2 ^ 128) (2 ^ 80) → let B := T.forger N A
      advantage U (errors ϱ) (JointTest.accepting B) + World.rom.stmsis87 (JointTest.solving (deal.map fun d => K.seen U d.1) B) ≤ 2⁻¹ ^ 96 →
      T.forgery N (given deal (ListedPass fun _ => True)) A ≤ 2⁻¹ ^ 92 := by
  intro K deal o T N A calls B small
  refine ((Main.rampRated ρ b ϱ R C U hz sub cU).1 _ _ _ _ (2 ^ 15) A le_rfl (by norm_num) (by norm_num) calls).trans ?_
  have row := (Proof.ramp_checks _ (List.of_mem_zip hz).1).1
  have a := Main.inBits.1 _ row
  have x0 : 0 ≤ advantage U (errors ϱ) (JointTest.accepting B) + World.rom.stmsis87 (JointTest.solving (deal.map fun d => K.seen U d.1) B) :=
    add_nonneg (abs_nonneg _) (Env.pr_nonneg ..)
  have e := (Main.inBits.2.1 _ _ x0 small (by norm_num)).2 _ hz
  have c : (2 : ℝ) ^ (-94.8 : ℝ) ≤ 2⁻¹ ^ 94 := Proof.rpow_le_of_pow 5 (by norm_num) (-474) (by positivity) (by norm_num) (by norm_num)
  have d : (2 : ℝ) ^ (if ϱ = (1, 0.663) then 2.7 else 0.93 : ℝ) ≤ 8 := by
    refine (rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ (3 : ℝ) by split_ifs <;> norm_num)).trans ?_
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]; norm_num
  refine (sub_le_iff_le_add.1 e).trans ((add_le_add (mul_le_mul_of_nonneg_right d (by positivity)) ((a _).trans c)).trans (by norm_num))

/-- **Control.** One bit is too few for the last term at `R = 1.6`. -/
theorem oneBitFails (ρ : Row) : ¬ lastTerm ρ 1.6 (2⁻¹ ^ 249) ≤ 2 ^ (1 : ℝ) * 2⁻¹ ^ 249 := by
  rw [lastTerm_eq, not_le, rpow_one]
  have c0 : 0 ≤ (((2 ^ 128 : ℕ) : ℝ) + 2 ^ 27 * (2 ^ 80 : ℕ) + 4) ^ 2 / 2 ^ 513 := by positivity
  have c : (((2 ^ 128 : ℕ) : ℝ) + 2 ^ 27 * (2 ^ 80 : ℕ) + 4) ^ 2 / 2 ^ 513 ≤ 2⁻¹ ^ 150 := by norm_num
  generalize (((2 ^ 128 : ℕ) : ℝ) + 2 ^ 27 * (2 ^ 80 : ℕ) + 4) ^ 2 / 2 ^ 513 = u at c c0
  have g : (1.28 : ℝ) ≤ exp (0.2801 + 0.51 * ((2 ^ 64 : ℕ) : ℝ) * 2 ^ 15 * eps ^ 2) := by
    have : 0 ≤ 0.51 * ((2 ^ 64 : ℕ) : ℝ) * 2 ^ 15 * eps ^ 2 := by positivity
    linarith [add_one_le_exp (0.2801 + 0.51 * ((2 ^ 64 : ℕ) : ℝ) * 2 ^ 15 * eps ^ 2)]
  have p : (1.6 * 2⁻¹ ^ 249 : ℝ) ≤ (1.6 * (2⁻¹ ^ 249 + u)) ^ (1 - 1 / 2 ^ 15 : ℝ) := by
    have one : (1.6 * (2⁻¹ ^ 249 + u) : ℝ) ≤ 1 := le_trans (by gcongr : _ ≤ (1.6 * (2⁻¹ ^ 249 + 2⁻¹ ^ 150) : ℝ)) (by norm_num)
    refine le_trans (by nlinarith) ((rpow_one _).ge.trans (rpow_le_rpow_of_exponent_ge (by positivity) one (by norm_num)))
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul g p (by positivity) (exp_pos _).le)

/-- **Control on the method.** On the first row on a ramp the computed shells are refused for variances that are 1% larger, and for a bound on the chance of failure that is 1% smaller.
On nine teams among 25 the certificate is refused for rests with squared weights up to 1.01. -/
theorem certificateRefuses : (rated.zip shells)[0]?.isSome ∧ (∀ y ∈ (rated.zip shells)[0]?,
    let r := y.1.1.1; let v := restVar r.1 (rampAt r.1 y.1.1.2); let c := certOf r v.2 y.2
    certified c r (1.01 * v.1) (1.01 * v.2) = false ∧ certified { c with ε := 0.99 * c.ε } r v.1 v.2 = false) ∧
    Pack.check { pack9 with hi := 1.01 } rows[9] = false := by
  decide +kernel

def spike (c : ℝ) (j : Fin 15) (t : Fin 256) : ℝ := if j = 0 ∧ t = 0 then c else 0
theorem value_spike (c : ℝ) (j : Fin 15) (k : Fin 256) : Glaze.value (spike c j) k = if j = 0 then (c : ℂ) else 0 := by
  unfold Glaze.value spike
  split_ifs with h
  · rw [sum_eq_single 0] <;> simp +contextual [h]
  · simp [h]
theorem spike_fails {r : Row × ℕ} (row : r ∈ rows) (share) (κ : Fin 128 → ℤ) : ¬ Passes (checked r.1 r.2 ⟨share, spike 10000, κ⟩) 60 54.9 := by
  rintro ⟨-, -, low, top⟩
  set R := checked r.1 r.2 ⟨share, spike 10000, κ⟩
  have hw := (rows_wide _ row).1
  have v0 : (0 : ℝ) < (variances r.1 r.2).1 := (var_pos hw false).trans_eq (Int.cast_natCast _)
  have v1 : ((variances r.1 r.2).1 : ℝ) ≤ 4 * 10 ^ 9 := by exact_mod_cast (show ∀ r ∈ rows, (variances r.1 r.2).1 ≤ 4 * 10 ^ 9 by decide +kernel) r row
  have load (j) : R.load j = 10000 ^ 2 / (variances r.1 r.2).1 := by
    unfold Glaze.Checked.load
    rw [sum_eq_single 0]
    · simp [R, checked, value_spike]
    · intro p _ h; simp [R, checked, value_spike, h]
    · simp
  obtain ⟨r2, r1⟩ : 0 ≤ R.reserve ∧ R.reserve < 1 := by
    have := reserve_mem hw
    simp only [reserve, variance, if_true, Bool.false_eq_true, if_false, Int.cast_natCast] at this
    exact this
  have k (j) : (0.025 : ℝ) ≤ R.kappaSq j := le_trans (by
    rw [load, le_div_iff₀ (by linarith), le_div_iff₀ v0]; nlinarith) (low j)
  have a := (Glaze.Proof.avg_const 0.025).ge.trans (Glaze.Proof.avg_mono k)
  have s : 0 ≤ Glaze.sd R.kappaSq := sqrt_nonneg _
  have l : R.len ≤ 0.17 := dev_le row
  have l0 : 0 ≤ R.len := div_nonneg (Nat.cast_nonneg _) Squares.varpi_pos.le
  nlinarith
def lone {ρ : Row} {K : Ramp} (V : Sets ρ.N (ρ.active - 1)) (c : ℤ) : K.Draw ρ :=
  ⟨fun W => if W = V then (fun i => if i.val = 0 then 1024 * c else 0, 0) else 0, 0⟩
theorem lone_rest {ρ : Row} {K : Ramp} (shape : Shape) (V : Sets ρ.N (ρ.active - 1)) (c : ℤ) (i A) :
    ((lone V c : K.Draw ρ).part shape i A).rest = spike (if i ∉ V.1 then c / #(A \ V.1) else 0) := funext₂ fun p k => by
  have e : Pieces.coeff (fun i => if i.val = 0 then 1024 * c else 0, 0) p k = if p = 0 ∧ k = 0 then 1024 * c else 0 := by
    unfold Pieces.coeff
    split_ifs with h h' h'
    · simp [h'.1, h'.2]
    · exact if_neg fun (e : 256 * p.val + k.val = 0) => h' ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
    · simp [h'.1] at h
    · rfl
  simp only [lone, Draw.part, Pi.zero_apply, smul_zero, sum_const_zero, Game.Ramp.coeff_zero]
  rw [sum_filter, sum_eq_single V (fun W _ e => by rw [if_neg e, Game.Ramp.coeff_zero]; simp) (by simp), if_pos rfl, e, spike]
  split_ifs <;> simp <;> field_simp
/-- **Control.** On each row on a ramp some deal fails under each rule for `κ`, so the rate is below 1. -/
theorem someDealFails [Nonempty Scores.KeptWords] (shape : Shape) : ∀ x ∈ rampRows, ∃ d ∈ ((rampAt x.1.1 x.2).deal x.1.1 shape).support,
    ¬ ListedPass (Γ := design x.1.1 x.1.2 Pair) (fun _ => True) d := by
  rintro ⟨⟨ρ, b⟩, ϱ⟩ hx
  obtain ⟨row, -, ⟨ft, an, -⟩, -, -, ⟨p1, p2, n1, n2⟩, -⟩ := Proof.ramp_checks _ hx
  have any {x : ℕ × ℕ} (h1 : 0 < x.1) (h2 : 0 < x.2) (v) : wide x v ≠ 0 := by
    rw [wide, Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
      (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
  have all (d : (rampAt ρ ϱ).Draw ρ) : d ∈ ((rampAt ρ ϱ).draw ρ).support := by
    refine (PMF.mem_support_bind_iff _ _ _).2 ⟨d.piece, ?_, (PMF.mem_support_bind_iff _ _ _).2 ⟨d.est, ?_, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
    · rw [PMF.mem_support_iff, indep_apply]; exact prod_ne_zero_iff.2 fun _ _ => any (x := (rampAt ρ ϱ).piece) p1 p2 _
    · rw [PMF.mem_support_iff, indep_apply]
      exact prod_ne_zero_iff.2 fun G _ => (PMF.mem_support_map_iff _ _ _).2 ⟨d.est G - _, any (x := (rampAt ρ ϱ).noise) n1 n2 _, add_sub_cancel _ _⟩
  dsimp only at ft an
  obtain ⟨V, -, hV⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.N))) (n := ρ.active - 1) (by rw [card_univ, Fintype.card_fin]; omega)
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := V) (t := univ) (by rw [card_univ, Fintype.card_fin]; omega)
  have r := lone_rest (K := rampAt ρ ϱ) shape ⟨V, hV⟩ 10000 i (insert i V)
  rw [if_pos hi, insert_sdiff_of_notMem _ hi, Finset.sdiff_self, insert_empty_eq, card_singleton, Nat.cast_one, div_one] at r
  have e : (lone ⟨V, hV⟩ 10000 : (rampAt ρ ϱ).Draw _).store shape i (insert i V) = _ :=
    (if_pos (mem_insert_self _ _)).trans (congrArg (fun y => Pingo.Part.mk _ y (shape y)) r)
  refine ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨lone ⟨V, hV⟩ 10000, all _, rfl⟩, fun pass => ?_⟩
  have p := pass ⟨insert i V, (card_insert_of_notMem hi).trans (show #V + 1 = ρ.active by omega)⟩ trivial i (mem_insert_self _ _)
  exact spike_fails row _ _ (by exact_mod_cast (congrArg (fun z => Passes (checked ρ b z) 60 54.9) e).mp p)

end Ml87.Pingo.Rate.Witness
