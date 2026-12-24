import Block.Engine.Proof.Caps
import Block.Engine.Proof.FactsMaps
import Block.Engine.Proof.Witness.SmallNull
import MoulinUnaided.Proof.EngineWitness.SmallReach
open _root_.Common MoulinBlock.Engine
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (In_gamma In_zero cell_uncell cell_zero cen_congr cen_self co_fold_zero co_onCo co_pos cong_pos
  ext_co lawH_eq natAbs_le_size size_gamma_mul size_neg π1 π2 π3)
export MoulinUnaided.Engine (Witness.Small.cen_zero Witness.Small.cong_of_eq Witness.Small.size_one Witness.Small.size_zero
  Witness.Small.uncell_zero)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Small
open Classical Finset
variable {G : Setup}
attribute [local irreducible] poly co In elt family Moulin.Engine.size cen pos uncell onCo cell

theorem own_err (τ : Tape G) (D : Scene G) (j : Party G) {γ : O} (hγ : In 128 γ) {l : Relation G} (h1 : ∀ r, l ≠ .ko r)
    (h2 : ∀ c, l ≠ .cl c) : D.err γ (τ.sent D j γ) (τ.z γ) l = cen Q0 (τ.me l + γ * τ.x.e l) := by
  have key (l : Relation G) (hm : D.map τ.w l = D.plain τ.x.w l) (hn : τ.noise l = τ.me l) :
      Cong Q0 (pos Q0 ((D.map τ.mask + τ.noise) l) + γ * pos Q0 (D.plain τ.x.w l + τ.x.e l + 0) - D.map (τ.z γ) l)
        (τ.me l + γ * τ.x.e l) := by
    rw [Tape.z, lineMap_add, lineMap_mul D hγ, hm, ← hn]
    refine (((cong_pos _ _).add ((Cong.refl _ γ).mul (cong_pos _ _))).sub (Cong.refl _ _)).trans ?_
    rw [Pi.add_apply]
    exact cong_of_eq (by ring)
  cases l with
  | ko r => exact absurd rfl (h1 r)
  | cl c => exact absurd rfl (h2 c)
  | _ => exact cen_congr (key _ rfl rfl)
theorem weigh_zero (D : Scene G) (h : D.lane = 0) (l : ℕ) (d : Fin 8) (J : Fin 728 → O) (ph : Fin 656 → O) :
    co (D.weigh l d J ph) 0 = 0 := by
  have h0 (v : Cell → Var) : (uncell fun c => 16384 * (nth D.lane l).1.1 (v c)) = 0 := by
    rw [← uncell_zero]
    refine congrArg uncell (funext fun c => ?_)
    rw [h, show nth (0 : Fin 3 → Form × Moulin.Engine.Fq) l = 0 by unfold nth; split_ifs <;> rfl]
    exact mul_zero _
  have h1 : onCo (fun c => (c + 8407562695312) / 45 ^ d.val % 45 - 22) 0 = 0 := ext_co fun i hi => by
    rw [co_onCo, if_pos hi, co_zero]; fin_cases d <;> rfl
  unfold Scene.weigh
  simp only [h0, h1, zero_mul, sum_const_zero, ite_self, add_zero, co_fold_zero, co_zero]
theorem goes_plain (D : Scene G) (j : Party G) (h1 : D.c1.1 = 0) (hl : D.lane = 0) {b : ℤ} (hb : b ∈ ({0, 1} : Set ℤ)) (lo)
    (c : Coin3) : (plainTape b lo).Goes D j (challenge c) := by
  have hs : Moulin.Engine.size (b : O) ≤ 1 := by
    rcases hb with rfl | rfl
    · simp [size_zero]
    · simpa using size_one
  have hw (x : Moulin.Engine.Part G) (hx : ∀ r, x ≠ .lk r) : Moulin.Engine.size ((plainTape (G := G) b lo).z (challenge c) x) ≤ 4600 := by
    have h0 : (plainTape (G := G) b lo).mask x = 0 := by cases x <;> rfl
    have h1 : Moulin.Engine.size ((plainTape (G := G) b lo).w x) ≤ 1 := by
      cases x with
      | sk => exact hs
      | lk r => exact absurd rfl (hx _)
      | _ => exact size_zero.trans_le zero_le_one
    rw [Tape.z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, zero_add]
    exact (size_gamma_mul c _).trans (by omega)
  have he (l : Relation G) (h1 : ∀ r, l ≠ .ko r) (h2 : ∀ c, l ≠ .cl c) : Moulin.Engine.size (D.err (challenge c)
      ((plainTape b lo).sent D j (challenge c)) ((plainTape b lo).z (challenge c)) l) ≤ 4600 := by
    rw [own_err _ _ _ (In_gamma c) h1 h2]
    change Moulin.Engine.size (cen Q0 (0 + challenge c * 0)) ≤ _
    rw [mul_zero, add_zero, cen_zero, size_zero]; exact Nat.zero_le _
  refine ⟨fun i => ?_, fun l d => ?_, fun r n _ => ?_, ?_⟩
  · have h0 : (plainTape b lo).pr D = 0 := by
      funext i r
      have (s : Slot G) (n : ℕ) : D.entry r s n = 0 := by
        unfold Scene.entry nth; rw [h1]; split_ifs <;> rfl
      change 0 + D.proj _ i r = 0
      simp only [Scene.proj, this, zero_mul, sum_const_zero, add_zero]
    rw [h0]
    fin_cases i <;> simp [(projCap_pos _).le]
  · rw [weigh_zero D hl]
    cases D.L.block <;> exact ⟨by norm_num [plainTape, claimMargin], by norm_num [plainTape, claimMargin]⟩
  · have key {y : O} (hy : Moulin.Engine.size y ≤ 1) : Moulin.Engine.Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (0 - challenge c * y) n) := by
      have h : Moulin.Engine.size (0 - challenge c * y) ≤ 32 := by
        rw [zero_sub, size_neg]; exact (size_gamma_mul c y).trans (by omega)
      have := natAbs_le_size (0 - challenge c * y) n
      constructor <;> omega
    refine ⟨key ?_, key ?_⟩
    · change Moulin.Engine.size ((b : O) * b) ≤ 1
      rcases hb with rfl | rfl
      · simp [size_zero]
      · simpa using size_one
    · change Moulin.Engine.size ((0 : O) * _ + 0 * _) ≤ 1
      simp [size_zero]
  · simp only [Scene.Binds, mul_one]
    exact ⟨fun i _ e => ⟨hw _ nofun, he _ nofun nofun⟩, hw _ nofun, hw _ nofun, hw _ nofun, he _ nofun nofun,
      fun g => he _ nofun nofun, fun g => ⟨hw _ nofun, he _ nofun nofun⟩⟩
theorem old_nonempty {t : Task G} (hG : G.Ok) (ht : t.Ok) : t.old.Nonempty := by
  obtain ⟨h1, h2⟩ := ht
  rw [← card_pos]
  obtain ⟨kind⟩ := t
  cases kind with
  | make ρ => exact lt_of_lt_of_le (by have := (hG.2 ρ).2.1; omega) (h1 ρ rfl)
  | batch P home no K => exact lt_of_lt_of_le (by have := (hG.2 home).2.1; omega) h2.2.1
  | hand P home no ρ => exact lt_of_lt_of_le (by have := (hG.2 home).2.1; omega) h2.2.1
def lone (y : Fin 656 → O) : Crs G := ⟨fun k => pos Q (-y k), 0, 0, 0, 0, 0, 0⟩
theorem lone_mem (y : Fin 656 → O) : lone y ∈ (Shared.Circuit.Stock.lawH 0 (crs (G := G))).support := by
  rw [lawH_eq]
  have z {d N : ℕ} (hd : d ∣ 16384) (hN : 0 < N) : Can (fun x => PMF.pure ((0 : Bytes → Out) x)) (elt d (below N) : Coin.P O) 0 :=
    Can.elt_zero hd (Can.below ⟨le_rfl, by exact_mod_cast hN⟩)
  exact Can.bind _ (Can.family fun k => Can.elt one_pos (In_all _) fun i hi => Can.below (co_pos (by norm_num) _ hi))
    (Can.bind 0 (Can.family fun _ => z (one_dvd _) (by norm_num)) (Can.bind 0 (z (one_dvd _) (by norm_num))
    (Can.bind 0 (z (one_dvd _) (by norm_num)) (Can.bind 0 (z (one_dvd _) (by norm_num))
    (Can.bind 0 (Can.family fun _ => Can.family fun _ => z (by norm_num) (by norm_num))
    (Can.bind 0 (Can.family fun _ => Can.family fun _ => Can.family fun _ => z (by norm_num) (by norm_num)) (Can.pure _)))))))
theorem phase_plain (D : Scene G) {y : Fin 656 → O} (hs : D.s = lone y) (hy : ∀ k, 2 * Moulin.Engine.size (y k) < π0) (p : Prop) [Decidable p]
    (lo) (k : Fin 656) : D.phase (plainTape (if p then 1 else 0) lo).x k = if p then y k else 0 := by
  have hq : π0 ∣ Q := ⟨π1 * π2 * π3, by norm_num⟩
  change 0 - cen π0 (pos Q (D.s.a k * ((if p then 1 else 0 : ℤ) : O) + 0)) = _
  rw [cen_congr ((cong_pos Q _).of_dvd hq), hs]
  split_ifs
  · rw [Int.cast_one, mul_one, add_zero]
    change 0 - cen π0 (pos Q (-y k)) = _
    rw [cen_congr ((cong_pos Q _).of_dvd hq), cen_self (by rw [size_neg]; exact hy k), zero_sub, neg_neg]
  · rw [Int.cast_zero, mul_zero, add_zero, cen_zero, sub_zero]
theorem coins_plain (X : Crew G) (D : Scene G) {σ : Signs} (h : X.c = fun _ _ => ((0, σ), 0, 1, 0)) (hD : D.t.old.Nonempty) :
    X.coins D = ((0, σ), 0, 1, 0) := by
  obtain ⟨j, hj⟩ := hD
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort (· ≤ ·)).2 hj)))
  unfold Crew.coins
  rw [h, hi]
  rfl
theorem late_c1 (X : Crew G) (D : Scene G) : (X.late D).c1 = (X.coins D).1 := rfl
theorem late_lane (X : Crew G) (D : Scene G) {σ : Signs} (h : X.coins D = ((0, σ), 0, 1, 0)) : (X.late D).lane = 0 := by
  funext l
  change (∑ x : Fin 728 × Cell with _, (X.coins D).2.1.2 l (.inl x) • _) +
    ∑ i : Fin 8388608, (X.coins D).2.1.2 l (.inr i) • _ = (0 : Form × Moulin.Engine.Fq)
  have h0 (y) : (X.coins D).2.1.2 l y = 0 := by rw [h]; rfl
  simp only [h0, zero_smul, sum_const_zero, add_zero]
theorem _root_.MoulinBlock.Engine.Witness.reaches : Reaches := fun G t L n g fresh signs hG ht hL hP => by
  obtain ⟨i, hi⟩ := old_nonempty hG ht
  let y (k : Fin 656) : O := uncell fun c => fresh (k, c)
  have mem (j : Party G) : (if j = i then 1 else 0 : ℤ) ∈ ({0, 1} : Set ℤ) := by split_ifs <;> simp
  refine ⟨lone y, lone_mem y, fun j => plainTape (if j = i then 1 else 0) 0, fun _ _ => ((0, signs), 0, 1, 0),
    ⟨hG, ht, ⟨hL, n, hP⟩, rfl, fun _ _ => In_zero (by norm_num), fun _ _ _ => In_zero (by norm_num)⟩,
    fun j => (nulls G j _ 0 rfl _ (mem j)).1, funext fun x => ?_, by rw [coins_plain _ _ rfl ⟨i, hi⟩], fun j _ => ?_⟩
  · refine (sum_congr rfl (g := fun j => if j = i then fresh x else 0) fun j _ => ?_).trans (by rw [sum_ite_eq', if_pos hi])
    refine (congrArg (cell · x.2) (phase_plain ⟨lone y, t, L, 0, 0, 0, 0⟩ (y := y) rfl
      (fun k => (size_uncell _).trans (by norm_num [Moulin.Engine.q])) (j = i) 0 x.1)).trans ?_
    split_ifs
    · exact cell_uncell _ _
    · exact cell_zero _
  · exact goes_plain _ j (by rw [late_c1, coins_plain _ _ rfl ⟨i, hi⟩]) (late_lane _ _ (coins_plain _ _ rfl ⟨i, hi⟩))
      (mem j) _ _
end MoulinBlock.Engine.Witness.Small
