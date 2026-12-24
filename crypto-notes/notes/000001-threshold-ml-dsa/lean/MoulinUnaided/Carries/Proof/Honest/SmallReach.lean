import MoulinUnaided.Carries.Proof.Honest.Plan
import MoulinUnaided.Proof.EngineWitness.SmallReach
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Small
open Classical Finset
variable {G : Setup}
attribute [local irreducible] poly co In elt family Moulin.Engine.size cen pos uncell onCo cell

theorem own_errC (τ : Tape G) (D : Scene G) (j : Party G) {γ : O} (hγ : In 128 γ) {l : Relation G} (h1 : ∀ r, l ≠ .ko r)
    (h2 : ∀ c, l ≠ .cl c) : D.err γ (τ.sentC D j γ) (τ.z γ) l = cen Q0 (τ.me l + γ * τ.x.e l) := by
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
theorem goes_plainC (D : Scene G) (j : Party G) (h1 : D.c1 = 0) (hl : D.lane = 0) {b : ℤ} (hb : b ∈ ({0, 1} : Set ℤ)) (lo)
    (c : Coin3) : (plainTape b lo).GoesC D j (challenge c) := by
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
      ((plainTape b lo).sentC D j (challenge c)) ((plainTape b lo).z (challenge c)) l) ≤ 4600 := by
    rw [own_errC _ _ _ (In_gamma c) h1 h2]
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
    fin_cases i <;> simp
  · rw [weigh_zero D hl]
    exact ⟨by norm_num [plainTape], by norm_num [plainTape]⟩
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
theorem late_c1C (X : Crew G) (D : Scene G) : (X.lateC D).c1 = (X.coins D).1 := rfl
theorem late_laneC (X : Crew G) (D : Scene G) (h : X.coins D = (0, 0, 1, 0)) : (X.lateC D).lane = 0 := by
  funext l
  change (∑ x : Fin 192 × Cell with _, (X.coins D).2.1.2 l (.inl x) • _) +
    ∑ i : Fin 2097152, (X.coins D).2.1.2 l (.inr i) • _ = (0 : Form × Moulin.Engine.Fq)
  have h0 (y) : (X.coins D).2.1.2 l y = 0 := by rw [h]; rfl
  simp only [h0, zero_smul, sum_const_zero, add_zero]
theorem _root_.MoulinUnaided.Engine.Witness.reachesC : ReachesC := fun G t L n g fresh hG ht hL hP => by
  obtain ⟨i, hi⟩ := old_nonempty hG ht
  let y (k : Fin 176) : O := uncell fun c => fresh (k, c)
  have mem (j : Party G) : (if j = i then 1 else 0 : ℤ) ∈ ({0, 1} : Set ℤ) := by split_ifs <;> simp
  refine ⟨lone y, lone_mem y, fun j => plainTape (if j = i then 1 else 0) 0, fun _ _ => (0, 0, 1, 0),
    ⟨hG, ht, ⟨hL, n, hP⟩, rfl, fun _ _ => In_zero (by norm_num), fun _ _ _ => In_zero (by norm_num)⟩,
    fun j => (nulls G j 0 rfl _ (mem j)).1, funext fun x => ?_, fun j _ => ?_⟩
  · refine (sum_congr rfl (g := fun j => if j = i then fresh x else 0) fun j _ => ?_).trans (by rw [sum_ite_eq', if_pos hi])
    refine (congrArg (cell · x.2) (phase_plain ⟨lone y, t, L, 0, 0, 0, 0⟩ (y := y) rfl
      (fun k => (size_uncell _).trans (by norm_num [Moulin.Engine.q])) (j = i) 0 x.1)).trans ?_
    split_ifs
    · exact cell_uncell _ _
    · exact cell_zero _
  · exact goes_plainC _ j (by rw [late_c1C, coins_plain _ _ rfl]) (late_laneC _ _ (coins_plain _ _ rfl)) (mem j) _ _
end MoulinUnaided.Engine.Witness.Small
