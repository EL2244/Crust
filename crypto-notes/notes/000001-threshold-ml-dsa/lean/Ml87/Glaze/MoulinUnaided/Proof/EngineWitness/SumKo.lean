import Ml87.Glaze.Moulin.Proof.Engine.SoundRing
import Ml87.Glaze.MoulinUnaided.Witness.EngineParty
-- A copy of `MoulinUnaided.Proof.EngineWitness.SumKo`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Sum
open Classical Finset
variable {G : Setup} {ι : Type}

theorem card_old {D : Scene G} (hG : G.Ok) (ht : D.t.Ok) : 2 ≤ D.T ∧ D.T ≤ 128 := by
  obtain ⟨hto, hk⟩ := ht
  unfold Scene.T Task.old
  split <;> rename_i hkd <;> rw [hkd] at hk
  · rename_i ρ
    have h1 : G.t ρ ≤ #(G.on ρ) := hto ρ (by simp [Task.to, hkd])
    exact ⟨(hG.2 ρ).2.1.trans h1, Sound.card_on hG ρ⟩
  · exact ⟨(hG.2 _).2.1.trans hk.2.1, (card_le_card hk.1).trans (Sound.card_on hG _)⟩
  · exact ⟨(hG.2 _).2.1.trans hk.2.1, (card_le_card hk.1).trans (Sound.card_on hG _)⟩

theorem cong_add_cen (N : ℕ) (x y : O) : Cong N x (y + cen N (x + -y)) := by
  have := (cong_cen N (x + -y)).symm.add (Cong.refl N y)
  rwa [neg_add_cancel_right, add_comm] at this
theorem gap_read {N a e : ℕ} {b : ℤ} {x A B : O} (h : Cong N x (b • A + B)) (hA : size A ≤ a) (hB : size B ≤ e)
    (h1 : 2 * (e : ℤ) < b) (h2 : 2 * (b * a + e) < (N : ℤ)) : cen N x = b • A + B ∧ rounded b (cen N x) = A := by
  have hs : size (b • A + B) ≤ b.natAbs * a + e :=
    (size_add_le _ _).trans (add_le_add ((size_smul b A).le.trans (Nat.mul_le_mul_left _ hA)) hB)
  have hb : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg (by omega)
  have hc : cen N x = b • A + B := by
    rw [cen_congr h]; refine cen_self ?_
    have h3 : (size (b • A + B) : ℤ) ≤ b * a + e := by
      have := Int.ofNat_le.2 hs
      rwa [Nat.cast_add, Nat.cast_mul, hb] at this
    omega
  exact ⟨hc, by rw [hc, rounded_add A B (by omega)]⟩
theorem size_sum_le_card {S : Finset ι} (f : ι → O) {b : ℕ} (h : ∀ j ∈ S, size (f j) ≤ b) : size (∑ j ∈ S, f j) ≤ #S * b :=
  (size_sum_le _ _).trans (by simpa using sum_le_card_nsmul S (fun j => size (f j)) b h)
theorem size_mul_small {x y : O} {a b : ℕ} (hx : size x ≤ a) (hy : size y ≤ b) : size (x * y) ≤ 16384 * a * b :=
  (size_mul_le x y).trans (Nat.mul_le_mul ((len1_le x).trans (Nat.mul_le_mul_left _ hx)) hy)

theorem ko_split (s : Crs G) (r : Fin 1) {Ka Kb sk uk e0 e1 : O} (hka : Cong QK Ka (s.ka r * sk + e0))
    (hkb : Cong QK Kb (Γ • sk - s.ka r * uk + e1)) :
    Cong QK (Kb * sk + Ka * uk) (Γ • (sk * sk) + (e1 * sk + e0 * uk)) := by
  have e : Γ • (sk * sk) + (e1 * sk + e0 * uk) = (Γ • sk - s.ka r * uk + e1) * sk + (s.ka r * sk + e0) * uk := by
    generalize sk = y; generalize Γ = b
    simp only [zsmul_eq_mul]; ring
  rw [e]; exact (hkb.mul (Cong.refl QK sk)).add (hka.mul (Cong.refl QK uk))
theorem t14_of (D : Scene G) (hT : D.T ≤ 128) {A B : Fin 1 → O} (h : ∀ r, Cong QK (D.V (.line (.ko r))) (Γ • A r + B r))
    (hA : ∀ r, size (A r) ≤ 27 * 2 ^ 38 * D.T) (hB : ∀ r, size (B r) ≤ 27 * 2 ^ 38 * D.T) : D.E1 ∧ ∀ r, D.Ω r = A r := by
  have hr (r : Fin 1) := gap_read (a := 27 * 2 ^ 38 * 128) (e := 27 * 2 ^ 38 * 128) (h r)
    ((hA r).trans (Nat.mul_le_mul_left _ hT)) ((hB r).trans (Nat.mul_le_mul_left _ hT)) (by norm_num) (by norm_num)
  have e (r : Fin 1) : D.Ω r = A r := (hr r).2
  refine ⟨fun r => ⟨e r ▸ hA r, ?_⟩, e⟩
  rw [e, (hr r).1, add_sub_cancel_left]; exact hB r
variable (D : Scene G) (m : Party G → Moulin.Engine.Field G → O) (k : Party G → Keys)
theorem ka_sum (S : Finset (Party G)) (r : Fin 1) : Cong QK (∑ j ∈ S, m j (.ka r))
    (D.s.ka r * ∑ j ∈ S, (k j).sk + ∑ j ∈ S, read D j (m j) (k j) (.e0 r)) := by
  rw [mul_sum, ← sum_add_distrib]
  exact Cong.sum _ fun j _ => cong_add_cen QK _ _
theorem kb_sum (S : Finset (Party G)) (r : Fin 1) : Cong QK (∑ j ∈ S, m j (.kb r))
    (Γ • (∑ j ∈ S, (k j).sk) - D.s.ka r * ∑ j ∈ S, (k j).uk + ∑ j ∈ S, read D j (m j) (k j) (.e1 r)) := by
  rw [smul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact Cong.sum _ fun j _ => cong_add_cen QK _ _
theorem ko_sum (S : Finset (Party G)) (r : Fin 1) : Cong QK (∑ j ∈ S, m j (.line (.ko r)))
    (D.V (.kb r) * ∑ j ∈ S, (k j).sk + D.V (.ka r) * ∑ j ∈ S, (k j).uk + ∑ j ∈ S, gap D (m j) (k j) r) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine Cong.sum _ fun j _ => ?_
  rw [gap, sub_sub, sub_eq_add_neg]; exact cong_add_cen QK _ _
theorem rooms {T : ℕ} (hT : T ≤ 128) : 2 * (16384 * (T * 48) * (T * 48)) + T * (53 * 2 ^ 37) ≤ 27 * 2 ^ 38 * T := by
  have : 16384 * (T * 48) * (T * 48) = T * (16384 * 48 * 48 * T) := by ring
  have : T * (16384 * 48 * 48 * T) ≤ T * 2 ^ 36 := Nat.mul_le_mul_left _ (by omega)
  omega
theorem omega_sum (hG : G.Ok) (ht : D.t.Ok) (hV : ∀ f : Moulin.Engine.Field G, f.step ≤ 2 → D.V f = ∑ j ∈ D.t.old, m j f)
    (h : ∀ j ∈ D.t.old, Item1 D j (m j) (k j) ∧ Item2 D (m j) (k j)) :
    D.E1 ∧ ∀ r, D.Ω r = (∑ j ∈ D.t.old, (k j).sk) * (∑ j ∈ D.t.old, (k j).sk) + ∑ j ∈ D.t.old, lk D (m j) (k j) r := by
  have hT := (card_old (D := D) hG ht).2
  have hsk := size_sum_le_card (fun j => (k j).sk) fun j hj => (h j hj).1.1 .sk
  have huk := size_sum_le_card (fun j => (k j).uk) fun j hj => (h j hj).1.1 .uk
  have he0 (r : Fin 1) := size_sum_le_card (b := 48) _ fun j hj => (h j hj).1.2 1 (.e0 r) rfl
  have he1 (r : Fin 1) := size_sum_le_card (b := 48) _ fun j hj => (h j hj).1.2 1 (.e1 r) rfl
  have hroom := rooms hT
  refine t14_of D hT (B := fun r => (∑ j ∈ D.t.old, read D j (m j) (k j) (.e1 r)) * (∑ j ∈ D.t.old, (k j).sk) +
    (∑ j ∈ D.t.old, read D j (m j) (k j) (.e0 r)) * (∑ j ∈ D.t.old, (k j).uk) +
    ∑ j ∈ D.t.old, (gap D (m j) (k j) r - Γ • lk D (m j) (k j) r)) (fun r => ?_) (fun r => ?_) fun r => ?_
  · have hka := ka_sum D m k D.t.old r; have hkb := kb_sum D m k D.t.old r
    rw [← hV _ one_le_two] at hka hkb
    rw [hV _ le_rfl]
    refine (ko_sum D m k _ r).trans (((ko_split D.s r hka hkb).add (Cong.refl QK _)).trans (Sound.cong_of_eq ?_))
    rw [sum_sub_distrib, ← smul_sum, smul_add]; abel
  · have h1 := size_mul_small hsk hsk
    have h2 := size_sum_le_card _ fun j hj => ((h j hj).2 r).1
    exact (size_add_le _ _).trans (le_trans (add_le_add h1 h2) (le_trans (by unfold Scene.T; omega) hroom))
  · have h1 := size_mul_small (he1 r) hsk; have h1' := size_mul_small (he0 r) huk
    have h2 := size_sum_le_card _ fun j hj => ((h j hj).2 r).2
    exact (size_add_le _ _).trans (le_trans (add_le_add ((size_add_le _ _).trans (add_le_add h1 h1')) h2)
      (le_trans (by unfold Scene.T; omega) hroom))
end MoulinUnaided.Engine.Witness.Sum
