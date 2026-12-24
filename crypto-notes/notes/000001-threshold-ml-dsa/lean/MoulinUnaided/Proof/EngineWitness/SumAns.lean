import Moulin.Proof.Engine.FactsMaps
import Moulin.Proof.Engine.SoundLaneSize
import MoulinUnaided.Proof.EngineWitness.SumKo
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Sum
open Classical Finset
variable {G : Setup} {ι : Type}

theorem map_sum' {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y)
    (S : Finset ι) (v : ι → A) : f (∑ j ∈ S, v j) = ∑ j ∈ S, f (v j) := map_sum (AddMonoidHom.mk' f hf) v S
theorem shownSide_add (B B' : Moulin.Engine.Field G → O) : shownSide (B + B') = shownSide B + shownSide B' := funext fun s => by
  cases s <;> simp only [shownSide, Pi.add_apply, smul_add, add_zero]
variable (D : Scene G) (γ : O)
theorem b_add (B B' : Moulin.Engine.Field G → O) (l : Relation G) : D.b (B + B') l = D.b B l + D.b B' l := by
  cases l
  case cl c =>
    have := Ξ_add D c (fun g => B (.cm (g.castAdd 36))) (fun g => B' (.cm (g.castAdd 36))) (shownSide B) (shownSide B') 0 0 0 0
    rw [add_zero, add_zero, ← shownSide_add] at this
    simp only [Scene.b, Pi.add_apply]
    split_ifs
    · rw [show (fun g : Fin 6 => B (.cm (g.castAdd 36)) + B' (.cm (g.castAdd 36))) =
        (fun g : Fin 6 => B (.cm (g.castAdd 36))) + fun g : Fin 6 => B' (.cm (g.castAdd 36)) from rfl, this]
      abel
    · abel
  all_goals rfl
def raw (B : Moulin.Engine.Field G → O) (z : Moulin.Engine.Part G → O) (l : Relation G) : O := B (.tau l) + γ * D.b B l - D.map z l
theorem err_eq (B : Moulin.Engine.Field G → O) (z : Moulin.Engine.Part G → O) (l : Relation G) : D.err γ B z l = cen l.mod (raw D γ B z l) := rfl
variable {S : Finset ι} (m : ι → Moulin.Engine.Field G → O) (z : ι → Moulin.Engine.Part G → O)
theorem raw_sum (l : Relation G) : raw D γ (∑ j ∈ S, m j) (∑ j ∈ S, z j) l = ∑ j ∈ S, raw D γ (m j) (z j) l := by
  simp only [raw]
  rw [map_sum' (D.b · l) (b_add D · · l), map_sum' (D.map · l) (lineMap_add D · · l), Finset.sum_apply, mul_sum,
    sum_sub_distrib, sum_add_distrib]
theorem raw_cong (l : Relation G) : Cong l.mod (raw D γ (∑ j ∈ S, m j) (∑ j ∈ S, z j) l) (∑ j ∈ S, D.err γ (m j) (z j) l) := by
  rw [raw_sum]; exact Cong.sum _ fun j _ => (cong_cen _ _).symm
theorem size_err_sum (l : Relation G) {b : ℕ} (h : ∀ j ∈ S, size (D.err γ (m j) (z j) l) ≤ b) :
    size (D.err γ (∑ j ∈ S, m j) (∑ j ∈ S, z j) l) ≤ #S * b :=
  (size_cen_le (raw_cong D γ m z l)).trans (size_sum_le_card _ h)
theorem read_line {B : Moulin.Engine.Field G → O} {y y' : Moulin.Engine.Part G → O} {l : Relation G} {a e : ℕ} {b : ℤ} {A : O}
    (hy : D.map y l = D.map y' l + b • A) (hA : size A ≤ a) (he : size (D.err γ B y l) ≤ e) (h1 : 2 * (e : ℤ) < b)
    (h2 : 2 * (b * a + e) < (l.mod : ℤ)) : rounded b (D.err γ B y' l) = A := by
  refine (gap_read (B := D.err γ B y l) ?_ hA he h1 h2).2
  have e : raw D γ B y' l = b • A + raw D γ B y l := by simp only [raw, hy]; abel
  change Cong _ (raw D γ B y' l) _
  rw [e]; exact (Cong.refl _ _).add (cong_cen _ _).symm

theorem answer_eq (y : Moulin.Engine.Part G → O) {b bk : ℕ} (hrk : ∀ i e, y (.rk i e) = D.V (.z (.rk i e))) (hck : y .ck = D.V (.z .ck))
    (hsk : size (y .sk) ≤ b) (huk : size (y .uk) ≤ b) (hub : ∀ g, size (D.err γ D.V y (.ub g)) ≤ b)
    (hcb : ∀ g, size (y (.cn g)) ≤ b ∧ size (D.err γ D.V y (.cb g)) ≤ b)
    (hko : ∀ r, size (y (.lk r)) ≤ bk ∧ size (D.err γ D.V y (.ko r)) ≤ bk)
    (hΘ : 2 * (b : ℤ) < Θ ∧ 2 * (Θ * b + b) < (Q0 : ℤ)) (hΓ : 2 * (bk : ℤ) < Γ ∧ 2 * (Γ * bk + bk) < (QK : ℤ)) :
    D.answer γ = y := by
  let z0 : Moulin.Engine.Part G → O | .rk j i => D.V (.z (.rk j i)) | .ck => D.V (.z .ck) | _ => 0
  have zero (d j : ℕ) : strand d j 0 = 0 := by simpa using strand_smul d j 0 0
  have hk (g : Fin 32) : rounded Θ (D.err γ D.V z0 (.ub g)) = strand 16 (g % 16) (if g.val < 16 then y .sk else y .uk) := by
    refine read_line D γ (y := y) (a := b) ?_ ?_ (hub g) hΘ.1 hΘ.2
    · simp only [Scene.map, Scene.plain, hrk, z0, ite_self, zero, smul_zero, add_zero]
    · refine (size_strand_le (by norm_num) _ _).trans ?_
      split_ifs; exacts [hsk, huk]
  let k (g : ℕ) : O := nth (fun g => rounded Θ (D.err γ D.V z0 (.ub g))) g
  have hs : ∑ g ∈ range 16, Z ^ g * k g = y .sk := by
    rw [← sum_strand (d := 16) (by norm_num) (y .sk)]
    refine sum_congr rfl fun g hg => ?_
    have hg := mem_range.1 hg
    simp only [k]
    rw [Sound.nth_of_lt _ (by omega : g < 32), hk, if_pos hg, Nat.mod_eq_of_lt hg]
  have hu : ∑ g ∈ range 16, Z ^ g * k (16 + g) = y .uk := by
    rw [← sum_strand (d := 16) (by norm_num) (y .uk)]
    refine sum_congr rfl fun g hg => ?_
    have hg := mem_range.1 hg
    simp only [k]
    rw [Sound.nth_of_lt _ (by omega : 16 + g < 32), hk, if_neg (by simp), show (16 + g) % 16 = g by omega]
  have hc (g : Fin 42) : rounded Θ (D.err γ D.V z0 (.cb g)) = y (.cn g) := by
    refine read_line D γ (y := y) ?_ (hcb g).1 (hcb g).2 hΘ.1 hΘ.2
    simp only [Scene.map, Scene.plain, hck, z0, smul_zero, add_zero]
  let z1 : Moulin.Engine.Part G → O | .sk => ∑ g ∈ range 16, Z ^ g * k g | .uk => ∑ g ∈ range 16, Z ^ g * k (16 + g)
                                    | .cn g => rounded Θ (D.err γ D.V z0 (.cb g)) | x => z0 x
  have hl (r : Fin 1) : rounded Γ (D.err γ D.V z1 (.ko r)) = y (.lk r) := by
    refine read_line D γ (y := y) ?_ (hko r).1 (hko r).2 hΓ.1 hΓ.2
    simp only [Scene.map, Scene.plain, z1, z0, hs, hu, smul_zero, add_zero]
  funext p
  cases p
  exacts [hs, hu, hck.symm, (hrk _ _).symm, hc _, hl _]
theorem answer_sum (D : Scene G) (γ : O) (S : Finset (Party G)) (m : Party G → Moulin.Engine.Field G → O) (z : Party G → Moulin.Engine.Part G → O)
    (b bk : ℕ) (hV : ∀ f, D.V f = ∑ j ∈ S, m j f)
    (hz : ∀ j ∈ S, (∀ i e, z j (.rk i e) = m j (.z (.rk i e))) ∧ z j .ck = m j (.z .ck))
    (hb : ∀ j ∈ S, size (z j .sk) ≤ b ∧ size (z j .uk) ≤ b ∧ (∀ g, size (D.err γ (m j) (z j) (.ub g)) ≤ b) ∧
      ∀ g, size (z j (.cn g)) ≤ b ∧ size (D.err γ (m j) (z j) (.cb g)) ≤ b)
    (hk : ∀ j ∈ S, ∀ r, size (z j (.lk r)) ≤ bk ∧ size (D.err γ (m j) (z j) (.ko r)) ≤ bk)
    (hΘ : 2 * (#S * b) < Θ ∧ 2 * (Θ * (#S * b) + #S * b) < (Q0 : ℤ))
    (hΓ : 2 * (#S * bk) < Γ ∧ 2 * (Γ * (#S * bk) + #S * bk) < (QK : ℤ)) :
    D.answer γ = ∑ j ∈ S, z j := by
  have hV' : D.V = ∑ j ∈ S, m j := funext fun f => by rw [hV, Finset.sum_apply]
  have hp (p : Moulin.Engine.Part G) {c : ℕ} (h : ∀ j ∈ S, size (z j p) ≤ c) : size ((∑ j ∈ S, z j) p) ≤ #S * c := by
    rw [Finset.sum_apply]; exact size_sum_le_card _ h
  have he (l : Relation G) {c : ℕ} (h : ∀ j ∈ S, size (D.err γ (m j) (z j) l) ≤ c) :
      size (D.err γ D.V (∑ j ∈ S, z j) l) ≤ #S * c := by
    have := size_err_sum D γ m z l h
    rwa [← hV'] at this
  refine answer_eq D γ _ (b := #S * b) (bk := #S * bk) (fun i e => ?_) ?_ (hp _ fun j hj => (hb j hj).1)
    (hp _ fun j hj => (hb j hj).2.1) (fun g => he _ fun j hj => (hb j hj).2.2.1 g)
    (fun g => ⟨hp _ fun j hj => ((hb j hj).2.2.2 g).1, he _ fun j hj => ((hb j hj).2.2.2 g).2⟩)
    (fun r => ⟨hp _ fun j hj => (hk j hj r).1, he _ fun j hj => (hk j hj r).2⟩) (by exact_mod_cast hΘ) (by exact_mod_cast hΓ)
  · rw [hV, Finset.sum_apply]; exact sum_congr rfl fun j hj => (hz j hj).1 i e
  · rw [hV, Finset.sum_apply]; exact sum_congr rfl fun j hj => (hz j hj).2

theorem sum_of {S : Finset (Party G)} {m : Party G → Moulin.Engine.Field G → O} (hs : ∀ j ∈ S, Shaped j (m j)) {f : Moulin.Engine.Field G} {i : Party G}
    (hi : i ∈ S) (hf : f.Of i) : ∑ j ∈ S, m j f = m i f :=
  sum_eq_single_of_mem i hi fun j hj hne => (hs j hj f).2 i hne.symm hf
theorem t18_sum (D : Scene G) (γ : O) (m : Party G → Moulin.Engine.Field G → O) (z : Party G → Moulin.Engine.Part G → O) (hT : D.T ≤ 128)
    (hV : ∀ f, D.V f = ∑ j ∈ D.t.old, m j f)
    (hz : ∀ j ∈ D.t.old, (∀ i e, z j (.rk i e) = m j (.z (.rk i e))) ∧ z j .ck = m j (.z .ck))
    (hs : ∀ j ∈ D.t.old, Shaped j (m j)) (hbind : ∀ j ∈ D.t.old, D.Binds {j} 1 γ (m j) (z j))
    (hcl : ∀ j ∈ D.t.old, ∀ c, D.err γ (m j) (z j) (.cl c) = 0)
    (hko : ∀ j ∈ D.t.old, ∀ r, size (z j (.lk r)) ≤ 27 * 2 ^ 45 ∧ size (D.err γ (m j) (z j) (.ko r)) ≤ 27 * 2 ^ 45) :
    D.E5 γ := by
  have hT' : (#D.t.old : ℤ) ≤ 128 := by exact_mod_cast hT
  have h0 : (0 : ℤ) ≤ #D.t.old := Int.natCast_nonneg _
  have ha := answer_sum D γ _ m z (4600 * 1) (27 * 2 ^ 45) hV hz
    (fun j hj => ⟨(hbind j hj).2.1, (hbind j hj).2.2.1, (hbind j hj).2.2.2.2.2.1, (hbind j hj).2.2.2.2.2.2⟩) hko
    (by norm_num; constructor <;> linarith) (by norm_num; constructor <;> linarith)
  have hV' : D.V = ∑ j ∈ D.t.old, m j := funext fun f => by rw [hV, Finset.sum_apply]
  have hp (p : Moulin.Engine.Part G) {c : ℕ} (h : ∀ j ∈ D.t.old, size (z j p) ≤ c * 1) : size ((∑ j ∈ D.t.old, z j) p) ≤ c * D.T := by
    rw [Finset.sum_apply, mul_comm]; exact size_sum_le_card _ (by simpa using h)
  have he (l : Relation G) {c : ℕ} (h : ∀ j ∈ D.t.old, size (D.err γ (m j) (z j) l) ≤ c * 1) :
      size (D.err γ D.V (∑ j ∈ D.t.old, z j) l) ≤ c * D.T := by
    have := size_err_sum D γ m z l (b := c) (by simpa using h)
    rwa [← hV', mul_comm] at this
  have hr (j) (hj : j ∈ D.t.old) (i : Fin 6) : (∑ j ∈ D.t.old, z j) (.rk j i) = z j (.rk j i) := by
    rw [Finset.sum_apply, sum_congr rfl fun j' hj' => (hz j' hj').1 j i, sum_of hs (f := .z (.rk j i)) hj rfl, (hz j hj).1]
  unfold Scene.E5
  rw [ha]
  refine ⟨⟨fun j hj i => ?_, hp _ fun j hj => (hbind j hj).2.1, hp _ fun j hj => (hbind j hj).2.2.1,
    hp _ fun j hj => (hbind j hj).2.2.2.1, he _ fun j hj => (hbind j hj).2.2.2.2.1,
    fun g => he _ fun j hj => (hbind j hj).2.2.2.2.2.1 g, fun g => ⟨hp _ fun j hj => ((hbind j hj).2.2.2.2.2.2 g).1,
      he _ fun j hj => ((hbind j hj).2.2.2.2.2.2 g).2⟩⟩, fun c => ?_, fun r =>
    ⟨hp _ fun j hj => (hko j hj r).1.trans (mul_one _).ge, he _ fun j hj => (hko j hj r).2.trans (mul_one _).ge⟩⟩
  · have e : D.err γ D.V (∑ j ∈ D.t.old, z j) (.ua j i) = D.err γ (m j) (z j) (.ua j i) := by
      simp only [Scene.err, Scene.b, Scene.map, Scene.plain, hr j hj]
      rw [hV, hV, sum_of hs (f := .tau (.ua j i)) hj rfl, sum_of hs (f := .line (.ua j i)) hj rfl]
    rw [e, hr j hj]; exact (hbind j hj).1 j (mem_singleton_self j) i
  · have := he (.cl c) (c := 0) fun j hj => by rw [hcl j hj c]; exact Sound.size_zero.le
    exact size_eq_zero.1 (by omega)
theorem nth_sum {α : Type} [AddCommGroup α] {n : ℕ} (S : Finset ι) (v : ι → Fin n → α) (i : ℕ) :
    nth (∑ j ∈ S, v j) i = ∑ j ∈ S, nth (v j) i := map_sum' (nth · i) (nth_add · · i) S v
theorem t19_sum (D : Scene G) {S : Finset ι} (m : ι → Moulin.Engine.Field G → O) (pr : ι → Fin 3 → Fin 256 → ℤ)
    (hV : ∀ c, D.V (.line (.cl c)) = ∑ j ∈ S, m j (.line (.cl c))) (h : ∀ j ∈ S, ({ D with V := m j } : Scene G).E6 (pr j)) :
    D.E6 (∑ j ∈ S, pr j) := fun c hc => by
  rw [hV, co_sum]
  simp only [nth_sum, Finset.sum_apply, mul_sum]
  rw [sum_comm]
  exact Sound.modEq_sum _ fun j hj => h j hj c hc
theorem t16_sum {S : Finset ι} (pr : ι → Fin 3 → Fin 256 → ℤ) (h : ∀ j ∈ S, E2 1 (pr j)) : E2 #S (∑ j ∈ S, pr j) := fun i => by
  simp only [Finset.sum_apply]
  refine (sum_le_sum fun r _ => sq_sum_le_card_mul_sum_sq).trans ?_
  rw [← mul_sum, sum_comm, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
  have := sum_le_card_nsmul S _ _ fun j hj => h j hj i
  simpa using this
end MoulinUnaided.Engine.Witness.Sum
