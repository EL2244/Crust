import Pingo.Ramp.Statement.Cover
import Pingo.Ramp.Proof.Checked
import Common.Ladder.Proof.Convolve
/-! Keys on a covering. -/
noncomputable section
namespace Pingo.Ramp.Proof
open Classical Function Common Common.Threshold JointTest Coin Game Game.Ramp
open Finset hiding image
open scoped ENNReal
variable {N : ℕ} (K : Cover N) {ρ : Row}

theorem card_lack' (u c) : #(K.lack u c) = #(K.listed u) := card_map _
theorem meets {A : Finset (Fin N)} {u} (h : #(K.listed u) < #A) (c) : #(A \ K.lack u c) ≠ 0 := by
  have := le_card_sdiff (K.lack u c) A
  rw [card_lack'] at this; omega
theorem sum_left {F : Type} [CommRing F] (A : Finset (Fin N)) (c) (x w : K.ι → F) (h : ∀ u, #(A \ K.lack u c) * w u = 1) :
    ∑ i ∈ A, ∑ u with i ∉ K.lack u c, x u * w u = ∑ u, x u := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← sdiff_eq_filter, mul_left_comm, h, mul_one]
theorem cover_rests (s : K.Values) {A : Finset (Fin N)} (h : ∀ u, #(K.listed u) < #A) :
    ∑ i ∈ A, (K.store s i A).pair = real (parts (∑ u, s u)) := by
  have e (c) : ∑ i ∈ A, (K.store s i A).rest c.divNat c.modNat = ((∑ u, s u) c : ℤ) := by
    rw [Finset.sum_apply, Int.cast_sum, ← sum_left K A c (fun u => (s u c : ℝ)) (fun u => (#(A \ K.lack u c) : ℝ)⁻¹) fun u =>
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (meets K (h u) c))]
    exact sum_congr rfl fun i hi => by simp only [Cover.store, if_pos hi, Negacyclic.pair_div_mod, div_eq_mul_inv]
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · simp only [Prod.fst_sum, Finset.sum_apply]; exact e _
  · simp only [Prod.snd_sum, Finset.sum_apply]; exact e _
theorem cover_shares (s : K.Values) {A : Finset (Fin N)} (h : ∀ u, #(K.listed u) < #A) (few : #A ≤ 17) :
    ∑ i ∈ A, (K.store s i A).share = modq (parts (∑ u, s u)).1 := funext fun c => by
  have := sum_left K A ⟨c, by omega⟩ (fun u => (s u ⟨c, by omega⟩ : Fq)) (fun u => (#(A \ K.lack u ⟨c, by omega⟩) : Fq)⁻¹) fun u =>
    ZMod.coe_mul_inv_eq_one _ (Nat.coprime_of_lt_prime (meets K (h u) _)
      (((card_le_card sdiff_subset).trans few).trans_lt (by norm_num)) (by norm_num [q])).symm
  simp only [Finset.sum_apply, modq, parts, Int.cast_sum, ← this]
  exact sum_congr rfl fun i hi => by simp only [Cover.store, if_pos hi, parts]

/-- The values at the chosen places may be drawn again. -/
theorem resample (x : Fin (11 * 256) → K.ι) (g : K.Values → ℝ≥0∞) : mean K.draw g =
    mean K.draw fun s => mean (each _ fun _ => interval (-4) 8) fun b => g fun u c => if u = x c then b c else s u c := by
  have e {n : ℕ} (p : PMF ℤ) : (each n fun _ => p) = indep fun _ => p := by rw [indep_eq, Subgaussian.pi_eq_each]
  have sw (g : K.Values → ℝ≥0∞) : mean K.draw g =
      mean (indep fun _ => indep fun _ : K.ι => interval (-4) 8) fun t => g fun u c => t c u := by
    rw [Cover.draw, e]; exact mean_indep_swap (fun _ _ => interval (-4) 8) g
  rw [sw, sw, e]
  conv_lhs => rw [funext fun c => indep_update (fun _ : K.ι => interval (-4) 8) (x c), mean_indep_bind]
  simp only [mean_indep_map, update_apply]
theorem each_append {m n : ℕ} (p : PMF ℤ) (g : (Fin m → ℤ) × (Fin n → ℤ) → ℝ≥0∞) :
    mean (each (m + n) fun _ => p) (fun y => g ((Fin.appendEquiv m n).symm y)) =
      mean (each m fun _ => p) fun a => mean (each n fun _ => p) fun b => g (a, b) := by
  simp only [mean, each_apply, ← ENNReal.tsum_mul_left]
  rw [← (Fin.appendEquiv m n).tsum_eq, ENNReal.tsum_prod']
  simp [Fin.prod_univ_add, mul_assoc]
theorem mean_key (g : Pair → ℝ≥0∞) : mean Stock.key g = mean (each (11 * 256) fun _ => interval (-4) 8) fun b => g (parts b) := by
  rw [Ladder.key_eq, Gauss.mean_indep₂]; exact (each_append (m := 5 * 256) (n := 6 * 256) _ g).symm
/-- A party reads no value that it lacks. -/
theorem store_congr {s s' : K.Values} {i : Fin N} (h : ∀ u c, i ∉ K.lack u c → s u c = s' u c) : K.store s i = K.store s' i := by
  have e {R : Type} [AddCommMonoid R] (c) (f : K.ι → ℤ → R) :
      ∑ u with i ∉ K.lack u c, f u (s u c) = ∑ u with i ∉ K.lack u c, f u (s' u c) :=
    sum_congr rfl fun u hu => by rw [h u c (mem_filter.1 hu).2]
  funext W
  unfold Cover.store
  split_ifs with hi
  · have r := funext₂ fun (p : Fin 11) (k : Fin 256) => e (finProdFinEquiv (p, k)) fun u y => (y : ℝ) / #(W \ K.lack u (finProdFinEquiv (p, k)))
    have t := funext fun c => e c fun u y => (y : Fq) * (#(W \ K.lack u c) : Fq)⁻¹
    exact congr (congr (congrArg (fun y => Part.mk (parts y).1) t) r) (congrArg K.shape r)
  · exact congrArg (Part.holding <| parts ·) (funext fun c => sum_congr rfl fun u hu => h u c ((mem_filter.1 hu).2 ▸ hi))

theorem coverKey : CoverKey := by
  intro ρ h tw K C row few ⟨small, covers⟩
  obtain ⟨-, aN, a17⟩ := sizes row
  refine ⟨?_, fun pass => ⟨fun fit all some => ⟨row, few, rfl, fit, rfl, fun d hd => ?_⟩, fun x hx D => ?_⟩⟩
  · obtain ⟨U, hU, e⟩ := exists_superset_card_eq few (by
      have := (Coin.Proof.rowSizes.2 ρ row).active; rw [Fintype.card_fin]; omega)
    choose x hx using fun c => covers (U.map (K.turn c).symm.toEmbedding) ((card_map _).trans e)
    exact ⟨x, fun c i hi => mem_map_equiv.2 (hx c (mem_map_of_mem _ (hU hi)))⟩
  · obtain ⟨d, hd', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
    have ok := all d (support_given_subset hd') (given_passes (event_ne_zero_iff.2 (some.imp fun _ h => h.symm)) hd')
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (support_given_subset hd')
    refine ⟨rfl, fun i hi => if_pos hi, fun A => ?_, fun A => ?_, fun A => ok A.1 A.2⟩
    · exact sum_honest A.1 C (K.store s) _ (fun o => (o A.1).pair) (cover_rests K s fun u => (small u).trans_eq A.2.symm)
    · exact sum_honest A.1 C (K.store s) _ (fun o => (o A.1).share)
        (cover_shares K s (fun u => (small u).trans_eq A.2.symm) (A.2.trans_le a17))
  · let seen (s : K.Values) (i : Fin ρ.N) := if i ∈ C then K.store s i else fun _ => ⟨0, 0, 0⟩
    refine Eq.trans (congrArg (decides · D) ?_) ((decides_map _ seen D).trans
      ((JointTest.ends _ fun _ _ => pure ([], ⟨[], 0, fun _ => false⟩)).2 
        ((fun (s : K.Values) u c => if u = x c then 0 else s u c) <$> K.draw) Stock.key (fun s : K.Values => parts (∑ u, s u))
        fun s => D (seen s)))
    refine Eq.trans (PMF.map_comp _ _ _ : _ = K.draw.map fun s => (seen s, parts (∑ u, s u)))
      (ext_mean fun g : (Fin ρ.N → Finset (Fin ρ.N) → Part) × Pair → ℝ≥0∞ => ?_)
    simp only [mean_map, mean_map', mean_bind', mean_pure', mean_key]
    rw [resample K x]
    refine mean_congr _ fun s _ => mean_congr _ fun b _ => congrArg g (Prod.ext (funext fun i => ?_) ?_)
    · show (if i ∈ C then _ else _) = if i ∈ C then _ else _
      split_ifs with hi
      · refine store_congr K fun u c hu => ?_
        have : u ≠ x c := fun e => hu (e ▸ hx c hi)
        rw [if_neg this, if_neg this]
      · rfl
    · refine congrArg parts (?_ : _ = b + ∑ u, fun c => if u = x c then 0 else s u c)
      funext c
      simp only [Finset.sum_apply, Pi.add_apply]
      rw [← add_sum_erase _ _ (mem_univ (x c)), ← add_sum_erase _ _ (mem_univ (x c)), if_pos rfl, if_pos rfl, zero_add]
      exact congrArg _ (sum_congr rfl fun u hu => by rw [if_neg (ne_of_mem_erase hu), if_neg (ne_of_mem_erase hu)])

/-- The listed set at place `u`. -/
def listedAt (N : ℕ) (u : Fin (masks N).length) : Finset (Fin N) := {i | (masks N)[u].testBit i}
theorem of_bits {N : ℕ} (l : List (Fin N)) (h : (masks N).any fun m => (l.map Fin.val).all m.testBit) : ∃ u, l.toFinset ⊆ listedAt N u := by
  obtain ⟨m, hm, h⟩ := List.any_eq_true.1 h
  obtain ⟨u, rfl⟩ := List.mem_iff_get.1 hm
  exact ⟨u, fun i hi => mem_filter.2 ⟨mem_univ _, List.all_eq_true.1 h _ (List.mem_map_of_mem (List.mem_toFinset.1 hi))⟩⟩
theorem ten : ∀ a < 10, ∀ b < 10, ∀ c < 10, (masks 10).any fun m => [a, b, c].all m.testBit := by decide +kernel
theorem thirteen : ∀ a < 13, ∀ b < 13, ∀ c < 13, ∀ d < 13, (masks 13).any fun m => [a, b, c, d].all m.testBit := by decide +kernel
theorem lists (ρ : Row) (row : ρ ∈ rows) (cover : ρ.key = .covering) : (∀ u v, listedAt ρ.N u = listedAt ρ.N v → u = v) ∧
    (∀ u, #(listedAt ρ.N u) = ρ.active - 1) ∧ ∀ C ∈ powersetCard ρ.f univ, ∃ u, C ⊆ listedAt ρ.N u := by
  have two : ∀ ρ ∈ rows, ρ.key = .covering → ρ.N = 10 ∧ ρ.f = 3 ∧ ρ.active = 7 ∨ ρ.N = 13 ∧ ρ.f = 4 ∧ ρ.active = 9 := by decide
  have := two ρ row cover
  generalize ρ.N = N, ρ.f = f, ρ.active = T at this ⊢
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := this <;> refine ⟨by decide +kernel, by decide +kernel, fun C hC => ?_⟩
  · obtain ⟨a, b, c, -, -, -, rfl⟩ := card_eq_three.1 (mem_powersetCard.1 hC).2
    simpa using of_bits [a, b, c] (ten a a.2 b b.2 c c.2)
  · obtain ⟨d, C, -, rfl, h3⟩ := card_eq_succ.1 (mem_powersetCard.1 hC).2
    obtain ⟨a, b, c, -, -, -, rfl⟩ := card_eq_three.1 h3
    simpa using of_bits [d, a, b, c] (thirteen d d.2 a a.2 b b.2 c c.2)
theorem listed : Listed := by
  intro ρ row cover turn K
  obtain ⟨one, size, all⟩ := lists ρ row cover
  have small (u) : #(K.listed u) < ρ.active := by have := (sizes row).1; have := size u; change #(K.listed u) = _ at this; omega
  refine ⟨one, size, ⟨small, fun C hC => all C (mem_powersetCard.2 ⟨subset_univ _, hC⟩)⟩, fun d hd h A hA i hi => ?_⟩
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  have L0 : (scale ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (scale_pos row).ne'
  refine passes_of row (D := scale ρ) (Nat.cast_pos.2 (scale_pos row)) (r := fun p k => let c := finProdFinEquiv (p, k)
    ∑ u with i ∉ K.lack u c, (scale ρ / #(A \ K.lack u c) : ℕ) * s u c) (fun p k => ?_) ?_ (h A hA i hi)
  · simp only [Cover.store, if_pos hi, Int.cast_sum, Int.cast_mul, Int.cast_natCast, sum_div]
    refine sum_congr rfl fun u _ => ?_
    rw [Nat.cast_div (dvd_scale row hA ((card_lack' K u _).trans (size u))) (Nat.cast_ne_zero.2 (meets K ((small u).trans_eq hA.symm) _))]
    field_simp
  · simp only [Cover.store, if_pos hi]; rfl
theorem coverSigns : CoverSigns := fun _ _ _ K _ row small fit all some J off => signs row fit all some J fun d hd A hA => by
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  rw [off]
  exact (cover_shares K s (fun u => (small u).trans_eq hA.symm) (hA.trans_le (sizes row).2.2)).trans (add_zero _).symm

theorem cover_key {h tw} {K : Cover ρ.N} {C x} (pass) (row : ρ ∈ rows) (few : #C ≤ ρ.f) (cov : K.Covers ρ.active ρ.f)
    (hx : ∀ c, C ⊆ K.lack (x c) c) (B) : let Γ := design ρ h tw Unit ((given K.deal pass).map Prod.swap)
    keyOnly (K.deal.map fun d => ((ownParts Γ C ()).seen d.1, d.2)) B ≤ World.rom.mlwe65 (K.planting C x (accepting B)) +
      World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B) :=
  ((JointTest.ends _ B).1 _).trans_eq (congrArg₂ _ (((coverKey ρ h tw K C row few cov).2 pass).2 x hx _)
    (congrArg (World.rom.stmsis65 <| solving · B) (PMF.map_comp _ _ _)))
theorem wholeCover_of (u : WholeToKeyOnly) : WholeCover := by
  intro ρ h tw K C x pass some R Z t α α' N L row few fit cov hx all rate Γ κ A hκ hN h2 h12 h2' h28 hL hZ ht hl htl B
  have pos : K.deal.toOuterMeasure {d | pass d} ≠ 0 := fun z => by simp [z] at rate
  exact u Γ κ C (ownParts Γ C ()) some K.deal pass R Z t α α' A N L (((coverKey ρ h tw K C row few cov).2 pass).1 fit all
    ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)) hκ rate hN h2 h12 h2' h28 hL hZ ht hl htl _ (cover_key pass row few cov hx B)
theorem coverSized_of (s : Sized) (p : Scores.Printed) : CoverSized := by
  intro _ ρ h turn C pass some R N K row cover few x hx all rate Γ κ A fit hN B
  have pos : K.deal.toOuterMeasure {d | pass d} ≠ 0 := fun z => by simp [z] at rate
  obtain ⟨-, -, cov, ok⟩ := listed ρ row cover turn
  have hp := ((coverKey ρ h Scores.printed K C row few cov).2 pass).1 p.2.1 (fun d hd e => ok d hd (all d e))
    ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  exact figures_whole (Γ := Γ) row few fit hN (s Γ C (ownParts Γ C ()) some K.deal pass R (relay C A) N.relayed hp p.2.2 rate
    (Engine.relayCounts Γ κ C A N hN) _ (cover_key pass row few cov hx B))
end Pingo.Ramp.Proof
