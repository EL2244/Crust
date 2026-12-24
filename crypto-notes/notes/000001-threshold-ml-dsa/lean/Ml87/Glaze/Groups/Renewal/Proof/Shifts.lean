import Ml87.Glaze.Groups.Renewal.Statement.Shifts
import Ml87.Glaze.Groups.Proof.Key.Splits
/-! # Shifts keep the sums of rests less the key -/
noncomputable section
namespace Glaze.Game.Joined.Renewal
open Classical Finset Groups
variable {ρ : Row} {M : Type} [AddCommMonoid M] {g : Generation}

theorem wrap {x s z : ℕ} (hx : x < z) (hs : s < z) : (x + z - s) % z = if s ≤ x then x - s else x + z - s := by
  split_ifs with c
  · rw [show x + z - s = x - s + z by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)
theorem card_starts {x z h : ℕ} (hx : x < z) (hh : h ≤ z) : #{a ∈ range z | (x + z - a) % z < h} = h := by
  conv_rhs => rw [← card_range h]
  refine card_nbij' (fun a => (x + z - a) % z) (fun y => (x + z - y) % z) (fun a ha => ?_) (fun y hy => ?_) (fun a ha => ?_) fun y hy => ?_
  all_goals simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at *
  · exact ha.2
  · rw [wrap hx (s := y) (by omega), wrap hx (by split_ifs <;> omega)]; split_ifs <;> omega
  · rw [wrap hx ha.1, wrap hx (by split_ifs <;> omega)]; split_ifs <;> omega
  · rw [wrap hx (s := y) (by omega), wrap hx (by split_ifs <;> omega)]; split_ifs <;> omega
/-- Each member of a set lies in `κ_z` of its windows, at any size. -/
theorem card_covers (h1 : 1 ≤ ρ.h) {Z : Finset (Party ρ)} {i} (hi : i ∈ Z) : #{w ∈ range (ρ.windows #Z) | Groups.Covers #Z ρ.h w (rank Z i)} = ρ.fold #Z := by
  have x := rank_lt hi
  unfold Row.windows Row.fold
  split_ifs with c
  · rw [range_one, filter_singleton, if_pos ((Nat.mod_lt _ (by omega)).trans_le c), card_singleton]
  have c' := not_le.1 c
  have pos : 0 < (#Z).gcd ρ.h := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨z, hz⟩ := Nat.gcd_dvd_left (#Z) ρ.h
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (#Z) ρ.h
  unfold Groups.Covers
  generalize (#Z).gcd ρ.h = d at *
  generalize rank Z i = r at *
  generalize ρ.h = h at *
  rw [hz] at x c' ⊢
  subst hk
  rw [Nat.mul_div_cancel_left _ pos, Nat.mul_div_cancel_left _ pos]
  refine (congrArg card (filter_congr fun a _ => ?_)).trans
    (card_starts (h := k) (x := r / d) (z := z) ((Nat.div_lt_iff_lt_mul pos).2 (by rwa [mul_comm])) (Nat.lt_of_mul_lt_mul_left c').le)
  rw [mul_comm d k, ← Nat.div_lt_iff_lt_mul pos, Nat.mod_mul_right_div_self, mul_comm a, Nat.sub_mul_div, Nat.add_mul_div_left _ _ pos]
theorem sum_held (h1 : 1 ≤ ρ.h) (i : Party ρ) (f : Finset (Party ρ) → M) :
    ∑ x : Copy ρ with i ∈ x.window, f x.set = ∑ Z with i ∈ Z ∧ #Z ≤ ρ.m, ρ.fold #Z • f Z := by
  simp only [mem_window]
  rw [sum_filter, sum_copy fun Z w => if i ∈ Z ∧ Groups.Covers #Z ρ.h w (rank Z i) then f Z else 0, sum_filter, sum_filter]
  refine sum_congr rfl fun Z _ => ?_
  by_cases a : i ∈ Z ∧ #Z ≤ ρ.m
  · rw [if_pos ⟨⟨i, a.1⟩, a.2⟩, if_pos a, ← card_covers h1 a.1, ← sum_filter, sum_const]
    simp only [a.1, true_and]
  · rw [if_neg a]
    split_ifs with b
    · exact sum_eq_zero fun w _ => if_neg fun e => a ⟨e.1, b.2⟩
    · rfl

/-- The left side of equation (1). -/
def side (g : Generation) (t' t : ℕ) : ℚ := ∑ z ∈ Icc 1 g.ρ.m, ∑ j ∈ Icc 1 z, g.ρ.fold z * g.γ t' z j * (t - 1).choose (j - 1) * (g.ρ.m - t).choose (z - j)
/-- The weights of a member of `x` on the copies inside `x`. -/
theorem sum_weights (f : g.Fits) (x : g.Tops) {S : Finset (Party g.ρ)} {i} (hi : i ∈ S) :
    ∑ k : Copy g.ρ with i ∈ k.window, (if k.set ⊆ x.1 then g.γ #S #k.set #(k.set ∩ S) else 0) = if i ∈ x.1 then side g #S #(S ∩ x.1) else 0 := by
  split_ifs with ix
  swap
  · exact sum_eq_zero fun k hk => if_neg fun s => ix (s (window_subset k (mem_filter.1 hk).2))
  have out := x.2.1
  let U : PieceSet g.ρ := ⟨x.1ᶜ, by rw [card_compl, Fintype.card_fin, out, Row.m]; have := f.1; have := f.2.1; omega⟩
  have e1 : S \ U.1 = S ∩ x.1 := by ext; simp [U]
  have e2 : U.1ᶜ = x.1 := compl_compl _
  have idle : #(x.1 \ S) = g.ρ.m - #(S ∩ x.1) := by have := card_sdiff_add_card_inter x.1 S; rw [inter_comm] at this; omega
  rw [side, sum_held f.2.2 i fun Z => if Z ⊆ x.1 then g.γ #S #Z #(Z ∩ S) else 0]
  simp only [smul_ite, smul_zero, ← sum_filter, filter_filter]
  rw [filter_congr (q := fun Z => i ∈ Z ∧ Z ⊆ x.1) fun Z _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, out ▸ card_le_card h.2⟩, h.2⟩⟩, sum_sigma',
    ← sum_fiberwise_of_maps_to (t := (Icc 1 g.ρ.m).sigma (Icc 1 ·)) (g := fun Z => (⟨#Z, #(Z ∩ S)⟩ : Σ _ : ℕ, ℕ)) fun Z hZ => by
      obtain ⟨a, b⟩ := (mem_filter.1 hZ).2
      simp only [mem_sigma, mem_Icc]
      exact ⟨⟨card_pos.2 ⟨i, a⟩, out ▸ card_le_card b⟩, card_pos.2 ⟨i, mem_inter.2 ⟨a, hi⟩⟩, card_le_card inter_subset_left⟩]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨j1, jz⟩ := mem_Icc.1 (mem_sigma.1 hy).2
  have kind := card_kind (U := U) (S := S) (i := i) (e1 ▸ mem_inter.2 ⟨hi, ix⟩) j1 jz
  rw [e1, e2, idle] at kind
  rw [sum_congr rfl (g := fun _ => g.ρ.fold y.1 • g.γ #S y.1 y.2) fun Z hZ => by rw [← (mem_filter.1 hZ).2], sum_const, filter_filter]
  simp only [Sigma.ext_iff, heq_eq_eq, kind, nsmul_eq_mul]
  push_cast; ring
theorem signers (f : g.Fits) (x : g.Tops) {S : Finset (Party g.ρ)} (hS : g.ρ.T ≤ #S) : #(S ∩ x.1) ∈ Icc (#S - g.ρ.T + 1) g.ρ.m := by
  have a := card_sdiff_add_card_inter S x.1
  have b : #(S \ x.1) ≤ #x.1ᶜ := card_le_card fun k hk => mem_compl.2 (mem_sdiff.1 hk).2
  have c : #(S ∩ x.1) ≤ #x.1 := card_le_card inter_subset_right
  rw [card_compl, Fintype.card_fin, x.2.1] at b
  rw [x.2.1] at c
  have := f.1; have := f.2.1
  have : g.ρ.m = g.ρ.N - g.ρ.T + 1 := rfl
  exact mem_Icc.2 ⟨by omega, c⟩
/-- How a shift moves one exact sum. -/
theorem exact_move (f : g.Fits) {n n' : Copy g.ρ → ℤ} {δ : g.Tops → ℤ} (e : ∀ k, n' k = n k + g.spread δ k) {S : Finset (Party g.ρ)} {i} (hi : i ∈ S) :
    g.exact n' S i = g.exact n S i + ∑ x, δ x / 32 * if i ∈ x.1 then side g #S #(S ∩ x.1) else 0 := by
  simp only [← sum_weights f _ hi, mul_sum, Generation.exact, e, Generation.spread, sum_filter (p := fun x : g.Tops => _ ⊆ x.1)]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [add_div, mul_add, sum_div, mul_sum]
  exact congrArg _ (sum_congr rfl fun x _ => by split_ifs <;> ring)
/-- How it moves the sum over the signers outside `U`. -/
theorem sum_move (f : g.Fits) {n n' : Copy g.ρ → ℤ} {δ : g.Tops → ℤ} (e : ∀ k, n' k = n k + g.spread δ k) (S : Finset (Party g.ρ)) :
    ∑ i ∈ S \ g.U, g.exact n' S i = ∑ i ∈ S \ g.U, g.exact n S i + ∑ x, δ x / 32 * (#(S ∩ x.1) * side g #S #(S ∩ x.1)) := by
  rw [sum_congr rfl fun i hi => exact_move f e (mem_sdiff.1 hi).1, sum_add_distrib, sum_comm]
  refine congrArg _ (sum_congr rfl fun x _ => ?_)
  rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
  refine congrArg (fun A : Finset (Party g.ρ) => _ * ((#A : ℚ) * _)) (ext fun i => ?_)
  simp only [mem_filter, mem_sdiff, mem_inter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, disjoint_left.1 x.2.2 h.2⟩, h.2⟩⟩
theorem spread_outer (δ : g.Tops → M) {k : Copy g.ρ} (h : ¬Disjoint k.set g.U) : g.spread δ k = 0 :=
  sum_eq_zero fun x hx => absurd (x.2.2.mono_left (mem_filter.1 hx).2) h

theorem finer_mem (m : ℕ) : 0 < finer m ∧ ∀ t ∈ Icc 1 m, t ∣ 2520 * finer m :=
  Nat.sInf_mem (s := {L | 0 < L ∧ ∀ t ∈ Icc 1 m, t ∣ 2520 * L}) ⟨m.factorial, m.factorial_pos, fun _ ht => (Nat.dvd_factorial (mem_Icc.1 ht).1 (mem_Icc.1 ht).2).mul_left _⟩
theorem grid : Grid := by
  have eleven : ∀ m, 11 ≤ m → (∀ t ∈ Icc 1 m, t ∣ 2520 * 11) → finer m = 11 := fun m h all =>
    le_antisymm (Nat.sInf_le ⟨by norm_num, all⟩) (Nat.le_of_dvd (finer_mem m).1
      ((by norm_num : Nat.Coprime 11 2520).dvd_of_dvd_mul_left ((finer_mem m).2 11 (mem_Icc.2 ⟨by norm_num, h⟩))))
  exact ⟨fun m h => le_antisymm (Nat.sInf_le ⟨one_pos, (by decide : ∀ m ≤ 10, ∀ t ∈ Icc 1 m, t ∣ 2520 * 1) m h⟩) (finer_mem m).1,
    eleven _ le_rfl (by decide), eleven _ (by norm_num) (by decide)⟩

theorem shifts : Shifts := fun ι g f n s n' s' sh e S hS bal => by
  obtain ⟨δ, sum, move⟩ := sh e
  have side (x : (g e).Tops) : side (g e) #S #(S ∩ x.1) = 1 / #(S ∩ x.1) := bal _ (signers (f e) x hS)
  have pos (x : (g e).Tops) : 1 ≤ #(S ∩ x.1) := le_add_self.trans (mem_Icc.1 (signers (f e) x hS)).1
  refine ⟨?_, fun i hi => ?_, fun i hi => sum_congr rfl fun k hk => ?_⟩
  · have : (∑ x, δ x : ℚ) = 32 * (s' - s) := by exact_mod_cast sum
    rw [sum_move (f e) move, sum_congr (s₁ := univ) rfl fun x _ => by rw [side, mul_one_div_cancel (Nat.cast_ne_zero.2 (by have := pos x; omega)), mul_one], ← sum_div, this]
    ring
  · obtain ⟨L0, dvd⟩ := finer_mem (g e).ρ.m
    choose c hc using fun x : (g e).Tops => dvd _ (mem_Icc.2 ⟨pos x, (mem_Icc.1 (signers (f e) x hS)).2⟩)
    refine ⟨∑ x, if i ∈ x.1 then δ x * c x else 0, ?_⟩
    rw [exact_move (f e) move hi, mul_add, mul_sum, Int.cast_sum, sum_div]
    refine congrArg _ (sum_congr rfl fun x _ => ?_)
    split_ifs
    · have a : (2520 * finer (g e).ρ.m : ℚ) = #(S ∩ x.1) * c x := by exact_mod_cast hc x
      have : (#(S ∩ x.1) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by have := pos x; omega)
      have : (finer (g e).ρ.m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 L0.ne'
      rw [side]; push_cast; field_simp; linear_combination δ x * a
    · simp
  · rw [move, spread_outer _ fun d => disjoint_left.1 d (window_subset k (mem_filter.1 hk).2) hi, add_zero]

theorem card_tops : Fintype.card g.Tops = (g.ρ.N - #g.U).choose g.ρ.m := by
  rw [Fintype.card_subtype, show g.ρ.N - #g.U = #g.Uᶜ by rw [card_compl, Fintype.card_fin], ← card_powersetCard]
  congr 1; ext x; simp [subset_compl_iff_disjoint_right, and_comm]
theorem room (f : g.Fits) : g.ρ.m ≤ g.ρ.N - #g.U := by have := f.1; have := f.2.1; rw [Row.m]; omega
theorem orbits : Orbits := fun ι g f => by
  refine ⟨⟨fun a e => ⟨0, by simp, by simp [Generation.spread]⟩, fun h e => ?_, fun h h' e => ?_⟩, fun n s s' => ?_, fun n s n' s' sh e k hk => ?_⟩
  · obtain ⟨δ, a, b⟩ := h e
    exact ⟨-δ, by simp only [Pi.neg_apply, sum_neg_distrib, a]; ring, fun k => by simp [b, Generation.spread]⟩
  · obtain ⟨δ, a, b⟩ := h e
    obtain ⟨δ', a', b'⟩ := h' e
    exact ⟨δ + δ', by simp only [Pi.add_apply, sum_add_distrib, a, a']; ring, fun k => by simp [b, b', Generation.spread, sum_add_distrib, add_assoc]⟩
  · have x (e) : Nonempty (g e).Tops := Fintype.card_pos_iff.1 (card_tops ▸ Nat.choose_pos (room (f e)))
    exact ⟨fun e k => n e k + (g e).spread (Pi.single (x e).some (32 * (s' - s))) k, fun e => ⟨_, by simp, fun _ => rfl⟩⟩
  · obtain ⟨δ, -, b⟩ := sh e
    rw [b, spread_outer _ hk, add_zero]

end Glaze.Game.Joined.Renewal
