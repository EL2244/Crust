import LowerBounds.LocalRounds.Proof.Tools
/-! # Designs inside and outside the class

Pieces are uniform strings, and the events `B_j` are coins of chance 0.0163, just under the `π` of the column for 17 signers. -/
noncomputable section
namespace LowerBounds.LocalRounds.Witness
open Common Finset
open scoped Classical ENNReal NNReal
variable {n H : ℕ}

/-- Independent values below 10,000. The event `B_j` is a value below 163. -/
def tosses (n : ℕ) : PMF (Fin n → Fin 10000) := each n fun _ => unif (Fin 10000)
/-- Independent uniform pieces of `H` bits. -/
def strings (n H : ℕ) : PMF (Fin n → Fin H → Bool) := each n fun _ => unif (Fin H → Bool)
/-- A piece as a vector of integers. -/
def vec (x : Fin H → Bool) : Fin H → ℤ := fun i => if x i then 1 else 0

theorem vec_injective : Function.Injective (vec (H := H)) := fun x y h => funext fun i => by
  have := congrFun h i; simp only [vec] at this
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- A design with no private coins, in which the named value is the piece itself. -/
abbrev design {Pub Rest : Type} (pub : PMF Pub) (pieces : PMF (Fin n → Fin H → Bool)) (rest : PMF Rest)
    (msg : Pub → (Fin n → Fin H → Bool) → List Bool) (names : Pub → List Bool → Finset (Fin n × (Fin H → Bool)))
    (B : Pub → Rest → Fin n → Prop) : Design n where
  Pub := Pub
  Piece := Fin H → Bool
  Coins := Unit
  Rest := Rest
  Z := Fin H → ℤ
  pub := pub
  pieces _ := pieces
  coins _ _ := pure ()
  rest _ := rest
  first := vec
  others _ _ _ := 0
  known _ _ := 0
  msg σ x _ := msg σ x
  names σ m _ := (names σ m).map ⟨Prod.map id vec, Function.injective_id.prodMap vec_injective⟩
  B σ _ _ r := B σ r

theorem each_map {α : Type} (p : PMF α) (j : Fin n) : (each n fun _ => p).map (· j) = p :=
  ext_mean fun g => by rw [mean_map, mean_each_update _ j]; simp

theorem toss_all (J : Finset (Fin n)) : chance (tosses n) (fun r => ∀ j ∈ J, (r j : ℕ) < 163) = 0.0163 ^ #J := by
  have : ∀ r : Fin n → Fin 10000, ind (∀ j ∈ J, (r j : ℕ) < 163) = ∏ j, ind (j ∈ J → (r j : ℕ) < 163) := fun r => by
    by_cases h : ∀ j ∈ J, (r j : ℕ) < 163
    · rw [ind_pos h, prod_eq_one fun i _ => ind_pos (h i)]
    · rw [ind_neg h]; push Not at h; obtain ⟨i, hi, hh⟩ := h
      exact (prod_eq_zero (mem_univ i) (ind_neg fun f => absurd (f hi) (by omega))).symm
  have one : mean (unif (Fin 10000)) (fun v => ind ((v : ℕ) < 163)) = 163 / 10000 := by
    rw [mean_unif, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun v => ind (v < 163)),
      ← sum_subset (s₁ := range 163) (by simp) fun v _ hv => ind_neg (by simpa using hv),
      sum_congr rfl fun v hv => ind_pos (mem_range.1 hv)]
    simp
  rw [chance_eq]; simp only [this]
  rw [tosses, Gauss.mean_each_prod (fun _ => unif (Fin 10000)) fun j v => ind (j ∈ J → (v : ℕ) < 163),
    ← prod_subset (subset_univ J) fun j _ hj => by simp [hj], prod_congr rfl (g := fun _ => 163 / 10000) fun j hj => by
      simpa [hj] using one, prod_const, ENNReal.toReal_pow, ENNReal.toReal_div]
  norm_num

theorem toss_one (j : Fin n) : chance (tosses n) (fun r => (r j : ℕ) < 163) = 0.0163 := by
  simpa using toss_all {j}

theorem toss_apart (J : Finset (Fin n)) : chance (tosses n) (fun r => ∀ j ∈ J, (r j : ℕ) < 163) =
    ∏ j ∈ J, chance (tosses n) fun r => (r j : ℕ) < 163 := by simp only [toss_all, toss_one, prod_const]

theorem toss_some (J : Finset (Fin n)) : chance (tosses n) (fun r => ∃ j ∈ J, (r j : ℕ) < 163) = 1 - (1 - 0.0163) ^ #J := by
  have h1 := chance_none (tosses n) (fun r j => (r j : ℕ) < 163) toss_apart J ∅ (disjoint_empty_left _)
  have h2 := chance_not (tosses n) fun r => ∃ j ∈ J, (r j : ℕ) < 163
  rw [chance_congr _ (E' := fun r => (∀ j ∈ (∅ : Finset (Fin n)), (r j : ℕ) < 163) ∧ ∀ j ∈ J, ¬ (r j : ℕ) < 163)
    (fun r => by simp), h1] at h2
  simp only [toss_one, prod_const, card_empty, pow_zero, one_mul] at h2; linarith

section
variable {Pub Rest : Type} {pub : PMF Pub} {pieces : PMF (Fin n → Fin H → Bool)} {rest : PMF Rest}
  {msg : Pub → (Fin n → Fin H → Bool) → List Bool} {names : Pub → List Bool → Finset (Fin n × (Fin H → Bool))}
  {B : Pub → Rest → Fin n → Prop}

theorem mean_design (g : (design pub pieces rest msg names B).Run → ℝ≥0∞) : mean (design pub pieces rest msg names B).run g =
    mean pub fun σ => mean pieces fun x => mean rest fun r => g ⟨σ, x, (), r⟩ := by
  simp [Design.run]

theorem signs_iff (w : (design pub pieces rest msg names B).Run) : (design pub pieces rest msg names B).Signs w ↔
    ∃ j, (j, w.x j) ∈ names w.σ (msg w.σ w.x) ∧ B w.σ w.r j := by
  simp only [Design.Signs, mem_map, add_zero]
  constructor
  · rintro ⟨_, ⟨⟨j, v⟩, hp, rfl⟩, e, hB⟩
    exact ⟨j, (vec_injective e : v = w.x j) ▸ hp, hB⟩
  · rintro ⟨j, hp, hB⟩
    exact ⟨_, ⟨_, hp, rfl⟩, rfl, hB⟩

theorem fixes : (design pub pieces rest msg names B).Fixes := fun _ _ => vec_injective.injOn

theorem prefixFree {l : ℕ} (h : ∀ σ x, (msg σ x).length = l) : (design pub pieces rest msg names B).PrefixFree :=
  fun σ x _ x' _ p => p.eq_of_length ((h σ x).trans (h σ x').symm)

theorem bits_eq {l : ℕ} (h : ∀ σ x, (msg σ x).length = l) : (design pub pieces rest msg names B).bits = l :=
  (mean_congr _ fun w _ => congrArg _ (h w.σ w.x)).trans (mean_const _ _)

theorem few (h : ∀ σ m, #(names σ m) ≤ 2 ^ 256) : (design pub pieces rest msg names B).Few :=
  fun σ m _ => (card_map _).le.trans (h σ m)

theorem apart : (design pub (strings n H) rest msg names B).Apart := fun _ =>
  congrArg (each n) (funext fun j => (each_map _ j).symm)

theorem light {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ j, pieces.map (· j) = unif (Fin H → Bool)) :
    (design pub pieces rest msg names B).Light H ε := fun j => by
  rw [chance_eq, (mean_ind_eq_zero _ _).2 fun w _ => ?_]
  · simpa
  · have : (design pub pieces rest msg names B).piece w.σ j = unif (Fin H → Bool) := h j
    rw [this, unif_apply, Real.rpow_neg zero_le_two, Real.rpow_natCast]; simp
end

theorem rare {Pub : Type} {pub : PMF Pub} {pieces : PMF (Fin n → Fin H → Bool)} {msg names} {π : ℝ} (h : 0.0163 ≤ π) :
    (design pub pieces (tosses n) msg names fun _ r j => (r j : ℕ) < 163).Rare π :=
  fun _ _ _ => ⟨fun j => (toss_one j).le.trans h, toss_apart⟩

/-- The signer sends its first `k` pieces. -/
def serves (n H k : ℕ) (hk : k ≤ n) : Design n :=
  design (H := H) (pure ()) (strings n H) (tosses n) (fun _ x => List.ofFn fun i : Fin (k * H) => x (i.divNat.castLE hk) i.modNat)
    (fun _ m => univ.image fun j : Fin k => (j.castLE hk, fun i => m.getD (finProdFinEquiv (j, i)) false))
    fun _ r j => (r j : ℕ) < 163

theorem serves_chance {k : ℕ} (hk : k ≤ n) :
    chance (serves n H k hk).run (serves n H k hk).Signs = 1 - (1 - 0.0163) ^ k := by
  have := toss_some (n := n) (univ.map (Fin.castLEEmb hk))
  rw [card_map, card_univ, Fintype.card_fin] at this
  rw [← this, chance_eq, chance_eq, serves, mean_design]
  simp only [mean_pure', signs_iff]
  refine congrArg _ (Eq.symm ((mean_const (strings n H) _).symm.trans
    (mean_congr _ fun x _ => mean_congr _ fun r _ => ind_congr (Iff.symm ?_))))
  simp only [mem_image, mem_univ, true_and, mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨j, rfl, -⟩, h⟩; exact ⟨_, ⟨j, rfl⟩, h⟩
  · rintro ⟨_, ⟨j, rfl⟩, h⟩
    refine ⟨_, ⟨j, rfl, funext fun i => ?_⟩, h⟩
    have e := finProdFinEquiv.symm_apply_apply (j, i)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
    rw [List.getD_eq_getElem _ _ (by simpa using (finProdFinEquiv (j, i)).2), List.getElem_ofFn]
    simp only [Fin.eta, e.1, e.2]

theorem serves_rest {k : ℕ} (hk : k ≤ n) (hn : n ≤ 2 ^ 256) {π : ℝ} (h : 0.0163 ≤ π) : (serves n H k hk).Apart ∧
    (serves n H k hk).Fixes ∧ (serves n H k hk).PrefixFree ∧ (serves n H k hk).Few ∧ (serves n H k hk).Rare π :=
  ⟨apart, fixes, prefixFree (l := k * H) (by simp), few fun _ _ => card_image_le.trans (by simpa using hk.trans hn), rare h⟩

theorem pi17 : (0.0163 : ℝ) ≤ (1.001 / 1.2944) ^ 16 := by norm_num

/-- Witness: at the numbers of the column for 17 signers, a signer that sends `k` whole pieces lies in the class, and the
coordinator signs with chance `1 - (1 - 0.0163)^k`. This passes 0.5 at 75 kB and 0.93 at 283 kB. -/
theorem served : (∀ k ≤ 4096, ∃ D : Design 4096, D.InClass (8 * (1743 : ℕ)) (1 / 2 ^ 64) ((1.001 / 1.2944) ^ 16) ∧
      D.bits = (k * 13944 : ℕ) ∧ chance D.run D.Signs = 1 - (1 - 0.0163) ^ k) ∧
    (0.5 ≤ 1 - (1 - 0.0163 : ℝ) ^ 43 ∧ 43 * 13944 ≤ 8000 * 75) ∧ 0.93 ≤ 1 - (1 - 0.0163 : ℝ) ^ 162 ∧ 162 * 13944 ≤ 8000 * 283 := by
  refine ⟨fun k hk => ⟨serves 4096 13944 k hk, ?_, bits_eq (by simp), serves_chance hk⟩, by norm_num, by norm_num⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := serves_rest (H := 13944) hk (by norm_num) pi17
  refine ⟨h1, ?_, h2, h3, h4, h5⟩
  rw [show (8 * (1743 : ℕ) : ℝ) = (13944 : ℕ) by norm_num]
  exact light (by positivity) (each_map _)

theorem many {n : ℕ} (hn : 43 ≤ n) : (0.5 : ℝ) ≤ 1 - (1 - 0.0163) ^ n := by
  have h1 : (1 - 0.0163 : ℝ) ^ n ≤ (1 - 0.0163) ^ 43 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have h2 : (1 - 0.0163 : ℝ) ^ 43 ≤ 0.5 := by norm_num
  exact le_sub_comm.1 (h1.trans (h2.trans (by norm_num)))

theorem small {b : ℝ} (h0 : 0 ≤ b) (hb : b ≤ 13944) : bound 4096 13944 0 0.0163 b < 0.5 := by
  have e : net 13944 4096 = 13612 := by
    rw [net, show ((4096 : ℕ) : ℝ) = 2 ^ 12 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have := Real.rpow_le_rpow_of_exponent_ge' (x := 1 - 0.0163) (y := (2 : ℕ)) (z := (b + 64) / 13612) (by norm_num) (by norm_num)
    (by positivity) (by rw [div_le_iff₀ (by norm_num)]; push_cast; linarith)
  rw [Real.rpow_natCast] at this
  rw [bound, e]; norm_num at this ⊢; linarith

/-- Control: if pieces are not light, the bound fails on an empty string. -/
theorem heavy_pieces : ∃ D : Design 4096, D.Apart ∧ D.Fixes ∧ D.PrefixFree ∧ D.Few ∧ D.Rare 0.0163 ∧ D.bits = 0 ∧
    bound 4096 13944 0 0.0163 D.bits.toReal < chance D.run D.Signs := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := serves_rest (n := 4096) (H := 0) le_rfl (by norm_num) le_rfl
  have e : (serves 4096 0 4096 le_rfl).bits = (0 : ℕ) := bits_eq (by simp)
  refine ⟨_, h1, h2, h3, h4, h5, by simpa using e, ?_⟩
  rw [serves_chance, e]; exact (small (by simp) (by simp)).trans_le (many (by norm_num))

theorem all_sign {Pub : Type} {pub : PMF Pub} {pieces : PMF (Fin n → Fin H → Bool)} {msg names}
    (h : ∀ σ, ∀ x ∈ pieces.support, ∀ j, (j, x j) ∈ names σ (msg σ x)) :
    chance (design pub pieces (tosses n) msg names fun _ r j => (r j : ℕ) < 163).run
      (design pub pieces (tosses n) msg names fun _ r j => (r j : ℕ) < 163).Signs = 1 - (1 - 0.0163) ^ n := by
  have := toss_some (n := n) univ
  rw [card_univ, Fintype.card_fin] at this
  rw [← this, chance_eq, chance_eq, mean_design]
  simp only [signs_iff]
  refine congrArg _ (Eq.symm ((mean_const pub _).symm.trans (mean_congr _ fun σ _ => (mean_const pieces _).symm.trans
    (mean_congr _ fun x hx => mean_congr _ fun r _ => ind_congr ?_))))
  simp only [h σ x hx, true_and, mem_univ]

theorem all_pairs_at (n H : ℕ) : ∃ D : Design n, D.Apart ∧ D.Light H 0 ∧ D.Fixes ∧ D.PrefixFree ∧ D.Rare 0.0163 ∧ D.bits = 0 ∧
    chance D.run D.Signs = 1 - (1 - 0.0163) ^ n :=
  ⟨design (H := H) (pure ()) (strings n H) (tosses n) (fun _ _ => []) (fun _ _ => univ) fun _ r j => (r j : ℕ) < 163,
    apart, light le_rfl (each_map _), fixes, prefixFree (l := 0) fun _ _ => rfl, rare le_rfl,
    (bits_eq (l := 0) fun _ _ => rfl).trans Nat.cast_zero, all_sign fun _ _ _ _ => mem_univ _⟩

/-- Control: if the coordinator may name all pairs, the bound fails on an empty string. -/
theorem all_pairs : ∃ D : Design 4096, D.Apart ∧ D.Light 13944 0 ∧ D.Fixes ∧ D.PrefixFree ∧ D.Rare 0.0163 ∧ D.bits = 0 ∧
    bound 4096 13944 0 0.0163 D.bits.toReal < chance D.run D.Signs := by
  obtain ⟨D, h1, h2, h3, h4, h5, h6, h7⟩ := all_pairs_at 4096 13944
  refine ⟨D, h1, by exact_mod_cast h2, h3, h4, h5, h6, ?_⟩
  rw [h6, h7]; exact (small (by simp) (by simp)).trans_le (many (by norm_num))

theorem getD_ofFn (v : Fin H → Bool) : (fun i : Fin H => (List.ofFn v).getD i false) = v := funext fun i => by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]

theorem one_piece_at (n H : ℕ) (j₀ : Fin n) (hn : n ≤ 2 ^ 256) : ∃ D : Design n, D.Light H 0 ∧ D.Fixes ∧ D.PrefixFree ∧ D.Few ∧
    D.Rare 0.0163 ∧ D.bits = H ∧ chance D.run D.Signs = 1 - (1 - 0.0163) ^ n := by
  refine ⟨design (H := H) (pure ()) ((unif (Fin H → Bool)).map fun v _ => v) (tosses n) (fun _ x => List.ofFn (x j₀))
    (fun _ m => univ.image fun j => (j, fun i => m.getD i false)) fun _ r j => (r j : ℕ) < 163,
    light le_rfl fun j => by rw [PMF.map_comp]; exact PMF.map_id _, fixes, prefixFree fun _ _ => List.length_ofFn,
    few fun _ _ => card_image_le.trans (by simpa), rare le_rfl, bits_eq fun _ _ => List.length_ofFn, all_sign fun _ x hx j => ?_⟩
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  exact mem_image.2 ⟨j, mem_univ _, Prod.ext rfl (getD_ofFn v)⟩

/-- Control: if one piece serves all attempts, the bound fails on a string of one piece. -/
theorem one_piece : ∃ D : Design 4096, D.Light 13944 0 ∧ D.Fixes ∧ D.PrefixFree ∧ D.Few ∧ D.Rare 0.0163 ∧ D.bits = 13944 ∧
    bound 4096 13944 0 0.0163 D.bits.toReal < chance D.run D.Signs := by
  obtain ⟨D, h1, h2, h3, h4, h5, h6, h7⟩ := one_piece_at 4096 13944 0 (by norm_num)
  refine ⟨D, by exact_mod_cast h1, h2, h3, h4, h5, by exact_mod_cast h6, ?_⟩
  rw [h6, h7]; exact (small (by simp) (by simp)).trans_le (many (by norm_num))

theorem bits_first_at (n H : ℕ) (j₀ : Fin n) : ∃ D : Design n, D.Apart ∧ D.Light H 0 ∧ D.Fixes ∧ D.PrefixFree ∧ D.Few ∧
    (∀ J : Finset (Fin n), chance D.run (fun w => ∀ j ∈ J, D.B w.σ w.x w.c w.r j) = 0.0163 ^ #J) ∧ D.bits = H ∧
    1 - (1 - 0.0163) ^ n ≤ chance D.run D.Signs := by
  let pick : (Fin n → Fin 10000) → Fin n := fun σ => if h : ∃ j, (σ j : ℕ) < 163 then h.choose else j₀
  refine ⟨design (H := H) (tosses n) (strings n H) (pure ()) (fun σ x => List.ofFn (x (pick σ)))
    (fun σ m => {(pick σ, fun i : Fin H => m.getD i false)}) fun σ _ j => (σ j : ℕ) < 163, apart, light le_rfl (each_map _), fixes,
    prefixFree fun _ _ => List.length_ofFn, few fun _ _ => (card_singleton _).le.trans Nat.one_le_two_pow, fun J => ?_,
    bits_eq fun _ _ => List.length_ofFn, ?_⟩
  · rw [← toss_all, chance_eq, chance_eq, mean_design]; simp only [mean_const]
  have := toss_some (n := n) univ
  rw [card_univ, Fintype.card_fin] at this
  rw [← this, chance_eq, chance_eq, mean_design]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun σ _ => ?_)
  refine le_mean _ fun x _ => le_mean _ fun r _ => ind_mono fun ⟨j, _, hj⟩ => (signs_iff _).2 ⟨pick σ, ?_, ?_⟩
  · exact mem_singleton.2 (Prod.ext rfl (getD_ofFn _).symm)
  · have h : ∃ j, (σ j : ℕ) < 163 := ⟨j, hj⟩
    simp only [pick, dif_pos h]; exact h.choose_spec

/-- Control: let the events `B_j` be independent with chance 0.0163 over the whole run, and let the public values show them. Then
the signer sends the piece of one attempt whose event holds, and the bound fails. -/
theorem bits_first : ∃ D : Design 4096, D.Apart ∧ D.Light 13944 0 ∧ D.Fixes ∧ D.PrefixFree ∧ D.Few ∧
    (∀ J : Finset (Fin 4096), chance D.run (fun w => ∀ j ∈ J, D.B w.σ w.x w.c w.r j) = 0.0163 ^ #J) ∧ D.bits = 13944 ∧
    bound 4096 13944 0 0.0163 D.bits.toReal < chance D.run D.Signs := by
  obtain ⟨D, h1, h2, h3, h4, h5, h6, h7, h8⟩ := bits_first_at 4096 13944 0
  refine ⟨D, h1, by exact_mod_cast h2, h3, h4, h5, h6, by exact_mod_cast h7, ?_⟩
  rw [h7]; exact (small (by simp) (by simp)).trans_le ((many (by norm_num)).trans h8)

end LowerBounds.LocalRounds.Witness
