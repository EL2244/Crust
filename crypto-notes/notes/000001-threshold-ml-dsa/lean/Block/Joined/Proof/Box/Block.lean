import MoulinUnaided.Proof.Box.BatchLaw
import MoulinTracked.Proof.Game.Tie
import Block.Joined.Proof.Box.Long
/-! # What a block gives on the black box -/
open Common Moulin Moulin.Proof
noncomputable section
namespace Block.Joined.Box
open Classical Finset Function Shared.Games MoulinUnaided.Box
open MoulinUnaided.Box.Program (Takes)
open MoulinTracked.Lines (p18 Profile)
open MoulinTracked.Signer (lines18)
open scoped ENNReal
variable {G : Setup} {S S' S'' δ : Type}

/-! ## Images under linear maps -/
section
variable [AddCommGroup S] [Module Fp S] [AddCommGroup S'] [Module Fp S'] (φ : S →ₗ[Fp] S')
theorem map_short (A pt own l) : φ (short A pt own l) = short A (φ ∘ pt) (φ ∘ own) l := by
  simp only [short, read, comp_apply, map_smul, map_add, map_sum]
theorem map_long (A pt own l) : φ (long A pt own l) = long A (φ ∘ pt) (φ ∘ own) l := by
  simp only [long, read, comp_apply, map_smul, map_add, map_sum]
theorem map_mixed (e v) : φ (mixed e v) = mixed (φ ∘ e) v := by
  simp only [mixed, comp_apply, map_smul, map_sum]
attribute [local irreducible] signs MoulinUnaided.Box.bits Num.less num candidate pairing tied Num.hot untied covering each mul loading short long mixed
theorem image_nonces (A : p18.Public) : Program.Image φ (φ ∘ ·) (nonces A) (nonces A) :=
  image_bind (image_signs φ _) fun _ => image_bind (image_signs φ _) fun _ => image_bind (image_signs φ _) fun _ =>
    image_bind (image_mul (funext (map_short φ A _ _)) (funext (map_long φ A _ _))) fun _ => image_mul rfl (funext (map_mixed φ _))
variable [One S] [One S'] {φ} (h : φ 1 = 1)
include h
theorem image_noise : Program.Image φ φ noise noise :=
  image_bind (image_each fun _ => image_num h _) fun _ => image_bind (image_bits h _) fun _ =>
    image_bind (image_each fun _ => image_less h _ _) fun _ =>
    image_pure (by simp only [comp_apply, map_smul, map_sum, map_add])
attribute [local irreducible] noise nonces
theorem image_trying (r : Proof.Row) {m : KeyVec S} {m' : KeyVec S'} (hm : (fun b a => φ (m b a)) = m') {x : Both S} {x' : Both S'}
    (hx : Prod.map (φ ∘ ·) (φ ∘ ·) x = x') : Program.Image φ (Option.map (Attempt.map φ)) (attempt r m x) (attempt r m' x') := by
  subst hm hx
  unfold attempt
  refine image_bind (image_noise h) fun gn => image_bind (image_candidate h) fun a =>
    image_bind (image_candidate h) fun b => ?_
  rw [← Option.map_or]
  rcases a.or b with _ | c
  · exact image_pure rfl
  refine image_bind (image_pairing φ _ _ rfl (map_s φ m)) fun u => image_bind (image_tied φ ?_) fun _ =>
    image_bind (image_hot h c) fun _ => image_bind (image_tied φ rfl) fun _ => image_bind (image_untied _ _) fun _ =>
    image_bind (image_covering φ) fun _ => image_pure rfl
  funext _ p
  rcases p with (p | p) | p | p | p
  exacts [congrFun (comp_ntts φ _) p, congrFun (comp_ntts φ _) p, rfl, map_at φ m _, by rw [← MoulinUnaided.Box.map_val, ← map_add]; rfl]
attribute [local irreducible] attempt
theorem image_block (r : Proof.Row) (A : p18.Public) : Program.Image φ (Block.map φ) (block r A) (block r A) := by
  unfold block
  exact image_bind (image_entering φ) fun e => image_bind (image_nonces φ A) fun x =>
    image_bind (image_each fun i => image_trying h r rfl rfl) fun _ => image_pure rfl
end

/-! ## The length of the tape -/
section
variable [AddCommGroup S] [Module Fp S]
attribute [local irreducible] signs MoulinUnaided.Box.bits Num.less num candidate pairing tied Num.hot untied covering each mul loading Takes
theorem takes_nonces (A : p18.Public) : (nonces A : Program S _).Takes 12588930 :=
  Takes.mono (takes_bind (takes_signs _) fun _ => takes_bind (takes_signs _) fun _ => takes_bind (takes_signs _) fun _ =>
    takes_bind (takes_mul _ _) fun _ => takes_mul _ _) (by simp only [Fintype.card_prod, Fintype.card_fin]; norm_num)
variable [One S]
theorem takes_noise : (noise : Program S _).Takes 3123 :=
  Takes.mono (takes_bind (takes_each fun _ => takes_num _) fun _ => takes_bind (takes_bits _) fun _ =>
    takes_bind (takes_each fun _ => takes_less _ _) fun _ => takes_pure _) (by simp)
attribute [local irreducible] noise nonces
theorem takes_trying (r : Proof.Row) (m : KeyVec S) (x : Both S) : (attempt r m x).Takes 26896 := by
  unfold attempt
  refine Takes.mono (takes_bind takes_noise fun _ => takes_bind takes_candidate fun a => takes_bind (m' := 23333)
    takes_candidate fun b => ?_) (by norm_num)
  rcases a.or b with _ | c
  · exact (takes_pure _).mono (Nat.zero_le _)
  exact Takes.mono (takes_bind (takes_pairing _ _ _ _) fun _ => takes_bind (takes_tied _) fun _ =>
    takes_bind (takes_hot c) fun _ => takes_bind (takes_tied _) fun _ => takes_bind (takes_untied _ _) fun _ =>
    takes_bind takes_covering fun _ => takes_pure _) (by simp)
attribute [local irreducible] attempt
theorem takes_block (r : Proof.Row) (A : p18.Public) : (block r A : Program S _).Takes (2 ^ 25) := by
  unfold block
  exact Takes.mono (takes_bind takes_entering fun e => takes_bind (takes_nonces A) fun x =>
    takes_bind (takes_each fun _ => takes_trying _ _ _) fun _ => takes_pure _) (by norm_num)
end

/-! ## The nonces on plain values -/
theorem even_weights (l : p18.Line) : Even (22 + ∑ k : Fin 97 with 4 ≤ k.val, p18.weight l k) := by
  unfold Profile.weight
  dsimp only
  split_ifs <;> decide +kernel
theorem half_cast {x : ℤ} (h : Even x) : ((x / 2 : ℤ) : Fp) = (2 : Fp)⁻¹ * x := by
  obtain ⟨y, rfl⟩ := h
  rw [← two_mul, Int.mul_ediv_cancel_left _ two_ne_zero, Int.cast_mul, Int.cast_ofNat, inv_mul_cancel_left₀ two_ne]
/-- The product of the two sums is the value of the line. -/
theorem entry_eq (A : p18.Public) (s : p18.Secret) {pt : p18.Point → Fp} {own : Fin 2 × p18.Line → Fp}
    (h : ∀ p, pt p = Moulin.sign (s.1 p)) (l) (h0 : own (0, l) = Moulin.sign (s.2.1 l)) (h1 : own (1, l) = Moulin.sign (s.2.2.1 l)) :
    short A pt own l * long A pt own l = (Profile.value A s l : ℤ) := by
  have e1 := MoulinTracked.Proof.Game.even_signs (univ.filter fun k : Fin 97 => k.val < 4) (fun _ => 1) (A l) (fun k => s.1 (p18.point l k))
    40 (s.2.1 l) (by decide +kernel)
  have e2 := MoulinTracked.Proof.Game.even_signs _ (fun k : Fin 97 => p18.weight l k) (A l) (fun k => s.1 (p18.point l k)) 22 (s.2.2.1 l)
    (even_weights l)
  simp only [one_mul] at e1
  have four : (4 : Fp)⁻¹ = (2 : Fp)⁻¹ * (2 : Fp)⁻¹ := by rw [← mul_inv]; norm_num
  unfold Profile.value
  rw [Int.cast_mul, half_cast (by exact e1), half_cast (by exact e2)]
  simp only [short, long, read, h, h0, h1, smul_eq_mul, four, Profile.read, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat]
  ring
/-- The secret signs, from those that the program draws and the 192 last signs that no coordinate reads. -/
def secretOf : ((p18.Point → Bool) × (Fin 2 × p18.Line → Bool) × (Coord → Bool)) × (Fin 192 → Bool) ≃ p18.Secret where
  toFun x := (x.1.1, fun l => x.1.2.1 (0, l), fun l => x.1.2.1 (1, l), fun l : Fin 670400 =>
    if h : l.val < 670208 then x.1.2.2 ⟨l, h⟩ else x.2 ⟨l - 670208, by omega⟩)
  invFun s := ((s.1, fun y => if y.1 = 0 then s.2.1 y.2 else s.2.2.1 y.2, fun v => s.2.2.2 (⟨v, by omega⟩ : Fin 670400)),
    fun v => s.2.2.2 (⟨670208 + v, by omega⟩ : Fin 670400))
  left_inv x := Prod.ext (Prod.ext rfl (Prod.ext (funext fun ⟨e, l⟩ => by fin_cases e <;> rfl) (funext fun v => dif_pos v.2)))
    (funext fun v => (dif_neg (by simp)).trans (congrArg x.2 (Fin.ext (Nat.add_sub_cancel_left ..))))
  right_inv s := Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun l : Fin 670400 => by
    dsimp only
    split_ifs with h
    exacts [rfl, congrArg s.2.2.2 (Fin.ext (show 670208 + (l.val - 670208) = l by omega))])))
/-- The coordinates that a block keeps. -/
def coordinates (A : p18.Public) (s : p18.Secret) (v : Coord) : ℤ := Profile.mixed A s (v.castLE (by decide))
theorem slice_coordinates (A s i) : slice (coordinates A s) i = Profile.nonce A s i := rfl
attribute [local irreducible] short long Profile.value Profile.mixer in
theorem total_nonces (A : p18.Public) (view : ℕ → Fp) (w : ℕ) : ∃ N w', ∀ F,
    (nonces A).total view w F = N * ∑' s : p18.Secret, F (fun v => (coordinates A s v : Fp)) w' := by
  obtain ⟨N1, w1, h1⟩ := total_signs p18.Point view w
  obtain ⟨N2, w2, h2⟩ := total_signs (Fin 2 × p18.Line) view w1
  obtain ⟨N3, w3, h3⟩ := total_signs Coord view w2
  obtain ⟨M, hM⟩ := tsum_void (Fin 192 → Bool)
  refine ⟨N1 * (N2 * (N3 * M)), w3, fun F => ?_⟩
  rw [← secretOf.tsum_eq, tsum_pair, tsum_pair]
  simp only [nonces, total_bind, h1, h2, h3, total_mul, ENNReal.tsum_mul_left, mul_assoc]
  refine congrArg _ (congrArg _ (congrArg _ ?_))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun pt => ?_
  rw [tsum_pair, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun own => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun out => (hM _).trans (congrArg _ (tsum_congr fun z => congrFun (congrArg F (funext fun v => ?_)) w3))
  rw [coordinates, Profile.mixed, Int.cast_mul, Int.cast_sum, Pi.mul_apply, mixed]
  refine congrArg₂ _ (congrArg (fun b => (Moulin.sign b : Fp)) (show out v = (if h : v.val < 670208 then out ⟨v, h⟩ else z ⟨v - 670208, by omega⟩) by rw [dif_pos v.2])) (sum_congr rfl fun l _ => ?_)
  rw [Int.cast_mul, smul_eq_mul, Pi.mul_apply]
  exact congrArg _ (entry_eq A (secretOf ((pt, own, out), z)) (fun _ => rfl) l rfl rfl)

/-! ## The noise, an attempt and the block on plain values -/
theorem threshold_lt : ∀ k, lines18.threshold k < 4 ^ 23 := by decide
theorem total_noise (view : ℕ → Fp) (w : ℕ) : ∃ N w', ∀ F,
    noise.total view w F = N * ∑' u : Moulin.Coin, F (MoulinTracked.Signer.noise (K := lines18) u : Fp) w' := by
  obtain ⟨-, N, w1, h1⟩ := total_each (view := view) (A := Unit) (T := Unit) (X := Fin (2 ^ 46)) 12 (fun _ _ => num 23)
    (fun _ _ _ n => .of 23 n) (fun _ w => (total_num 23 view w).elim fun N h => h.elim fun w' h => ⟨(), N, w', fun _ => h⟩) w
  obtain ⟨N', w2, h2⟩ := total_bits (Fin 124) view w1
  refine ⟨N * N', w2, fun F => ?_⟩
  simp only [noise, total_bind, h1 (), h2, ENNReal.tsum_mul_left, total_pure, mul_assoc, tsum_pair]
  refine congrArg _ (congrArg _ (tsum_congr fun U => tsum_congr fun nb => ?_))
  rw [total_each_plain 13 _ (fun k => if (U (.ofNat 12 (min k.val 11))).val < lines18.threshold k then 1 else 0) fun k w F =>
    total_less (by norm_num) (U _).2 (threshold_lt k) F]
  refine congrFun (congrArg F ?_) w2
  rw [noise_weights fun i k => if (U i).val < lines18.threshold k then 1 else 0]
  unfold MoulinTracked.Signer.noise
  push_cast
  rfl
attribute [local irreducible] MoulinTracked.Signer.noise
theorem total_trying (r : Proof.Row) (view : ℕ → Fp) (w : ℕ) : ∃ (t : Option (Attempt Fp)) (N : ℝ≥0∞) (w' : ℕ),
    ∀ m x F, (attempt r m (Proof.modP x)).total view w F = N * ∑' z : (Moulin.Coin × Fp) × TryFree,
      F (t.map fun y => (y.map fun _ => 0).plus r m x (MoulinTracked.Signer.noise (K := lines18) z.1.1) z.1.2 z.2.1 z.2.2) w' := by
  obtain ⟨N1, w1, h1⟩ := total_noise view w
  obtain ⟨g2, N2, w2, h2⟩ := total_candidate view w1
  obtain ⟨g3, N3, w3, h3⟩ := total_candidate view w2
  obtain ⟨t4, w4, h4⟩ := total_tied_one TestMask view w3
  obtain ⟨t5, w5, h5⟩ := total_tied_one (Fin 120) view w4
  obtain ⟨t6, w6, h6⟩ := total_covering view w5
  by_cases hg : g2 = true ∨ g3 = true
  · refine ⟨some ⟨.blank t4, .blank t5, fun _ => .blank 0, fun i => .blank (t6 i)⟩, N1 * (N2 * (N3 * ENat.card Fp)), w6,
      fun m x F => ?_⟩
    rw [tsum_pair, tsum_pair]
    cases g2
    · obtain rfl : g3 = true := hg.resolve_left (by simp)
      simp only [attempt, total_bind, h1, h2, h3, Bool.false_eq_true, if_true, if_false, Option.none_or, total_pairing, h4,
        total_hot, h5, total_untied, h6, total_pure, val_of_val, ENNReal.tsum_const, ENNReal.tsum_mul_left, mul_assoc]
      rw [mul_left_comm N3]
      exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (tsum_congr fun u => tsum_congr fun gr => tsum_tryFree _))))
    · simp only [attempt, total_bind, h1, h2, h3, if_true, Option.some_or, total_pairing, h4,
        total_hot, h5, total_untied, h6, total_pure, val_of_val, ENNReal.tsum_const, ENNReal.tsum_mul_left, mul_assoc]
      exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (tsum_congr fun u => tsum_congr fun gr => tsum_tryFree _))))
  · obtain ⟨M, hM⟩ := tsum_void ((Moulin.Coin × Fp) × TryFree)
    obtain ⟨rfl, rfl⟩ : g2 = false ∧ g3 = false := by simpa using hg
    refine ⟨none, N1 * (ENat.card Moulin.Coin * (N2 * (ENat.card Fp * (N3 * (ENat.card Fp * M))))), w3, fun m x F => ?_⟩
    simp only [attempt, total_bind, h1, h2, h3, Bool.false_eq_true, if_false, Option.none_or, total_pure, Option.map_none,
      mul_assoc, ← hM]
    simp only [ENNReal.tsum_const]
attribute [local irreducible] attempt nonces loading each in
theorem total_block (r : Proof.Row) (A : p18.Public) (view : ℕ → Fp) (w : ℕ) : ∃ (t : Block Fp) (N : ℝ≥0∞) (w' : ℕ), ∀ F,
    (block r A).total view w F = N * ∑' d : Free, F ((t.map fun _ => 0).plus r A d) w' := by
  obtain ⟨t, w1, h1⟩ := total_entering view w
  obtain ⟨N, w2, h2⟩ := total_nonces A view w1
  obtain ⟨t', N', w3, h3⟩ := total_each (view := view) (A := KeyVec Fp × (Coord → ℤ)) 238
    (fun p i => attempt r p.1 (Proof.modP (slice p.2 i))) _
    (fun i w => (total_trying r view w).imp fun t h => h.imp fun N h => h.imp fun w' h p => h p.1 (slice p.2 i)) w2
  refine ⟨⟨.blank t, t'⟩, N * N', w3, fun F => ?_⟩
  simp only [block, total_bind, h1, h2, total_pure]
  rw [tsum_pair, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [tsum_pair, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun α => ?_
  rw [mul_assoc, tsum_pair (X := p18.Secret), ← ENNReal.tsum_mul_left (a := N')]
  refine congrArg _ (tsum_congr fun s => (h3 (((Loading.blank t).plus k α).k.v, coordinates A s) _).trans (congrArg _ (tsum_congr fun n => ?_)))
  refine congrFun (congrArg F ?_) w3
  rw [Block.plus, show ((Loading.blank t).plus k α).k = k from zero_add k]
  refine congrArg₂ Block.mk rfl (funext fun i => ?_)
  simp only [Block.map, slice_coordinates]
  cases t' i <;> rfl

/-! ## The new draw -/
theorem Block.map_map (f : S → S') (g : S' → S'') (b : Block S) : (b.map f).map g = b.map (g ∘ f) :=
  congrArg (Block.mk _) (funext fun _ => Option.map_map ..)
variable {r : Proof.Row} {A : p18.Public} {P : Finset (Party G)} {h : Party G} {x : Long G} {o : Block (Sh G)}
theorem block_law (hP : h ∈ P) (ho : x.out (block r A) = some o) (hx : x.True P (block r A)) (Ψ : Block (Sh G) → δ) (out : Block Fp → δ)
    (hΨ : ∀ o', o'.map (blind h) = o.map (blind h) → Ψ o' = out (o'.map (value P))) (μ : PMF δ) (N : ℝ≥0∞)
    (hT : ∀ F, (block r A).total x.view 0 (fun a _ =>
      if a.map (fun _ => (0 : Fp)) = o.map (fun _ => 0) then F (out a) else 0) = N * avg μ F) :
    (x.again P h (block r A) o).map Ψ = μ := by
  refine Long.redraw_law hP (image_block (value_one P) r A) (image_block (blind_one h) r A)
    (image_block (φ := (0 : Fp →ₗ[Fp] Unit)) rfl r A) (takes_block r A) ho hx _ (fun x' o' _ e => ?_) Ψ out
    (fun o' e _ => hΨ o' e) hT
  have := congrArg (Block.map fun _ => (0 : Fp)) e
  rw [Block.map_map, Block.map_map] at this
  rw [Block.map_map]
  exact (and_iff_left this).symm
def Block.merge (y z : Block Fp) : Block Fp :=
  ⟨⟨y.entry.k + z.entry.k, fun b => (y.entry.key b).merge (z.entry.key b)⟩,
    fun i => (y.attempts i).map fun a => a.merge ((z.attempts i).getD a)⟩
theorem Block.merge_map (o : Block S) (f g : S → Fp) : (o.map f).merge (o.map g) = o.map (f + g) := by
  refine congrArg (Block.mk _) (funext fun i => ?_)
  simp only [Block.map]
  cases o.attempts i <;> rfl
theorem Block.merge_plus (z : Block Fp) (r : Proof.Row) (A) (d : Free) : z.merge ((z.map fun _ => 0).plus r A d) = z.plus r A d := by
  refine congrArg₂ Block.mk (congrArg₂ Loading.mk (congrArg (z.entry.k + ·) (zero_add d.1))
    (funext fun b => Row.merge_plus ..)) (funext fun i => ?_)
  simp only [Block.plus, Block.map]
  cases z.attempts i
  · rfl
  · exact congrArg some (Attempt.merge_plus ..)
theorem Block.plus_zero (z : Block Fp) (r : Proof.Row) (A) (d : Free) :
    (z.plus r A d).map (fun _ => (0 : Fp)) = z.map fun _ => 0 := by
  have zero (k : Auth Fp) : (fun _ => (0 : Fp)) ∘ k = 0 := rfl
  refine congrArg₂ Block.mk (congrArg₂ Loading.mk ((zero _).trans (zero _).symm) (funext fun b => Row.plus_zero ..))
    (funext fun i => ?_)
  simp only [Block.plus]
  cases z.attempts i
  · rfl
  · refine congrArg some ?_
    rw [Attempt.map, Attempt.map]
    exact congr (congr (congrArg₂ Attempt.mk (Row.plus_zero ..) (Row.plus_zero ..)) (funext fun _ => Row.plus_zero ..))
      (funext fun _ => Row.plus_zero ..)
theorem blockValues (hP : h ∈ P) (ho : x.out (block r A) = some o) (hx : x.True P (block r A)) :
    (x.again P h (block r A) o).map (·.map (value P)) = (unif Free).map fun d => (o.map fun _ => (0 : Fp)).plus r A d := by
  obtain ⟨t, N, w, ht⟩ := total_block r A x.view 0
  refine block_law hP ho hx _ id (fun _ _ => rfl) _
    (if (t.map fun _ => (0 : Fp)) = o.map fun _ => 0 then N * Fintype.card Free else 0) fun F => ?_
  have twice : (t.map fun _ => (0 : Fp)).map (fun _ => (0 : Fp)) = t.map fun _ => 0 := Block.map_map ..
  simp only [ht, Block.plus_zero, twice]
  split_ifs with e
  · simp only [e, id]
    rw [tsum_eq_avg, mean_map, mul_assoc]
  · rw [tsum_zero, mul_zero, zero_mul]
theorem blockGives : BlockGives := by
  intro G r A P h x o hP ho hx
  obtain ⟨t, N, w, ht⟩ := total_block r A x.view 0
  have blind_map {o' : Block (Sh G)} (e : o'.map (blind h) = o.map (blind h)) {φ : Sh G → Fp}
      (hφ : ∀ v, φ (blind h v) = φ v) : o'.map φ = o.map φ := by
    rw [← (funext hφ : φ ∘ blind h = φ), ← Block.map_map, e, Block.map_map]
  refine block_law hP ho hx _ (fun a j => if j = h then (o.map (stand P h)).merge a else o.map (share P j))
    (fun o' e => funext fun j => ?_) _
    (if (t.map fun _ => (0 : Fp)) = o.map fun _ => 0 then N * Fintype.card Free else 0) fun F => ?_
  · split_ifs with hj
    · rw [hj, ← blind_map e (stand_blind hP), Block.merge_map]
      exact congrArg o'.map (funext (share_eq P h))
    · exact blind_map e (share_blind P hj)
  · have twice : (t.map fun _ => (0 : Fp)).map (fun _ => (0 : Fp)) = t.map fun _ => 0 := Block.map_map ..
    simp only [ht, Block.plus_zero, twice]
    split_ifs with e
    · have e' : (t.map fun _ => (0 : Fp)) = (o.map (stand P h)).map fun _ => 0 :=
        e.trans (Block.map_map (stand P h) (fun _ => 0) o).symm
      simp only [e', Block.merge_plus]
      rw [tsum_eq_avg, mean_map, mul_assoc]
    · rw [tsum_zero, mul_zero, zero_mul]
end Block.Joined.Box
