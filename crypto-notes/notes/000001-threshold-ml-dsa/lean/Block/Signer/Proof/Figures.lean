import Block.Signer.Proof.Late.Top
import Block.Signer.Proof.Late.Cheap
import MoulinTracked.Signer.Proof.Figures
import Moulin.IdealSigner.Proof.Released.Top
/-! # The claims, and the figures -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Real LowBits
open MoulinTracked.Signer (Loss bound under_of bound_figure bound_mono)
open IdealSigner.Released (few_calls)
set_option exponentiation.threshold 6000

theorem holds_of {D : KeySet} {N : ℕ} {l : Caps → Loss}
    (h : ∀ R C, 238 * C.blocks D ≤ N → C.attempts ≤ 2 ^ 60 → @Covered ⟨D, R, C⟩ (l C)) : Holds D N l := fun F R C α hb ha h1 h2 => by
  letI S : Setting := ⟨D, R, C⟩
  have go (A v M) (hv : Gains.Bounds v Call.isOracle A) (hs : Sends Call.isOracle A M)
      (small : ∀ k ≤ 34 * C.attempts + 6 + 34 * (M + 2), Chain.Small v k C.attempts) (pos : 0 ≤ v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)) :
      Secure F D R C A (l C) α v M := by
    cases F
    exacts [secure_signing (h R C hb ha) h1 h2 A v M hv hs (small _ le_self_add) pos, Late.secure_late (h R C hb ha) h1 h2 A v M hv hs small pos]
  exact ⟨fun A n M hn hs q => go A _ M ((Hop.meets _ _ _ _ _).1 A n hn) hs (fun _ hk => Chain.small_counted (few_calls ha q hk) ha)
      (by unfold Gains.counted; positivity),
    fun A n d h M hn hs q => go _ _ M ((Hop.meets _ _ _ _ _).2 A n d h hn) hs
      (fun _ hk => Chain.small_quantum (by rw [add_comm _ h, ← add_assoc]; exact few_calls ha q hk) ha) (sq_nonneg _)⟩
theorem bound_holds : Bound := fun _ ρ hρ => holds_of fun R C hb ha => @Covered.mk ⟨_, R, C⟩ _ hb ha ⟨ρ, hρ, rfl, le_rfl, le_rfl⟩
theorem map_of {D : KeySet} (p1 r1 p2 r2 p3 r3 a c T E : ℕ) (x : ℚ) (c1 : 2 ^ 60 ≤ c) (c2 : c ≤ 2 ^ 69) {t : ℝ} (ht : (T : ℝ) / 1000 ≤ t)
    (mem : (⟨a, p1 / 2 ^ r1, p2 / 2 ^ r2, p3 / 2 ^ r3⟩ : Rate) ∈ D.rates)
    (chk : 0 < 238 ∧ 0 < a ∧ c * (p1 / 2 ^ r1 / (238 : ℕ) + p2 / 2 ^ r2 : ℚ) ≤ a * x ∧ 0 ≤ x ∧ x ≤ 1024 ∧
      (1 + x / 1024 + (x / 1024) ^ 2) ^ 1024 ≤ T / 1000 ∧ c * (p3 / 2 ^ r3 / (238 : ℕ) : ℚ) ≤ 1 / 2 ^ E) :
    Holds D c fun _ => ⟨a, t, 1 / 2 ^ E⟩ := holds_of fun R C hb ha =>
  let u := under_of chk hb (ha.trans c1)
  @Covered.mk ⟨_, R, C⟩ _ (hb.trans c2) ha ⟨_, mem, rfl, u.1.trans ht, u.2⟩
theorem maps : Maps := by
  refine ⟨fun D hD => ⟨map_of 197 54 395 65 59 188 1680 _ 1040 130 (40769 / 2 ^ 20) le_rfl (by norm_num) (by norm_num) ?_ (by decide +kernel),
      map_of 45 55 275 67 29 192 672 _ 1216 131 (204694 / 2 ^ 20) (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel)⟩,
    map_of 305 54 459 65 119 187 1424 _ 1071 128 (70957 / 2 ^ 20) le_rfl (by norm_num) (by norm_num) ?_ (by decide +kernel),
    map_of 217 57 185 67 57 192 480 _ 1339 130 (305466 / 2 ^ 20) (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel)⟩
  iterate 2 simp only [List.mem_cons, List.not_mem_nil, or_false] at hD; rcases hD with rfl | rfl <;> simp [KeySet.rates]
  all_goals simp [KeySet.rates]
theorem positive : Positive := fun F D R C A => by
  letI S : Setting := ⟨D, R, C⟩
  have t : (1 / 2 ^ 5000 : ℝ) ≤ 1 / 2 ^ 4000 := by norm_num
  cases F
  exacts [((Hop.chance_nonneg _ _).trans (to_lattices A)).trans (add_le_add le_rfl t),
    ((Hop.chance_nonneg _ _).trans (Late.Second.to_lattices A)).trans (add_le_add le_rfl t)]
theorem toStock_holds : ToStock := fun F D R C A pre S N L h h' => by
  have up (B) : World.rom.nma65 true B ≤ World.rom.euf65 false L (LowBits.reduce .rom pre S N (silent .rom B)) +
      (1 / 2 ^ 200 + cone N + N / 2 ^ 512) :=
    (Common.LowBits.Main.keyOnly .rom true Stock.key L B).trans_le ((Common.LowBits.Main.forStockKeys L h h').1 pre S N _).1
  have a := up (F.solver D R C A lastForgery)
  have b := up (KeyOnly.signWith .rom pre (2 ^ 17) (F.solver D R C A lastKey))
  have c := KeyOnly.recovered_key_forges.1 Stock.key pre (2 ^ 17) (F.solver D R C A lastKey) short_key
  have d := KeyOnly.stock_signer_answers.2 pre
  have e (x y z w : ℝ) : x + z + (y + z + w) = x + y + 2 * z + w := by ring
  exact (add_le_add a (c.trans (add_le_add b d))).trans_eq (e ..)
theorem factor_ge (F : Form) (D : KeySet) : 1 ≤ F.factor D ∧ 2.2 ≤ Form.late.factor D := by
  cases F <;> cases D <;> norm_num [Form.factor, KeySet.most]
theorem price_ge (F : Form) (D : KeySet) {Y : ℝ} (h : 0 ≤ Y) : 0 ≤ F.price D Y := by
  have := mul_nonneg (zero_le_one.trans (factor_ge F D).1) h
  unfold Form.price; cases F <;> dsimp only <;> positivity
theorem atStock : AtStock := fun D ρ hρ F R C α A n d h M pre S N L hb ha h1 h2 hn hs q l l' => by
  have r := @rejects ⟨D, R, C⟩ ρ hρ
  have y0 : 0 ≤ toForgery F D R C A.shadow + (Gains.quantum n d h).search 1 (64 * (M + 2)) (1 / 2 ^ 512) :=
    add_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sq_nonneg _)
  refine ((bound_holds D ρ hρ F R C α hb ha h1 h2).2 A n d h M hn hs q).1.trans (bound_mono (one_le_two.trans r.2.2.2.1)
    (rpow_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans r.1) _) (pow_nonneg (zero_le_one.trans r.2.1) _)) _)
    (mul_nonneg (Nat.cast_nonneg _) r.2.2.1) _ h1 (price_ge F D y0) ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (toStock_holds F D R C _ pre S N L l l') le_rfl)
    (zero_le_one.trans (factor_ge F D).1)) le_rfl
theorem search_le {n d h M : ℕ} (hd : d ≤ n) (q : n + h + 64 * (M + 2) ≤ 2 ^ 180) :
    (Gains.quantum n d h).search 1 (64 * (M + 2)) (1 / 2 ^ 512) ≤ (1 / 2 ^ 166 + 2 * (1 / 2 ^ 76)) ^ 2 := by
  have e1 : √((((64 * (M + 2) : ℕ) : ℝ) + (1 : ℕ) * h) * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 166 := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : (((64 * (M + 2) : ℕ) : ℝ) + (1 : ℕ) * h) ≤ 2 ^ 180 := by
      have : 64 * (M + 2) + 1 * h ≤ 2 ^ 180 := (by omega : _ ≤ n + h + 64 * (M + 2)).trans q
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  have e2 : √(((1 : ℕ) : ℝ) * d * n * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 76 := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : ((1 : ℕ) : ℝ) * d * n ≤ 2 ^ 360 := by
      have : 1 * d * n ≤ 2 ^ 180 * 2 ^ 180 := Nat.mul_le_mul ((by omega : _ ≤ n + h + 64 * (M + 2)).trans q)
        ((by omega : _ ≤ n + h + 64 * (M + 2)).trans q)
      exact_mod_cast this
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
  exact pow_le_pow_left₀ (by positivity) (add_le_add e1 (mul_le_mul_of_nonneg_left e2 zero_le_two)) 2
theorem priced {F : Form} {D : KeySet} {a E Q : ℕ} {c k p Y Z w : ℝ} (hQ : Q ≤ 2 ^ 22) (a1 : 1 ≤ a) (c1 : 1 ≤ c) (hE : E ≤ 131)
    (hk : 1.0175 * (1.0001 * c) ≤ k) (p0 : 0 ≤ p) (p1 : p ≤ 1) (hp : p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) (w1 : w ≤ 1)
    (y0 : 0 ≤ Y + 1 / 2 ^ 4000) (hZ : Y + 1 / 2 ^ 199 + 1 / 2 ^ 4000 ≤ Z + 1 / 2 ^ 4000) (h : w ≤ bound ⟨a, c, 1 / 2 ^ E⟩ Q 4096 (F.price D Y)) :
    w ≤ F.factor D * k * Z ^ p + 1.05 / 2 ^ E := by
  obtain ⟨f1, f2⟩ := factor_ge F D
  have t : 5 * (1 / 2 ^ 4000) ≤ (1 / 2 ^ 250 : ℝ) ∧ (1 / 2 ^ 250 : ℝ) ≤ 1 / 2 ^ 199 / 100 ∧ (1 / 2 ^ 198 : ℝ) = 2 * (1 / 2 ^ 199) := by norm_num
  have u : (0 : ℝ) ≤ 1 / 2 ^ 4000 := by positivity
  have f3 : Form.late.factor D ≤ 4 := by cases D <;> norm_num [Form.factor, KeySet.most]
  have Z0 : 0 ≤ Z := by linarith [t.1, t.2.1]
  have b : 0 ≤ F.price D Y + 1 / 2 ^ 4000 ∧ F.price D Y + 1 / 2 ^ 4000 ≤ F.factor D * Z := by
    unfold Form.price
    cases F <;> dsimp only
    · simp only [Form.factor, one_mul, add_zero]; constructor <;> linarith [t.1, t.2.1]
    · generalize Form.late.factor D = f at *
      generalize (1 / 2 ^ 4000 : ℝ) = x at *; generalize (1 / 2 ^ 250 : ℝ) = y at *; generalize (1 / 2 ^ 198 : ℝ) = z' at *
      generalize (1 / 2 ^ 199 : ℝ) = z at *
      constructor <;> nlinarith [mul_nonneg (zero_le_one.trans f1) y0, mul_le_mul_of_nonneg_left hZ (zero_le_one.trans f1), t.1, t.2.1, t.2.2]
  refine (bound_figure hQ a1 c1 hE hk p0 hp w1 b.1 b.2 h).trans (add_le_add ?_ le_rfl)
  rw [mul_rpow (by linarith) Z0, mul_comm (F.factor D) k, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le f1 p1) (rpow_nonneg Z0 _)) (by linarith)
theorem inNumbers {D : KeySet} {N a E : ℕ} {c k p : ℝ} (H : Holds D N fun _ => ⟨a, c, 1 / 2 ^ E⟩) (a1 : 1 ≤ a) (c1 : 1 ≤ c) (hE : E ≤ 131)
    (hk : 1.0175 * (1.0001 * c) ≤ k) (p0 : 0 ≤ p) (p1 : p ≤ 1) (hp : p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) : InNumbers D N k p E :=
  fun F R C A n d h M hb ha hQ hn hs hd q => by
  obtain ⟨a, b, -⟩ := (H F R C 4096 hb ha (by norm_num) (by norm_num)).2 A n d h M hn hs
    ((by omega : n + h + M ≤ n + h + 64 * (M + 2)).trans (q.trans (by norm_num)))
  have one := Hop.chance_le_one (F.game D R C .mu) A.shadow
  have f0 : 0 ≤ toForgery F D R C A.shadow := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have s := search_le hd q
  have u : ((1 / 2 ^ 166 + 2 * (1 / 2 ^ 76)) ^ 2 + 1 / 2 ^ 199 : ℝ) ≤ 1 / 2 ^ 148 := by norm_num
  exact ⟨priced hQ a1 c1 hE hk p0 p1 hp one (add_nonneg (add_nonneg f0 (sq_nonneg _)) (by positivity)) (add_le_add ((add_assoc ..).trans_le (add_le_add le_rfl ((add_le_add s le_rfl).trans u))) le_rfl) a,
    priced hQ a1 c1 hE hk p0 p1 hp one (positive F D R C _) le_rfl b⟩
theorem two_pow {x : ℝ} {a b : ℕ} (x0 : 0 ≤ x) (hb : b ≠ 0) (h : x ^ b ≤ 2 ^ a) : x ≤ 2 ^ ((a : ℝ) / b) := by
  rw [div_eq_mul_inv, rpow_mul zero_le_two, rpow_natCast, ← pow_rpow_inv_natCast x0 hb]
  exact rpow_le_rpow (pow_nonneg x0 _) h (by positivity)
theorem figure : Figure := by
  refine ⟨fun D hD => ⟨inNumbers (maps.1 D hD).1 ?_ ?_ ?_ ?_ ?_ ?_ ?_, inNumbers (maps.1 D hD).2 ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    ⟨inNumbers maps.2.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_, inNumbers maps.2.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩, ?_, ?_, ?_⟩
  iterate 28 norm_num
  · exact (two_pow (x := 1.0001 / (1 - 0.674)) (a := 81) (b := 50) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by norm_num)
  · exact (two_pow (x := 1.0001 / (1 - 0.608)) (a := 34) (b := 25) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by norm_num)
  · exact (two_pow (x := 1.0001 / (1 - 0.547)) (a := 23) (b := 20) (by norm_num) (by norm_num) (by norm_num)).trans_eq (by norm_num)
theorem messages : Messages := fun F D R C A n M hn hs q => by
  letI S : Setting := ⟨D, R, C⟩
  have hv := (Hop.meets _ _ _ _ _).1 A n hn
  have c : (Gains.counted n).collide 1 (64 * (M + 2)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 153 := by
    have : (((1 : ℕ) : ℝ) * n + (64 * (M + 2) : ℕ)) ≤ 2 ^ 180 := by rw [Nat.cast_one, one_mul]; exact_mod_cast q
    have z : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) * n + (64 * (M + 2) : ℕ) := by positivity
    change (((1 : ℕ) : ℝ) * n + (64 * (M + 2) : ℕ)) * (((1 : ℕ) : ℝ) * n + (64 * (M + 2) : ℕ) - 1) / 2 * (1 / 2 ^ 512) ≤ _
    generalize ((1 : ℕ) : ℝ) * n + (64 * (M + 2) : ℕ) = x at *
    have : x * (x - 1) ≤ 2 ^ 180 * 2 ^ 180 :=
      (mul_le_mul_of_nonneg_left (sub_le_self x zero_le_one) z).trans (mul_self_le_mul_self z this)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right this zero_le_two) (by positivity)).trans (by norm_num)
  cases F
  exacts [(message_le A).trans (add_le_add le_rfl ((clash_le A _ M hv hs).trans c)),
    (Late.Digest.message_le A).trans (add_le_add le_rfl ((Late.Digest.clash_le A _ M hv hs).trans c))]
end BlockSigner
