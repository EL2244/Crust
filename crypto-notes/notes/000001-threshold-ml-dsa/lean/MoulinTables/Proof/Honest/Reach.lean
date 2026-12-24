import MoulinTables.Proof.Honest.Point
import MoulinCores.Proof.Table.Magnitudes
import Common.LowBits.Proof.Chance

/-! # The values of this point lie in the supports of the ideal steps -/
noncomputable section
namespace MoulinTables.Honest
open Common Common.KeyOnly Common.Gauss Function Classical
open Finset hiding image
open MoulinCores (Chal bits byMass restAtZero)
variable {p : Profile}

theorem mem_indep {f : Fin (5 * 256) → PMF ℤ} {g : Fin (6 * 256) → PMF ℤ} {y : Pair} (h1 : ∀ i, y.1 i ∈ (f i).support)
    (h2 : ∀ i, y.2 i ∈ (g i).support) : y ∈ (indep₂ f g).support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨y.1, LowBits.mem_support_each.2 h1, (PMF.mem_support_bind_iff _ _ _).2
    ⟨y.2, LowBits.mem_support_each.2 h2, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩

/-! ## Commit -/
theorem dev_ne (ok : p.Ok) : p.dev.1 ≠ 0 ∧ p.dev.2 ≠ 0 := by
  obtain ⟨-, -, a, b⟩ := ok.widths
  have s1 : 0 ≤ Row.three.smooth₁ := by unfold Row.smooth₁; positivity
  have s2 : 0 ≤ Row.three.smooth₂ := by unfold Row.smooth₂; positivity
  exact ⟨fun e => by rw [e] at a; nlinarith, fun e => by rw [e] at b; nlinarith⟩
theorem honest_member {S C : Finset p.Party} (h : p.f + 1 ≤ #S) (hC : #C ≤ p.f) : ∃ j, j ∈ S ∧ j ∉ C :=
  exists_mem_notMem_of_card_lt_card (by omega)
/-- Each total noise is possible. -/
theorem commit_reaches (ok : p.Ok) {C : Finset p.Party} (hC : #C ≤ p.f) (key : Key) (a : Name) (s : Split p) (V : Vault p) (y : Pair) :
    ((modq y.1 - (V.nonces a).mask, modq y.2 + key.1.2.app (V.nonces a).mask), V) ∈ (Vault.answer key (.commit a C s) V).support := by
  choose g hg using fun i => honest_member (S := p.wide a i) (((ok.panels a).1 i).symm ▸ ok.sizes.2.2.1) hC
  choose g' hg' using fun i => honest_member (S := p.narrow a i) (((ok.panels a).2 i).symm ▸ ok.sizes.2.2.2) hC
  let z (j : p.Party) : Pair := (fun i => if j = g i then y.1 i else 0, fun i => if j = g' i then y.2 i else 0)
  have total : ∑ j, z j = y := Prod.ext (funext fun i => by simp [z, Prod.fst_sum]) (funext fun i => by simp [z, Prod.snd_sum])
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨z, LowBits.mem_support_each.2 fun j => ?_, (PMF.mem_support_pure_iff _ _).2 (by rw [total])⟩
  split_ifs with h
  · refine (PMF.mem_support_pure_iff _ _).2 (Prod.ext (funext fun i => if_neg ?_) (funext fun i => if_neg ?_))
    · rintro rfl; exact (hg i).2 h
    · rintro rfl; exact (hg' i).2 h
  · refine mem_indep (fun i => ?_) fun i => ?_ <;> split_ifs with m
    · exact mem_support_gauss (dev_ne ok).1 _ _
    · exact (PMF.mem_support_pure_iff _ _).2 (if_neg (by rintro rfl; exact m (hg i).1))
    · exact mem_support_gauss (dev_ne ok).2 _ _
    · exact (PMF.mem_support_pure_iff _ _).2 (if_neg (by rintro rfl; exact m (hg' i).1))
/-- Beside each noise of the corrupt parties, the sums of the point are possible. -/
theorem commit_quiet (ok : p.Ok) {C : Finset p.Party} (hC : #C ≤ p.f) (key : Key) (a : Name) (s : Split p) (V : Vault p) (help : Pair) :
    ∃ e : Sums, (e, V) ∈ (Vault.answer key (.commit a C s) V).support ∧ e + (modq help.1, modq help.2) = quiet key.1.2 (V.nonces a).mask :=
  ⟨_, commit_reaches ok hC key a s V (centred (-offset 0) - help.1, -help.2), by
    simp only [quiet, modq_sub, modq_neg, modq_centred, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> abel⟩

/-! ## The nonce zero -/
theorem sizes_lt {n : ℕ} {s : ℝ} (hs : s ≠ 0) : ∑ m : Fin (n + 1) with m ≠ 0, 2 * (gauss s 0 (m.val : ℤ)).toReal < 1 := by
  have e (m : ℤ) : gauss s 0 (-m) = gauss s 0 m := by simpa using gauss_neg hs 0 m
  let S : Finset (Fin (n + 1)) := {m | m ≠ 0}
  have pos (m) (h : m ∈ S) : (0 : ℤ) < (m.val : ℤ) := by
    have : m.val ≠ 0 := fun x => (mem_filter.1 h).2 (Fin.ext x)
    omega
  have i1 : Injective fun m : Fin (n + 1) => (m.val : ℤ) := fun a b h => Fin.ext (by simpa using h)
  have i2 : Injective fun m : Fin (n + 1) => -(m.val : ℤ) := fun a b h => Fin.ext (by simpa using h)
  have le := ENNReal.sum_le_tsum (f := gauss s 0) (insert 0 (S.map ⟨_, i1⟩ ∪ S.map ⟨_, i2⟩))
  rw [PMF.tsum_coe, sum_insert (by
      simp only [mem_union, mem_map, Embedding.coeFn_mk, not_or, not_exists, not_and]
      exact ⟨fun m h => (pos m h).ne', fun m h => by have := pos m h; omega⟩),
    sum_union (disjoint_left.2 fun x a b => by
      obtain ⟨m, hm, rfl⟩ := mem_map.1 a; obtain ⟨m', hm', e⟩ := mem_map.1 b
      have := pos m hm; have := pos m' hm'; simp only [Embedding.coeFn_mk] at e; omega), sum_map, sum_map] at le
  simp only [Embedding.coeFn_mk, e] at le
  have fin (x) : gauss s 0 x ≠ ⊤ := PMF.apply_ne_top _ _
  have := ENNReal.toReal_mono ENNReal.one_ne_top le
  rw [ENNReal.toReal_add (fin _) (by simp [fin]), ENNReal.toReal_add (by simp [fin]) (by simp [fin]), ENNReal.toReal_sum (by simp [fin])] at this
  have z := ENNReal.toReal_pos (gauss_pos hs 0 0).ne' (fin 0)
  rw [← mul_sum]; simp only [ENNReal.toReal_one] at this; linarith
theorem zero_signed {n b : ℕ} {s : ℝ} (hs : s ≠ 0) {w : Fin (n + 1) → ℕ} (h : ∀ m, w m ≤ ⌊2 ^ b * (2 * (gauss s 0 (m.val : ℤ)).toReal)⌋₊) :
    0 ∈ (Row.signed (restAtZero b w)).support := by
  have lt : ∑ m with m ≠ 0, w m < 2 ^ b := by
    have : ((∑ m with m ≠ 0, w m : ℕ) : ℝ) < 2 ^ b := by
      push_cast
      refine lt_of_le_of_lt (sum_le_sum fun m _ => (Nat.cast_le.2 (h m)).trans (Nat.floor_le (by positivity))) ?_
      rw [← mul_sum]; exact mul_lt_of_lt_one_right (by positivity) (sizes_lt hs)
    exact_mod_cast this
  have z : restAtZero b w 0 ≠ 0 := by rw [restAtZero, if_pos rfl]; omega
  have t : ∑ j, restAtZero b w j ≠ 0 := fun e => z (sum_eq_zero_iff.1 e 0 (mem_univ _))
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨0, ?_, (PMF.mem_support_bind_iff _ _ _).2 ⟨false, PMF.mem_support_uniformOfFintype _, by simp [pure]⟩⟩
  rw [PMF.mem_support_iff, MoulinCores.byMass_apply _ t]
  exact ENNReal.div_ne_zero.2 ⟨by simpa using z, by simp⟩
theorem zero_table : 0 ∈ Row.three.table.support :=
  mem_indep (fun _ => zero_signed (s := √Row.three.v₁) (by simp [Row.v₁, Row.v₂]) fun _ => le_rfl)
    fun _ => zero_signed (s := √Row.three.v₂) (by simp [Row.v₂]) fun _ => Nat.sub_le ..
/-- The nonce zero, with zero masks and the true reply. -/
def calm (key : Key) (known : Fin p.seeds → Fin 256 → Short) : Nonce p.seeds :=
  ⟨⟨known, (fun i => (product 0 key.2 i : Short)) - ∑ U, known U - 0⟩, 0, 0, 0⟩
theorem nonce_reaches (key : Key) (a : Name) (known : Fin p.seeds → Fin 256 → Short) (V : Vault p) :
    ((calm key known).reply, { V with nonces := update V.nonces a (calm key known) }) ∈ (Vault.answer key (.nonce a known) V).support :=
  (PMF.mem_support_bind_iff _ _ _).2 ⟨0, zero_table, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_bind_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩⟩

/-! ## A kit that passes, and one that refuses -/
theorem level_mem : 0.5 ≤ Row.three.level ∧ Row.three.level ≤ 0.55 := by
  have a : 1.63 ≤ √Row.three.v₁ := Real.le_sqrt_of_sq_le (by norm_num [Row.v₁, Row.v₂])
  have b : √Row.three.v₁ ≤ 1.64 := Real.sqrt_le_iff.2 (by norm_num [Row.v₁, Row.v₂])
  have c : Row.three.step₁ = 516 * 8380417 / 2 ^ 17 := by norm_num [Row.step₁, Row.k₁, Row.k₂, Row.n, q]
  simp only [Row.level, c]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> nlinarith
theorem circle_mem : 1.48 ≤ Row.three.circle ∧ Row.three.circle ≤ 1.5 := by
  norm_num [Row.circle, Row.step₁, Row.k₁, Row.k₂, Row.n, Row.v₁, Row.v₂, q]
theorem margin_le {m : ℕ} (h : m + 1 ≤ mostSeeds) : margin m ≤ 0.02 := by
  obtain ⟨c0, c1⟩ := circle_mem
  have hm : (m : ℝ) + 1 ≤ 5200300 := by exact_mod_cast h
  have s : √((m : ℝ) + 1) ≤ 2300 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have t : 25 * ((m : ℝ) + 2) / prime ≤ 0.001 := by
    rw [div_le_iff₀ (by norm_num [prime, q])]; norm_num [prime, q]; linarith
  have u : lead m ≤ Row.three.level / Row.three.circle + 0.01 := by
    rw [lead, div_le_iff₀ (by positivity)]
    refine (Int.ceil_lt_add_one _).le.trans ?_
    nlinarith
  have := mul_le_mul_of_nonneg_left u (show 0 ≤ Row.three.circle by linarith)
  rw [mul_add, mul_div_cancel₀ _ (by linarith)] at this
  rw [margin]; linarith
theorem zero_ratio {ν : Pair} (h : ShortShift ν) : -0.01 ≤ logRatio .three ν 0 ∧ logRatio .three ν 0 ≤ 0 := by
  have a0 : (0 : ℝ) ≤ (∑ i, ν.1 i ^ 2 : ℤ) := Int.cast_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
  have b0 : (0 : ℝ) ≤ (∑ i, ν.2 i ^ 2 : ℤ) := Int.cast_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
  have c : ((∑ i, ν.1 i ^ 2 : ℤ) : ℝ) + 12 * (∑ i, ν.2 i ^ 2 : ℤ) ≤ 3140 ^ 2 := by exact_mod_cast h.1
  simp only [logRatio, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul, sum_const_zero, Int.cast_zero, mul_zero, zero_add]
  generalize ((∑ i, ν.1 i ^ 2 : ℤ) : ℝ) = a at *
  generalize ((∑ i, ν.2 i ^ 2 : ℤ) : ℝ) = b at *
  norm_num [Row.step₁, Row.step₂, Row.k₁, Row.k₂, Row.n, Row.v₁, Row.v₂, q] at *
  constructor <;> linarith

/-- At a nonce zero with a true reply and a fit challenge, a new kit may pass and may refuse. -/
theorem kit_reaches (hv : Verdict) (hk : KnownErrors) (ok : p.Ok) (key : Key) {c : Chal} (hc : Fit c) (hs : ShortShift (shift c key.2))
    (n : Nonce p.seeds) (hx : n.x = 0) (hn : n.reply = (fun i => (product n.x key.2 i : Short)) - ∑ U, n.known U - n.hidden)
    (κ : Name) (known : Fin p.seeds → Fp) (V : Vault p) (pass : Prop) : ∃ (e : (Fin p.seeds → Fp) × Dial) (k : Kit p.seeds),
      (e, { V with kits := update V.kits κ k }) ∈ (Vault.answer key (.kit κ known) V).support ∧
      (k.Passes .three (index p.seeds (statistic key.2 n c + k.mask)) ↔ pass) := by
  have b (x : ℝ) (h : 0 < x) : 0 < bits x ∧ bits x < 1 := ⟨Real.rpow_pos_of_pos two_pos _, Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)⟩
  have small (x : ℝ) (h : 7 ≤ x) : bits x ≤ 0.01 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (show -x ≤ -7 by linarith)).trans (by rw [Real.rpow_neg two_pos.le]; norm_num)
  obtain ⟨υ, hυ⟩ : ∃ υ : Fin p.seeds → Fp, Face.Small ⟨fun U => (known U, υ U), 0⟩ := by
    by_contra h
    have := (hk p.seeds).1 known 0
    rw [(PMF.toOuterMeasure_apply_eq_one_iff _ {υ : Fin p.seeds → Fp | ¬ Face.Small ⟨fun U => (known U, υ U), 0⟩}).2 fun υ _ e => h ⟨υ, e⟩,
      ENNReal.one_le_ofReal] at this
    linarith [(b 340 (by norm_num)).2]
  obtain ⟨⟨-, top⟩, rest⟩ := hv p.seeds key.2 c n _ 0 ok.sizes.2.1 hc hs hυ hn
  obtain ⟨l0, l1⟩ := level_mem; obtain ⟨c0, c1⟩ := circle_mem; obtain ⟨θ0, θ1⟩ := zero_ratio hs
  have mg := margin_le (m := p.seeds) ok.sizes.2.1
  rw [hx] at rest
  obtain ⟨up, lo, -⟩ := rest (by
    have := small 14 (by norm_num)
    simp only [Row.farEnd, widest, Row.top, Row.cells, Row.k₀]; norm_num; linarith)
  replace lo := lo (by linarith [small 15 (by norm_num)])
  set μ : PMF (Fp × ℕ × ℕ) := (do pure (← unif Fp, ← Row.three.coin)) with hμ
  set G : Set (Fp × ℕ × ℕ) := {y | (Kit.mk ⟨fun U => (known U, υ U), 0⟩ (0, y.1) y.2).Passes .three
    (index p.seeds (statistic key.2 n c + (Kit.mk ⟨fun U => (known U, υ U), 0⟩ (0, 0) 0).mask))} with hG
  obtain ⟨y, hy, e⟩ : ∃ y ∈ μ.support, (y ∈ G ↔ pass) := by
    by_contra none
    by_cases h : pass
    · rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun y a g => none ⟨y, a, iff_of_true g h⟩)] at lo
      exact absurd lo (not_le.2 (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (sub_pos.2 (b _ (by norm_num [Row.testBits])).2)))
    · rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun y a => by_contra fun g => none ⟨y, a, iff_of_false g h⟩] at up
      have e1 : Real.exp (-Row.three.level) ≤ 0.7 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.add_one_le_exp Row.three.level]
      have e2 := Real.exp_le_one_iff.2 θ1
      have e3 := small Row.three.testBits (by norm_num [Row.testBits])
      have e4 := mul_le_mul (mul_le_mul (top.trans e1) e2 (Real.exp_pos _).le (by norm_num)) (add_le_add_right e3 1)
        (by linarith [(b Row.three.testBits (by norm_num [Row.testBits])).1]) (by norm_num)
      simp only [ENNReal.toReal_one] at up; linarith
  obtain ⟨h, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain ⟨E, hE, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
  refine ⟨(υ, 0), ⟨⟨fun U => (known U, υ U), 0⟩, (0, h), E⟩, ?_, e⟩
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨υ, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff _ _ _).2
    ⟨(0, h), PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff _ _ _).2 ⟨E, hE, (PMF.mem_support_bind_iff _ _ _).2
      ⟨E.1 + scaledSum (fun U => (known U, υ U)) (0, h), PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff _ _).2 ?_⟩⟩⟩⟩
  rw [add_sub_cancel_left, sub_self]

end MoulinTables.Honest
