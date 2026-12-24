import SeedEngine.Specified.Proof.StringsFits
/-! # Witnesses and controls for values from strings of bytes -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Finset Function Classical Common Proof Proof.Strings
open scoped ENNReal

/-- One part of `L` bytes with the rules `ds`. -/
def onePart (L : ℕ) (ds : List Rule) : Course (Fin L → Fin 256) where
  parts := 1
  length _ := L
  cut := (Equiv.funUnique (Fin 1) _).symm
  rules _ := ds

theorem onePart_short {L ds} {t : Fin L → Fin 256} : (onePart L ds).Short t ↔ readOn L ds (List.ofFn t) = none :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩

theorem belowQ_ok : Rule.belowQ.Ok := (stringFigures.1 _ (by simp)).1

/-- The reader of 256 values modulo `q` from `L` bytes. -/
abbrev polynomial (L : ℕ) := onePart L (.replicate 256 .belowQ)

/-- The values that it gives. -/
def coefficients (L : ℕ) (v : Fin (polynomial L).parts → List ℕ) : Fin 256 → ZMod q := fun i => ((v (0 : Fin 1)).getD i 0 : ℕ)

theorem under_replicate {d : Rule} : ∀ {n : ℕ} {v : List ℕ}, Under (.replicate n d) v ↔ v.length = n ∧ ∀ x ∈ v, x < d.m
  | 0, v => by cases v <;> simp
  | n + 1, [] => by simp [List.replicate_succ]
  | n + 1, x :: v => by simp [List.replicate_succ, under_replicate (n := n) (v := v), and_left_comm]

theorem polynomial_fits (L : ℕ) : (polynomial L).Fits (coefficients L) := by
  have al {v : Fin 1 → List ℕ} : (polynomial L).Allowed v ↔ (v 0).length = 256 ∧ ∀ x ∈ v 0, x < q :=
    Fin.forall_fin_one.trans (under_replicate (d := .belowQ))
  refine fits_of_bijOn ⟨fun _ d hd => List.eq_of_mem_replicate hd ▸ belowQ_ok, fun _ _ => trivial, fun v hv v' hv' h => ?_, fun x _ => ?_⟩
  · obtain ⟨l, a⟩ := al.1 hv
    obtain ⟨l', a'⟩ := al.1 hv'
    refine funext (Fin.forall_fin_one.2 (List.ext_getElem (l.trans l'.symm) fun i b b' => ?_))
    have := congrArg ZMod.val (congrFun h ⟨i, l ▸ b⟩)
    simp only [coefficients, List.getD_eq_getElem _ _ b, List.getD_eq_getElem _ _ b'] at this
    rwa [ZMod.val_cast_of_lt (a _ (List.getElem_mem _)), ZMod.val_cast_of_lt (a' _ (List.getElem_mem _))] at this
  · refine ⟨fun _ => List.ofFn fun i => (x i).val, al.2 ⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 fun i => (x i).val_lt⟩,
      funext fun i => ?_⟩
    rw [coefficients, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn, ZMod.natCast_zmod_val]

/-- No map from strings of bytes gives a uniform value of a type whose size `q` divides. -/
theorem never_uniform {V : Type} [Fintype V] [Nonempty V] (hV : q ∣ Fintype.card V) (L : ℕ) (f : (Fin L → Fin 256) → V) :
    (unif (Fin L → Fin 256)).map f ≠ unif V := fun h => by
  have := hV.trans (dvd_of_unif h)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
  have c : Nat.Coprime q (256 ^ L) := Nat.Coprime.pow_right _ (by decide)
  exact absurd (c.eq_one_of_dvd this) (by decide)

set_option exponentiation.threshold 900 in
/-- **A course that fits.** One page of 1,088 bytes gives 256 values modulo `q` by BelowQ. The share of pages that run out is under `2⁻⁴⁹⁰`. -/
theorem page_fits : (polynomial 1088).Fits (coefficients 1088) ∧
    (#{t | (polynomial 1088).Short t} : ℝ) ≤ 1 / 2 ^ 490 * Fintype.card (Fin 1088 → Fin 256) := by
  refine ⟨polynomial_fits _, (runsOut _ (polynomial 1088) 256 3 106 (1 / 2 ^ 8) (fun k =>
    ⟨List.length_replicate.le, (by decide : 3 * (256 + 106) ≤ 1088), fun d hd => ?_⟩)
    (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  · obtain rfl := List.eq_of_mem_replicate hd
    exact ⟨belowQ_ok, le_rfl, (stringFigures.1 _ (by simp)).2.le⟩
  · have a : ((256 + 106).choose (106 + 1) : ℝ) ≤ 2 ^ (256 + 106) := by exact_mod_cast Nat.choose_le_two_pow _ _
    rw [show ((polynomial 1088).parts : ℝ) = 1 from Nat.cast_one, one_mul]
    exact (mul_le_mul_of_nonneg_right a (by positivity)).trans (by norm_num)

/-- **The tuple to fall back on is needed.** At each length some strings of bytes run out, and zeros in place of the tuple do not give uniform
values. -/
theorem always_short (L : ℕ) : (∃ t, (polynomial L).Short t) ∧
    (unif (Fin L → Fin 256)).map (fun t => (polynomial L).read (coefficients L) (0, t)) ≠ unif (Fin 256 → ZMod q) := by
  have n := never_uniform (V := Fin 256 → ZMod q) (by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact dvd_pow_self _ (by decide)) L
    fun t => (polynomial L).read (coefficients L) (0, t)
  refine ⟨by_contra fun k => n (statDist_eq_zero.1 (le_antisymm ?_ (statDist_nonneg ..))), n⟩
  refine (nearly _ _ _ _ 0 (polynomial_fits L)).trans (le_of_eq ?_)
  rw [filter_eq_empty_iff.2 fun t _ s => k ⟨t, s⟩, card_empty, Nat.cast_zero, zero_div]

/-- **Control: a map onto all values is not enough.** Some course on three bytes has rules whose sizes fit and a map from the allowed lists onto all values modulo `q`, and the
value that it reads is not uniform. -/
theorem unrefused : ∃ (c : Course (Fin 3 → Fin 256)) (e : (Fin c.parts → List ℕ) → ZMod q), (∀ k, ∀ d ∈ c.rules k, d.Ok) ∧
    Set.SurjOn e {v | c.Allowed v} Set.univ ∧ (unif (ZMod q × (Fin 3 → Fin 256))).map (c.read e) ≠ unif (ZMod q) := by
  let d : Rule := ⟨3, 23, 2 ^ 23⟩
  refine ⟨onePart 3 [d], fun v => ((v (0 : Fin 1)).headD 0 : ℕ), fun _ d hd => ?_, fun x _ => ⟨fun _ => [x.val], fun _ => ?_, ?_⟩, fun h => ?_⟩
  · obtain rfl := List.mem_singleton.1 hd
    exact ⟨by decide, by decide, by decide, le_rfl⟩
  · exact .cons (x.val_lt.trans (by decide)) .nil
  · exact ZMod.natCast_zmod_val x
  · have long (t) : ¬ (onePart 3 [d]).Short t := fun s => by
      have := onePart_short.1 s
      rw [readOn, if_neg (by simp [d]), if_pos (show d.string _ < d.m from Nat.mod_lt _ (by positivity)), readOn_nil] at this
      cases this
    refine never_uniform (V := ZMod q) (by rw [ZMod.card]) 3 (fun t => (onePart 3 [d]).read (fun v => ((v (0 : Fin 1)).headD 0 : ℕ)) (0, t)) ?_
    rw [← h, ← unif_snd (V := ZMod q), PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun a => by simp only [comp, Course.read, if_neg (long _)])

/-- **Control: no spare room.** With 768 bytes for 256 values modulo `q` the course fits, and more than a fifth of the strings run out. -/
theorem no_room : (polynomial 768).Fits (coefficients 768) ∧
    1 / 5 * (Fintype.card (Fin 768 → Fin 256) : ℝ) < #{t | (polynomial 768).Short t} := by
  refine ⟨polynomial_fits _, ?_⟩
  have a := ENNReal.toReal_mono (by finiteness) (some_le belowQ_ok 768 256)
  have b := congrArg ENNReal.toReal (mean_ind_add_not (unif (Fin 768 → Fin 256)) (polynomial 768).Short)
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), mean_ind_toReal, ENNReal.toReal_one] at b
  rw [mean_bytes] at a
  simp only [onePart_short] at b ⊢
  rw [← lt_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
  have c : (((Rule.belowQ.m : ℝ≥0∞) / (2 ^ Rule.belowQ.bits : ℕ)) ^ 256).toReal < 4 / 5 := by
    simp only [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_natCast, Rule.belowQ, q]
    norm_num
  have := a.trans_lt c
  change (mean (unif (Fin 768 → Fin 256)) fun t => ind (¬ readOn 768 (.replicate 256 .belowQ) (List.ofFn t) = none)).toReal < 4 / 5 at this
  linarith

/-- **Control: no spare string.** One string of 10 bits, with zero after a refusal, lies more than `1 / 600` from uniform modulo 1021. -/
theorem no_spare : 1 / 600 < statDist ((unif (Fin 1 → Fin (2 ^ 10))).map (spared 1 1021)) (unif (ZMod 1021)) := by
  refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (abs_apply_sub_le _ _ 0))
  have a : (mean (unif (Fin 1 → Fin (2 ^ 10))) fun x => ind (Refused 1021 x)) ≤ (unif (Fin 1 → Fin (2 ^ 10))).map (spared 1 1021) 0 := by
    rw [← mean_ind_eq, mean_map]
    refine mean_ind_mono _ fun x _ r => ?_
    rw [spared, List.find?_eq_none.2 (List.forall_mem_ofFn_iff.2 fun i => by simpa using r i)]
    rfl
  have b := ENNReal.toReal_mono (PMF.apply_ne_top _ _) a
  rw [mean_refused 1021 (by norm_num)] at b
  rw [unif_apply, ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num at b ⊢
  linarith

set_option exponentiation.threshold 400 in
/-- **Many values with spares.** 256 values modulo `q` with 33 strings each lie within `2⁻³¹²` of uniform. -/
theorem spares_serve : statDist ((unif (Fin 256 → Fin 33 → Fin (2 ^ 23))).map fun t i => spared 1 q (t i)) (unif (Fin 256 → ZMod q)) <
    1 / 2 ^ 312 := by
  refine (sparedAll_one (Fin 256) _ Unit _ (fun _ => q) (fun _ => 23) (fun _ => 32) (fun _ => by decide) (Equiv.prodUnique ..).symm
    (.refl _)).trans_lt ?_
  have := stringFigures.2.2.2.1
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_lt_mul_of_pos_left this (by norm_num)).trans_le (by norm_num)

/-- The one value of a course with one rule, reduced modulo `m`. -/
def reduced (L : ℕ) (d : Rule) (m : ℕ) (v : Fin (onePart L [d]).parts → List ℕ) : ZMod m := ((v (0 : Fin 1)).headD 0 : ℕ)

theorem reduced_fits (L : ℕ) {d : Rule} (ok : d.Ok) {k m : ℕ} (e : d.m = k * m) : (onePart L [d]).Fits (reduced L d m) := by
  have p := e ▸ ok.2.2.1
  have pk := Nat.pos_of_mul_pos_right p
  have pm := Nat.pos_of_mul_pos_left p
  have : NeZero m := ⟨pm.ne'⟩
  have al {v : Fin 1 → List ℕ} : (onePart L [d]).Allowed v ↔ ∃ x < k * m, v = fun _ => [x] := by
    refine Fin.forall_fin_one.trans ⟨fun h => ?_, ?_⟩
    · obtain ⟨x, _, a, b, c⟩ := List.forall₂_cons_left_iff.1 h
      exact ⟨x, e ▸ a, funext (Fin.forall_fin_one.2 (c.trans (by rw [List.forall₂_nil_left_iff.1 b])))⟩
    · rintro ⟨x, a, rfl⟩
      exact .cons (e ▸ a) .nil
  refine ⟨fun _ _ hd => List.mem_singleton.1 hd ▸ ok, Fin k, inferInstance, ⟨⟨0, pk⟩⟩,
    fun v => ⟨(v (0 : Fin 1)).headD 0 / m % k, Nat.mod_lt _ pk⟩, fun _ _ => trivial, fun v hv w hw h => ?_, fun y _ => ?_⟩
  · obtain ⟨x, a, rfl⟩ := al.1 hv
    obtain ⟨z, b, rfl⟩ := al.1 hw
    have c : x % m = z % m := (ZMod.natCast_eq_natCast_iff' ..).1 (congrArg Prod.fst h)
    have c' : x / m % k = z / m % k := congrArg (·.2.val) h
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (mul_comm k m ▸ a)), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (mul_comm k m ▸ b))] at c'
    rw [← Nat.div_add_mod x m, c, c', Nat.div_add_mod]
  · have a := y.1.val_lt
    have b := y.2.2
    refine ⟨fun _ => [m * y.2 + y.1.val], al.2 ⟨_, by nlinarith, rfl⟩, Prod.ext ?_ (Fin.ext ?_)⟩
    · simp [reduced]
    · show (m * y.2 + y.1.val) / m % k = _
      rw [Nat.mul_add_div pm, Nat.div_eq_of_lt a, add_zero, Nat.mod_eq_of_lt b]

/-- **A sampler that reduces.** Take a string of 16 bits if it lies under `64 · 1021`, and reduce it modulo 1021. This course fits at each length, though
two allowed strings give one value. As one string with no spare it lies within `1 / 341` of uniform. -/
theorem multiple_serves (L : ℕ) : (onePart L [⟨2, 16, 64 * 1021⟩]).Fits (reduced L _ 1021) ∧
    ¬ Set.InjOn (reduced L ⟨2, 16, 64 * 1021⟩ 1021) {v | (onePart L [⟨2, 16, 64 * 1021⟩]).Allowed v} ∧
    statDist ((unif (Fin 1 → Fin (2 ^ 16))).map (spared 64 1021)) (unif (ZMod 1021)) < 1 / 341 := by
  refine ⟨reduced_fits L ⟨by decide, by decide, by decide, by decide⟩ (k := 64) rfl, fun h => ?_,
    (spared' 64 1021 16 0 (by decide) (by decide)).trans_lt (by norm_num)⟩
  have := @h (fun _ => [0]) (fun _ => .cons (by decide) .nil) (fun _ => [1021]) (fun _ => .cons (by decide) .nil)
    (show ((0 : ℕ) : ZMod 1021) = (1021 : ℕ) from Nat.cast_zero.trans (ZMod.natCast_self 1021).symm)
  exact absurd (congrFun this (0 : Fin 1)) (by decide)

end SeedEngine.Specified.Witness
