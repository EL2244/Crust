import SeedEngine.Specified.Proof.StringsTimed
import SeedEngine.Keyed.Proof.Streams

/-! # The price of refused strings on the spare strings of the specifications

The figures at size take `perStep * m * δ ≤ 2⁻¹²⁹` for `m` calls that read, with one `δ` for all labels. The streams of seeds set it. On the spares of the
specifications modulo 1021 or a prime of 49 bits the premise holds for fewer calls than `2¹²⁸`. -/
noncomputable section
set_option exponentiation.threshold 1200
namespace SeedEngine.Specified.Enough
open Finset Function Classical Common Proof Proof.Strings
open scoped ENNReal

/-- The values in a long stream: bits, and residues modulo `q`, 1021, the prime of Serac and the prime of Frazil. -/
inductive Kind | bit | q | p | serac | frazil

namespace Kind
/-- The modulus. -/
def modulus : Kind → ℕ | bit => 2 | q => Common.q | p => 1021 | serac => 330 * 2 ^ 17 * Common.q + 1 | frazil => 60392640 * Common.q + 1
/-- The bits of a string. -/
def bits : Kind → ℕ | bit => 1 | q => 23 | p => 10 | serac | frazil => 64
/-- A string is taken if it lies under this multiple of the modulus. -/
def times : Kind → ℕ | bit | q | p => 1 | serac => (2 ^ 64 - 1) / modulus serac | frazil => (2 ^ 64 - 1) / modulus frazil
/-- The spare strings of a value. -/
def spares : Kind → ℕ | bit => 0 | q | p => 32 | serac | frazil => 16
/-- The chance that a string and all its spares are refused. -/
def lost (a : Kind) : ℝ := (1 - (a.times * a.modulus : ℝ) / 2 ^ a.bits) ^ (a.spares + 1)
instance (a : Kind) : NeZero a.modulus := ⟨by cases a <;> simp [modulus, Common.q]⟩

theorem fits (a : Kind) : 1 ≤ a.times ∧ a.times * a.modulus ≤ 2 ^ a.bits := by
  cases a <;> norm_num [times, modulus, bits, Common.q]

theorem lost_in : bit.lost = 0 ∧ (0 ≤ q.lost ∧ q.lost ≤ 1 / 2 ^ 329) ∧ (1 / 2 ^ 278 ≤ p.lost ∧ p.lost ≤ 1 / 2 ^ 277) ∧
    (1 / 2 ^ 274 ≤ serac.lost ∧ serac.lost ≤ 1 / 2 ^ 273) ∧ (1 / 2 ^ 267 ≤ frazil.lost ∧ frazil.lost ≤ 1 / 2 ^ 266) := by
  norm_num [lost, times, modulus, bits, spares, Common.q]
end Kind

/-- A stream with one string and its spares for each value, and a rest that nobody reads. -/
structure Spares (Raw V : Type) where
  (ι Rest : Type)
  [fin : Fintype ι]
  kind : ι → Kind
  cut : Raw ≃ ((i : ι) → Fin ((kind i).spares + 1) → Fin (2 ^ (kind i).bits)) × Rest
  values : ((i : ι) → ZMod (kind i).modulus) ≃ V
attribute [instance] Spares.fin

namespace Spares
variable {Raw V : Type} (S : Spares Raw V)
/-- The values that the stream gives. -/
def read (t : Raw) : V := S.values fun i => spared (S.kind i).times (S.kind i).modulus ((S.cut t).1 i)
/-- The refused strings, which time shows. -/
def shown (t : Raw) (i : S.ι) : Finset (Fin ((S.kind i).spares + 1)) := refusedAt ((S.kind i).times * (S.kind i).modulus) ((S.cut t).1 i)
/-- The number of values of a kind. -/
def count (a : Kind) : ℕ := #{i | S.kind i = a}

theorem sum_lost : ∑ i, (S.kind i).lost = S.count .q * Kind.q.lost + S.count .p * Kind.p.lost + S.count .serac * Kind.serac.lost +
    S.count .frazil * Kind.frazil.lost := by
  simp only [count, card_filter, Nat.cast_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases S.kind i <;> simp [Kind.lost_in.1]

variable [Fintype Raw] [Nonempty Raw] [Fintype V] [Nonempty V]

/-- Time shows that all strings of some value of kind `a` were refused, and this value is then zero. -/
theorem le_leak (a : Kind) : (1 - 1 / a.modulus) * (1 - (1 - a.lost) ^ S.count a) ≤ leak S.read S.shown := by
  let X (i : S.ι) := Fin ((S.kind i).spares + 1) → Fin (2 ^ (S.kind i).bits)
  let B (w : (i : S.ι) → Finset (Fin ((S.kind i).spares + 1))) : Prop := ∃ i, S.kind i = a ∧ w i = univ
  let G (y : V × ((i : S.ι) → Finset (Fin ((S.kind i).spares + 1)))) : Prop := ∃ h : B y.2, S.values.symm y.1 h.choose = 0
  have all (t i) : S.shown t i = univ ↔ Refused ((S.kind i).times * (S.kind i).modulus) ((S.cut t).1 i) := by
    simp [shown, refusedAt, Refused, filter_eq_self]
  have k := event_le_add_statDist ((unif Raw).map fun t => (S.read t, S.shown t))
    ((unif V).bind fun v => (unif Raw).map fun t => (v, S.shown t)) {y | G y}
  rw [← mean_ind, ← mean_ind, beside_eq, mean_map, mean_map, mean_unif_prod, mean_comm] at k
  have real : (mean (unif Raw) fun t => ind (G (S.read t, S.shown t))) = mean (unif Raw) fun t => ind (B (S.shown t)) :=
    mean_congr _ fun t _ => ind_congr ⟨fun h => h.1, fun h => ⟨h, by
      have r := (all t _).1 h.choose_spec.2
      simp only [read, Equiv.symm_apply_apply, spared]
      rw [List.find?_eq_none.2 fun y hy => ?_]
      · rfl
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
        simpa using r j⟩⟩
  have ideal : (mean (unif Raw) fun t => mean (unif V) fun v => ind (G (v, S.shown t))) =
      (mean (unif Raw) fun t => ind (B (S.shown t))) * (a.modulus : ℝ≥0∞)⁻¹ := by
    rw [← mean_mul_const]
    refine mean_congr _ fun t _ => ?_
    by_cases h : B (S.shown t)
    · have e (v) : G (v, S.shown t) ↔ S.values.symm v h.choose = 0 := ⟨fun g => g.2, fun g => ⟨h, g⟩⟩
      simp only [e]
      rw [ind_pos h, one_mul, mean_unif_congr S.values.symm fun y => ind (y h.choose = 0),
        mean_unif_at (A := fun i => ZMod (S.kind i).modulus) h.choose fun y => ind (y = 0), mean_ind_eq, unif_apply, ZMod.card, h.choose_spec.1]
    · have e (v) : ¬ G (v, S.shown t) := fun g => h g.1
      simp only [ind_neg (e _), ind_neg h, mean_const, zero_mul]
  have : Finite S.Rest := .of_injective (fun r => S.cut.symm (fun _ _ => 0, r)) fun r r' c => by simpa using c
  have := Fintype.ofFinite S.Rest
  have : Nonempty S.Rest := ⟨(S.cut (Classical.arbitrary _)).2⟩
  have none : (mean (unif Raw) fun t => ind (¬ B (S.shown t))).toReal = (1 - a.lost) ^ S.count a := by
    have e (t) : ¬ B (S.shown t) ↔ ∀ i, ¬ (S.kind i = a ∧ Refused ((S.kind i).times * (S.kind i).modulus) ((S.cut t).1 i)) := by
      simp only [B, not_exists, all]
    simp only [e, ind_forall]
    rw [mean_unif_congr S.cut fun y => ∏ i, ind (¬ (S.kind i = a ∧ Refused ((S.kind i).times * (S.kind i).modulus) (y.1 i)))]
    simp only [mean_unif_prod, mean_const]
    rw [mean_unif_pi (A := X) fun i y => ind (¬ (S.kind i = a ∧ Refused ((S.kind i).times * (S.kind i).modulus) y)), ENNReal.toReal_prod,
      count, ← prod_const, prod_filter]
    refine prod_congr rfl fun i _ => ?_
    split_ifs with c
    · have s := congrArg ENNReal.toReal (mean_ind_add_not (unif (X i)) fun y => Refused ((S.kind i).times * (S.kind i).modulus) y)
      rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), mean_refused _ (S.kind i).fits.2, ENNReal.toReal_one] at s
      simp only [eq_true c, true_and]
      rw [← c, Kind.lost, ← Nat.cast_mul]
      linarith
    · simp [c, ind_pos trivial, mean_const]
  have s := congrArg ENNReal.toReal (mean_ind_add_not (unif Raw) fun t => B (S.shown t))
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), none, ENNReal.toReal_one] at s
  rw [real, ideal, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← beside_eq, eq_sub_of_add_eq s] at k
  rw [leak, one_div]
  linarith
end Spares

/-- The bound on reads in one call, by the kinds of keys. -/
theorem perStep_eq (E : Setting) [E.Chosen] : E.perStep =
    1 + (Fintype.card E.H - #E.corrupt).choose 2 * (Fintype.card E.H + 1) + #{B ∈ E.family | Disjoint B E.corrupt} := by
  have c := Keyed.Proof.termCount E {E.plus}
  let L : Finset E.KeyName := {a ∈ Setting.hiddenKeys {E.plus} | ∃ b, a = .inr (.inl b)}
  have d : {a ∈ Setting.hiddenKeys {E.plus} | ¬ ∃ b, a = .inr (.inl b)} =
      ({E.plus} : Finset E.Sets).disjSum ((∅ : Finset (Sym2 E.H)).disjSum {B ∈ E.family | Disjoint B E.corrupt}) := by
    ext a
    rcases a with U | a | B <;> simp [Setting.hiddenKeys, and_comm]
  have n := card_filter_add_card_filter_not (s := Setting.hiddenKeys {E.plus}) fun a => ∃ b, a = .inr (.inl b)
  have s := sum_filter_add_sum_filter_not (Setting.hiddenKeys {E.plus}) (fun a => ∃ b, a = .inr (.inl b)) Setting.perKey
  rw [sum_const_nat (m := Fintype.card E.H + 1) fun a ha => by obtain ⟨b, rfl⟩ := (mem_filter.1 ha).2; rfl,
    sum_const_nat (m := 1) fun a ha => by
      rcases a with U | a | B
      exacts [rfl, absurd ⟨a, rfl⟩ (mem_filter.1 ha).2, rfl]] at s
  rw [d, card_disjSum, card_disjSum, card_singleton, card_empty] at n s
  rw [card_singleton] at c
  rw [Setting.perStep, ← s, show #{a ∈ Setting.hiddenKeys {E.plus} | ∃ b, a = .inr (.inl b)} = (Fintype.card E.H - #E.corrupt).choose 2 by omega]
  omega

variable {Raw V : Type} [Fintype Raw] [Nonempty Raw] [Fintype V] [Nonempty V] (S : Spares Raw V)

/-- **The spares meet the premise on refused strings at these counts.** Take at most 32 holders, `2¹⁶` keys for covers, `2³²` values modulo `q`
in a stream and `2ʳ` calls that read. Let `r` be 112 for `2¹⁹` values modulo 1021 (Yedoma), 110 for `2¹⁷` modulo the prime of Serac, or 102 for `2¹⁸`
modulo that of Frazil. One `δ` serves all such streams. `Nearly` and `NearlyTimed` have pads, covers and MACs. -/
theorem spares_met (E : Setting) [E.Chosen] (holders : Fintype.card E.H ≤ 32) (covers : #E.family ≤ 2 ^ 16) (m r : ℕ) (hm : m ≤ 2 ^ r)
    (hq : S.count .q ≤ 2 ^ 32)
    (h : (S.count .p ≤ 2 ^ 19 ∧ S.count .serac = 0 ∧ S.count .frazil = 0 ∧ r = 112) ∨
      (S.count .p = 0 ∧ S.count .serac ≤ 2 ^ 17 ∧ S.count .frazil = 0 ∧ r = 110) ∨
      (S.count .p = 0 ∧ S.count .serac = 0 ∧ S.count .frazil ≤ 2 ^ 18 ∧ r = 102)) :
    let δ : ℝ := 3 / 2 ^ (r + 147)
    statDist ((unif Raw).map S.read) (unif V) ≤ δ ∧ leak S.read S.shown ≤ δ ∧ E.perStep * m * δ ≤ 1 / 2 ^ 129 := by
  intro δ
  obtain ⟨-, ⟨q0, q1⟩, ⟨p0, p1⟩, ⟨s0, s1⟩, f0, f1⟩ := Kind.lost_in
  have hq : (S.count .q : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hq
  have all {a b c : ℕ} (ha : S.count .p ≤ a) (hb : S.count .serac ≤ b) (hc : S.count .frazil ≤ c) : ∑ i, (S.kind i).lost ≤
      (2 ^ 32 * (1 / 2 ^ 329) + a * (1 / 2 ^ 277) + b * (1 / 2 ^ 273) + c * (1 / 2 ^ 266) : ℝ) := by
    rw [S.sum_lost]
    gcongr <;> exact le_trans (by positivity) ‹_›
  have small : ∑ i, (S.kind i).lost ≤ δ := by
    rcases h with ⟨c, c', c'', rfl⟩ | ⟨c, c', c'', rfl⟩ | ⟨c, c', c'', rfl⟩
    exacts [(all c c'.le c''.le).trans (by norm_num [δ]), (all c.le c' c''.le).trans (by norm_num [δ]), (all c.le c'.le c'').trans (by norm_num [δ])]
  refine ⟨(Proof.sparedAll _ Raw _ V _ _ _ _ (fun i => (S.kind i).fits) S.cut S.values).trans small,
    (Proof.sparedTimed.2 _ Raw _ V _ _ _ _ (fun i => (S.kind i).fits) S.cut S.values).trans small, ?_⟩
  have a : (Fintype.card E.H - #E.corrupt).choose 2 * (Fintype.card E.H + 1) ≤ Nat.choose 32 2 * 33 :=
    Nat.mul_le_mul (Nat.choose_le_choose 2 (by omega)) (by omega)
  have b : #{B ∈ E.family | Disjoint B E.corrupt} ≤ 2 ^ 16 := (card_filter_le ..).trans covers
  have step : (E.perStep : ℝ) ≤ 81905 := by
    rw [show Nat.choose 32 2 = 496 by decide] at a
    exact_mod_cast (by rw [perStep_eq]; omega : E.perStep ≤ 81905)
  have hm : (m : ℝ) ≤ 2 ^ r := by exact_mod_cast hm
  calc E.perStep * m * δ ≤ 81905 * 2 ^ r * (3 / 2 ^ (r + 147)) := by gcongr
    _ = 81905 * 3 / 2 ^ 147 := by rw [pow_add]; field_simp
    _ ≤ _ := by norm_num

/-- **Control: they miss it at `2¹²⁸` calls.** Among 25 holders with at most 12 corrupt, if time shows the refused strings of a stream with
`2¹²` values modulo 1021, `2¹⁰` modulo the prime of Serac or one modulo that of Frazil, the price passes `2⁻¹²⁹`. -/
theorem spares_miss (E : Setting) [E.Chosen] (holders : Fintype.card E.H = 25) (corrupt : #E.corrupt ≤ 12)
    (h : 2 ^ 12 ≤ S.count .p ∨ 2 ^ 10 ≤ S.count .serac ∨ 1 ≤ S.count .frazil) (δ : ℝ) (hδ : leak S.read S.shown ≤ δ) :
    1 / 2 ^ 129 < E.perStep * (2 ^ 128 : ℕ) * δ := by
  have step : (2029 : ℝ) ≤ E.perStep := by
    have a : Nat.choose 13 2 ≤ (Fintype.card E.H - #E.corrupt).choose 2 := Nat.choose_le_choose 2 (by omega)
    rw [show Nat.choose 13 2 = 78 by decide] at a
    exact_mod_cast (by rw [perStep_eq, holders] at *; omega : 2029 ≤ E.perStep)
  have one (a : Kind) (n : ℕ) (ε : ℝ) (hn : n ≤ S.count a) (e0 : 0 ≤ ε) (e : ε ≤ a.lost) (e1 : a.lost ≤ 1) (big : (1000 : ℝ) ≤ a.modulus) :
      999 / 1000 * (1 - 1 / (1 + n * ε)) ≤ δ := by
    refine le_trans ?_ ((S.le_leak a).trans hδ)
    have b : (1 - ε) ^ n * (1 + n * ε) ≤ 1 :=
      calc _ ≤ (1 - ε) ^ n * (1 + ε) ^ n := mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) n) (pow_nonneg (by linarith) n)
        _ ≤ 1 := by rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have c : (1 - a.lost) ^ S.count a ≤ 1 / (1 + n * ε) :=
      (pow_le_pow_of_le_one (by linarith) (by linarith) hn).trans
        ((pow_le_pow_left₀ (by linarith) (by linarith) n).trans ((le_div_iff₀ (by positivity)).2 b))
    have d : 1 / (a.modulus : ℝ) ≤ 1 / 1000 := by gcongr
    have z : 1 / (1 + n * ε) ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_right (by positivity))
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨-, -, ⟨p0, p1⟩, ⟨s0, s1⟩, f0, f1⟩ := Kind.lost_in
  have last : 99 / 100 / 2 ^ 267 ≤ δ := by
    rcases h with h | h | h
    · exact le_trans (by norm_num) (one .p _ _ h (by positivity) p0 (p1.trans (by norm_num)) (by norm_num [Kind.modulus]))
    · exact le_trans (by norm_num) (one .serac _ _ h (by positivity) s0 (s1.trans (by norm_num)) (by norm_num [Kind.modulus, Common.q]))
    · exact le_trans (by norm_num) (one .frazil _ _ h (by positivity) f0 (f1.trans (by norm_num)) (by norm_num [Kind.modulus, Common.q]))
  calc (1 : ℝ) / 2 ^ 129 < 2029 * (2 ^ 128 : ℕ) * (99 / 100 / 2 ^ 267) := by norm_num
    _ ≤ _ := by gcongr

/-- Streams with any number of values of one kind exist. -/
theorem spares_exist (a : Kind) (n : ℕ) : ∃ S : Spares ((Fin n → Fin (a.spares + 1) → Fin (2 ^ a.bits)) × Unit) (Fin n → ZMod a.modulus),
    ∀ b, S.count b = if a = b then n else 0 :=
  ⟨{ ι := Fin n, Rest := Unit, kind := fun _ => a, cut := .refl _, values := .refl _ }, fun b => by
    by_cases c : a = b <;> simp [Spares.count, c]⟩

end SeedEngine.Specified.Enough
