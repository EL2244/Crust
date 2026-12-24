import Ml87.Glaze.Game.Rate.Proof.Bridge
import Ml87.Glaze.Game.Rate.Proof.Ramp
import Ml87.Glaze.Game.Rate.Proof.Cert17of25
import Ml87.Glaze.Game.Rate.Proof.Cert13of19
import Ml87.Glaze.Game.Rate.Proof.Cert17of25All
import Ml87.Glaze.Game.Rate.Proof.Cert13of19All
import Ml87.Glaze.Game.Rate.Proof.Cert17of25Wide
import Ml87.Glaze.Game.Rate.Proof.Cert13of19Wide
import Ml87.Glaze.Game.Rate.Proof.Cert5of7
import Ml87.Glaze.Game.Rate.Proof.Cert5of7Six
import Ml87.Glaze.Game.Rate.Proof.Cert5of7All
import Ml87.Glaze.Game.Rate.Proof.Cert5of5
import Ml87.Glaze.Game.Rate.Proof.Cert8of8
import Ml87.Glaze.Game.Rate.Proof.Cert17of17
-- A copy of `Glaze.Game.Rate.Proof.Wider` at the constants of ML-DSA-87.
/-! # The rate on all rows -/
namespace Glaze.Game.Rate
open Common Common.Spectrum Finset
deriving instance DecidableEq for Rule

/-- The row has a job, and each test that keeps the served deals passes with the chance `1/R` at least. -/
def Bounded (ρ : Row) (R : ℝ) : Prop := 0 < R ∧ (∃ J w, Meets ρ J w) ∧ ∀ pass : Deal ρ → Prop, (∀ d, (∀ S, #S = ρ.T' → ∀ i ∈ S,
  Served ρ ρ.rules ((d.heldBy i).share S i - ρ.cut S i (d.heldBy i).estimate)) → pass d) → 1 ≤ R * ((deal ρ).toOuterMeasure {d | pass d}).toReal

variable {ρ : Row} {ε R : ℚ} {J : Job} {H : Spectrum.Chain} (h1 : J.first H = true) (h2 : J.Later H.δ' H.n' H.last H.S.s H.links)
  (h3 : J.total H ≤ ε)
/-- The numbers that the kernel compares. -/
def Adds (ρ : Row) (J : Job) (H : Spectrum.Chain) (a b C ε R : ℚ) : Prop := let w := (ρ.rules.headD ⟨1, 1, 1, 1, 1, 1⟩).w
  rules J w H = ρ.rules ∧ Meets ρ J w ∧ (J.a = a / w ∧ J.b = b / w) ∧ (0 ≤ J.μ / w ∧ J.μ / w * b ≤ J.μ) ∧ 0 ≤ C ∧ 0 ≤ ε ∧ 0 < R ∧ 1 ≤ R * (1 - ρ.N.choose ρ.T' * ρ.T' * (C * ε))
instance (a b C : ℚ) : Decidable (Adds ρ J H a b C ε R) := by unfold Adds; infer_instance

include h1 h2 h3
theorem bounded_of_cert {a b C : ℚ} (h : Adds ρ J H a b C ε R) (m : ∀ μ₀ : ℚ, 0 ≤ μ₀ → μ₀ * b ≤ J.μ → ∀ S, #S = ρ.T' → ∀ i ∈ S, Mgf (deal ρ)
    (fun d => loads ρ ((d.heldBy i).share S i - ρ.cut S i (d.heldBy i).estimate)) a b μ₀ (.ofReal C)) : Bounded ρ R := by
  obtain ⟨l, k, e, μ, C0, ε0, R0, hR⟩ := h
  have R0 : (0 : ℝ) < R := by exact_mod_cast R0
  refine ⟨R0, ⟨J, _, k⟩, fun pass keep => le_trans (by exact_mod_cast hR) (mul_le_mul_of_nonneg_left (pass_ge (ε := (C * ε : ℚ))
    (by exact_mod_cast mul_nonneg C0 ε0) (fun S hS i hi => ?_) keep) R0.le)⟩
  rw [← l, Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast C0)]
  exact (miss_le k e (m _ μ.1 μ.2 S hS i hi) h1 h2).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by exact_mod_cast h3)))
theorem even_of_cert {C : ℚ} (hρ : ρ ∈ rows.drop 9) (h : Even ρ J.μ C ∧ Adds ρ J H ρ.evenA ρ.evenB C ε R) : Bounded ρ R :=
  bounded_of_cert h1 h2 h3 h.2 fun _ m0 m _ hS i _ => by rw [cut_even hρ]; exact mgf_even hρ m0 m h.1 hS i
theorem ramp_of_cert {C : ℚ} (hρ : ρ ∈ rows) (h : Ramp ρ J.μ C ∧ Adds ρ J H ρ.rampA ρ.rampB C ε R) : Bounded ρ R :=
  bounded_of_cert h1 h2 h3 h.2 fun _ _ m _ hS _ hi => mgf_ramp hρ h.1 m hS hi
omit h1 h2 h3

theorem bounded : ∀ p ∈ rows.zip rates, Bounded p.1 p.2 := by
  intro p hp
  simp only [rows, rates, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact_mod_cast ramp_of_cert (C := 1.003) (R := 1.02) Cert17of25.first Cert17of25.later Cert17of25.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.002) (R := 1.02) Cert13of19.first Cert13of19.later Cert13of19.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.005) (R := 1.01) Cert17of25All.first Cert17of25All.later Cert17of25All.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.001) (R := 1.01) Cert13of19All.first Cert13of19All.later Cert13of19All.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.003) (R := 1.07) Cert17of25Wide.first Cert17of25Wide.later Cert17of25Wide.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.002) (R := 1.05) Cert13of19Wide.first Cert13of19Wide.later Cert13of19Wide.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.15) (R := 1.03) Cert5of7.first Cert5of7.later Cert5of7.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.28) (R := 1.02) Cert5of7Six.first Cert5of7Six.later Cert5of7Six.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast ramp_of_cert (C := 1.22) (R := 1.01) Cert5of7All.first Cert5of7All.later Cert5of7All.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast even_of_cert (C := 4.37) (R := 1.1) Cert5of5.first Cert5of5.later Cert5of5.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast even_of_cert (C := 4.37) (R := 1.07) Cert8of8.first Cert8of8.later Cert8of8.total (by simp [rows]) (by decide +kernel)
  · exact_mod_cast even_of_cert (C := 4.37) (R := 1.1) Cert17of17.first Cert17of17.later Cert17of17.total (by simp [rows]) (by decide +kernel)

/-! ## Several sizes under one key -/
/-- A deal for the key of `ρ` at other numbers for the size, read as a deal for `ρ`. -/
def recast {ρ : Row} (z : Size) (d : Deal (ρ.sized z)) : Deal ρ := ⟨d.piece, d.estimate⟩
theorem deal_recast (ρ : Row) (z : Size) : (deal (ρ.sized z)).map (recast z) = deal ρ := by
  show PMF.map _ (PMF.bind _ fun s => PMF.bind _ fun e => PMF.pure _) = _
  simp only [PMF.map_bind, PMF.pure_map]
  rfl
/-- Each rest of each set of the size of `z` is served at the row of this size. -/
def Good (ρ : Row) (z : Size) (d : Deal ρ) : Prop := ∀ S : Finset (Party ρ), #S = z.T' → ∀ i ∈ S,
  Served (ρ.sized z) (ρ.sized z).rules ((d.heldBy i).share S i - (ρ.sized z).cut S i (d.heldBy i).estimate)
theorem Bounded.misses {z : Size} {x : ℝ} (h : Bounded (ρ.sized z) x) : mean (deal ρ) (fun d => ind ¬ Good ρ z d) ≤ .ofReal (1 - 1 / x) := by
  have k := h.2.2 (fun d => Good ρ z (recast z d)) fun d hd => hd
  rw [show {d | Good ρ z (recast z d)} = recast z ⁻¹' {d | Good ρ z d} from rfl, ← PMF.toOuterMeasure_map_apply, deal_recast] at k
  have sum := mean_ind_add_not (deal ρ) (Good ρ z)
  rw [mean_ind] at sum
  have a := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans sum.le)
  have b := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans sum.le)
  have e := congrArg ENNReal.toReal sum
  rw [ENNReal.toReal_add a b, ENNReal.toReal_one] at e
  rw [← ENNReal.ofReal_toReal b]
  exact ENNReal.ofReal_le_ofReal (by linarith [(div_le_iff₀' h.1).2 k])

deriving instance DecidableEq for Row
/-- The bounds as fractions. -/
def fractions : List ℚ := [1.02, 1.02, 1.01, 1.01, 1.07, 1.05, 1.03, 1.02, 1.01, 1.1, 1.07, 1.1]
def keyFractions : List ℚ := [1.031, 1.031, 1.031, 1.031, 1.07, 1.05, 1.063, 1.063, 1.063, 1.1, 1.07, 1.1]
theorem rates_eq : rates = fractions.map (↑) := by simp only [rates, fractions, List.map]; norm_num
theorem keyRates_eq : keyRates = keyFractions.map (↑) := by simp only [keyRates, keyFractions, List.map]; norm_num
theorem bounded' {p : Row × ℚ} (h : p ∈ rows.zip fractions) : Bounded p.1 p.2 :=
  bounded (p.1, p.2) (by rw [rates_eq, List.zip_map_right]; exact List.mem_map.2 ⟨p, h, rfl⟩)
/-- The rows of the table with the key of `ρ`, each with its bound. -/
def kin (ρ : Row) : Finset (Row × ℚ) := ((rows.zip fractions).filter fun q => q.1 = ρ.sized q.1.size).toFinset
theorem listed : ∀ σ ∈ rows, ∃ q ∈ rows.zip fractions, q.1 = σ := by decide +kernel
theorem kin_adds : (∀ q ∈ rows.zip fractions, 0 ≤ 1 - 1 / q.2) ∧
    ∀ p ∈ rows.zip keyFractions, 0 < p.2 ∧ 1 ≤ p.2 * (1 - ∑ q ∈ kin p.1, (1 - 1 / q.2)) := by decide +kernel
theorem meets_of_mem (h : ρ ∈ rows) : ∃ J w, Meets ρ J w := let ⟨_, m, e⟩ := listed ρ h; e ▸ (bounded' m).2.1
/-- The union bound over the sizes of a key. -/
theorem family_ge : ∀ p ∈ rows.zip keyRates, 0 < p.2 ∧ ∀ pass : Deal p.1 → Prop, (∀ d, (∀ z, p.1.sized z ∈ rows → Good p.1 z d) → pass d) →
    1 ≤ p.2 * ((deal p.1).toOuterMeasure {d | pass d}).toReal := by
  rw [keyRates_eq, List.zip_map_right]
  intro p hp
  obtain ⟨⟨ρ, x⟩, m, rfl⟩ := List.mem_map.1 hp
  obtain ⟨x0, hx⟩ := kin_adds.2 _ m
  dsimp only [Prod.map, id] at x0 hx ⊢
  have x0 : (0 : ℝ) < x := by exact_mod_cast x0
  refine ⟨x0, fun pass keep => ?_⟩
  have mem {q : Row × ℚ} : q ∈ kin ρ ↔ q ∈ rows.zip fractions ∧ q.1 = ρ.sized q.1.size := by simp [kin]
  have pos : ∀ q ∈ kin ρ, (0 : ℝ) ≤ 1 - 1 / q.2 := fun q hq => by exact_mod_cast kin_adds.1 q (mem.1 hq).1
  have fail : mean (deal ρ) (fun d => ind ¬ pass d) ≤ .ofReal (∑ q ∈ kin ρ, (1 - 1 / (q.2 : ℝ))) := by
    rw [ENNReal.ofReal_sum_of_nonneg pos]
    refine (mean_ind_mono _ (E' := fun d => ∃ q ∈ kin ρ, ¬ Good ρ q.1.size d) fun d _ hd => ?_).trans
      ((mean_ind_exists_le _ _ _).trans (sum_le_sum fun q hq => Bounded.misses ((mem.1 hq).2 ▸ bounded' (mem.1 hq).1)))
    by_contra k
    refine hd (keep d fun z hz => by_contra fun e => ?_)
    obtain ⟨⟨_, y⟩, m, rfl⟩ := listed _ hz
    exact k ⟨_, mem.2 ⟨m, rfl⟩, e⟩
  have sum := mean_ind_add_not (deal ρ) pass
  rw [mean_ind] at sum
  have := toReal_le_add_ofReal (ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans sum.le)) (sum_nonneg pos) (sum.ge.trans (add_le_add le_rfl fail))
  rw [ENNReal.toReal_one] at this
  have hx : (1 : ℝ) ≤ x * (1 - ∑ q ∈ kin ρ, (1 - 1 / (q.2 : ℝ))) := by exact_mod_cast hx
  exact hx.trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 this) x0.le)

theorem keeps (ρ : Row) (size L) : (ρ.trier size L).Keeps := ⟨fun _ => rfl, fun d h S hS _ i hi => by
  obtain ⟨a, ha, c⟩ := h S hS i hi
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem ha), c _ (propose_rounds _ _ _)⟩⟩
theorem pass_of_good {Δ : Dealer ρ} (k : Δ.Keeps) {d} (h : ∀ t, Good ρ (Δ.size t) d) : Δ.pass d :=
  k.2 d fun S hS i hi => by rw [Dealer.rest, k.1]; exact h _ S hS i hi
theorem rate_le {Δ : Dealer ρ} {r x : ℝ} (s : Δ.Sound r) (x0 : 0 < x) (k : 1 ≤ x * ((deal ρ).toOuterMeasure {d | Δ.pass d}).toReal) : r ≤ x := by
  have e := s.rate
  have p0 := (mul_pos_iff_of_pos_left x0).1 (zero_lt_one.trans_le k)
  exact le_of_mul_le_mul_left (by linarith) p0
theorem onRows (h : ρ ∈ rows) (L) : (ρ.familyDealer L).OnRows := fun t => by
  have key : ∀ ρ ∈ rows, ∀ σ ∈ rows, (σ.T, σ.N, σ.width) = (ρ.T, ρ.N, ρ.width) → ρ.sized σ.size = σ := by decide +kernel
  show ρ.sized (ρ.family t) ∈ rows
  unfold Row.family
  generalize e : List.find? _ rows = o
  rcases o with _ | σ
  · exact h
  · have m := List.mem_of_find?_eq_some e
    have k := List.find?_some e
    simp only [decide_eq_true_eq, Prod.mk.injEq] at k
    exact (key ρ h σ m (by rw [k.1, k.2.1, k.2.2.1])).symm ▸ m

theorem rateDealer : RateDealer := fun p hp L =>
  let ⟨R0, k, h⟩ := bounded p hp
  trier_sound _ (fun _ => k) L R0 (h _ fun _ hd => pass_of_good (keeps ..) fun _ => hd)
theorem familySizes : FamilySizes := ⟨rfl, fun _ => onRows, by decide +kernel⟩
theorem rateFamily : RateFamily := fun p hp L =>
  have on := onRows (List.of_mem_zip hp).1 L
  let ⟨R0, h⟩ := family_ge p hp
  trier_sound _ (fun t => meets_of_mem (on t)) L R0 (h _ fun _ hd => pass_of_good (keeps ..) fun t => hd _ (on t))
theorem rateKept : RateKept := ⟨propose_rounds, keeps,
  fun p hp Δ _ s k one => rate_le s (bounded p hp).1 ((bounded p hp).2.2 _ fun _ hd => pass_of_good k fun t => by
    rw [show Δ.size t = p.1.size from congrArg Row.size (one t)]; exact hd),
  fun p hp _ _ s k on => rate_le s (family_ge p hp).1 ((family_ge p hp).2 _ fun _ hd => pass_of_good k fun t => hd _ (on t))⟩
end Glaze.Game.Rate
