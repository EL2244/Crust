import MoulinTables.Statement.Test
import MoulinTables.Proof.Coin.Step
import MoulinCores.Proof.Coin.Digits

/-! # The masses of the coin in numbers, by rational enclosures of the exponential -/
noncomputable section
namespace MoulinTables.Coin
open Common Finset
open MoulinCores (byMass restAtZero nearest)
open MoulinCores.CoinCheck (lo hi near encl nearest_eq byMass_toReal)

/-- The listed masses are the nearest integers to all values between `l j` and `u j`, and they total `2^B`. -/
def Listed (B n : ℕ) (ms : List ℕ) (l u : ℕ → ℚ) : Prop :=
  ∑ j ∈ range (n + 1), ms.getD j 0 = 2 ^ B ∧ ∀ j < n + 1, j ≠ 0 → near (l j) = ms.getD j 0 ∧ near (u j) = ms.getD j 0
instance (B n ms l u) : Decidable (Listed B n ms l u) := by unfold Listed; infer_instance
/-- The listed masses from `a` on are those of a cut geometric number, for all ratios in `[l, h]` and cuts in `[zl, zh]`. -/
def Tails (B n k : ℕ) (ms : List ℕ) (l h zl zh D U : ℚ) : Prop := 0 < l ∧ zh < 1 ∧ 0 ≤ D ∧ 0 ≤ U ∧ ∀ a < k + 1,
  let M : ℚ := (∑ j ∈ range (n + 1), if a ≤ j then ms.getD j 0 else 0 : ℕ) / 2 ^ B
  (h ^ a - zl) / (1 - zh) - M ≤ D * l ^ (a + 1) ∧ M - (l ^ a - zh) / (1 - zl) ≤ U * l ^ (a + 1)
instance (B n k ms l h zl zh D U) : Decidable (Tails B n k ms l h zl zh D U) := by unfold Tails; infer_instance

theorem Listed.eq {B n ms l u} (h : Listed B n ms l u) {x : Fin (n + 1) → ℝ} (hx : ∀ j, (l j.val : ℝ) ≤ x j ∧ x j ≤ u j.val) :
    restAtZero B (fun j => nearest (x j)) = fun j => ms.getD j.val 0 := by
  have e (j : Fin (n + 1)) (hj : j ≠ 0) : nearest (x j) = ms.getD j.val 0 := by
    obtain ⟨a, b⟩ := h.2 j j.2 fun e => hj (Fin.ext e)
    rw [nearest_eq (hx j).1 (hx j).2 (a.trans b.symm), a]
  funext j
  unfold restAtZero
  split_ifs with hj
  · have s := h.1
    rw [← Fin.sum_univ_eq_sum_range (fun j => ms.getD j 0), ← add_sum_erase _ _ (mem_univ 0), ← filter_ne'] at s
    rw [sum_congr rfl fun i hi => e i (mem_filter.1 hi).2, hj]
    omega
  · exact e j hj
theorem Listed.sum {B n ms l u} (h : Listed B n ms l u) : ∑ j : Fin (n + 1), ms.getD j.val 0 = 2 ^ B :=
  (Fin.sum_univ_eq_sum_range (fun j => ms.getD j 0) _).trans h.1

theorem Tails.fits {B n k ms l h zl zh D U} (t : Tails B n k ms l h zl zh D U) {d : PMF (Fin (n + 1))}
    (hd : ∀ j, (d j).toReal = (ms.getD j.val 0 : ℝ) / 2 ^ B) {R z : ℝ} (hl : (l : ℝ) ≤ R) (hh : R ≤ h) (h1 : (zl : ℝ) ≤ z) (h2 : z ≤ zh) {a : ℕ}
    (ha : a ≤ k) (hz : z ≤ R ^ a) : Fits d R z D U a := by
  obtain ⟨l0, z1, D0, U0, t⟩ := t
  obtain ⟨a1, a2⟩ := t a (by omega)
  have a1 := (Rat.cast_le (K := ℝ)).2 a1
  have a2 := (Rat.cast_le (K := ℝ)).2 a2
  have l0 : (0 : ℝ) < l := by exact_mod_cast l0
  have z1 : (zh : ℝ) < 1 := by exact_mod_cast z1
  have D0 : (0 : ℝ) ≤ D := by exact_mod_cast D0
  have U0 : (0 : ℝ) ≤ U := by exact_mod_cast U0
  have e : from' d a = ((∑ j ∈ range (n + 1), if a ≤ j then ms.getD j 0 else 0 : ℕ) : ℝ) / 2 ^ B := by
    rw [from', sum_filter, ← Fin.sum_univ_eq_sum_range (fun j => if a ≤ j then ms.getD j 0 else 0), Nat.cast_sum, sum_div]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp [hd]
  simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] at a1 a2
  rw [Fits, e]
  have p : (l : ℝ) ^ (a + 1) ≤ R ^ (a + 1) := by gcongr
  have R0 := l0.trans_le hl
  have pl : (l : ℝ) ^ a ≤ R ^ a := by gcongr
  have ph : R ^ a ≤ (h : ℝ) ^ a := by gcongr
  have up : (R ^ a - z) / (1 - z) ≤ (h ^ a - zl) / (1 - zh) := div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  have dn : ((l : ℝ) ^ a - zh) / (1 - zl) ≤ (R ^ a - z) / (1 - z) := by
    rcases le_total 0 ((l : ℝ) ^ a - zh) with s | s
    · exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    · exact (div_nonpos_of_nonpos_of_nonneg s (by linarith)).trans (div_nonneg (by linarith) (by linarith))
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left p D0, mul_le_mul_of_nonneg_left p U0]

/-- The test on `N = n + 1` masses on top of a number with the errors `e`, which leaves the errors `e'`. The ratio is `exp (-a)`. -/
def StepOk (a : ℚ) (B n : ℕ) (ms : List ℕ) (e e' : ℕ × ℕ) : Prop :=
  let c := (1 - lo a) / (1 - hi a ^ (n + 1))
  0 ≤ a ∧ a ≤ 1 / 40 ∧ Tails B n (n + 1) ms (lo a) (hi a) (lo a ^ (n + 1)) (hi a ^ (n + 1)) ((e'.1 - c * e.1) / 2 ^ 80) ((e'.2 - c * e.2) / 2 ^ 80)
instance (a B n ms e e') : Decidable (StepOk a B n ms e e') := by unfold StepOk; infer_instance

theorem StepOk.near {a B n ms e e'} (ok : StepOk a B n ms e e') {r : ℝ} {M : ℕ} {p : PMF ℕ} (h : Near r M p (e.1 / 2 ^ 80) (e.2 / 2 ^ 80))
    (r0 : 0 < r) (r1 : r < 1) (hM : 0 < M) (hr : r ^ M = Real.exp (-a)) {d : PMF (Fin (n + 1))}
    (hd : ∀ j, (d j).toReal = (ms.getD j.val 0 : ℝ) / 2 ^ B) : Near r (M * (n + 1)) (atop p M d) (e'.1 / 2 ^ 80) (e'.2 / 2 ^ 80) := by
  obtain ⟨a0, a1, t⟩ := ok
  obtain ⟨hl, hh⟩ := encl a0 a1
  rw [← hr] at hl hh
  have l0 : (0 : ℝ) < lo a := by exact_mod_cast t.1
  have z1 : ((hi a ^ (n + 1) : ℚ) : ℝ) < 1 := by exact_mod_cast t.2.1
  have R0 : 0 < r ^ M := pow_pos r0 _
  have R1 : r ^ M ≤ 1 := pow_le_one₀ r0.le r1.le
  have zl : ((lo a ^ (n + 1) : ℚ) : ℝ) ≤ (r ^ M) ^ (n + 1) := by push_cast; gcongr
  have zh : (r ^ M) ^ (n + 1) ≤ ((hi a ^ (n + 1) : ℚ) : ℝ) := by push_cast; gcongr
  have := h.digit (c := ((1 - lo a) / (1 - hi a ^ (n + 1)) : ℚ)) r0 r1 hM
    ⟨by positivity, by positivity, by exact_mod_cast t.2.2.1, by exact_mod_cast t.2.2.2.1⟩
    (by rw [Rat.cast_div, Rat.cast_sub, Rat.cast_sub, Rat.cast_one]; exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)) d
    fun b hb => t.fits hd hl hh zl zh hb (pow_le_pow_of_le_one R0.le R1 hb)
  convert this using 1 <;> push_cast <;> ring

/-- `L`. -/
def circleQ (r : Row) : ℚ := 3 * 2 ^ (2 * r.n) / ((match r with | .twoSmall => 34 / 5 | _ => 8) * r.k₁ * 8380417)
/-- The test on the digits from the bit `s` on. -/
def Chain (L : ℚ) : ℕ → List (ℕ × ℕ) → List (List ℕ × ℕ × ℕ) → ℕ × ℕ → ℕ × ℕ → Prop
  | _, [], _, e, e' => e = e'
  | _, _ :: _, [], _, _ => False
  | s, d :: l, x :: xs, e, e' => let a := 2 ^ s * L / 2 ^ 22; let n := 2 ^ d.1 - 1
    Listed (d.1 + d.2) n x.1 (fun j => 2 ^ (d.1 + d.2) * lo a ^ j / ∑ i ∈ range (n + 1), hi a ^ i)
      (fun j => 2 ^ (d.1 + d.2) * hi a ^ j / ∑ i ∈ range (n + 1), lo a ^ i) ∧ StepOk a (d.1 + d.2) n x.1 e x.2 ∧ Chain L (s + d.1) l xs x.2 e'
instance Chain.dec (L : ℚ) : ∀ s l xs e e', Decidable (Chain L s l xs e e')
  | _, [], _, e, e' => inferInstanceAs (Decidable (e = e'))
  | _, _ :: _, [], _, _ => instDecidableFalse
  | s, d :: l, x :: xs, _, e' => have := Chain.dec L (s + d.1) l xs x.2 e'; by unfold Chain; infer_instance

/-- Bounds on `exp (-8 a)`. -/
def lo8 (a : ℚ) : ℚ := (⌊lo a ^ 8 * 2 ^ 120⌋ : ℚ) / 2 ^ 120
def hi8 (a : ℚ) : ℚ := (⌈hi a ^ 8 * 2 ^ 120⌉ : ℚ) / 2 ^ 120
theorem encl8 {a : ℚ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 40) (l0 : 0 ≤ lo a) : (lo8 a : ℝ) ≤ Real.exp (-(8 * a)) ∧ Real.exp (-(8 * a)) ≤ hi8 a := by
  obtain ⟨hl, hh⟩ := encl h0 h1
  have l0 : (0 : ℝ) ≤ lo a := by exact_mod_cast l0
  have e : Real.exp (-(8 * a)) = Real.exp (-a) ^ 8 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have a1 : lo8 a ≤ lo a ^ 8 := by rw [lo8, div_le_iff₀ (by positivity)]; exact Int.floor_le _
  have a2 : hi a ^ 8 ≤ hi8 a := by rw [hi8, le_div_iff₀ (by positivity)]; exact Int.le_ceil _
  have a1 := (Rat.cast_le (K := ℝ)).2 a1
  have a2 := (Rat.cast_le (K := ℝ)).2 a2
  push_cast at a1 a2
  rw [e]
  exact ⟨a1.trans (by gcongr), le_trans (by have := Real.exp_pos (-(a : ℝ)); gcongr) a2⟩

/-- The bounds on the error after the fair bit, in units of `2^-80`. -/
def bitData : Row → ℕ × ℕ
  | .three => (1024, 107353520119377399)
  | .two => (1024, 214707192767710835)
  | .twoFine => (1024, 214707192767710835)
  | .twoSmall => (1024, 123427857116634471)
/-- The masses of each digit, and the bounds on the error after it. -/
def lowData : Row → List (List ℕ × ℕ × ℕ)
  | .three => [([134218443, 134218348, 134218252, 134218157, 134218062, 134217966, 134217871, 134217776, 134217680, 134217585, 134217490, 134217394,
      134217299, 134217204, 134217108, 134217013], 65900775725734, 6986379475073891),
    ([4295724028, 4295675201, 4295626375, 4295577549, 4295528723, 4295479899, 4295431075, 4295382251, 4295333428, 4295284605, 4295235783,
      4295186962, 4295138141, 4295089321, 4295040501, 4294991682, 4294942863, 4294894045, 4294845227, 4294796410, 4294747594, 4294698778,
      4294649963, 4294601148, 4294552334, 4294503520, 4294454707, 4294405895, 4294357083, 4294308271, 4294259460, 4294210650], 14448895531575, 220314647350679),
    ([138215211915, 138164948415, 138114703196, 138064476250, 138014267569, 137964077147, 137913904978, 137863751054, 137813615369,
      137763497916, 137713398689, 137663317682, 137613254887, 137563210298, 137513183908, 137463175710, 137413185699, 137363213867,
      137313260208, 137263324715, 137213407382, 137163508202, 137113627168, 137063764274, 137013919513, 136964092879, 136914284365,
      136864493964, 136814721670, 136764967476, 136715231376, 136665513363], 1321578841887, 6923725351586)]
  | .two => [([134219158, 134218968, 134218777, 134218586, 134218395, 134218205, 134218014, 134217823, 134217633, 134217442, 134217251, 134217061,
      134216870, 134216679, 134216488, 134216298], 225776903952348, 13605510768098432),
    ([2147849808, 2147800981, 2147752156, 2147703331, 2147654508, 2147605686, 2147556865, 2147508046, 2147459227, 2147410409, 2147361593,
      2147312778, 2147263964, 2147215150, 2147166338, 2147117528], 61560176953435, 865230001370841),
    ([34453549701, 34441020285, 34428495426, 34415975121, 34403459369, 34390948169, 34378441518, 34365939416, 34353441860, 34340948849,
      34328460382, 34315976456, 34303497070, 34291022222, 34278551910, 34266086134], 5375034448242, 55917557757086),
    ([1201567857481, 1194595477920, 1187663557224, 1180771860625, 1173920154713, 1167108207433, 1160335788077, 1153602667274, 1146908616985,
      1140253410494, 1133636822401, 1127058628614, 1120518606341, 1114016534082, 1107552191623, 1101125360030, 1094735821635,
      1088383360037, 1082067760089, 1075788807892, 1069546290789, 1063339997357, 1057169717399, 1051035241940, 1044936363214,
      1038872874664, 1032844570930, 1026851247843, 1020892702421, 1014968732857, 1009079138517, 1003223719931], 183560903235, 2044978106473)]
  | .twoFine => [([134219158, 134218968, 134218777, 134218586, 134218395, 134218205, 134218014, 134217823, 134217633, 134217442, 134217251, 134217061,
      134216870, 134216679, 134216488, 134216298], 225776903952348, 13605510768098432),
    ([2147849808, 2147800981, 2147752156, 2147703331, 2147654508, 2147605686, 2147556865, 2147508046, 2147459227, 2147410409, 2147361593,
      2147312778, 2147263964, 2147215150, 2147166338, 2147117528], 61560176953435, 865230001370841),
    ([34453549701, 34441020285, 34428495426, 34415975121, 34403459369, 34390948169, 34378441518, 34365939416, 34353441860, 34340948849,
      34328460382, 34315976456, 34303497070, 34291022222, 34278551910, 34266086134], 5375034448242, 55917557757086),
    ([574075919780, 570744709489, 567432829328, 564140167129, 560866611375, 557612051198, 554376376369, 551159477303, 547961245050,
      544781571290, 541620348333, 538477469114, 535352827190, 532246316735, 529157832535, 526087269990], 406250212723, 3738716980303)]
  | .twoSmall => [([134218550, 134218441, 134218331, 134218221, 134218112, 134218002, 134217892, 134217783, 134217673, 134217564, 134217454, 134217344,
      134217235, 134217125, 134217015, 134216906], 169220184725352, 7833854836847348),
    ([2147694134, 2147666069, 2147638003, 2147609937, 2147581871, 2147553806, 2147525741, 2147497676, 2147469612, 2147441548, 2147413485,
      2147385422, 2147357359, 2147329297, 2147301235, 2147273173], 10577308767100, 559772166264384),
    ([34413647908, 34406452954, 34399259504, 34392067559, 34384877117, 34377688178, 34370500743, 34363314810, 34356130379, 34348947451,
      34341766024, 34334586099, 34327407675, 34320230752, 34313055329, 34305881406], 2754539743339, 35040687185057),
    ([563657407319, 561774835147, 559898550623, 558028532743, 556164760579, 554307213270, 552455870025, 550610710124, 548771712914,
      546938857813, 545112124305, 543291491947, 541476940360, 539668449235, 537865998331, 536069567473], 389476974014, 2311376030234)]
/-- The masses of `E_hi`. -/
def highData : Row → List ℕ
  | .three => [26057372076766, 25755841436507, 25457800047844, 25163207533860, 24872023984874, 24584209953033, 24299726446966, 24018534926501,
      23740597297448, 23465875906432, 23194333535798, 22925933398565, 22660639133443, 22398414799908, 22139224873333, 21883034240174,
      21629808193214, 21379512426861, 21132113032501, 20887576493902, 20645869682677, 20406959853792, 20170814641134, 19937402053123,
      19706690468379, 19478648631438, 19253245648518, 19030450983336, 18810234452964, 18592566223749, 18377416807264, 18164757056319,
      17954558161007, 17746791644804, 17541429360712, 17338443487442, 17137806525649, 16939491294204, 16743470926513, 16549718866878,
      16358208866895, 16168914981904, 15981811567471, 15796873275912, 15614075052865, 15433392133889, 15254800041113, 15078274579918,
      14903791835663, 14731328170440, 14560860219875, 14392364889961, 14225819353931, 14061201049165, 13898487674132, 13737657185370,
      13578687794500, 13421557965274, 13266246410656, 13112732089941, 12960994205901, 12811012201970, 12662765759459, 12516234794801,
      12371399456834, 12228240124110, 12086737402233, 11946872121239, 11808625332992, 11671978308622, 11536912535985, 11403409717155,
      11271451765947, 11141020805466, 11012099165683, 10884669381045, 10758714188105, 10634216523187, 10511159520071, 10389526507710,
      10269301007971, 10150466733402, 10033007585028, 9916907650165, 9802151200271, 9688722688808, 9576606749142, 9465788192458,
      9356252005701, 9247983349547, 9140967556387, 9035190128344, 8930636735308, 8827293212993, 8725145561020, 8624179941019,
      8524382674755, 8425740242274, 8328239280075, 8231866579293, 8136609083915, 8042453889011, 7949388238982, 7857399525835,
      7766475287474, 7676603206012, 7587771106103, 7499966953290, 7413178852378, 7327395045818, 7242603912121, 7158793964275,
      7075953848198, 6994072341192, 6913138350427, 6833140911436, 6754069186631, 6675912463836, 6598660154832, 6522301793926,
      6446827036530, 6372225657765, 6298487551068, 537997884785010]
  | .two => [47827096198933, 39700508331146, 32954757595897, 27355217700130, 22707129107048, 18848825037196, 15646108480201, 12987584642074,
      10780786484287, 8948958595678, 7428387535908, 6166185796220, 5118452300679, 4248745467642, 20756233437617]
  | .twoFine => [50052179101589, 45602013296275, 41547514094301, 37853502567992, 34487927566802, 31421587624992, 28627877594634, 26082557805625,
      23763543749792, 21650714464304, 19725737951811, 17971912122580, 16374019878535, 14918197081868, 13591812262620, 12383357021529,
      11282346177219, 10279226791355, 9365295282417, 8532621908939, 7773981966975, 7082793104841, 6453058211236, 5879313381204,
      5356580508483, 4880324092876, 4446411887917, 4051079047367, 3690895459464, 3362735985500, 34458835430270]
  | .twoSmall => [29341397704387, 27812100803277, 26362512068606, 24988477047569, 23686057820738, 22451521716163, 21281330611716, 20172130794997,
      19120743351755, 18124155055268, 17179509730580, 16284100068837, 15435359868267, 14630856679568, 13868284834625, 13145458838571,
      12460307106263, 11810866025219, 11195274327995, 10611767757879, 10058674012622, 9534407951688, 9037467053325, 8566427108406,
      8119938138710, 7696720527953, 7295561354464, 6915310915011, 6554879429808, 6213233919252, 112995120797793]
/-- The bound on the relative error of the tail. -/
def errQ : Row → ℚ | .three => 131 / 100 / 2 ^ 44 | .twoSmall => 1 / 2 ^ 43 | _ => 131 / 100 / 2 ^ 42
/-- The errors of `E_lo`. -/
def lowErr (r : Row) : ℕ × ℕ := ((lowData r).getLastD default).2
/-- All tests of one row. -/
def RowOk (r : Row) : Prop := let a := circleQ r / (8 * r.cells); let l := lo8 a; let h := hi8 a; let B := 44 + Nat.log 2 r.cells
  StepOk (circleQ r / 2 ^ 22) 1 1 [1, 1] (0, 0) (bitData r) ∧ Chain (circleQ r) 1 r.digits (lowData r) (bitData r) (lowErr r) ∧
  (0 ≤ a ∧ a ≤ 1 / 40 ∧ 0 ≤ lo a ∧ h ≤ 1) ∧ 2 ^ B = 2 ^ 44 * r.cells ∧ 2 ^ (1 + (r.digits.map (·.1)).sum) = 2 ^ 22 / r.cells ∧
  2 ^ 22 / r.cells * r.cells = 2 ^ 22 ∧
  Listed B r.top (highData r) (fun j => 2 ^ 44 * r.cells * l ^ j * if j = r.top then 1 else 1 - h)
    (fun j => 2 ^ 44 * r.cells * h ^ j * if j = r.top then 1 else 1 - l) ∧
  Tails B r.top r.top (highData r) l h 0 0 (errQ r - (1 - l) * ((lowErr r).1 / 2 ^ 80)) (errQ r - (1 - l) * ((lowErr r).2 / 2 ^ 80))
instance (r : Row) : Decidable (RowOk r) := by unfold RowOk; infer_instance

theorem ok_three : RowOk .three := by decide +kernel
theorem ok_two : RowOk .two := by decide +kernel
theorem ok_twoFine : RowOk .twoFine := by decide +kernel
theorem ok_twoSmall : RowOk .twoSmall := by decide +kernel
theorem rowOk : ∀ r, RowOk r | .three => ok_three | .two => ok_two | .twoFine => ok_twoFine | .twoSmall => ok_twoSmall

end MoulinTables.Coin
