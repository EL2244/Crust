import MoulinMajority.Proof.RunGauss
/-! # The table of the base Gaussian, entry by entry

The model defines each entry as a sum of floors of real numbers. Here the kernel checks, from bounds on the
exponential function, that the listed integers are these entries. -/
open Moulin.Sampler
namespace MoulinMajority.Run
open Finset Real Shared.Games

/-- The entries 1 to 155 of the table. -/
def gaList : List ℕ := [164999023481687556270983098898619259518, 154744173158230400127560978904502775047, 144577226034341790807129372508625183078,
  134555113002864087552149335666501526376, 124732308045233947481727924720780657214, 115159943321290322796604892293215104962,
  105885017451683011099196260529136568474, 96949717226129882015880125893121443340, 88390868624243344766529691063342624931,
  80239528186958431877443639035361238572, 72520720658677501121500956345018223436, 65253323671727617579029954158660374624,
  58450095296412106481826064946344553092, 52117835742302318646812895922555032783, 46257670548892865892488719155501579891,
  40865439386441514001155342482561469184, 35932172196078366417360112450933356445, 31444632880281901330785959745734040159,
  27385910112212392234605654006889116324, 23736035023609029694550398452590494015, 20472606476949594285299767769032601561,
  17571406219280544164135031271862526232, 15006988322089693501558272010313270595, 12753229791041299253183431531260690234,
  10783831935174514202751263558212208206, 9072764875967655061519492875251696786, 7594650323058848993584564970833526463,
  6325080333382042506319319957039957191, 5240872113317665252302403305897508182, 4320260951906843675380111851003115017,
  3543035043924920025012327385955522057, 2890617254336556003157468157843284524, 2346099790879147630867569610852829752,
  1894238307541802494471664135314247213, 1521412190971244417298845107388292034, 1215557727049749166134163919578187457,
  966080555151033721508861181446085809, 763753344771181716846613935074355935, 600604024859697854799549274971479453,
  469799208772352828609329335657849202, 365526730918686754381559881283819341, 282880482189386842724531845158908090,
  217750030417495579507223636542854040, 166716862538843046605939372983451189, 126958502894116767062821843277651273,
  96161257003383790943365700732603671, 72441906335008970849257441671426853, 54278336681852600622496029887579630,
  40448816761751245063062976088731286, 29979447995251367561242579449480989, 22099172817917998680557664587091743,
  16201648210157557339576211765230392, 11813254006157407312361864448735309, 8566502904688589364838824008458773,
  6178142553374709152059520587911306, 4431282144688810501167495629939924, 3160930238318283545148528590362635,
  2242391709226122616772478931674686, 1582035592535169898650654516788101, 1110008936521813134924696619224214,
  774532256233729769411263540059212, 537468237846731990541360086190183, 370906041395174793774273794454686,
  254548448217507172624227826258603, 173728138158197098093649876627837, 117912770769626181005789980148462,
  79586677177100736240955832464737, 53420347037660993073740877099505, 35658072842249871826827934031973,
  23669656528277686726687751607440, 15624536003770117146439701390489, 10256557277715613662699128330126,
  6695356086543826946779212731197, 4346319794475585271202981028171, 2805717870718539995438246872476,
  1801105231664979831688454679608, 1149755359472104967501039561825, 729863437658296895917211481872,
  460729665008677333170207558784, 289212980997185369543356157386, 180532378631055452428920511238,
  112061611347771902482421760507, 69170643632738783846947995562, 42456947103287985239337693131,
  25914124077463358575880965554, 15728380188759562831242511111, 9492706608932375224666839166,
  5697097444045615098341900166, 3399959408327105718229658932, 2017666144074010454848416497,
  1190637058714667271930192177, 698655450869927899301701139, 407661176196162391125473157,
  236530638950398251378370430, 136466589109082303248336593, 78291624114103455293200342,
  44663574613304059718537087, 25336117508696058109040620, 14291383765243946720915919,
  8015956849915522315984547, 4470772740130508165915928, 2479449305769963407456217,
  1367327623667990845541361, 749780214832925073930718, 408826212885977021894068,
  221659430872991675245751, 119502168210479541890882, 64062935131333899850000,
  34149060243427199089759, 18100516708843167500607, 9539879961330217089945,
  4999585645064501527317, 2605335977473442516245, 1349993113623830332418,
  695563756618936766635, 356352168087417267502, 181534194832832289679,
  91954624742739625590, 46315284320281718563, 23195848196109757017,
  11551300920919352445, 5719865481417324427, 2816271898136951093,
  1378785722584589495, 671200070319453986, 324892606222848887,
  156372323583382328, 74836211652629295, 35611901874292466,
  16850377809391388, 7927839690914865, 3708774830646968,
  1725186775190709, 797942288732945, 366974781838103,
  167814703734466, 76304917461329, 34498756649611,
  15508950773045, 6932487025190, 3081221341700,
  1361705440815, 598368280075, 261442605309,
  113579677594, 49060029800, 21068143366,
  8993346325, 3814476385, 1605975072,
  669561258, 274790065, 109315751,
  40351628, 11774187]
/-- Entry k of the table, for k from 1, and 0 past its end. -/
def gaTab (k : ℕ) : ℕ := gaList.getD (k - 1) 0

noncomputable def rho : ℝ := exp (-(25 / 8712))
def rhoLo : ℕ := 115460287959614208611006024517704649605698989881878897704154471829404712068414
def seriesLo : ℚ := ∑ m ∈ range 30, (25 / 8712 : ℚ) ^ m / m.factorial
def seriesHi : ℚ := seriesLo + (25 / 8712 : ℚ) ^ 30 * (30 + 1) / ((30 : ℕ).factorial * 30)
theorem series_checks : (rhoLo : ℚ) / (2 ^ 256 : ℕ) ≤ seriesHi⁻¹ ∧ seriesLo⁻¹ ≤ (rhoLo + 1 : ℕ) / (2 ^ 256 : ℕ) ∧ 0 < seriesLo := by
  decide +kernel

theorem rho_bounds : (rhoLo : ℝ) / (2 ^ 256 : ℕ) ≤ rho ∧ rho ≤ (rhoLo + 1 : ℕ) / (2 ^ 256 : ℕ) := by
  have h0 : (0 : ℝ) ≤ 25 / 8712 := by norm_num
  have hlo : ((seriesLo : ℚ) : ℝ) ≤ exp (25 / 8712) := by
    have := Real.sum_le_exp_of_nonneg h0 30
    simpa only [seriesLo, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] using this
  have hhi : exp (25 / 8712) ≤ ((seriesHi : ℚ) : ℝ) := by
    have := Real.exp_bound' h0 (by norm_num) (n := 30) (by norm_num)
    simpa only [seriesHi, seriesLo, Rat.cast_add, Rat.cast_mul, Rat.cast_one, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_natCast, Nat.cast_ofNat] using this
  obtain ⟨c1, c2, c3⟩ := series_checks
  have d1 : (((rhoLo : ℚ) / (2 ^ 256 : ℕ) : ℚ) : ℝ) ≤ ((seriesHi⁻¹ : ℚ) : ℝ) := Rat.cast_le.2 c1
  have d2 : ((seriesLo⁻¹ : ℚ) : ℝ) ≤ ((((rhoLo + 1 : ℕ) : ℚ) / (2 ^ 256 : ℕ) : ℚ) : ℝ) := Rat.cast_le.2 c2
  have d3 : (0 : ℝ) < ((seriesLo : ℚ) : ℝ) := Rat.cast_pos.2 c3
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_inv] at d1 d2
  unfold rho
  rw [exp_neg]
  exact ⟨d1.trans (inv_anti₀ (exp_pos _) hhi), (inv_anti₀ d3 hlo).trans d2⟩

theorem floor_pow_le (a b n : ℕ) (x : ℝ) (h : (a : ℝ) / b ≤ x) : ((a ^ n * b / b ^ n : ℕ) : ℝ) ≤ b * x ^ n := by
  refine Nat.cast_div_le.trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_comm, mul_div_assoc, ← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h n) (Nat.cast_nonneg b)
theorem le_floor_pow (a b n : ℕ) (x : ℝ) (hx : 0 ≤ x) (h : x ≤ (a : ℝ) / b) :
    b * x ^ n ≤ ((a ^ n * b / b ^ n + 1 : ℕ) : ℝ) := by
  have e := Nat.lt_floor_add_one (((a ^ n * b : ℕ) : ℝ) / ((b ^ n : ℕ) : ℝ))
  rw [Nat.floor_div_eq_div] at e
  rw [Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ e.le
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_comm ((a : ℝ) ^ n), mul_div_assoc, ← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h n) (Nat.cast_nonneg b)

def lo (k : ℕ) : ℕ := (rhoLo ^ (k * k) * 2 ^ 256) >>> (256 * (k * k))
def hi (k : ℕ) : ℕ := ((rhoLo + 1) ^ (k * k) * 2 ^ 256) >>> (256 * (k * k)) + 1
theorem r_eq (k : ℕ) : Moulin.Sampler.r 13.2 k = rho ^ (k * k) := by
  unfold Moulin.Sampler.r rho
  rw [← exp_nat_mul, show (13.2 : ℝ) = 66 / 5 by norm_num]
  congr 1
  push_cast
  ring
theorem lo_le (k : ℕ) : (lo k : ℝ) ≤ (2 ^ 256 : ℕ) * Moulin.Sampler.r 13.2 k := by
  rw [r_eq, lo, Nat.shiftRight_eq_div_pow, pow_mul 2 256]
  exact floor_pow_le _ _ _ _ rho_bounds.1
theorem le_hi (k : ℕ) : (2 ^ 256 : ℕ) * Moulin.Sampler.r 13.2 k ≤ (hi k : ℝ) := by
  rw [r_eq, hi, Nat.shiftRight_eq_div_pow, pow_mul 2 256]
  exact le_floor_pow _ _ _ _ (exp_pos _).le rho_bounds.2

def sumLo : ℕ := 1857738939462969971843125065026798539904130640070628208763506826808473792665957
def sumHi : ℕ := 1857738939462969971843125065026798539904130640070628208763506826808473792668999
theorem sum_lo : ∑ k ∈ Icc 1 155, lo k = sumLo := by decide +kernel
theorem sum_hi : ∑ k ∈ Icc 1 155, hi k = sumHi := by decide +kernel
theorem floors : ∀ k ∈ Icc 1 155, 2 ^ 128 * lo k / (2 ^ 256 + 2 * sumHi) = gaTab k - gaTab (k + 1) ∧
    2 ^ 128 * hi k / (2 ^ 256 + 2 * sumLo) = gaTab k - gaTab (k + 1) := by decide +kernel
theorem tails : ∀ k ∈ Icc 1 155, ∑ j ∈ Icc k 155, (gaTab j - gaTab (j + 1)) = gaTab k := by decide +kernel

theorem floor_between (x : ℝ) (a b c d m : ℕ) (h1 : (a : ℝ) / b ≤ x) (h2 : x ≤ (c : ℝ) / d) (e1 : a / b = m) (e2 : c / d = m) :
    ⌊x⌋₊ = m := by
  apply le_antisymm
  · rw [← e2, ← Nat.floor_div_eq_div (K := ℝ)]; exact Nat.floor_mono h2
  · rw [← e1, ← Nat.floor_div_eq_div (K := ℝ)]; exact Nat.floor_mono h1

theorem share_between {B T r Z l h u v : ℝ} (hB : 0 < B) (hT : 0 ≤ T) (hl : 0 ≤ l) (hu : 0 < u) (h1 : l ≤ B * r) (h2 : B * r ≤ h)
    (h3 : u ≤ B * Z) (h4 : B * Z ≤ v) : T * l / v ≤ T * r / Z ∧ T * r / Z ≤ T * h / u := by
  have e : T * r / Z = T * (B * r) / (B * Z) := by rw [mul_left_comm, mul_div_mul_left _ _ hB.ne']
  rw [e]
  exact ⟨div_le_div₀ (mul_nonneg hT (hl.trans h1)) (mul_le_mul_of_nonneg_left h1 hT) (hu.trans_le h3) h4,
    div_le_div₀ (mul_nonneg hT ((hl.trans h1).trans h2)) (mul_le_mul_of_nonneg_left h2 hT) hu h3⟩

theorem scaled_Z (B : ℕ) : (B : ℝ) * Moulin.Sampler.Z 13.2 155 = B + 2 * ∑ k ∈ Icc 1 155, (B : ℝ) * Moulin.Sampler.r 13.2 k := by
  rw [Moulin.Sampler.Z, ← mul_sum]; ring
theorem m_eq (k : ℕ) (hk : k ∈ Icc 1 155) : Moulin.Sampler.m 13.2 155 16 k = gaTab k - gaTab (k + 1) := by
  have h3 : ((2 ^ 256 + 2 * sumLo : ℕ) : ℝ) ≤ (2 ^ 256 : ℕ) * Moulin.Sampler.Z 13.2 155 := by
    rw [scaled_Z, ← sum_lo, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => lo_le j) zero_le_two)
  have h4 : (2 ^ 256 : ℕ) * Moulin.Sampler.Z 13.2 155 ≤ ((2 ^ 256 + 2 * sumHi : ℕ) : ℝ) := by
    rw [scaled_Z, ← sum_hi, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => le_hi j) zero_le_two)
  have hT : ((2 ^ 128 : ℕ) : ℝ) = 256 ^ 16 := by norm_num
  have h := share_between (T := ((2 ^ 128 : ℕ) : ℝ)) (Nat.cast_pos.2 (by positivity)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.2 (by positivity)) (lo_le k) (le_hi k) h3 h4
  unfold Moulin.Sampler.m
  rw [← hT]
  refine floor_between _ _ _ _ _ _ ?_ ?_ (floors k hk).1 (floors k hk).2
  · rw [Nat.cast_mul (2 ^ 128)]; exact h.1
  · rw [Nat.cast_mul (2 ^ 128)]; exact h.2

theorem c_eq (k : ℕ) (hk : k ∈ Icc 1 155) : Moulin.Sampler.c 13.2 155 16 k = gaTab k := by
  rw [Moulin.Sampler.c, ← tails k hk]
  exact sum_congr rfl fun j hj => m_eq j (mem_Icc.2 ⟨(mem_Icc.1 hk).1.trans (mem_Icc.1 hj).1, (mem_Icc.1 hj).2⟩)

theorem gaussAt_eq (s : Stream) (i : ℕ) : gaussAt s i = gaussWith gaTab s i := gaussAt_with gaTab c_eq s i
theorem drawGa_eq (s : ℕ → Stream) (d : ℕ × ℕ) (i : ℕ) : drawGa s d i = drawGaWith gaTab s d i := drawGa_with gaTab c_eq s d i
end MoulinMajority.Run
