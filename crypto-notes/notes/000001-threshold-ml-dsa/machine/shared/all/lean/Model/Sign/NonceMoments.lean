import Model.Sign.NonceAvg
set_option linter.unusedSectionVars false
namespace Sig.Nonce
open Lean.Grind Real Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

noncomputable def radT (a : Nat → Int) (n j : Nat) : ℝ := expPow sgnR n (fun sg => term ((ipL a sg : Int) : ℝ) j)

theorem term_neg_par (x : ℝ) (j : Nat) : term (-x) j = if j % 2 = 0 then term x j else - term x j := by
  induction j with
  | zero => rw [term_zero, term_zero, if_pos rfl]
  | succ j ih =>
    have e1 := term_succ (-x) j
    have e2 := term_succ x j
    have h0 : (j : ℝ) + 1 ≠ 0 := by have := Exp.cast_nonneg (K := ℝ) j; grind
    by_cases h : j % 2 = 0
    · rw [if_pos h] at ih; rw [if_neg (by omega)]; grind
    · rw [if_neg h] at ih; rw [if_pos (by omega)]; grind

theorem radT_succ (a : Nat → Int) (n j : Nat) :
    radT a (n + 1) j = sumTo (j + 1) (fun i =>
      (if i % 2 = 0 then term ((a 0 : Int) : ℝ) i else 0) * radT (fun r => a (r + 1)) n (j - i)) := by
  have inner : ∀ s : Int, expPow sgnR n (fun l => term ((ipL a (s :: l) : Int) : ℝ) j)
      = sumTo (j + 1) (fun i => term ((a 0 * s : Int) : ℝ) i * radT (fun r => a (r + 1)) n (j - i)) := fun s => by
    simp only [ipL, Ring.intCast_add, term_add]
    rw [(mean_sgn.pow n).sumTo]
    exact sumTo_congr (fun i _ => (mean_sgn.pow n).smul _ _)
  show (expPow sgnR n (fun l => term ((ipL a (1 :: l) : Int) : ℝ) j)
    + expPow sgnR n (fun l => term ((ipL a (-1 :: l) : Int) : ℝ) j)) / 2 = _
  rw [inner, inner, ← sumTo_add, Field.div_eq_mul_inv, ← sumTo_mul_right]
  apply sumTo_congr; intro i _
  rw [Int.mul_one, Int.mul_neg, Int.mul_one, Ring.intCast_neg, term_neg_par]
  split <;> grind

theorem term_zero_succ (j : Nat) : term (0 : ℝ) (j + 1) = 0 := by
  have := term_succ (0 : ℝ) j
  have h0 : (j : ℝ) + 1 ≠ 0 := by have := Exp.cast_nonneg (K := ℝ) j; grind
  grind

theorem radT_zero (a : Nat → Int) (j : Nat) : radT a 0 j = if j = 0 then 1 else 0 := by
  show term ((0 : Int) : ℝ) j = _
  rw [Ring.intCast_zero]
  cases j with
  | zero => exact term_zero _
  | succ j => exact term_zero_succ j

theorem radT_odd (n : Nat) : ∀ (a : Nat → Int) (j : Nat), j % 2 = 1 → radT a n j = 0 := by
  induction n with
  | zero => intro a j hj; rw [radT_zero, if_neg (by omega)]
  | succ n ih =>
    intro a j hj
    rw [radT_succ]
    apply sumTo_eq_zero; intro i hi
    split
    · rw [ih _ _ (by omega), Semiring.mul_zero]
    · exact Semiring.zero_mul _

theorem sum_even {R : Type _} [CommRing R] (f : Nat → R) (n : Nat) :
    sumTo n (fun j => if j % 2 = 0 then f (j / 2) else 0) = sumTo ((n + 1) / 2) f := by
  induction n with
  | zero => rw [sumTo_zero]; exact (sumTo_zero f).symm
  | succ n ih =>
    rw [sumTo_succ, ih]
    split
    · rw [show (n + 1 + 1) / 2 = n / 2 + 1 by omega, show (n + 1) / 2 = n / 2 by omega, sumTo_succ]
    · rw [show (n + 1 + 1) / 2 = (n + 1) / 2 by omega]; grind

theorem radT_even (a : Nat → Int) (n k : Nat) :
    radT a (n + 1) (2 * k) = sumTo (k + 1) (fun i =>
      term ((a 0 : Int) : ℝ) (2 * i) * radT (fun r => a (r + 1)) n (2 * (k - i))) := by
  have := sum_even (fun i => term ((a 0 : Int) : ℝ) (2 * i) * radT (fun r => a (r + 1)) n (2 * (k - i))) (2 * k + 1)
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega] at this
  rw [radT_succ, ← this]
  apply sumTo_congr; intro i hi
  split
  · rw [show 2 * (i / 2) = i by omega, show 2 * (k - i / 2) = 2 * k - i by omega]
  · exact Semiring.zero_mul _

def cL : List Int := [61234458376886086861524070385274672740778091784697328983823014963978384987221689274204160000000000000000, 30617229188443043430762035192637336370389045892348664491911507481989192493610844637102080000000000000000, 2551435765703586952563502932719778030865753824362388707659292290165766041134237053091840000000000000000, 85047858856786231752116764423992601028858460812079623588643076338858868037807901769728000000000000000, 1518711765299754138430656507571296446943901085929993278368626363193908357817998245888000000000000000, 16874575169997268204785072306347738299376678732555480870762515146598981753533313843200000000000000, 127837690681797486399886911411725290146793020701177885384564508686355922375252377600000000000000, 702404893856030145054323689075413682125236377478999370244859937837120452611276800000000000000, 2926687057733458937726348704480890342188484906162497376020249740988001885880320000000000000, 9564336789978623979497871583270883471204199039746723451046567781006542110720000000000000, 25169307342049010472362819955976009134747892209859798555385704686859321344000000000000, 54479020220885304052733376528086599858761671449912983886116243910950912000000000000, 98693877211748739225966261826243840323843607699117724431370007085056000000000000, 151836734171921137270717325886528985113605550306334960663646164746240000000000, 200842240968149652474493817310223525282547024214728783946621911040000000000, 230853150538103048821257261276118994577640257718079062007611392000000000, 232714869494055492763364174673507050985524453344837764120576000000000, 207410757124826642391590173505799510682285609041744887808000000000, 164611712003830668564754105956983738636734610350591180800000000, 117078031297176862421588980054753725915173976067276800000000, 75050020062292860526659602599201106355880753889280000000, 43583054623863449783193729732404823667758858240000000, 23035441133120216587311696475901069591838720000000, 11128232431459041829619177041498101252096000000, 4932727141604185208164528830451286016000000, 2013358016981300084965113808347463680000, 759184772617383139127116820643840000, 265263722088533591588789944320000, 86124585093679737528827904000, 26050993676249164406784000, 7359037761652306329600, 1945805859770572800, 482590739030400, 112492013760, 24690960, 5112, 1]

theorem cL_spec : ∀ i, i < 37 → cL.getD i 0 * (fact (2 * i) : Nat) = (fact 72 : Nat) ∧ 0 ≤ cL.getD i 0 := by
  decide +kernel

def pInt (a : Nat → Int) : Nat → Nat → Int
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => sumTo (k + 1) (fun i => cL.getD i 0 * (a 0 * a 0) ^ i * pInt (fun r => a (r + 1)) n (k - i))

theorem pInt_cast (n : Nat) : ∀ (a : Nat → Int) (k : Nat), k < 37 →
    ((pInt a n k : Int) : ℝ) = ((fact 72 : Nat) : ℝ) ^ n * radT a n (2 * k) := by
  induction n with
  | zero =>
    intro a k _
    rw [pInt, radT_zero, Semiring.pow_zero, Semiring.one_mul]
    by_cases h : k = 0
    · rw [if_pos h, if_pos (by omega), Ring.intCast_one]
    · rw [if_neg h, if_neg (by omega), Ring.intCast_zero]
  | succ n ih =>
    intro a k hk
    rw [pInt, intCast_sumTo, radT_even, ← sumTo_mul_left]
    apply sumTo_congr; intro i hi
    have c := congrArg (fun z : Int => (z : ℝ)) (cL_spec i (by omega)).1
    simp only [Ring.intCast_mul, Ring.intCast_natCast] at c
    have h1 : ((fact (2 * i) : Nat) : ℝ) ≠ 0 := Noise.cast_ne (fact_pos _)
    rw [Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_pow, Ring.intCast_mul, ih _ _ (by omega), term,
      Noise.pow_mul', Semiring.pow_two, Semiring.pow_succ]
    generalize ((fact 72 : Nat) : ℝ) = F at *
    generalize (((a 0 : Int) : ℝ) * ((a 0 : Int) : ℝ)) ^ i = w
    generalize F ^ n = G
    rw [← c]; grind

theorem pInt_nonneg (n : Nat) : ∀ (a : Nat → Int) (k : Nat), k < 37 → 0 ≤ pInt a n k := by
  induction n with
  | zero => intro a k _; rw [pInt]; split <;> omega
  | succ n ih =>
    intro a k hk
    rw [pInt]
    have sq : 0 ≤ a 0 * a 0 := by
      rcases Int.le_total 0 (a 0) with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    exact sumTo_nonneg (fun i hi => Int.mul_nonneg
      (Int.mul_nonneg (cL_spec i (by omega)).2 (Int.pow_nonneg sq)) (ih _ _ (by omega)))

def val (B : Int) (f : Nat → Int) (n : Nat) : Int := sumTo n (fun k => f k * B ^ k)

theorem val_conv (B : Int) (f g : Nat → Int) (n : Nat) :
    val B (fun k => sumTo (k + 1) (fun i => f i * g (k - i))) n
      = sumTo n (fun i => f i * B ^ i * val B g (n - i)) := by
  induction n with
  | zero => rw [val, sumTo_zero, sumTo_zero]
  | succ n ih =>
    rw [val, sumTo_succ, ← val, ih, ← sumTo_mul_right]
    have e : sumTo n (fun i => f i * B ^ i * val B g (n - i))
        = sumTo (n + 1) (fun i => f i * B ^ i * val B g (n - i)) := by
      rw [sumTo_succ, Nat.sub_self, val, sumTo_zero]; omega
    rw [e, ← sumTo_add]
    apply sumTo_congr; intro i hi
    rw [show n + 1 - i = n - i + 1 by omega, val, val, sumTo_succ]
    have : B ^ n = B ^ i * B ^ (n - i) := by rw [← Int.pow_add]; congr 1; omega
    rw [this]
    clear this e ih
    generalize sumTo (n - i) (fun k => g k * B ^ k) = s
    generalize B ^ i = x
    generalize B ^ (n - i) = y
    grind

theorem val_split (B : Int) (g : Nat → Int) (m j : Nat) :
    val B g (m + j) = val B g m + B ^ m * val B (fun k => g (m + k)) j := by
  rw [val, sumTo_split, val, val, ← sumTo_mul_left]
  congr 1
  exact sumTo_congr (fun k _ => by rw [Int.pow_add]; grind)

theorem val_mul_mod (B : Int) (f g : Nat → Int) (n : Nat) :
    val B (fun k => sumTo (k + 1) (fun i => f i * g (k - i))) n % B ^ n = (val B f n * val B g n) % B ^ n := by
  rw [val_conv, val, ← sumTo_mul_right]
  apply sumTo_emod; intro i hi
  have h := val_split B g (n - i) i
  rw [show n - i + i = n by omega] at h
  have e : B ^ n = B ^ i * B ^ (n - i) := by rw [← Int.pow_add]; congr 1; omega
  rw [h, show f i * B ^ i * (val B g (n - i) + B ^ (n - i) * val B (fun k => g (n - i + k)) i)
    = f i * B ^ i * val B g (n - i) + B ^ n * (f i * val B (fun k => g (n - i + k)) i) by rw [e]; grind,
    Int.add_mul_emod_self_left]

theorem val_range {B : Int} {f : Nat → Int} {n : Nat} (h : ∀ k, k < n → 0 ≤ f k ∧ f k < B) :
    0 ≤ val B f n ∧ val B f n < B ^ n := by
  induction n with
  | zero => rw [val, sumTo_zero]; simp
  | succ n ih =>
    have a := ih (fun k hk => h k (by omega))
    have b := h n (by omega)
    have c := Int.mul_le_mul_of_nonneg_right (show f n + 1 ≤ B by omega) (show 0 ≤ B ^ n by omega)
    have d := Int.mul_nonneg b.1 (show 0 ≤ B ^ n by omega)
    rw [val, sumTo_succ, ← val, Int.pow_succ, Int.mul_comm (B ^ n) B]
    rw [Int.add_mul] at c
    omega

theorem val_digit {B : Int} {f : Nat → Int} {n k : Nat} (h : ∀ k, k < n → 0 ≤ f k ∧ f k < B) (hk : k < n) :
    val B f n / B ^ k % B = f k := by
  have r := val_range (B := B) (f := f) (n := k) (fun j hj => h j (by omega))
  have s := val_split B f k (n - k - 1 + 1)
  rw [show k + (n - k - 1 + 1) = n by omega] at s
  have t := val_split B (fun j => f (k + j)) 1 (n - k - 1)
  rw [show 1 + (n - k - 1) = n - k - 1 + 1 by omega, val, val, sumTo_succ _ (fun j => f (k + j) * B ^ j)] at t
  have b := h k hk
  rw [s, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt r.1 r.2, Int.zero_add, val, sumTo_succ, t,
    sumTo_succ, sumTo_zero, Int.pow_one, Int.add_mul_emod_self_left]
  simp only [Nat.add_zero, Int.pow_zero, Int.mul_one, Int.zero_add]
  exact Int.emod_eq_of_lt b.1 b.2

def horner (x : Int) : List Int → Int
  | [] => 0
  | c :: cs => c + x * horner x cs

theorem horner_eq (x : Int) (l : List Int) : horner x l = sumTo l.length (fun i => l.getD i 0 * x ^ i) := by
  induction l with
  | nil => rw [List.length_nil, sumTo_zero]; rfl
  | cons c l ih =>
    rw [List.length_cons, sumTo_succ', horner, ih, ← sumTo_mul_left]
    congr 1
    · simp
    · exact sumTo_congr (fun i _ => by simp only [List.getD_cons_succ, Int.pow_succ]; grind)

def packed (B M : Int) (a : Nat → Int) : Nat → Int
  | 0 => 1
  | n + 1 => horner (a 0 * a 0 * B) cL * packed B M (fun r => a (r + 1)) n % M

theorem packed_eq (B : Int) (n : Nat) : ∀ a : Nat → Int,
    val B (pInt a n) 37 % B ^ 37 = packed B (B ^ 37) a n % B ^ 37 := by
  induction n with
  | zero =>
    intro a
    rw [val, sumTo_single 37 0 _ (by omega) (fun i _ h => by rw [pInt, if_neg h, Int.zero_mul]), pInt, packed]
    simp
  | succ n ih =>
    intro a
    have e : horner (a 0 * a 0 * B) cL = val B (fun i => cL.getD i 0 * (a 0 * a 0) ^ i) 37 := by
      rw [horner_eq, show cL.length = 37 by decide +kernel, val]
      exact sumTo_congr (fun i _ => by rw [Int.mul_pow, Int.mul_assoc])
    have p : pInt a (n + 1) = fun k => sumTo (k + 1) (fun i =>
        (fun i => cL.getD i 0 * (a 0 * a 0) ^ i) i * pInt (fun r => a (r + 1)) n (k - i)) := by
      funext k; rw [pInt]
    rw [p, val_mul_mod, packed, Int.emod_emod, e, Int.mul_emod, ih, ← Int.mul_emod]

noncomputable def momT (j : Nat) : ℝ := enR (fun x => term ((2 * x : Int) : ℝ) j)

theorem bits_seven (G : Int → ℝ) : expPow bitR 7 (fun bs => G (nbOf (bs.getD · 0)))
    = (G 0 + 7 * G 1 + 21 * G 2 + 35 * G 3 + 35 * G 4 + 21 * G 5 + 7 * G 6 + G 7) / 128 := by
  simp only [expPow, bitR, nbOf, sumTo_succ, sumTo_zero, List.getD_cons_zero, List.getD_cons_succ, Int.reduceAdd]
  grind

theorem sgnR_supp (F G : Int → ℝ) (h : ∀ x, IsSign x → F x = G x) : sgnR F = sgnR G := by
  unfold sgnR; rw [h 1 (Or.inl rfl), h (-1) (Or.inr rfl)]

theorem momT_eq (j : Nat) : momT j = (radT (wAt 0) 14 j + 7 * radT (wAt 1) 14 j + 21 * radT (wAt 2) 14 j
    + 35 * radT (wAt 3) 14 j + 35 * radT (wAt 4) 14 j + 21 * radT (wAt 5) 14 j + 7 * radT (wAt 6) 14 j
    + radT (wAt 7) 14 j) / 128 := by
  have h : ∀ nb, expPow sgnR 14 (fun sg => term ((2 * en (sg.getD · 0) nb : Int) : ℝ) j) = radT (wAt nb) 14 j :=
    fun nb => expPow_congr_supp (E := sgnR) (n := 14) (G := fun sg => term ((ipL (wAt nb) sg : Int) : ℝ) j)
      IsSign sgnR_supp (fun l hl hs => by rw [two_en hl hs])
  rw [momT, enR]
  simp only [h]
  exact bits_seven (fun nb => radT (wAt nb) 14 j)

theorem momT_odd {j : Nat} (h : j % 2 = 1) : momT j = 0 := by
  rw [momT_eq]; simp only [radT_odd _ _ _ h]; grind

theorem enR_mono_supp (F G : Int → ℝ) (h : ∀ x, -33843 ≤ x ∧ x ≤ 33843 → F x ≤ G x) : enR F ≤ enR G := by
  have getD : ∀ (ok : Int → Prop) (l : List Int) (n : Nat), l.length = n → (∀ x ∈ l, ok x) →
      ∀ r, r < n → ok (l.getD r 0) := fun ok l n hl hs r hr => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hs _ (List.getElem_mem _)
  refine expPow_mono_supp IsBit bitR_mono (fun bs hb hbs => expPow_mono_supp IsSign sgnR_mono (fun sg hs hss => ?_))
  have n := nb_range (getD IsBit bs 7 hb hbs)
  exact h _ (en_bound (getD IsSign sg 14 hs hss) n.1 n.2)

theorem term_even_nonneg (x : ℝ) (k : Nat) : 0 ≤ term x (2 * k) := by
  rcases Std.le_total (a := (0 : ℝ)) (b := x) with h | h
  · exact term_nonneg h _
  · have := term_neg_par x (2 * k)
    rw [if_pos (by omega)] at this
    rw [← this]; exact term_nonneg (by grind) _

theorem momT_range (k : Nat) : 0 ≤ momT (2 * k) ∧ momT (2 * k) ≤ term ((67686 : Nat) : ℝ) (2 * k) := by
  refine ⟨?_, ?_⟩
  · rw [← mean_en.const 0]; exact mean_en.mono _ _ (fun x => term_even_nonneg _ k)
  · rw [← mean_en.const (term ((67686 : Nat) : ℝ) (2 * k))]
    refine enR_mono_supp _ _ (fun x hx => (term_abs ?_ ?_ _).2)
    · have := OrderedRing.nonneg_intCast_of_nonneg (R := ℝ) (2 * x + (67686 : Nat)) (by omega)
      rw [Ring.intCast_add, Ring.intCast_natCast] at this; grind
    · have := OrderedRing.nonneg_intCast_of_nonneg (R := ℝ) ((67686 : Nat) - 2 * x) (by omega)
      rw [Ring.intCast_sub, Ring.intCast_natCast] at this; grind

def pTot (k : Nat) : Int := pInt (wAt 0) 14 k + 7 * pInt (wAt 1) 14 k + 21 * pInt (wAt 2) 14 k + 35 * pInt (wAt 3) 14 k
  + 35 * pInt (wAt 4) 14 k + 21 * pInt (wAt 5) 14 k + 7 * pInt (wAt 6) 14 k + pInt (wAt 7) 14 k
def scaleQ : Nat := 128 * fact 72 ^ 14
def baseB : Nat := 2 ^ 6100
def modM : Int := (baseB ^ 37 : Nat)
def nTot : Int := (packed baseB modM (wAt 0) 14 + 7 * packed baseB modM (wAt 1) 14 + 21 * packed baseB modM (wAt 2) 14
  + 35 * packed baseB modM (wAt 3) 14 + 35 * packed baseB modM (wAt 4) 14 + 21 * packed baseB modM (wAt 5) 14
  + 7 * packed baseB modM (wAt 6) 14 + packed baseB modM (wAt 7) 14) % modM
def digit (k : Nat) : Int := nTot / (baseB ^ k : Nat) % baseB

theorem scale_lt : ∀ k, k < 37 → scaleQ * 67686 ^ (2 * k) < baseB := by decide +kernel

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

attribute [local irreducible] pInt packed fact scaleQ baseB radT momT

theorem pTot_cast {k : Nat} (hk : k < 37) : ((pTot k : Int) : ℝ) = (scaleQ : ℝ) * momT (2 * k) := by
  have lit : ∀ n : Nat, ((OfNat.ofNat n : Int) : ℝ) = OfNat.ofNat n := Ring.intCast_ofNat
  rw [momT_eq, pTot]
  simp only [Ring.intCast_add, Ring.intCast_mul, pInt_cast _ _ _ hk]
  rw [lit 7, lit 21, lit 35]
  unfold scaleQ
  rw [Noise.cast_mul, Semiring.natCast_pow, Noise.cast_lit 128]
  generalize ((fact 72 : Nat) : ℝ) ^ 14 = F
  grind

theorem pTot_range (k : Nat) (hk : k < 37) : 0 ≤ pTot k ∧ pTot k < baseB := by
  refine ⟨?_, ?_⟩
  · have := pInt_nonneg 14 (wAt 0) k hk; have := pInt_nonneg 14 (wAt 1) k hk; have := pInt_nonneg 14 (wAt 2) k hk
    have := pInt_nonneg 14 (wAt 3) k hk; have := pInt_nonneg 14 (wAt 4) k hk; have := pInt_nonneg 14 (wAt 5) k hk
    have := pInt_nonneg 14 (wAt 6) k hk; have := pInt_nonneg 14 (wAt 7) k hk
    unfold pTot; omega
  · have a := (momT_range k).2
    have f1 : (1 : ℝ) ≤ (fact (2 * k) : Nat) := by
      have := Noise.cast_le (K := ℝ) (fact_pos (2 * k)); rwa [Noise.cast_one] at this
    have t0 := term_even_nonneg ((67686 : Nat) : ℝ) k
    have t1 : term ((67686 : Nat) : ℝ) (2 * k) * (fact (2 * k) : Nat) = ((67686 ^ (2 * k) : Nat) : ℝ) := by
      rw [term, Semiring.natCast_pow]; grind
    have t2 := Noise.mul_le_left t0 f1
    rw [t1, Semiring.mul_one] at t2
    have b := Noise.mul_le_left (Noise.cast_nonneg (K := ℝ) scaleQ) (Std.le_trans a t2)
    rw [← pTot_cast hk, ← Noise.cast_mul, ← Ring.intCast_natCast] at b
    have c := OrderedRing.le_of_intCast_le_intCast (R := ℝ) _ _ b
    have d := scale_lt k hk
    omega

theorem pTot_eq {k : Nat} (hk : k < 37) : pTot k = digit k := by
  have hM : modM = (baseB : Int) ^ 37 := Int.natCast_pow _ _
  have lin : val baseB pTot 37 = val baseB (pInt (wAt 0) 14) 37 + 7 * val baseB (pInt (wAt 1) 14) 37
      + 21 * val baseB (pInt (wAt 2) 14) 37 + 35 * val baseB (pInt (wAt 3) 14) 37 + 35 * val baseB (pInt (wAt 4) 14) 37
      + 21 * val baseB (pInt (wAt 5) 14) 37 + 7 * val baseB (pInt (wAt 6) 14) 37 + val baseB (pInt (wAt 7) 14) 37 := by
    simp only [val, ← sumTo_mul_left, ← sumTo_add]
    exact sumTo_congr (fun i _ => by unfold pTot; grind)
  have r := val_range (B := baseB) (f := pTot) (n := 37) pTot_range
  have e : val baseB pTot 37 = nTot := by
    rw [← Int.emod_eq_of_lt r.1 r.2, lin, nTot, hM]
    have m := fun nb => packed_eq baseB 14 (wAt nb)
    have add : ∀ {M a a' b b' : Int}, a % M = a' % M → b % M = b' % M → (a + b) % M = (a' + b') % M :=
      fun h1 h2 => by rw [Int.add_emod, h1, h2, ← Int.add_emod]
    have mul : ∀ {M a a' : Int} (c : Int), a % M = a' % M → (c * a) % M = (c * a') % M :=
      fun c h => by rw [Int.mul_emod, h, ← Int.mul_emod]
    exact add (add (add (add (add (add (add (m 0) (mul 7 (m 1))) (mul 21 (m 2))) (mul 35 (m 3))) (mul 35 (m 4)))
      (mul 21 (m 5))) (mul 7 (m 6))) (m 7)
  rw [digit, ← e, Int.natCast_pow, val_digit pTot_range hk]

noncomputable def ratio (k : Nat) : ℝ := momT (2 * k) * (2 ^ k * (fact k : Nat)) / 167767695 ^ k
def ratioQ (k : Nat) : Rat := (digit k : Rat) * ((2 ^ k * fact k : Nat) : Rat) / ((scaleQ * 167767695 ^ k : Nat) : Rat)

theorem scaleQ_pos : 0 < scaleQ := by decide +kernel

theorem ratio_eq {k : Nat} (hk : k < 37) : ratio k = ofRat (ratioQ k) := by
  have q := Noise.cast_ne (K := ℝ) scaleQ_pos
  have v : (167767695 : ℝ) ^ k ≠ 0 := by have := Noise.pow_pos' (K := ℝ) (a := 167767695) (by grind) k; grind
  rw [ratioQ, ofRat_div, ofRat_mul, ofRat_intCast, ofRat_natCast, ofRat_natCast, ← pTot_eq hk, pTot_cast hk, ratio,
    Noise.cast_mul, Noise.cast_mul, Semiring.natCast_pow, Semiring.natCast_pow, Noise.cast_lit 2,
    Noise.cast_lit 167767695]
  generalize (167767695 : ℝ) ^ k = y at *
  generalize (2 : ℝ) ^ k = z
  grind

theorem ratioQ_checks : (ratioQ 0 = 1 ∧ ratioQ 1 = 1) ∧ (∀ k, k < 37 → ratioQ k ≤ (1 + 6 / 10 ^ 8) ^ k) ∧
    ∀ k, k < 35 → ratioQ (k + 2) - 1 ≤ 62 / 10 ^ 12 * 4 ^ k * (fact (k + 2) : Nat) ∧
      1 - ratioQ (k + 2) ≤ 62 / 10 ^ 12 * 4 ^ k * (fact (k + 2) : Nat) := by
  decide +kernel

theorem tail_nat (j : Nat) : 67686 ^ (2 * (37 + j)) * (2 ^ (37 + j) * fact (37 + j))
    ≤ 167767695 ^ (37 + j) * fact (2 * (37 + j)) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have f1 := fact_succ
    have step : 67686 * 67686 * (2 * (37 + j + 1)) ≤ 167767695 * ((2 * (37 + j) + 1 + 1) * (2 * (37 + j) + 1)) := by
      have : 75 * (2 * (37 + j) + 1 + 1) ≤ (2 * (37 + j) + 1 + 1) * (2 * (37 + j) + 1) := by
        rw [Nat.mul_comm 75]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have := Nat.mul_le_mul ih step
    rw [show 37 + (j + 1) = 37 + j + 1 by omega, show 2 * (37 + j + 1) = 2 * (37 + j) + 1 + 1 by omega, f1, f1, f1,
      Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    generalize 67686 ^ (2 * (37 + j)) = a at *
    generalize 2 ^ (37 + j) = b at *
    generalize 167767695 ^ (37 + j) = c at *
    generalize fact (37 + j) = d at *
    generalize fact (2 * (37 + j)) = e at *
    grind

theorem v_pos (k : Nat) : (0 : ℝ) < 167767695 ^ k := Noise.pow_pos' (by grind) k

theorem ratio_nonneg (k : Nat) : 0 ≤ ratio k := by
  rw [ratio, Field.div_eq_mul_inv]
  exact Noise.mul_nonneg' (Noise.mul_nonneg' (momT_range k).1 (Noise.mul_nonneg'
    (Std.le_of_lt (Noise.pow_pos' (by grind) k)) (Noise.cast_nonneg _))) (Std.le_of_lt (Noise.inv_pos' (v_pos k)))

theorem ratio_tail {k : Nat} (hk : 37 ≤ k) : ratio k ≤ 1 := by
  have a := Noise.cast_le (K := ℝ) (tail_nat (k - 37))
  rw [show 37 + (k - 37) = k by omega, Noise.cast_mul, Noise.cast_mul, Noise.cast_mul, Semiring.natCast_pow,
    Semiring.natCast_pow, Semiring.natCast_pow, Noise.cast_lit 2, Noise.cast_lit 167767695] at a
  have f := Noise.cast_pos (K := ℝ) (fact_pos (2 * k))
  have w : (0 : ℝ) ≤ 2 ^ k * (fact k : Nat) :=
    Noise.mul_nonneg' (Std.le_of_lt (Noise.pow_pos' (by grind) k)) (Noise.cast_nonneg _)
  have b := Noise.mul_le_right w (momT_range k).2
  have v := v_pos k
  have t : term ((67686 : Nat) : ℝ) (2 * k) * (fact (2 * k) : Nat) = ((67686 : Nat) : ℝ) ^ (2 * k) := by
    rw [term]; grind
  have c := Noise.mul_le_left (Std.le_of_lt f) b
  apply Noise.le_of_mul_le (Noise.mul_pos' f v)
  have e : ((fact (2 * k) : Nat) : ℝ) * 167767695 ^ k * ratio k
      = (fact (2 * k) : Nat) * (momT (2 * k) * (2 ^ k * (fact k : Nat))) := by
    rw [ratio]
    generalize (167767695 : ℝ) ^ k = y at *
    generalize (2 : ℝ) ^ k = z
    grind
  rw [e]
  rw [← t] at a
  generalize (167767695 : ℝ) ^ k = y at *
  generalize (2 : ℝ) ^ k * (fact k : Nat) = z at *
  grind

theorem ratio_le (k : Nat) : ratio k ≤ (1 + 6 / 10 ^ 8) ^ k := by
  by_cases hk : k < 37
  · have := ofRat_le.2 (ratioQ_checks.2.1 k hk)
    rw [ofRat_pow, ofRat_add, ofRat_div, ofRat_pow] at this
    rw [ratio_eq hk]; exact this
  · exact Std.le_trans (ratio_tail (by omega)) (Noise.one_le_pow' (by grind) k)

theorem ratio_small : ratio 0 = 1 ∧ ratio 1 = 1 := by
  rw [ratio_eq (by omega), ratio_eq (by omega), ratioQ_checks.1.1, ratioQ_checks.1.2]; exact ⟨rfl, rfl⟩

theorem fact_big (j : Nat) : 10 ^ 11 ≤ fact (37 + j) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [show 37 + (j + 1) = 37 + j + 1 by omega, fact_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (by omega))

theorem ratio_dev (k : Nat) : ratio (k + 2) - 1 ≤ 62 / 10 ^ 12 * 4 ^ k * (fact (k + 2) : Nat) ∧
    1 - ratio (k + 2) ≤ 62 / 10 ^ 12 * 4 ^ k * (fact (k + 2) : Nat) := by
  by_cases hk : k < 35
  · have a := ofRat_le.2 (ratioQ_checks.2.2 k hk).1
    have b := ofRat_le.2 (ratioQ_checks.2.2 k hk).2
    rw [ofRat_sub, ofRat_mul, ofRat_mul, ofRat_div, ofRat_pow, ofRat_pow, ofRat_natCast] at a b
    rw [ratio_eq (by omega)]; exact ⟨a, b⟩
  · have a := ratio_tail (k := k + 2) (by omega)
    have b := ratio_nonneg (k + 2)
    have c := Noise.cast_le (K := ℝ) (fact_big (k - 35))
    rw [show 37 + (k - 35) = k + 2 by omega, show (10 ^ 11 : Nat) = 100000000000 from rfl, Noise.cast_lit] at c
    have d := Noise.mul_le_mul4 (a := 1) (c := 100000000000) (by grind) (Noise.one_le_pow' (a := (4 : ℝ)) (by grind) k)
      (by grind) c
    rw [Semiring.mul_assoc]
    generalize (4 : ℝ) ^ k * (fact (k + 2) : Nat) = y at *
    grind

theorem uOf_nonneg (τ : ℝ) : 0 ≤ uOf τ := by
  have := OrderedRing.sq_nonneg (a := τ)
  unfold uOf; grind

noncomputable def mgfS (u : ℝ) (m : Nat) : ℝ := sumTo m (fun k => ratio k * term u k)

theorem mgf_isLim (τ : ℝ) : IsLim (fun n => mgfS (uOf τ) ((n + 1) / 2)) (mgf τ) := by
  have h := mean_en.lim (fun n x => S (τ * (x : ℝ)) n) _ (fun x => exp_isLim (τ * (x : ℝ)))
  have e : ∀ n, enR (fun x => S (τ * (x : ℝ)) n) = mgfS (uOf τ) ((n + 1) / 2) := fun n => by
    rw [mgfS, ← sum_even]
    unfold S
    rw [mean_en.sumTo n (fun j x => term (τ * (x : ℝ)) j)]
    apply sumTo_congr; intro j _
    have t : (fun x : Int => term (τ * (x : ℝ)) j) = fun x : Int => (τ / 2) ^ j * term ((2 * x : Int) : ℝ) j := by
      funext x
      rw [term, term, Ring.intCast_mul, show ((2 : Int) : ℝ) = 2 from Ring.intCast_ofNat 2,
        show τ * (x : ℝ) = τ / 2 * (2 * (x : ℝ)) by grind, CommSemiring.mul_pow, Field.mul_div]
    rw [t, mean_en.smul, ← momT]
    split
    · next hj =>
      obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
      rw [show 2 * k / 2 = k by omega, ratio, term, Noise.pow_mul']
      have v := v_pos k
      have f := Noise.cast_pos (K := ℝ) (fact_pos k)
      have p : (2 : ℝ) ^ k * uOf τ ^ k = 167767695 ^ k * ((τ / 2) ^ 2) ^ k := by
        rw [← CommSemiring.mul_pow, ← CommSemiring.mul_pow]; congr 1; unfold uOf; grind
      generalize (167767695 : ℝ) ^ k = y at *
      generalize (2 : ℝ) ^ k = z at *
      generalize ((τ / 2) ^ 2) ^ k = s at *
      generalize uOf τ ^ k = w at *
      grind
    · rw [momT_odd (by omega), Semiring.mul_zero]
  simp only [e] at h
  exact h

theorem S_le_exp {a : ℝ} (h : 0 ≤ a) (m : Nat) : S a m ≤ exp a := (exp_isLim a).ge m (fun _ hn => S_mono h hn)

theorem mgf_le (τ : ℝ) : mgf τ ≤ exp ((1 + 6 / 10 ^ 8) * uOf τ) := by
  have u0 := uOf_nonneg τ
  refine (mgf_isLim τ).le 0 (fun n _ => Std.le_trans ?_ (S_le_exp (Noise.mul_nonneg' (by grind) u0) ((n + 1) / 2)))
  apply sumTo_le; intro k _
  have := Noise.mul_le_right (term_nonneg u0 k) (ratio_le k)
  rw [term, term, CommSemiring.mul_pow, ← Field.mul_div, ← term]
  exact this

theorem geo_nonneg {u : ℝ} (h0 : 0 ≤ u) (j : Nat) : 0 ≤ u * u * (4 * u) ^ j := by
  have := term_nonneg (A := 4 * u) (by grind) j
  have g := Noise.mul_nonneg' this (Noise.cast_nonneg (K := ℝ) (fact j))
  have g1 := Noise.cast_pos (K := ℝ) (fact_pos j)
  rw [term, Field.div_mul_cancel (by grind)] at g
  exact Noise.mul_nonneg' (Noise.mul_nonneg' h0 h0) g

theorem gap_move {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) (i j : Nat) :
    (mgfS u (i + j + 2) - S u (i + j + 2)) - (mgfS u (i + 2) - S u (i + 2))
        + 124 / 10 ^ 12 * (u * u * (4 * u) ^ (i + j)) ≤ 124 / 10 ^ 12 * (u * u * (4 * u) ^ i) ∧
    (mgfS u (i + 2) - S u (i + 2)) - (mgfS u (i + j + 2) - S u (i + j + 2))
        + 124 / 10 ^ 12 * (u * u * (4 * u) ^ (i + j)) ≤ 124 / 10 ^ 12 * (u * u * (4 * u) ^ i) := by
  induction j with
  | zero => rw [Nat.add_zero]; grind
  | succ j ih =>
    have t0 := term_nonneg h0 (i + j + 2)
    have a := Noise.mul_le_right t0 (ratio_dev (i + j)).1
    have b := Noise.mul_le_right t0 (ratio_dev (i + j)).2
    have f := Noise.cast_pos (K := ℝ) (fact_pos (i + j + 2))
    have e : 62 / 10 ^ 12 * 4 ^ (i + j) * ((fact (i + j + 2) : Nat) : ℝ) * term u (i + j + 2)
        = 62 / 10 ^ 12 * (u * u * (4 * u) ^ (i + j)) := by
      rw [term, CommSemiring.mul_pow, Semiring.pow_succ u, Semiring.pow_succ u]
      generalize (4 : ℝ) ^ (i + j) = x
      generalize u ^ (i + j) = y
      grind
    rw [e] at a b
    have q := Noise.mul_le_left (geo_nonneg h0 (i + j)) (show 8 * u ≤ 1 by grind)
    rw [show i + (j + 1) + 2 = i + j + 2 + 1 by omega, show i + (j + 1) = i + j + 1 by omega, S_succ, mgfS,
      sumTo_succ, ← mgfS, Semiring.pow_succ (4 * u), ← Semiring.mul_assoc (u * u)]
    generalize u * u * (4 * u) ^ (i + j) = W at *
    generalize u * u * (4 * u) ^ i = U at *
    generalize term u (i + j + 2) = t at *
    grind

theorem mgfS_two (u : ℝ) : mgfS u 2 = S u 2 ∧ mgfS u 1 = S u 1 ∧ mgfS u 0 = S u 0 := by
  simp only [mgfS, S, sumTo_succ, sumTo_zero, ratio_small.1, ratio_small.2, Semiring.one_mul, and_self]

theorem mgfS_dev {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) (m : Nat) :
    mgfS u m - S u m ≤ 124 / 10 ^ 12 * (u * u) ∧ S u m - mgfS u m ≤ 124 / 10 ^ 12 * (u * u) := by
  have uu := Noise.mul_nonneg' h0 h0
  have two := mgfS_two u
  match m with
  | 0 => rw [two.2.2]; grind
  | 1 => rw [two.2.1]; grind
  | j + 2 =>
    have w := geo_nonneg h0 j
    have := gap_move h0 h1 0 j
    rw [Nat.zero_add, Nat.zero_add, two.1, Semiring.pow_zero, Semiring.mul_one] at this
    generalize u * u * (4 * u) ^ j = W at *
    generalize u * u = U at *
    grind

theorem mgf_near (τ : ℝ) (h : uOf τ ≤ 1 / 100) :
    exp (uOf τ) * (1 - 13 / 10 ^ 11 * (uOf τ * uOf τ)) ≤ mgf τ ∧
    mgf τ ≤ exp (uOf τ) * (1 + 13 / 10 ^ 11 * (uOf τ * uOf τ)) := by
  have u0 := uOf_nonneg τ
  have uu := Noise.mul_nonneg' u0 u0
  have e1 : 1 ≤ exp (uOf τ) := by have := add_one_le_exp (uOf τ); grind
  have p := Noise.mul_le_right uu e1
  have up : mgf τ ≤ exp (uOf τ) + 124 / 10 ^ 12 * (uOf τ * uOf τ) := (mgf_isLim τ).le 0 (fun n _ => by
    have := (mgfS_dev u0 h ((n + 1) / 2)).1
    have := S_le_exp u0 ((n + 1) / 2)
    grind)
  have dn : exp (uOf τ) ≤ mgf τ + 124 / 10 ^ 12 * (uOf τ * uOf τ) := (exp_isLim (uOf τ)).le 0 (fun m _ => by
    have : S (uOf τ) m - 124 / 10 ^ 12 * (uOf τ * uOf τ) ≤ mgf τ := (mgf_isLim τ).ge (2 * m) (fun n hn => by
      have := (mgfS_dev u0 h ((n + 1) / 2)).2
      have := S_mono u0 (show m ≤ (n + 1) / 2 by omega)
      grind)
    grind)
  generalize uOf τ * uOf τ = U at *
  generalize exp (uOf τ) = X at *
  constructor <;> grind

end Sig.Nonce
