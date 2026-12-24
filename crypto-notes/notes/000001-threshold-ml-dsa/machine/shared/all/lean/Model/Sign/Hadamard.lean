namespace Sig.Had

def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => isum f n + f n

theorem isum_congr {f g : Nat → Int} (n : Nat) (h : ∀ i, i < n → f i = g i) : isum f n = isum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [isum, isum, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem isum_mul_left (c : Int) (f : Nat → Int) (n : Nat) : isum (fun i => c * f i) n = c * isum f n := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum, isum, ih, Int.mul_add]

theorem isum_mul_right (c : Int) (f : Nat → Int) (n : Nat) : isum (fun i => f i * c) n = isum f n * c := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum, isum, ih, Int.add_mul]

theorem isum_add (f : Nat → Int) (m n : Nat) : isum f (m + n) = isum f m + isum (fun i => f (m + i)) n := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [← Nat.add_assoc, isum, isum, ih, Int.add_assoc]

theorem isum_blocks (f : Nat → Int) (w n : Nat) :
    isum f (w * n) = isum (fun c => isum (fun k => f (w * c + k)) w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, isum_add, ih, isum]

/-- The number of ones among the low n bits. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 + popcount n (x / 2)

noncomputable def popFast (n : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ r x => Nat.add (Nat.mod x 2) (r (Nat.div x 2))) n

theorem popFast_eq : ∀ n x, popFast n x = popcount n x
  | 0, _ => rfl
  | n + 1, x => by
    show x % 2 + popFast n (x / 2) = popcount (n + 1) x
    rw [popFast_eq n, popcount]

def pm (x c : Nat) : Int := 1 - 2 * ((x / 2 ^ c % 2 : Nat) : Int)

theorem isum_pm : ∀ (n x y : Nat), isum (fun c => pm x c * pm y c) n = n - 2 * (popcount n (x ^^^ y) : Nat) := by
  intro n
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    have shift : ∀ z c, pm z (1 + c) = pm (z / 2) c := fun z c => by
      rw [pm, pm, Nat.div_div_eq_div_mul, Nat.pow_add, Nat.pow_one]
    have h0 : pm x 0 * pm y 0 = 1 - 2 * (((x ^^^ y) % 2 : Nat) : Int) := by
      have := @Nat.xor_mod_two_eq_one x y
      simp only [pm, Nat.pow_zero, Nat.div_one]
      rcases Nat.mod_two_eq_zero_or_one x with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one y with h2 | h2 <;>
        rcases Nat.mod_two_eq_zero_or_one (x ^^^ y) with h3 | h3 <;>
        first | omega | (rw [h1, h2, h3]; rfl)
    rw [Nat.add_comm n 1, isum_add]
    simp only [shift]
    rw [ih, Nat.add_comm 1 n, popcount, Nat.xor_div_two, isum, isum, h0]
    omega

/-- x is a nonzero square modulo 43. -/
def nonzeroSquare43 (x : Nat) : Prop := x % 43 ≠ 0 ∧ ∃ y, y < 43 ∧ y * y % 43 = x % 43
instance (x : Nat) : Decidable (nonzeroSquare43 x) := by unfold nonzeroSquare43; infer_instance

/-- specs/moulin-signing.md, section 4.1: H_44 is Paley’s matrix of the first kind: entry (a, b) is 1 if a = b or a = 0, else −1 if
b = 0, else 1 if b − a is a nonzero square modulo 43 and −1 if not.  (b + 43 - a represents b − a modulo 43.) -/
def H44 (a b : Nat) : Int :=
  if a = b ∨ a = 0 then 1 else if b = 0 then -1 else if nonzeroSquare43 (b + 43 - a) then 1 else -1

def H44fast (a b : Nat) : Int :=
  if a = b ∨ a = 0 then 1 else if b = 0 then -1 else if (b + 43 - a) ^ 21 % 43 = 1 then 1 else -1

theorem square43_iff : ∀ x, x < 87 → (nonzeroSquare43 x ↔ x ^ 21 % 43 = 1) := by decide +kernel

theorem H44_eq_fast (a : Nat) (_ : a < 44) (b : Nat) (hb : b < 44) : H44 a b = H44fast a b := by
  simp only [H44, H44fast, square43_iff (b + 43 - a) (by omega)]

def rowTab : List Nat := [
  0, 10234784916313, 2877383788211, 5754767576421, 11509535152841, 5426884261267, 10853768522533,
  4115351000651, 8230702001301, 16461404002601, 15330621960787, 13069057877159, 8545929709903,
  17091859419805, 16591532795195, 15590879545975, 13589573047535, 9586960050655, 1581734056895,
  3163468113789, 6326936227577, 12653872455153, 7715558865891, 15431117731781, 13270049419147, 8947912793879,
  303639543343, 607279086685, 1214558173369, 2429116346737, 4858232693473, 9716465386945, 1840744729475,
  3681489458949, 7362978917897, 14725957835793, 11859729627171, 6127273209927, 12254546419853, 6916906795291,
  13833813590581, 10075441136747, 2558696229079, 5117392458157]
def colTab : List Nat := [
  17592186044414, 7357401128100, 14714802256200, 11837418467986, 6082650891558, 12165301783116,
  6738417521818, 13476835043636, 9361484042858, 1130782041302, 2261564082604, 4523128165208, 9046256330416,
  500326616418, 1000653232836, 2001306465672, 4002612931344, 8005225862688, 16010451725376, 14428717406338,
  11265248768262, 4938311492110, 9876622984220, 2161059924026, 4322119848052, 8644239696104, 17288479392208,
  16984772740002, 16377359435590, 15162532826766, 12732879609118, 7873573173822, 15747146347644,
  13902106650874, 10212027257334, 2831868470254, 5663736940508, 11327473881016, 5062761717618,
  10125523435236, 2658860826058, 5317721652116, 10635443304232, 3678700564050]

theorem tabs_spec : ∀ a, a < 44 → ∀ c, c < 44 →
    H44fast a c = pm (rowTab.getD a 0) c ∧ H44fast c a = pm (colTab.getD a 0) c := by decide +kernel
theorem tabs_xor : ∀ a, a < 44 → ∀ b, b < 44 →
    popcount 44 (rowTab.getD a 0 ^^^ rowTab.getD b 0) = (if a = b then 0 else 22) ∧
    popcount 44 (colTab.getD a 0 ^^^ colTab.getD b 0) = (if a = b then 0 else 22) := by
  simp only [← popFast_eq]
  decide +kernel

theorem H44fast_rows (a : Nat) (ha : a < 44) (b : Nat) (hb : b < 44) :
    isum (fun c => H44fast a c * H44fast b c) 44 = if a = b then 44 else 0 := by
  rw [isum_congr _ (fun c hc => by rw [(tabs_spec a ha c hc).1, (tabs_spec b hb c hc).1]), isum_pm,
    (tabs_xor a ha b hb).1]
  split <;> rfl
theorem H44fast_cols (a : Nat) (ha : a < 44) (b : Nat) (hb : b < 44) :
    isum (fun c => H44fast c a * H44fast c b) 44 = if a = b then 44 else 0 := by
  rw [isum_congr _ (fun c hc => by rw [(tabs_spec a ha c hc).2, (tabs_spec b hb c hc).2]), isum_pm,
    (tabs_xor a ha b hb).2]
  split <;> rfl

theorem H44_hadamard (a b : Nat) (ha : a < 44) (hb : b < 44) :
    (H44 a b = 1 ∨ H44 a b = -1) ∧
    isum (fun c => H44 a c * H44 b c) 44 = (if a = b then 44 else 0) ∧
    isum (fun c => H44 c a * H44 c b) 44 = (if a = b then 44 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold H44; split
    · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · split
        · exact Or.inl rfl
        · exact Or.inr rfl
  · rw [← H44fast_rows a ha b hb]
    exact isum_congr _ (fun c hc => by rw [H44_eq_fast a ha c hc, H44_eq_fast b hb c hc])
  · rw [← H44fast_cols a ha b hb]
    exact isum_congr _ (fun c hc => by rw [H44_eq_fast c hc a ha, H44_eq_fast c hc b hb])

def sgnN (n x : Nat) : Int := if popcount n x % 2 = 0 then 1 else -1
abbrev sgn (x : Nat) : Int := sgnN 8 x

theorem sgn_eq (x : Nat) : sgn x = (-1) ^ popcount 8 x := by
  unfold sgn sgnN
  generalize popcount 8 x = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, ← ih]
    split <;> split <;> omega

/-- specs/moulin-signing.md, section 4.1: H_256 is Sylvester’s matrix, with entry (−1)^{popcount(i∧j)}. -/
def H256 (i j : Nat) : Int := (-1) ^ popcount 8 (i &&& j)

theorem popcount_xor (n : Nat) : ∀ x y, popcount n (x ^^^ y) % 2 = (popcount n x + popcount n y) % 2 := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    have h1 := ih (x / 2) (y / 2)
    have h2 : (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
      have := @Nat.xor_mod_two_eq_one x y
      omega
    simp only [popcount, Nat.xor_div_two]
    omega

theorem sgn_xor (x y : Nat) : sgn (x ^^^ y) = sgn x * sgn y := by
  have := popcount_xor 8 x y
  unfold sgn sgnN
  split <;> split <;> split <;> omega

theorem sgnN_row_sums : ∀ n d, d < 2 ^ n →
    isum (fun k => sgnN n (d &&& k)) (2 ^ n) = if d = 0 then (2 : Int) ^ n else 0 := by
  intro n
  induction n with
  | zero =>
    intro d hd
    have : d = 0 := by simpa using hd
    subst this; rfl
  | succ n ih =>
    intro d hd
    have hd2 : d / 2 < 2 ^ n := by rw [Nat.pow_succ] at hd; omega
    have step : ∀ c, isum (fun k => sgnN (n + 1) (d &&& (2 * c + k))) 2 =
        (if d % 2 = 0 then 2 else 0) * sgnN n (d / 2 &&& c) := by
      intro c
      have a0 := @Nat.and_mod_two_eq_one d (2 * c + 0)
      have a1 := @Nat.and_mod_two_eq_one d (2 * c + 1)
      have e0 : (2 * c + 0) / 2 = c := by omega
      have e1 : (2 * c + 1) / 2 = c := by omega
      simp only [isum, sgnN, popcount, Nat.and_div_two, e0, e1]
      split <;> split <;> split <;> split <;> omega
    rw [Nat.pow_succ', isum_blocks, isum_congr _ (fun c _ => step c), isum_mul_left, ih _ hd2, Int.pow_succ]
    split <;> split <;> split <;> omega

theorem sgn_row_sums (d : Nat) (hd : d < 256) :
    isum (fun k => sgn (d &&& k)) 256 = if d = 0 then 256 else 0 := sgnN_row_sums 8 d hd

theorem H256_symm (i j : Nat) : H256 i j = H256 j i := by rw [H256, H256, Nat.and_comm]

theorem H256_hadamard (i j : Nat) (hi : i < 256) (hj : j < 256) :
    (H256 i j = 1 ∨ H256 i j = -1) ∧
    isum (fun k => H256 i k * H256 j k) 256 = (if i = j then 256 else 0) ∧
    isum (fun k => H256 i k * H256 k j) 256 = (if i = j then 256 else 0) := by
  have rows : isum (fun k => H256 i k * H256 j k) 256 = (if i = j then 256 else 0) := by
    have hx : i ^^^ j < 256 := Nat.xor_lt_two_pow (n := 8) hi hj
    have e : (i ^^^ j = 0) ↔ i = j := by
      constructor
      · intro h
        have := Nat.xor_assoc i i j
        have h2 := Nat.xor_assoc i j j
        rw [h, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at h2
        exact h2.symm
      · intro h; rw [h, Nat.xor_self]
    rw [isum_congr (g := fun k => sgn ((i ^^^ j) &&& k)) _ (fun k _ => by
      rw [H256, H256, ← sgn_eq, ← sgn_eq, ← sgn_xor, Nat.and_xor_distrib_right]), sgn_row_sums _ hx]
    simp only [e]
  refine ⟨?_, rows, ?_⟩
  · rw [H256, ← sgn_eq]; unfold sgn sgnN; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [← rows]; exact isum_congr _ (fun k _ => by rw [H256_symm k j])

/-- specs/moulin-signing.md, section 4.1: put [x'] = (H_44 ⊗ H_256)[en]; coordinate 256a + i has index a in the first factor and i in
the second. -/
def Hmix (x y : Nat) : Int := H44 (x / 256) (y / 256) * H256 (x % 256) (y % 256)

theorem Hmix_hadamard (x y : Nat) (hx : x < 11264) (hy : y < 11264) :
    (Hmix x y = 1 ∨ Hmix x y = -1) ∧
    isum (fun z => Hmix x z * Hmix y z) 11264 = if x = y then 11264 else 0 := by
  have hxa : x / 256 < 44 := by omega
  have hya : y / 256 < 44 := by omega
  have hxi : x % 256 < 256 := by omega
  have hyi : y % 256 < 256 := by omega
  constructor
  · rcases (H44_hadamard _ _ hxa hya).1 with h | h <;> rcases (H256_hadamard _ _ hxi hyi).1 with h' | h' <;>
      simp [Hmix, h, h']
  · rw [show 11264 = 256 * 44 from rfl, isum_blocks]
    rw [isum_congr (g := fun c => (H44 (x / 256) c * H44 (y / 256) c) *
        isum (fun k => H256 (x % 256) k * H256 (y % 256) k) 256) _ (fun c _ => by
      rw [← isum_mul_left]
      apply isum_congr
      intro k hk
      have e1 : (256 * c + k) / 256 = c := by omega
      have e2 : (256 * c + k) % 256 = k := by omega
      simp only [Hmix, e1, e2]
      grind)]
    rw [isum_mul_right, (H44_hadamard _ _ hxa hya).2.1, (H256_hadamard _ _ hxi hyi).2.1]
    by_cases h : x = y
    · subst h; simp
    · have : x / 256 ≠ y / 256 ∨ x % 256 ≠ y % 256 := by omega
      rcases this with h' | h' <;> simp [h, h']

end Sig.Had
