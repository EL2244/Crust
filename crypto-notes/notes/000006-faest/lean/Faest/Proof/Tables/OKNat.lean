import Faest.Proof.IrredFast
import Faest.Proof.BitsLin
/-! Kernel-friendly packed arithmetic for the table checks. -/
namespace Faest.TC

/-- XOR of `c k` over the set bits `k < N` of `X`. -/
def lin (N : Nat) (c : Nat → Nat) (X : Nat) : Nat := xorNat N fun k => if X.testBit k then c k else 0

noncomputable def onBit (x k a b : Nat) : Nat :=
  Nat.rec a (fun _ _ => b) (Nat.mod (Nat.shiftRight x k) 2)

theorem onBit_eq (x k a b : Nat) : onBit x k a b = if x.testBit k then b else a := by
  have h : x.testBit k = decide ((x >>> k) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  show (Nat.rec a (fun _ _ => b) ((x >>> k) % 2) : Nat) = _
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one (x >>> k) with e | e <;> rw [e] <;> rfl

noncomputable def flin (N : Nat) (c : Nat → Nat) (X : Nat) : Nat :=
  Nat.rec 0 (fun k acc => Nat.rec acc (fun _ _ => Nat.xor acc (c k)) (Nat.mod (Nat.shiftRight X k) 2)) N

theorem flin_eq (N c X) : flin N c X = lin N c X := by
  induction N with
  | zero => rfl
  | succ n ih =>
    show onBit X n (flin n c X) (flin n c X ^^^ c n) = _
    rw [onBit_eq, ih, lin, lin, xorNat_succ]; split <;> simp

noncomputable def fxor (N : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun k acc => Nat.xor acc (f k)) N
theorem fxor_eq (N f) : fxor N f = xorNat N f := rfl

theorem xorNat_add (n m : Nat) (f : Nat → Nat) :
    xorNat (n + m) f = xorNat n f ^^^ xorNat m fun j => f (n + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, xorNat_succ, xorNat_succ, ih, Nat.xor_assoc]

theorem eq_lin_pow {X N : Nat} (h : X < 2 ^ N) : X = lin N (2 ^ ·) X := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [lin, testBit_xorNat]
  by_cases hi : i < N
  · rw [parity_single hi fun j _ hj => by split <;> simp [Nat.testBit_two_pow_of_ne hj]]
    split <;> simp_all
  · rw [parity_false fun j hj => by
      split <;> simp [Nat.testBit_two_pow_of_ne (show j ≠ i by omega)]]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))

theorem map_lin (φ : Nat → Nat) (h0 : φ 0 = 0) (hx : ∀ a b, φ (a ^^^ b) = φ a ^^^ φ b) (N c X) :
    φ (lin N c X) = lin N (fun k => φ (c k)) X := by
  rw [lin, map_xorNat φ h0 hx]; exact xorNat_congr fun i _ => by split <;> simp [h0]

theorem lin_congr {N X : Nat} {c c' : Nat → Nat} (h : ∀ k, k < N → c k = c' k) : lin N c X = lin N c' X :=
  xorNat_congr fun i hi => by rw [h i hi]

/-- Slot `a` of width `S`. -/
def slot (S x a : Nat) : Nat := (x >>> (S * a)) % 2 ^ S

theorem testBit_slot (S x a r : Nat) : (slot S x a).testBit r = (decide (r < S) && x.testBit (S * a + r)) := by
  simp [slot, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
theorem slot_zero (S a : Nat) : slot S 0 a = 0 := by simp [slot]
theorem slot_xor (S a x y : Nat) : slot S (x ^^^ y) a = slot S x a ^^^ slot S y a := by
  apply Nat.eq_of_testBit_eq; intro r
  simp only [testBit_slot, Nat.testBit_xor]; cases decide (r < S) <;> simp
theorem slot_shift (S x a b : Nat) : slot S (x >>> (S * b)) a = slot S x (a + b) := by
  rw [slot, slot, ← Nat.shiftRight_add, Nat.mul_add, Nat.add_comm]
theorem slot_mod {S x a n : Nat} (h : a < n) : slot S (x % 2 ^ (S * n)) a = slot S x a := by
  apply Nat.eq_of_testBit_eq; intro r
  simp only [testBit_slot, Nat.testBit_mod_two_pow]
  by_cases hr : r < S
  · have : S * a + r < S * n := by
      have := Nat.mul_le_mul_left S (show a + 1 ≤ n from h); rw [Nat.mul_succ] at this; omega
    simp [this]
  · simp [hr]
theorem slot_cons_zero {S x : Nat} (y : Nat) (h : x < 2 ^ S) : slot S (x ^^^ y <<< S) 0 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  simp only [testBit_slot, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.mul_zero, Nat.zero_add]
  by_cases hr : r < S
  · simp [hr, Nat.not_le.2 hr]
  · simp [hr, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (Nat.not_lt.1 hr)))]
theorem slot_cons_succ {S x : Nat} (y a : Nat) (h : x < 2 ^ S) :
    slot S (x ^^^ y <<< S) (a + 1) = slot S y a := by
  apply Nat.eq_of_testBit_eq; intro r
  simp only [testBit_slot, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.mul_succ]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))]
  rw [show S * a + S + r - S = S * a + r by omega]; simp [show S ≤ S * a + S + r by omega]

/-! Powers of `x` modulo `m` (degree `d`), packed through `g`. -/
noncomputable def step (m d r : Nat) : Nat :=
  Nat.xor (Nat.shiftLeft r 1) (Nat.mul (Nat.shiftRight (Nat.shiftLeft r 1) d) m)

theorem step_pmod {m d n : Nat} (h1 : 2 ^ d ≤ m) (h2 : m < 2 ^ (d + 1)) :
    step m d (pmod (2 ^ n) m) = pmod (2 ^ (n + 1)) m := by
  have hm : m ≠ 0 := by have := Nat.two_pow_pos d; omega
  have hl : m.log2 = d := (Nat.log2_eq_iff hm).2 ⟨h1, h2⟩
  have hr := pmod_lt hm (2 ^ n); rw [hl] at hr
  have hc : Cong m (pmod (2 ^ n) m <<< 1) (2 ^ (n + 1)) := by
    have := (Cong.pmod hm (2 ^ n)).shiftLeft 1
    rwa [Nat.shiftLeft_eq (2 ^ n), ← Nat.pow_add] at this
  generalize pmod (2 ^ n) m = r at *
  symm
  show _ = (r <<< 1) ^^^ ((r <<< 1) >>> d) * m
  have hs : r <<< 1 < 2 ^ (d + 1) := by rw [Nat.shiftLeft_eq, Nat.pow_succ]; omega
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h : r <<< 1 < 2 ^ d
  · rw [Nat.div_eq_of_lt h, Nat.zero_mul, Nat.xor_zero]
    exact pmod_unique hm hc.symm (hl ▸ h)
  · have : r <<< 1 / 2 ^ d = 1 := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.pow_succ] at hs; omega)
    rw [this, Nat.one_mul]
    refine pmod_unique hm ?_ (hl ▸ xor_lt_of_same_log (by omega) hs h1 h2)
    have h3 : Cong m m 0 := by simpa using Cong.mul_self 1 m
    simpa using (hc.xor h3).symm

noncomputable def fseq (S m d : Nat) (g : Nat → Nat) (f : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ rec r => force r fun r => Nat.xor (g r) (Nat.shiftLeft (rec (step m d r)) S)) f

theorem slot_fseq {S m d : Nat} {g : Nat → Nat} (hg : ∀ r, g r < 2 ^ S) (h1 : 2 ^ d ≤ m)
    (h2 : m < 2 ^ (d + 1)) {f a : Nat} (n : Nat) (ha : a < f) :
    slot S (fseq S m d g f (pmod (2 ^ n) m)) a = g (pmod (2 ^ (n + a)) m) := by
  induction f generalizing n a with
  | zero => omega
  | succ f ih =>
    have e : fseq S m d g (f + 1) (pmod (2 ^ n) m) =
        g (pmod (2 ^ n) m) ^^^ (fseq S m d g f (step m d (pmod (2 ^ n) m))) <<< S :=
      force_eq _ fun r => Nat.xor (g r) (Nat.shiftLeft (fseq S m d g f (step m d r)) S)
    rw [e, step_pmod h1 h2]
    cases a with
    | zero => exact slot_cons_zero _ (hg _)
    | succ a => rw [slot_cons_succ _ _ (hg _), ih _ (by omega)]; congr 3; omega

theorem slot_fseq_one {S m d : Nat} {g : Nat → Nat} (hg : ∀ r, g r < 2 ^ S) (hd : 0 < d) (h1 : 2 ^ d ≤ m)
    (h2 : m < 2 ^ (d + 1)) {f a : Nat} (ha : a < f) :
    slot S (fseq S m d g f 1) a = g (pmod (2 ^ a) m) := by
  have hm : m ≠ 0 := by have := Nat.two_pow_pos d; omega
  have hl : m.log2 = d := (Nat.log2_eq_iff hm).2 ⟨h1, h2⟩
  have := slot_fseq hg h1 h2 0 ha
  rwa [Nat.pow_zero, pmod_of_lt hm (hl ▸ Nat.one_lt_two_pow (by omega)), Nat.zero_add] at this

/-! Lists packed into one number. -/
noncomputable def pack (s : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun h _ acc => Nat.xor (Nat.mod h (Nat.pow 2 s)) (Nat.shiftLeft acc s)) l

theorem slot_pack (s : Nat) (l : List Nat) (k : Nat) : slot s (pack s l) k = l.getD k 0 % 2 ^ s := by
  induction l generalizing k with
  | nil => exact (slot_zero s k).trans (by simp)
  | cons h t ih =>
    show slot s (h % 2 ^ s ^^^ pack s t <<< s) k = _
    cases k with
    | zero => exact slot_cons_zero _ (Nat.mod_lt _ (Nat.two_pow_pos _))
    | succ k => rw [slot_cons_succ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)), ih]; rfl

/-! Horner packing, and the outer product of two bit strings by multiplication. -/
def hp (s : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, c => c 0 + 2 ^ s * hp s n fun k => c (k + 1)

noncomputable def rep (s n : Nat) : Nat := Nat.rec 0 (fun _ acc => Nat.succ (Nat.shiftLeft acc s)) n

theorem rep_eq (s n : Nat) : rep s n = hp s n fun _ => 1 := by
  induction n with
  | zero => rfl
  | succ n ih => show rep s n <<< s + 1 = _; rw [hp, ih, Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

theorem mul_hp (W s n : Nat) (c : Nat → Nat) : W * hp s n c = hp s n fun k => W * c k := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [hp, hp, Nat.mul_add, ← ih, Nat.mul_left_comm]

theorem testBit_hp {s n : Nat} {c : Nat → Nat} (hc : ∀ k, c k < 2 ^ s) (a : Nat) {r : Nat} (hr : r < s) :
    (hp s n c).testBit (s * a + r) = (decide (a < n) && (c a).testBit r) := by
  induction n generalizing c a with
  | zero => simp [hp]
  | succ n ih =>
    rw [hp, Nat.add_comm (c 0), Nat.testBit_two_pow_mul_add _ (hc 0)]
    cases a with
    | zero => simp [hr]
    | succ a =>
      rw [ite_eq_right (by rw [Nat.mul_succ]; omega), show s * (a + 1) + r - s = s * a + r by rw [Nat.mul_succ]; omega,
        ih fun k => hc _]
      simp

theorem spread_eq {l x : Nat} (hx : x < 2 ^ l) :
    (x * rep l l) &&& rep (l + 1) l = hp (l + 1) l fun a => (x.testBit a).toNat := by
  apply Nat.eq_of_testBit_eq; intro p
  have hp' : p = (l + 1) * (p / (l + 1)) + p % (l + 1) := (Nat.div_add_mod _ _).symm
  have hr : p % (l + 1) < l + 1 := Nat.mod_lt _ (by omega)
  generalize p / (l + 1) = a at *; generalize p % (l + 1) = r at *; subst hp'
  have h1 : 1 < 2 ^ (l + 1) := Nat.one_lt_two_pow (by omega)
  rw [Nat.testBit_and, rep_eq, rep_eq, mul_hp, testBit_hp (fun _ => h1) a hr,
    testBit_hp (fun k => by cases x.testBit k <;> simp <;> omega) a hr]
  by_cases ha : a < l
  · cases r with
    | zero =>
      rw [show (l + 1) * a + 0 = l * a + a by rw [Nat.succ_mul]; rfl,
        testBit_hp (fun _ => by simpa using hx) a ha]
      cases h : x.testBit a <;> simp [ha, h]
    | succ r => cases x.testBit a <;> simp [Nat.testBit_succ]
  · simp [ha]

noncomputable def outer (l K Mk F W : Nat) : Nat :=
  Nat.mul (Nat.mod W (Nat.pow 2 l)) (Nat.land (Nat.mul (Nat.mod F (Nat.pow 2 l)) K) Mk)

theorem testBit_outer {l F W a r : Nat} (ha : a < l) (hr : r < l) :
    (outer l (rep l l) (rep (l + 1) l) F W).testBit ((l + 1) * a + r) = (F.testBit a && W.testBit r) := by
  show (W % 2 ^ l * ((F % 2 ^ l * rep l l) &&& rep (l + 1) l)).testBit _ = _
  have hW : W % 2 ^ l < 2 ^ l := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [spread_eq (Nat.mod_lt _ (Nat.two_pow_pos _)), mul_hp,
    testBit_hp (fun k => by rw [Nat.pow_succ]; cases (F % 2 ^ l).testBit k <;> simp <;> omega) a (by omega)]
  rw [Nat.testBit_mod_two_pow]
  cases h : F.testBit a <;> simp [ha, hr, Nat.testBit_mod_two_pow]

noncomputable def gsum (T : Nat → Nat → Nat) (j : Nat) (F : List Nat) : List Nat → List Nat → Nat :=
  List.rec (fun _ _ => 0) (fun f _ rec G W =>
    List.rec 0 (fun g G' _ => List.rec 0 (fun w W' _ =>
      Nat.rec (rec G' W') (fun _ _ => Nat.xor (T f w) (rec G' W')) (Nat.mod (Nat.shiftRight g j) 2)) W) G) F

theorem testBit_gsum (T : Nat → Nat → Nat) (j p n : Nat) (F G W : List Nat) (hF : F.length = n)
    (hG : G.length = n) (hW : W.length = n) :
    (gsum T j F G W).testBit p =
      parity n fun e => (G.getD e 0).testBit j && (T (F.getD e 0) (W.getD e 0)).testBit p := by
  induction F generalizing G W n with
  | nil => subst hF; simp [gsum]
  | cons f F ih =>
    subst hF
    match G, W, hG, hW with
    | g :: G, w :: W, hG, hW =>
      show (onBit g j (gsum T j F G W) (T f w ^^^ gsum T j F G W)).testBit p = _
      rw [List.length_cons, Nat.add_comm, parity_add, onBit_eq]
      have := ih _ G W rfl (by simpa using hG) (by simpa using hW)
      simp only [Nat.add_comm 1, List.getD_cons_succ, ← this]
      cases h : g.testBit j <;> simp [parity_succ, h]

noncomputable def fall (lo n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec true (fun k acc => Bool.rec false acc (p (Nat.add lo k))) n

theorem fall_spec {lo n : Nat} {p : Nat → Bool} (h : fall lo n p = true) (j : Nat) (h1 : lo ≤ j)
    (h2 : j < lo + n) : p j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : fall lo (n + 1) p = Bool.rec false (fall lo n p) (p (lo + n)) := rfl
    rw [e] at h
    cases hp : p (lo + n) with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h
      by_cases hj : j = lo + n
      · rw [hj, hp]
      · exact ih h (by omega)

end Faest.TC
