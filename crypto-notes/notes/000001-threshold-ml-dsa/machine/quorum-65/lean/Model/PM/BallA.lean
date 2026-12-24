import Oracle.RunOut
/-! No challenge of SampleInBall has a large chance. -/
namespace E2E.PM.Ball
open Skel Skel.Dist Classical Sig
open Threshold.Orc (iid_mass iid_add iid_mul iid_take iid_map iid_congr)
attribute [local irreducible] sumTo

abbrev Cf := Nat → Int
/-- The loop with a uniform place at each step and the signs bs. -/
noncomputable def ideal (g : Cf → Rat) : List Bool → Nat → Cf → Rat
  | [], _, c => g c
  | b :: bs, i, c => (unifNat (i + 1)).E fun j => ideal g bs (i + 1) (sibStep c i j b)
theorem ideal_nonneg {g : Cf → Rat} (h : ∀ c, 0 ≤ g c) : ∀ bs i c, 0 ≤ ideal g bs i c
  | [], _, c => h c
  | _ :: bs, _, _ => E_nonneg _ fun _ => ideal_nonneg h bs _ _
theorem skip {i : Nat} (hi : i < 256) (y : Nat → Rat) :
    (unifNat 256).E (fun j => if i < j then (unifNat (i + 1)).E y else y j) = (unifNat (i + 1)).E y := by
  have a := lsum_eq_length_mul_unif (List.range (i + 1)) y
  obtain ⟨k, hk⟩ : ∃ k, 256 = i + 1 + k := ⟨255 - i, by omega⟩
  have e : ((i + 1 : Nat) : Rat) + (k : Nat) = 256 := by rw [← Rat.natCast_add, ← hk]; rfl
  unfold unifNat
  generalize (unif (List.range (i + 1))).E y = x at *
  rw [E_unif, List.length_range, show List.range 256 = List.range (i + 1 + k) by rw [← hk], List.range_add, lsum_append, lsum_map,
    lsum_congr (g := y) (fun j hj => if_neg (by have := List.mem_range.1 hj; omega)),
    lsum_congr (u := List.range k) (g := fun _ => x) (fun j hj => if_pos (by omega)), lsum_const, a, List.length_range, List.length_range]
  simp only [Rat.natCast_ofNat]
  generalize ((i + 1 : Nat) : Rat) = u at *
  grind
theorem stream_le {g : Cf → Rat} (h : ∀ c, 0 ≤ g c) (sign : Nat → Bool) (n : Nat) : ∀ (bs : List Bool) (i : Nat) (c : Cf), 207 ≤ i →
    i + bs.length = 256 → (∀ t, t < bs.length → sign (i + t + 49 - 256) = bs.getD t false) →
    (iid (unifNat 256) n).E (fun b => if (sibLoop sign b i c).2 < 256 then 0 else g (sibLoop sign b i c).1) ≤ ideal g bs i c := by
  induction n with
  | zero =>
    intro bs i c _ hl _
    simp only [iid, E_pure]
    by_cases z : i < 256
    · exact Rat.le_trans (le_of_eq' (if_pos z)) (ideal_nonneg h ..)
    · cases bs with
      | nil => exact le_of_eq' (if_neg z)
      | cons b bs => simp only [List.length_cons] at hl; omega
  | succ n ih =>
    intro bs i c lo hl hs
    simp only [iid, E_bind, E_map]
    cases bs with
    | nil =>
      have : 256 ≤ i := by simp only [List.length_nil] at hl; omega
      simp only [sibLoop, this, if_true, show ¬ i < 256 by omega, if_false]
      exact E_le_const _ (h c) fun _ _ => E_le_const _ (h c) fun _ _ => Rat.le_refl
    | cons b bs =>
      simp only [List.length_cons] at hl
      refine Rat.le_trans (E_mono _ fun j => ?_) (le_of_eq' (skip (i := i) (by omega) _))
      simp only [Sig.sibLoop_cons, show ¬ 256 ≤ i by omega, if_false]
      by_cases hj : i < j
      · simp only [hj, if_true]; exact ih (b :: bs) i c lo hl hs
      · simp only [hj, if_false]
        rw [show sign (i + 49 - 256) = b from hs 0 (by simp)]
        exact ih bs (i + 1) _ (by omega) (by omega) fun t ht => by
          rw [show i + 1 + t = i + (t + 1) by omega]; exact hs (t + 1) (by simp only [List.length_cons]; omega)

def bitD : Dist Bool := (unifNat 2).map fun x => decide (x = 1)
theorem E_bit (G : Bool → Rat) : bitD.E G = (G false + G true) / 2 := by
  unfold bitD unifNat
  rw [E_map, E_unif]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, lsum_cons, lsum_nil, List.length_cons, List.length_nil]
  show ((2 : Nat) : Rat)⁻¹ * (G false + (G true + 0)) = _
  simp only [Rat.natCast_ofNat]
  grind
theorem step_inj {c c' : Cf} {i j : Nat} {b : Bool} (h : c i = 0) (h' : c' i = 0) (e : sibStep c i j b = sibStep c' i j b) : c = c' := by
  funext k
  by_cases a : k = i
  · rw [a, h, h']
  · by_cases d : k = j
    · have := congrFun e i
      unfold sibStep at this
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl] at this
      rw [d]; exact this
    · have := congrFun e k
      unfold sibStep at this
      rwa [if_neg d, if_neg a, if_neg d, if_neg a] at this
theorem count_eq (c : Cf) (x : Rat) : ∀ n, Skel.lsum (List.range n) (fun j => if c j ≠ 0 then x else 0) =
    ((sumTo n (fun k => (iv (c k ≠ 0) : Int)) : Int) : Rat) * x
  | 0 => by rw [sumTo_zero]; simp
  | n + 1 => by
    rw [List.range_succ, lsum_append, count_eq c x n, sumTo_succ, Rat.intCast_add]
    generalize ((sumTo n (fun k => (iv (c k ≠ 0) : Int)) : Int) : Rat) = u
    simp only [lsum_cons, lsum_nil, iv]
    split
    · show _ = (_ + 1) * x; grind
    · show _ = (_ + 0) * x; grind
noncomputable def next (D : Dist Cf) (i : Nat) : Dist Cf := bitD.bind fun b => (unifNat (i + 1)).bind fun j => D.map fun c => sibStep c i j b
def rate (i : Nat) : Rat := ((i + 1 : Nat) : Rat)⁻¹ * (((i + 1 - 207 : Nat) : Rat) / 2)
theorem rate_nonneg (i : Nat) : 0 ≤ rate i := Rat.mul_nonneg (inv_nonneg' Rat.natCast_nonneg) (div_nonneg' Rat.natCast_nonneg (by decide))
theorem next_inv {D : Dist Cf} {i : Nat} (hi : i < 256) (h : ∀ c, D.Supp c → SibInv c i) (c : Cf) (hc : (next D i).Supp c) : SibInv c (i + 1) := by
  obtain ⟨b, _, hc⟩ := supp_bind hc
  obtain ⟨j, hj, hc⟩ := supp_bind hc
  obtain ⟨x, hx, rfl⟩ := supp_map hc
  exact (h x hx).step hi (by have := PF.unifNat_supp hj; omega) b
theorem next_point {D : Dist Cf} {i : Nat} {p : Rat} (p0 : 0 ≤ p) (hi : i < 256) (h : ∀ c, D.Supp c → SibInv c i)
    (hp : ∀ c', D.E (fun c => ind (decide (c = c'))) ≤ p) (c' : Cf) : (next D i).E (fun c => ind (decide (c = c'))) ≤ p * rate i := by
  by_cases s : (next D i).Supp c'
  case neg => exact E_le_const _ (Rat.mul_nonneg p0 (rate_nonneg i)) fun c hc => by
                rw [decide_eq_false fun e : c = c' => s (e ▸ hc)]; exact Rat.mul_nonneg p0 (rate_nonneg i)
  have I := next_inv hi h c' s
  have one : ∀ b j, D.E (fun c => ind (decide (sibStep c i j b = c'))) ≤ if c' j = (if b then -1 else 1) then p else 0 := fun b j => by
    by_cases z : c' j = (if b then -1 else 1)
    · rw [if_pos z]
      by_cases e : ∃ x, D.Supp x ∧ sibStep x i j b = c'
      · obtain ⟨x, hx, e⟩ := e
        refine Rat.le_trans (E_mono_supp fun c hc => ?_) (hp x)
        by_cases z : sibStep c i j b = c'
        · rw [decide_eq_true (step_inj ((h c hc).zero i (Nat.le_refl i)) ((h x hx).zero i (Nat.le_refl i)) (z.trans e.symm))]; exact ind_le_one _
        · rw [decide_eq_false z]; exact ind_nonneg _
      · exact E_le_const _ p0 fun c hc => by rw [decide_eq_false fun z => e ⟨c, hc, z⟩]; exact p0
    · rw [if_neg z]
      exact E_le_const _ Rat.le_refl fun c _ => by
        rw [decide_eq_false fun e : sibStep c i j b = c' => z (by rw [← e]; exact if_pos rfl)]; exact Rat.le_refl
  have h2 : (0 : Rat) ≤ p / 2 := div_nonneg' p0 (by decide)
  simp only [next, E_bind, E_map]
  rw [E_comm]
  refine Rat.le_trans (E_mono _ (g := fun j => if c' j ≠ 0 then p / 2 else 0) fun j => Rat.le_trans (E_mono _ fun b => one b j) ?_) ?_
  · rw [E_bit]
    rcases I.tern j with e | e | e <;> simp [e] <;> grind
  · have a := count_eq c' (p / 2) 256
    obtain ⟨k, hk⟩ : ∃ k, 256 = i + 1 + k := ⟨255 - i, by omega⟩
    have lo := I.lo
    rw [I.count, show List.range 256 = List.range (i + 1 + k) by rw [← hk], List.range_add, lsum_append, lsum_map,
      lsum_congr (u := List.range k) (g := fun _ => 0) (fun j _ => if_neg fun z => z (I.zero _ (by omega))), lsum_const,
      show ((i + 1 : Nat) : Int) - 207 = ((i + 1 - 207 : Nat) : Int) by omega, Rat.intCast_natCast, Rat.mul_zero, Rat.add_zero] at a
    unfold unifNat rate
    rw [E_unif, a, List.length_range]
    exact le_of_eq' (by grind)
def rates : Nat → Nat → Rat | 0, _ => 1 | n + 1, i => rate i * rates n (i + 1)
theorem ideal_le (c₀ : NP Int) : ∀ (n i : Nat) (D : Dist Cf) (p : Rat), 0 ≤ p → i + n = 256 → (∀ c, D.Supp c → SibInv c i) →
    (∀ c', D.E (fun c => ind (decide (c = c'))) ≤ p) →
    (iid bitD n).E (fun bs => D.E (ideal (fun c => ind (decide (NP.ofCoeffs c = c₀))) bs i)) ≤ p * rates n i
  | 0, i, D, p, _, e, h, hp => by
    simp only [iid, E_pure, rates, Rat.mul_one]
    refine Rat.le_trans (E_mono_supp fun c hc => ?_) (hp fun k => if k < 256 then c₀.coeff k else 0)
    show ind (decide (NP.ofCoeffs c = c₀)) ≤ _
    by_cases z : NP.ofCoeffs c = c₀
    · rw [decide_eq_true (p := c = _) (funext fun k => by
        split
        · next u => rw [← z, NP.coeff_ofCoeffs _ u]
        · exact (h c hc).zero k (by omega))]
      exact ind_le_one _
    · rw [decide_eq_false z]; exact ind_nonneg _
  | n + 1, i, D, p, p0, e, h, hp => by
    have a := ideal_le c₀ n (i + 1) (next D i) _ (Rat.mul_nonneg p0 (rate_nonneg i)) (by omega) (next_inv (by omega) h)
      (next_point p0 (by omega) h hp)
    rw [rates, ← Rat.mul_assoc]
    refine Rat.le_trans (le_of_eq' ?_) a
    simp only [iid, next, E_bind, E_map]
    rw [E_comm]
    exact E_congr _ fun bs => E_congr _ fun b => E_comm D (unifNat (i + 1)) fun c j =>
      ideal (fun c => ind (decide (NP.ofCoeffs c = c₀))) bs (i + 1) (sibStep c i j b)
theorem rates_le : rates 49 207 ≤ 1 / 2 ^ 225 := by decide +kernel

def bitsN : Nat → Nat → List Bool | 0, _ => [] | n + 1, x => decide (x % 2 = 1) :: bitsN n (x / 2)
theorem bits_law : ∀ (n : Nat) (G : List Bool → Rat), (unifNat (2 ^ n)).E (fun x => G (bitsN n x)) = (iid bitD n).E G
  | 0, G => by simp only [bitsN, iid, E_pure]; exact PF.E_one (PF.unifNat_mass (by decide)) _
  | n + 1, G => by
    rw [Nat.pow_succ, Nat.mul_comm]
    refine (PF.unifNat_mul (2 ^ n) 2 fun a b => G (decide (a = 1) :: bitsN n b)).trans ?_
    rw [E_comm]
    simp only [iid, E_bind, E_map]
    refine Eq.trans (E_congr _ fun a => bits_law n fun l => G (decide (a = 1) :: l)) ?_
    exact (E_map (fun x => decide (x = 1)) (unifNat 2) fun b => (iid bitD n).E fun l => G (b :: l)).symm
theorem bits_len : ∀ n x, (bitsN n x).length = n | 0, _ => rfl | n + 1, x => congrArg (· + 1) (bits_len n (x / 2))
theorem bits_get : ∀ n x t, t < n → (bitsN n x).getD t false = x.testBit t
  | n + 1, x, 0, _ => by rw [Nat.testBit_zero]; rfl
  | n + 1, x, t + 1, h => by rw [Nat.testBit_succ, ← bits_get n (x / 2) t (by omega)]; rfl
theorem flat_get : ∀ (a : List Nat) (t : Nat), (a.map (bitsN 8)).flatten.getD t false = (a.getD (t / 8) 0).testBit (t % 8)
  | [], t => by simp
  | x :: a, t => by
    rw [List.map_cons, List.flatten_cons]
    by_cases c : t < 8
    · rw [show t / 8 = 0 by omega, show t % 8 = t by omega, List.getD_cons_zero, ← bits_get 8 x t c, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [bits_len]; exact c), ← List.getD_eq_getElem?_getD]
    · rw [show t / 8 = (t - 8) / 8 + 1 by omega, show t % 8 = (t - 8) % 8 by omega, List.getD_cons_succ, ← flat_get a (t - 8),
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [bits_len]; omega), bits_len, ← List.getD_eq_getElem?_getD]
theorem flat_len : ∀ a : List Nat, (a.map (bitsN 8)).flatten.length = 8 * a.length
  | [] => rfl
  | x :: a => by rw [List.map_cons, List.flatten_cons, List.length_append, bits_len, flat_len a, List.length_cons]; omega
theorem signs_law (G : List Bool → Rat) : (iid (unifNat 256) 8).E (fun a => G ((a.map (bitsN 8)).flatten.take 49)) = (iid bitD 49).E G := by
  have m : bitD.mass = 1 := (PF.mass_map _ _).trans (PF.unifNat_mass (by decide))
  rw [← iid_take m (show 49 ≤ 8 * 8 by decide), iid_mul, ← iid_map (unifNat 256) (bitsN 8) 8 fun l => G (l.flatten.take 49)]
  exact iid_congr (fun g => (E_map ..).trans (bits_law 8 g)) 8 _

end E2E.PM.Ball
