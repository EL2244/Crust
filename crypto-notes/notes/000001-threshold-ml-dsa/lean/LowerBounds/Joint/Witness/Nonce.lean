import LowerBounds.Joint.Main

/-! # The bounds on nonces are met, and their hypotheses are needed

* `signs_tight`: a protocol with no step, in which the nonce is a sum of `T` signs, meets the bound `Var(Y) / T`.
* `ole_tight`: two signs multiplied by one OLE modulo `q` meet the constant 2, and break the constant 1.
* `parity_breaks`: at `2^D W = q` the bound of degree `D` fails for `D + 1` parties.
* `one_ot`: one OT of residues modulo 3 makes a shared bit that both parties hide in full, within the count of calls.
* `dealt_hidden`: dealt shares of a uniform value meet the hypotheses under which a nonce gives an oblivious transfer. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Witness

open Var

/-- The sign of a bit. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]
theorem sg_sq (b : Bool) : (sg b : ℝ) ^ 2 = 1 := by cases b <;> simp [sg]

/-! ## A sum of signs -/

/-- `T` parties with one fair bit each, no key and no step. -/
noncomputable def silent (T : ℕ) : Protocol (Fin T) (fun _ => Bool) Unit Unit Unit Unit where
  key _ := 1
  key_nonneg _ := zero_le_one
  key_sum := by simp
  coins := uniformInputs _ Bool
  f _ _ := ()
  steps _ := []

/-- The hypotheses of `ClaimProtocol` hold for the sum of `T` signs at `D = 1`, `W = 2 T` and any modulus above `4 T`, and
every input hides variance 1, one `T`-th of the variance `T` of the sum. -/
theorem signs_tight (T : ℕ) (q : ℝ) :
    (silent T).Plain ∧ Width (2 * T) (fun z : Unit × (Fin T → Bool) => ∑ i, (sg (z.2 i) : ℝ)) ∧
    CongDeg (silent T).see q 1 (fun z => ∑ i, (sg (z.2 i) : ℝ)) ∧
    (∀ h, (uniformInputs (Fin T) Bool).hiddenVar (fun ω => ∑ i, (sg (ω i) : ℝ)) h = 1) := by
  refine ⟨fun _ _ => rfl, ⟨-T, fun z => ?_⟩, ⟨fun e z => if e.card = 1 then ∑ i ∈ e, (sg (z.2 i) : ℝ) else 0,
    fun e z z' h => ?_, fun e he => ?_, fun z => ⟨0, ?_⟩⟩, fun h => ?_⟩
  · have b : ∀ i, -1 ≤ (sg (z.2 i) : ℝ) ∧ (sg (z.2 i) : ℝ) ≤ 1 := fun i => by cases z.2 i <;> simp [sg]
    have l := sum_le_sum fun i (_ : i ∈ univ) => (b i).1
    have u := sum_le_sum fun i (_ : i ∈ univ) => (b i).2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at l u
    constructor <;> linarith
  · beta_reduce
    rw [sum_congr rfl fun i hi => by rw [show z.2 i = z'.2 i from congrArg (·.2.1) (h i hi)]]
  · funext z; simp [he.ne']
  · rw [← sum_filter, show (univ.filter fun e : Finset (Fin T) => e.card = 1) = powersetCard 1 univ by
      ext; simp, powersetCard_one, sum_map]
    simp
  · have a : ∀ ω, (uniformInputs (Fin T) Bool).avg h (fun ω => ∑ i, (sg (ω i) : ℝ)) ω =
        ∑ i ∈ univ.erase h, (sg (ω i) : ℝ) := fun ω => by
      have u : ∀ x, ∑ i, (sg (update ω h x i) : ℝ) = sg x + ∑ i ∈ univ.erase h, (sg (ω i) : ℝ) := fun x => by
        rw [← add_sum_erase _ _ (mem_univ h), update_self]
        exact congrArg _ (sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)])
      simp only [Inputs.avg, u]
      simp [uniformInputs, sg]; ring
    simp only [Inputs.hiddenVar, Inputs.mean, a]
    rw [sum_congr rfl fun ω _ => by rw [← add_sum_erase _ _ (mem_univ h), add_sub_cancel_right, sg_sq, mul_one],
      Inputs.wt_sum]

/-- The sum of `T` signs has variance `T`. -/
theorem signs_var (T : ℕ) : (uniformInputs (Fin T) Bool).var (fun ω => ∑ i, (sg (ω i) : ℝ)) = T := by
  set P := uniformInputs (Fin T) Bool
  have z : ∀ (i : Fin T) (g : (Fin T → Bool) → ℝ), (∀ ω x, g (update ω i x) = g ω) →
      P.mean (fun ω => sg (ω i) * g ω) = 0 := fun i g hg =>
    (hidden_eq_var P _ i 0 fun ω => by simp [Inputs.avg, hg, P, uniformInputs, sg]).1
  have lin : ∀ g : Fin T → (Fin T → Bool) → ℝ, P.mean (fun ω => ∑ i, g i ω) = ∑ i, P.mean (g i) := fun g => by
    simp only [Inputs.mean, mul_sum]; exact sum_comm
  have m : P.mean (fun ω => ∑ i, (sg (ω i) : ℝ)) = 0 := by
    rw [lin]; exact sum_eq_zero fun i _ => by simpa using z i (fun _ => 1) fun _ _ => rfl
  simp only [Inputs.var, m, sub_zero, sq, sum_mul_sum]
  rw [lin, sum_congr rfl fun i _ => show P.mean (fun ω => ∑ j, (sg (ω i) : ℝ) * sg (ω j)) = 1 from by
    rw [lin, sum_eq_single i (fun j _ hj => z i _ fun ω x => by rw [update_of_ne hj]) (by simp)]
    simp only [← sq, sg_sq, Inputs.mean, mul_one, P.wt_sum]]
  simp

/-! ## One OLE on two signs -/

/-- Party 0 receives a uniform `u` and party 1 receives `x₀ x₁ - u` modulo `q`. -/
noncomputable def ole : Pairwise (Fin 2) Unit (fun _ => Bool) (fun _ => ZMod 8380417) (ZMod 8380417) where
  seeds := uniformInputs _ Bool
  coins := uniformInputs _ (ZMod 8380417)
  coins_pos _ _ := by simp [uniformInputs]
  ends _ := univ
  two := by simp
  one_edge := by intros; rfl
  out _ i x u := if i = 0 then u else ((sg (x 0) * sg (x 1) : ℤ) : ZMod 8380417) - u
  reads_ends := by simp
  silent := by simp
  hides_seed e i _ x x' _ φ := by
    by_cases hi : i = 0
    · simp [hi]
    · simp only [hi, if_false, uniformInputs]
      exact (Equiv.sum_comp (Equiv.subLeft _) fun u => _ * φ u).trans
        (Equiv.sum_comp (Equiv.subLeft _) fun u => _ * φ u).symm

/-- The product of the two signs. -/
def prod2 (z : (Fin 2 → Bool) × (Unit → ZMod 8380417)) : ℤ := sg (z.1 0) * sg (z.1 1)

theorem ole_wt : ∑ z, ole.wt z = 1 := by
  simp only [Pairwise.wt, Fintype.sum_prod_type, ← mul_sum, Inputs.wt_sum, mul_one]

theorem prod2_sq (z) : (prod2 z : ℝ) ^ 2 = 1 := by simp [prod2, mul_pow, sg_sq]

theorem ole_hidden (h : Fin 2) : ole.hiddenVar (fun z => prod2 z) h = 1 := by
  have fin : ∑ z, ole.wt z * (prod2 z : ℝ) ^ 2 = 1 := by simp [prod2_sq, ole_wt]
  have i0 : Involutive fun z : (Fin 2 → Bool) × (Unit → ZMod 8380417) =>
      (update z.1 0 (!z.1 0), fun e => z.2 e - 2 * (prod2 z : ZMod 8380417)) := by
    rintro ⟨x, u⟩
    refine Prod.ext (by simp) (funext fun e => ?_)
    simp [prod2, sg_not]
  have i1 : Involutive fun z : (Fin 2 → Bool) × (Unit → ZMod 8380417) => (update z.1 1 (!z.1 1), z.2) := by
    rintro ⟨x, u⟩; simp
  unfold Pairwise.hiddenVar
  fin_cases h
  · rw [condVar_of_symm _ _ _ i0.toPerm, fin]
    · intro z; simp [Pairwise.wt, Inputs.wt, ole, uniformInputs]
    · rintro ⟨x, u⟩
      funext ⟨i, hi⟩
      have : i = 1 := by fin_cases i <;> simp_all
      subst this
      simp only [Pairwise.see, ole, Involutive.coe_toPerm]
      refine Prod.ext (by simp) (funext fun e => ?_)
      simp [sg_not, prod2]; ring
    · rintro ⟨x, u⟩; simp [prod2, sg_not]
  · rw [condVar_of_symm _ _ _ i1.toPerm, fin]
    · intro z; simp [Pairwise.wt, Inputs.wt, ole, uniformInputs]
    · rintro ⟨x, u⟩
      funext ⟨i, hi⟩
      have : i = 0 := by fin_cases i <;> simp_all
      subst this
      simp [Pairwise.see, ole]
    · rintro ⟨x, u⟩; simp [prod2, sg_not]

/-- The hypotheses of `ClaimPairwise` hold, and the hidden variances sum to exactly twice the variance. -/
theorem ole_tight : (∀ z, prod2 z ≡ ∑ i, ((ole.see z i).2 ()).val [ZMOD 8380417]) ∧ Width 2 (fun z => (prod2 z : ℝ)) ∧
    ∑ h, ole.hiddenVar (fun z => prod2 z) h = 2 * ∑ z, ole.wt z * ((prod2 z : ℝ) - 0) ^ 2 ∧
    ∑ z, ole.wt z * ((prod2 z : ℝ) - 0) ^ 2 = 1 := by
  refine ⟨fun z => ?_, ⟨-1, fun z => by simp only [prod2, sg]; split_ifs <;> norm_num⟩,
    by simp [ole_hidden, prod2_sq, ole_wt], by simp [prod2_sq, ole_wt]⟩
  rw [show (8380417 : ℤ) = ((8380417 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff]
  simp [Fin.sum_univ_two, Pairwise.see, ole, prod2]

/-! ## Parity -/

/-- With `2^D W = q` all other hypotheses of `ClaimDegree` hold for `D + 1` bits, and its conclusion fails. -/
theorem parity_breaks (D : ℕ) : Width 1 (parity (ι := Fin (D + 1)) 1) ∧
    CongDeg id (2 ^ D * 1) D (parity (ι := Fin (D + 1)) 1) ∧
    D * (uniformInputs (Fin (D + 1)) Bool).var (parity 1) <
      ∑ h, (uniformInputs (Fin (D + 1)) Bool).hiddenVar (parity 1) h := by
  obtain ⟨a, b, c⟩ := parityHidden (ι := Fin (D + 1)) D 1 zero_le_one
  refine ⟨a, b, ?_⟩
  rw [sum_congr rfl fun h _ => (c h).1, (c 0).2]
  simp

/-! ## One oblivious transfer -/

/-- Each of two parties holds a bit and a mask modulo 3. Party 0 offers `(-r, 1 - r)` in the order that its bit `x₀`
sets, and party 1 picks by its bit `x₁`, so it receives `(x₀ xor x₁) - r`. -/
noncomputable def xorByOT : Protocol (Fin 2) (fun _ => Bool × ZMod 3) Unit (ZMod 3) (ZMod 3 × ZMod 3) Bool where
  key _ := 1
  key_nonneg _ := zero_le_one
  key_sum := by simp
  coins := uniformInputs _ _
  f a b := if b then a.2 else a.1
  steps _ := [.call 0 1 (fun x _ => if x.1 then (1 - x.2, -x.2) else (-x.2, 1 - x.2)) fun x _ => x.1]

/-- The shared bit `x₀ xor x₁`. -/
def xorBit (z : Unit × (Fin 2 → Bool × ZMod 3)) (_ : Fin 1) : ℤ := if (z.2 0).1 = (z.2 1).1 then 0 else 1

/-- The hypotheses of `ClaimCalls` and `ClaimCallsBox` hold with `q = 3`, `W = 1` and one call that hides `(3, 2)`, and both parties
hide all of the variance `1/4`: the bound for messages alone, `∑ Vₕ ≤ Var`, fails once a call is allowed. With
the call charged to the receiver and one bit of entropy on each side, `ClaimCallsBox` reads `2^1 + 2^(1 - 1) ≤ 1 + 2`, an equality. -/
theorem one_ot : Hides xorByOT.f 3 2 ∧ xorByOT.ShortSum 3 1 xorBit ∧ xorByOT.calls {0, 1} 0 = 1 ∧
    ∀ h, xorByOT.hiddenVar (fun z => xorBit z 0 - 1 / 2) h = 1 / 4 := by
  refine ⟨⟨by norm_num, by norm_num, by decide, by simp⟩, ⟨⟨fun i v _ => if i = 0 then v.2.1.2.val else (v.2.2.headD 0).val,
    fun z k => ?_⟩, fun k => ⟨0, fun z => by simp only [xorBit]; split_ifs <;> norm_num⟩⟩,
    by simp [Protocol.calls, xorByOT, callsWithin], fun h => ?_⟩
  · obtain ⟨_, ω⟩ := z
    have : ∀ a b : Bool × ZMod 3, (if a.1 = b.1 then 0 else 1 : ℤ) ≡ a.2.val +
        (if b.1 then (if a.1 then (1 - a.2, -a.2) else (-a.2, 1 - a.2)).2
          else (if a.1 then (1 - a.2, -a.2) else (-a.2, 1 - a.2)).1 : ZMod 3).val [ZMOD 3] := by decide
    simpa [Fin.sum_univ_two, Protocol.see, xorByOT, histories, xorBit] using this (ω 0) (ω 1)
  have fin : ∑ z, xorByOT.wt z * ((xorBit z 0 : ℝ) - 1 / 2) ^ 2 = 1 / 4 := by
    rw [sum_congr rfl fun z _ => by
      rw [show ((xorBit z 0 : ℝ) - 1 / 2) ^ 2 = 1 / 4 by simp only [xorBit]; split_ifs <;> norm_num],
      ← sum_mul, Protocol.wt_sum, one_mul]
  have neg : ∀ a b a' b' : Bool, (a' = b' ↔ ¬ a = b) →
      ((if a' = b' then 0 else 1 : ℤ) : ℝ) - 1 / 2 = -(((if a = b then 0 else 1 : ℤ) : ℝ) - 1 / 2) := by
    intro a b a' b' e; by_cases c : a = b <;> simp [c, e] <;> norm_num
  let s0 : Bool × ZMod 3 → Bool → Bool × ZMod 3 := fun a b => (!a.1, if a.1 = b then a.2 + 1 else a.2 - 1)
  have i0 : Involutive fun z : Unit × (Fin 2 → Bool × ZMod 3) => (z.1, update z.2 0 (s0 (z.2 0) (z.2 1).1)) := by
    rintro ⟨_, ω⟩
    have : ∀ a b, s0 (s0 a b) b = a := by decide
    simp [this]
  have i1 : Involutive fun z : Unit × (Fin 2 → Bool × ZMod 3) => (z.1, update z.2 1 (!(z.2 1).1, (z.2 1).2)) := by
    rintro ⟨_, ω⟩; simp
  unfold Protocol.hiddenVar
  fin_cases h
  · rw [condVar_of_symm _ _ _ i0.toPerm, fin]
    · intro z; simp [Protocol.wt, Inputs.wt, xorByOT, uniformInputs]
    · rintro ⟨⟨⟩, ω⟩
      refine Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_)
      have : i = 1 := by fin_cases i <;> simp_all
      subst this
      simp only [Protocol.others, Protocol.see, xorByOT, histories, Involutive.coe_toPerm, update_self,
        update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      generalize ω 0 = a; generalize ω 1 = b
      revert a b; decide
    · rintro ⟨_, ω⟩
      exact neg _ _ _ _ (by simp [s0]; cases (ω 0).1 <;> cases (ω 1).1 <;> simp)
  · rw [condVar_of_symm _ _ _ i1.toPerm, fin]
    · intro z; simp [Protocol.wt, Inputs.wt, xorByOT, uniformInputs]
    · rintro ⟨_, ω⟩
      refine Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_)
      have : i = 0 := by fin_cases i <;> simp_all
      subst this
      simp [Protocol.others, Protocol.see, xorByOT, histories]
    · rintro ⟨_, ω⟩
      exact neg _ _ _ _ (by simp; cases (ω 0).1 <;> cases (ω 1).1 <;> simp)

/-! ## A dealt nonce -/

/-- A dealer draws `Y` uniform on `n` values and `r` uniform modulo `q`, and hands out `r` and `Y - r`. Both sides find `Y`
uniform, so the hypotheses of `ClaimNonceGivesOT` hold. -/
theorem dealt_hidden (q n : ℕ) [NeZero q] :
    let w : Fin n × ZMod q → ℝ := fun _ => 1 / (n * q)
    HiddenUniform w (fun ω => ω.2) (fun ω => ω.1) n ∧ HiddenUniform w (fun ω => (ω.1.1 : ZMod q) - ω.2) (fun ω => ω.1) n := by
  intro w
  have key : ∀ v : Fin n × ZMod q → ZMod q, (∀ (t : Fin n) a, ∃! r, v (t, r) = a) →
      HiddenUniform w v (fun ω => ω.1) n := fun v hv => by
    classical
    have one : ∀ (t : Fin n) a (c : ℝ), ∑ r, (if v (t, r) = a then c else 0) = c := fun t a c => by
      obtain ⟨r, h1, h2⟩ := hv t a
      rw [sum_eq_single r (fun r' _ n => if_neg fun e => n (h2 r' e)) (by simp), if_pos h1]
    refine ⟨fun ω => ω.1.2, fun a t ht => ?_⟩
    have n0 : (n : ℝ) ≠ 0 := by have : n ≠ 0 := by omega
                                exact_mod_cast this
    simp only [pr, Fintype.sum_prod_type, w]
    rw [sum_eq_single ⟨t, ht⟩ (fun s _ n => sum_eq_zero fun r _ => if_neg fun e => n (Fin.ext e.2)) (by simp)]
    simp only [and_true]
    convert (one ⟨t, ht⟩ a _).trans (?_ : (1 / (n * q) : ℝ) = (∑ s : Fin n, ∑ r, if v (s, r) = a then 1 / (n * q : ℝ) else 0) / n)
    simp only [one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  exact ⟨key _ fun t a => ⟨a, rfl, fun _ e => e⟩,
    key _ fun t a => ⟨(t.1 : ZMod q) - a, by simp, fun r e => by rw [← e]; simp⟩⟩

end LowerBounds.Joint.Witness
