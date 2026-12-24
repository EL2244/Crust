import NistP.Inversion.SizePortable
import NistP.Inversion.SizeTables

/-!
# Inversion with fewer limbs, modulo the primes and group orders of P-384 and P-521
-/
namespace NistP.Inversion

/-- The tables for 384 bits, with their rules. -/
def tables384 : List (Sizes × Rule) :=
  [(half50x384, halfDelta), (half52x384, halfDelta), (half60x384, halfDelta), (three51x384, periodThree),
   (three60x384, periodThree), (fifty50x384, periodFifty)]

/-- The tables for 521 bits, with their rules. -/
def tables521 : List (Sizes × Rule) :=
  [(half50x521, halfDelta), (half52x521, halfDelta), (half60x521, halfDelta), (three51x521, periodThree),
   (three60x521, periodThree), (fifty50x521, periodFifty)]

theorem lt_mul_limbsFor {W : Nat} (hW : 0 < W) (k : Nat) : k < W * limbsFor W k := Nat.lt_mul_div_succ k hW

theorem coBound_le {M N e₀ : Nat} {plan : Nat → Widths} (hk : ∀ i, (plan i).a + N ≤ (plan i).k) (i : Nat) :
    coBound M N e₀ plan i ≤ e₀ + i * M := by
  induction i with
  | zero => simp [coBound]
  | succ i ih =>
    rw [coBound]
    apply Nat.div_le_of_le_mul
    have h1 : 2 ^ (plan i).a * (2 ^ N * coBound M N e₀ plan i) ≤ 2 ^ (plan i).k * (e₀ + i * M) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hk i)) ih
    have h2 : (2 ^ (plan i).k - 1) * M ≤ 2 ^ (plan i).k * M := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.mul_add]
    omega

theorem coBound_lt {M N e₀ bits W : Nat} {plan : Nat → Widths} (hM : M ≤ 2 ^ bits) (he : e₀ ≤ M) (hW : 0 < W)
    (hk : ∀ i, (plan i).a + N ≤ (plan i).k) {i : Nat} (hi : i < 63) :
    2 * coBound M N e₀ plan i < 2 ^ (W * limbsFor W (bits + 6)) := by
  have b1 := coBound_le (M := M) (e₀ := e₀) hk i
  have b2 : i * M ≤ 62 * 2 ^ bits := Nat.mul_le_mul (by omega) hM
  have b3 : 2 ^ (bits + 7) ≤ 2 ^ (W * limbsFor W (bits + 6)) := Nat.pow_le_pow_right (by decide) (lt_mul_limbsFor hW _)
  have b4 : 0 < 2 ^ bits := by positivity
  rw [pow_add] at b3; omega

/-- A table allows its own plan in limbs of any width. -/
theorem Sizes.allows_inLimbs {S : Sizes} (hp : S.passes < 63)
    (hs : ∀ i < S.passes, S.short.getD i 0 ≤ S.long.getD i 0) {M e₀ W : Nat} (hM : M ≤ 2 ^ S.bits)
    (he : e₀ ≤ M) (hW : 2 ≤ W) (j : Nat) (ordered : Bool) :
    S.allows M e₀ 2 (S.inLimbs W j ordered) = true := by
  refine List.all_eq_true.2 fun i hi => decide_eq_true ?_
  have hi := List.mem_range.1 hi
  have l1 := lt_mul_limbsFor (W := W) (by omega) (S.long.getD i 0)
  have l2 := lt_mul_limbsFor (W := W) (by omega) (S.short.getD i 0)
  have l4 : W * 1 ≤ W * limbsFor W (S.long.getD i 0) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hB := coBound_lt (N := S.N) (plan := S.inLimbs W j ordered) hM he (W := W) (by omega)
    (fun _ => by simp [Sizes.inLimbs]) (i := i + 1) (by omega)
  have := hs i hi
  refine ⟨by show 2 ≤ W * _; omega, .inl l1, .inl ?_, hB, .inl hB⟩
  cases ordered
  · exact lt_of_le_of_lt this l1
  · exact l2

/-- What the instances need of a table. -/
def Sizes.Good (bits : Nat) (t : Sizes × Rule) : Prop :=
  t.1.Holds t.2 ∧ t.1.bits = bits ∧ t.1.passes < 63 ∧ ∀ i < t.1.passes, t.1.short.getD i 0 ≤ t.1.long.getD i 0

theorem good384 : ∀ t ∈ tables384, Sizes.Good 384 t := by
  simp only [tables384, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨half50x384_holds, by decide⟩, ⟨half52x384_holds, by decide⟩, ⟨half60x384_holds, by decide⟩,
    ⟨three51x384_holds, by decide⟩, ⟨three60x384_holds, by decide⟩, ⟨fifty50x384_holds, by decide⟩⟩

theorem good521 : ∀ t ∈ tables521, Sizes.Good 521 t := by
  simp only [tables521, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨half50x521_holds, by decide⟩, ⟨half52x521_holds, by decide⟩, ⟨half60x521_holds, by decide⟩,
    ⟨three51x521_holds, by decide⟩, ⟨three60x521_holds, by decide⟩, ⟨fifty50x521_holds, by decide⟩⟩

theorem cutInverse_inLimbs {bits : Nat} {t : Sizes × Rule} (ht : Sizes.Good bits t) {p : Nat} [hp : Fact p.Prime]
    (ho : (p : Int) % 2 = 1) (hb : p ≤ 2 ^ bits) {W : Nat} (hW : 2 ≤ W) (j : Nat) (ordered : Bool) {w x : Int}
    (hw : (2 : Int) ^ (t.1.N + j) ∣ w * p + 1) (h0 : 0 ≤ x) (hx : x < p) :
    cutInverse t.2 p w t.1.N (t.1.inLimbs W j ordered) (2 ^ (j * t.1.passes) % p) t.1.passes x =
      inverse t.2 p w t.1.N j t.1.passes x := by
  obtain ⟨h1, rfl, h3, h4⟩ := ht
  exact cutInverse_eq_inverse h1 (fun _ => ⟨rfl, rfl⟩)
    (Sizes.allows_inLimbs h3 h4 hb (Nat.mod_lt _ hp.out.pos).le hW j ordered) ho (by exact_mod_cast hb) hw h0 hx

/-- STATUS: modulo the prime or the group order of P-384, for each table and limbs of any width `W ≥ 2`: the inversion
that cuts `f` and `g` to the table's limbs after each pass (one count for both, or a count each for the long and the short
number) returns the same as the full one for every `0 ≤ x < M`, 0 included. -/
theorem cutInverse_384 : ∀ t ∈ tables384, ∀ M ∈ [P384.p, P384.n], ∀ W j : Nat, 2 ≤ W → ∀ (ordered : Bool) (w x : Int),
    (2 : Int) ^ (t.1.N + j) ∣ w * M + 1 → 0 ≤ x → x < M →
    cutInverse t.2 M w t.1.N (t.1.inLimbs W j ordered) (2 ^ (j * t.1.passes) % M) t.1.passes x =
      inverse t.2 M w t.1.N j t.1.passes x := by
  intro t ht M hM W j hW o w x hw h0 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl <;>
    exact cutInverse_inLimbs (good384 t ht) (by decide +kernel) (by decide +kernel) hW j o hw h0 hx

/-- STATUS: the same modulo the prime or the group order of P-521. -/
theorem cutInverse_521 : ∀ t ∈ tables521, ∀ M ∈ [P521.p, P521.n], ∀ W j : Nat, 2 ≤ W → ∀ (ordered : Bool) (w x : Int),
    (2 : Int) ^ (t.1.N + j) ∣ w * M + 1 → 0 ≤ x → x < M →
    cutInverse t.2 M w t.1.N (t.1.inLimbs W j ordered) (2 ^ (j * t.1.passes) % M) t.1.passes x =
      inverse t.2 M w t.1.N j t.1.passes x := by
  intro t ht M hM W j hW o w x hw h0 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl <;>
    exact cutInverse_inLimbs (good521 t ht) (by decide +kernel) (by decide +kernel) hW j o hw h0 hx

/-! ## Scaled matrices, and short cofactors in the first passes -/

/-- The finite check for the deferred plans of a list of tables. -/
def deferredOk (ts : List Sizes) (M : Nat) : Bool :=
  ts.all fun S => [64, 60, 51, 50, 30].all fun W => [S.N, 56, 60].all fun K => [0, S.bits / K].all fun m =>
    [false, true].all fun o => decide (K < S.N) ||
      (decide (K ≤ 60) && S.allows M 1 2 (S.deferred W (K - S.N) m o) &&
        divided (S.deferred W (K - S.N) m o) S.passes == S.N * S.passes + raised (S.deferred W (K - S.N) m o) S.passes)

theorem cutInverse_deferred {bits : Nat} {ts : List (Sizes × Rule)} (hg : ∀ t ∈ ts, Sizes.Good bits t) {p : Nat}
    [Fact p.Prime] (ho : (p : Int) % 2 = 1) (hb : p ≤ 2 ^ bits) (h : deferredOk (ts.map (·.1)) p = true)
    {t : Sizes × Rule} (ht : t ∈ ts) {W : Nat} (hW : W ∈ [64, 60, 51, 50, 30]) {K : Nat} (hK : K ∈ [t.1.N, 56, 60])
    (hN : t.1.N ≤ K) {m : Nat} (hm : m ∈ [0, bits / K]) (o : Bool) {w x : Int}
    (hw : (2 : Int) ^ 120 ∣ w * p + 1) (h0 : 0 ≤ x) (hx : x < p) :
    cutInverse t.2 p w t.1.N (t.1.deferred W (K - t.1.N) m o) 1 t.1.passes x = ((x : ZMod p)⁻¹).val := by
  obtain ⟨h1, rfl, -, -⟩ := hg t ht
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1
    (List.all_eq_true.1 h _ (List.mem_map_of_mem ht)) W hW) K hK) m hm) o (by cases o <;> simp)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨⟨a1, a2⟩, a3⟩ := this.resolve_left (by omega)
  refine cutInverse_prime (e₀ := 1) h1 a2 ho (by exact_mod_cast hb) (fun i => ?_) (by simp [a3]) h0 hx
  refine (pow_dvd_pow 2 ?_).trans hw
  simp only [Sizes.deferred]
  split_ifs <;> simp only <;> omega

/-- STATUS: modulo the prime or the group order of P-384, for each table, limbs of 64, 60, 51, 50 or 30 bits, and the matrix
of a pass of `N` steps as it is (`K = N`) or scaled to `2^K` with `K = 56` or `60`: the inversion that cuts `f` and `g` to the
table's limbs, and either divides the cofactors in every pass or leaves them undivided and short in the first
`⌊384 / K⌋` passes and divides them twice in as many passes after these, returns the canonical inverse of every
`0 ≤ x < M`, and 0 for 0 (`w = -1/M` modulo `2^120`). -/
theorem cutInverse_deferred_384 : ∀ t ∈ tables384, ∀ W ∈ [64, 60, 51, 50, 30], ∀ K ∈ [t.1.N, 56, 60], t.1.N ≤ K →
    ∀ m ∈ [0, 384 / K], ∀ (ordered : Bool) (w x : Int), 0 ≤ x →
    ((2 : Int) ^ 120 ∣ w * P384.p + 1 → x < P384.p →
      cutInverse t.2 P384.p w t.1.N (t.1.deferred W (K - t.1.N) m ordered) 1 t.1.passes x = ((x : P384.F)⁻¹).val) ∧
    ((2 : Int) ^ 120 ∣ w * P384.n + 1 → x < P384.n →
      cutInverse t.2 P384.n w t.1.N (t.1.deferred W (K - t.1.N) m ordered) 1 t.1.passes x = ((x : P384.S)⁻¹).val) :=
  fun _ ht _ hW _ hK hN _ hm o _ _ h0 =>
    ⟨fun hw hx => cutInverse_deferred good384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ht hW hK hN hm o hw h0 hx,
     fun hw hx => cutInverse_deferred good384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ht hW hK hN hm o hw h0 hx⟩

/-- STATUS: the same for P-521, with `⌊521 / K⌋` passes. -/
theorem cutInverse_deferred_521 : ∀ t ∈ tables521, ∀ W ∈ [64, 60, 51, 50, 30], ∀ K ∈ [t.1.N, 56, 60], t.1.N ≤ K →
    ∀ m ∈ [0, 521 / K], ∀ (ordered : Bool) (w x : Int), 0 ≤ x →
    ((2 : Int) ^ 120 ∣ w * P521.p + 1 → x < P521.p →
      cutInverse t.2 P521.p w t.1.N (t.1.deferred W (K - t.1.N) m ordered) 1 t.1.passes x = ((x : P521.F)⁻¹).val) ∧
    ((2 : Int) ^ 120 ∣ w * P521.n + 1 → x < P521.n →
      cutInverse t.2 P521.n w t.1.N (t.1.deferred W (K - t.1.N) m ordered) 1 t.1.passes x = ((x : P521.S)⁻¹).val) :=
  fun _ ht _ hW _ hK hN _ hm o _ _ h0 =>
    ⟨fun hw hx => cutInverse_deferred good521 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ht hW hK hN hm o hw h0 hx,
     fun hw hx => cutInverse_deferred good521 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ht hW hK hN hm o hw h0 hx⟩

/-! ## Cuts by the steps that are left need no bound on sizes -/

/-- STATUS: the table without shrinking holds for every rule whose passes suffice. -/
theorem Sizes.plain_holds {r : Rule} {bits N passes : Nat} (hb : 0 < bits)
    (hu : ∀ f g : Int, f % 2 = 1 → 0 ≤ g → g ≤ f → f ≤ 2 ^ bits → Int.gcd f g = 1 →
      (run r (start f g) (N * passes)).f.natAbs = 1) : (Sizes.plain bits N passes).Holds r := by
  intro f g hf h0 hg hM
  simp only [Sizes.plain, Sizes.passes, List.length_replicate] at *
  refine ⟨fun i hi => ?_, hu f g hf h0 hg hM⟩
  have := run_abs_le r (start f g) hf (B := f) (by simp only [start]; rw [abs_le]; omega)
    (by simp only [start]; rw [abs_le]; omega) (N * (i + 1))
  have h2 : (2 : Int) ∣ 2 ^ bits := dvd_pow_self 2 hb.ne'
  have key : ∀ {a : Int} {k : Nat}, |a| < 2 ^ k → a.natAbs < 2 ^ k := fun h => by
    rw [← Int.natCast_natAbs] at h; exact_mod_cast h
  obtain ⟨n1, n2⟩ := mat_rowsLe r (start f g) (N * (i + 1))
  have := abs_nonneg (mat r (start f g) (N * (i + 1))).u
  have := abs_nonneg (mat r (start f g) (N * (i + 1))).q
  have : (0 : Int) < 2 ^ (N * (i + 1)) := by positivity
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, if_true, Option.getD_some,
    List.getElem?_map, List.getElem?_range hi, Option.map_some, State.long, State.short]
  by_cases hy : 0 ≤ (run r (start f g) (N * (i + 1))).y <;> simp only [hy, if_true, if_false] <;>
    refine ⟨.inl (key ?_), key ?_, key ?_⟩ <;> first | omega | (rw [pow_succ]; omega)

/-- STATUS: for every rule and odd prime `p ≤ 2^bits`, if fewer than 63 passes of `N` steps give `f = ±1`, then `f` and `g` may be cut
after each pass to the limbs that hold two bits more than there are steps left: the result is that of the full
inversion for every `0 ≤ x < p`. -/
theorem cutInverse_byStepsLeft {r : Rule} {bits N passes p W : Nat} [hp : Fact p.Prime] (h1 : 0 < bits)
    (hu : ∀ f g : Int, f % 2 = 1 → 0 ≤ g → g ≤ f → f ≤ 2 ^ bits → Int.gcd f g = 1 →
      (run r (start f g) (N * passes)).f.natAbs = 1) (h63 : passes < 63) (ho : (p : Int) % 2 = 1)
    (hb : p ≤ 2 ^ bits) (hW : 0 < W) (j : Nat) {w x : Int} (hw : (2 : Int) ^ (N + j) ∣ w * p + 1) (h0 : 0 ≤ x)
    (hx : x < p) :
    cutInverse r p w N ((Sizes.plain bits N passes).byStepsLeft W j 2) (2 ^ (j * passes) % p) passes x =
      inverse r p w N j passes x := by
  have hl : (Sizes.plain bits N passes).passes = passes := List.length_replicate
  have := cutInverse_eq_inverse (Sizes.plain_holds h1 hu) (p := p) (j := j) (w := w) (x := x)
    (plan := (Sizes.plain bits N passes).byStepsLeft W j 2) (fun _ => ⟨rfl, rfl⟩) ?_ ho (by exact_mod_cast hb) hw h0 hx
  · rwa [hl] at this
  refine List.all_eq_true.2 fun i hi => decide_eq_true ?_
  have hi := List.mem_range.1 hi
  rw [hl] at hi
  have l1 := lt_mul_limbsFor hW (min bits (N * (passes - (i + 1)) + 2 - 1))
  have hB := coBound_lt (N := N) (plan := (Sizes.plain bits N passes).byStepsLeft W j 2) hb
    (Nat.mod_lt (2 ^ (j * passes)) hp.out.pos).le hW (fun _ => by simp [Sizes.byStepsLeft, Sizes.plain])
    (i := i + 1) (by omega)
  simp only [hl]
  simp only [Sizes.plain, Sizes.byStepsLeft, Sizes.passes, List.length_replicate, List.getD_eq_getElem?_getD,
    List.getElem?_replicate, hi, if_true, Option.getD_some] at *
  exact ⟨by omega, by omega, by omega, hB, .inl hB⟩

/-! ## The inversion with a lagged update -/

/-- The plans in limbs of 60 bits: by the table, with short cofactors at first, and by the steps left. -/
def Sizes.portablePlans (S : Sizes) : List (Nat → Widths) :=
  [S.inLimbs 60 0 false, S.inLimbs 60 0 true, S.deferred 60 0 (S.bits / 60) false, S.deferred 60 0 (S.bits / 60) true,
   S.byStepsLeft 60 0 30]

theorem portableCut_plans {S : Sizes} (hS : S.Holds halfDelta) {p n b : Nat} [Fact p.Prime] (hN : S.N = 60)
    (h : S.passes = b + 1 ∧ b < 2 ^ 32 ∧ (p : Int) < 2 ^ n ∧ 65 * (2 ^ n - (p : Int)) < 2 ^ n ∧ (p : Int) % 2 = 1 ∧
      (p : Int) ≤ 2 ^ S.bits ∧ (S.portablePlans.all fun plan => S.allows p 1 30 plan &&
        divided plan (b + 1) == 60 * (b + 1) + raised plan (b + 1) && decide (coBound p 60 1 plan (b + 1) ≤ 32 * p)) = true)
    {plan : Nat → Widths} (hp : plan ∈ S.portablePlans) {w x : Int} (hw : (2 : Int) ^ 120 ∣ w * p + 1)
    (h0 : 0 ≤ x) (hx : x < p) : portableCut n (2 ^ n - p) w 30 plan b x = ((x : ZMod p)⁻¹).val := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  have := List.all_eq_true.1 a7 plan hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  refine portableCut_prime hS (sub_sub_cancel _ _) hN a1 (by decide) (by decide) a2 (by omega) a4 a5 a6 this.1.1
    (fun i => (pow_dvd_pow 2 ?_).trans hw) this.1.2 this.2 h0 hx
  simp only [Sizes.portablePlans, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [Sizes.deferred, Sizes.inLimbs, Sizes.byStepsLeft, hN] <;>
    first | omega | (split_ifs <;> simp only <;> omega)

/-- STATUS: the inversion with a lagged update in 15 passes with any of the five plans in limbs of 60 bits returns the canonical
inverse of every `0 ≤ x < M`, and 0 for 0, modulo the prime and the group order of P-384 (`w = -1/M` modulo `2^120`). -/
theorem portableCut_384 : ∀ plan ∈ half60x384.portablePlans, ∀ w x : Int, 0 ≤ x →
    ((2 : Int) ^ 120 ∣ w * P384.p + 1 → x < P384.p →
      portableCut 384 (2 ^ 384 - P384.p) w 30 plan 14 x = ((x : P384.F)⁻¹).val) ∧
    ((2 : Int) ^ 120 ∣ w * P384.n + 1 → x < P384.n →
      portableCut 384 (2 ^ 384 - P384.n) w 30 plan 14 x = ((x : P384.S)⁻¹).val) :=
  fun _ hp _ _ h0 =>
    ⟨fun hw hx => portableCut_plans half60x384_holds rfl (by decide +kernel) hp hw h0 hx,
     fun hw hx => portableCut_plans half60x384_holds rfl (by decide +kernel) hp hw h0 hx⟩

/-- STATUS: the same in 20 passes for P-521. -/
theorem portableCut_521 : ∀ plan ∈ half60x521.portablePlans, ∀ w x : Int, 0 ≤ x →
    ((2 : Int) ^ 120 ∣ w * P521.p + 1 → x < P521.p →
      portableCut 521 (2 ^ 521 - P521.p) w 30 plan 19 x = ((x : P521.F)⁻¹).val) ∧
    ((2 : Int) ^ 120 ∣ w * P521.n + 1 → x < P521.n →
      portableCut 521 (2 ^ 521 - P521.n) w 30 plan 19 x = ((x : P521.S)⁻¹).val) :=
  fun _ hp _ _ h0 =>
    ⟨fun hw hx => portableCut_plans half60x521_holds rfl (by decide +kernel) hp hw h0 hx,
     fun hw hx => portableCut_plans half60x521_holds rfl (by decide +kernel) hp hw h0 hx⟩

/-! ## The plans in limbs, and runs -/

set_option maxRecDepth 100000

-- Limbs of `f` and `g` after each pass of the inversion with a lagged update on P-521: long, short, by the steps left; cofactors.
example : half60x521.long.map (limbsFor 60) = [9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 7, 7, 6, 5, 4, 4, 3, 2, 1, 1] ∧
    half60x521.short.map (limbsFor 60) = [9, 8, 8, 7, 7, 7, 6, 6, 5, 5, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1] ∧
    (List.range 20).map (fun i => (half60x521.byStepsLeft 60 0 30 i).long / 60) =
      [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 7, 6, 5, 4, 3, 2, 1] ∧
    (List.range 9).map (fun i => (half60x521.deferred 60 0 8 true i).colong / 60) = [2, 3, 4, 5, 6, 7, 8, 9, 9] ∧
    (List.range 9).map (fun i => (half60x521.deferred 60 0 8 true i).coshort / 60) = [1, 2, 2, 3, 3, 4, 4, 5, 9] := by
  decide

-- The definitions run, and the premises on `w` can be met.
example : (2 : Int) ^ 120 ∣ 1 * P521.p + 1 ∧
    portableCut 521 1 1 30 (half60x521.deferred 60 0 8 true) 19 2 = 2 ^ 520 ∧
    cutInverse periodThree P521.p 1 51 (three51x521.inLimbs 51 0 true) 1 27 2 = 2 ^ 520 := by decide +kernel

-- A cut that is too narrow gives a wrong result: the short width for both numbers, on the input `2^500`.
example : cutInverse halfDelta P521.p 1 60
    (fun i => { half60x521.inLimbs 60 0 true i with long := (half60x521.inLimbs 60 0 true i).short }) 1 20 (2 ^ 500)
    ≠ 2 ^ 21 ∧ cutInverse halfDelta P521.p 1 60 (half60x521.inLimbs 60 0 true) 1 20 (2 ^ 500) = 2 ^ 21 := by
  decide +kernel

end NistP.Inversion
