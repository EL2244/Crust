import NistP.Models.P521Avx2.Half
import NistP.Models.Vartime.P521Avx2
/-!
# P-521 on four AVX2 lanes, variable time: the stages that make digits, read stored points and choose the result
-/
set_option exponentiation.threshold 600

namespace NistP.Models.P521Avx2.Vt
open NistP.Link NistP.Sched
open NistP.Models.Vartime.P521Avx2 (FixedOk)

variable {I : Interp P521.Point P521.F} {x : Nat}

/-- Four numbers `e` to the x-coordinates, then the y-coordinates, of `2 e + 1` times `c G`, from a table of `N` entries. -/
def tableSpec (c : Int) (N : Nat) : Link.Spec where
  nArg := 4
  nOut := 8
  nPt := 1
  pre := [{ rep := 7, pt := [(1, 0)] }]
  post := (List.range 4).map fun l => { rep := 64, pt := [(c, 0)], args := [.var l, .var (4 + l), .var (8 + l), .const N] }

/-- For each of four numbers `e`, which stand for place and sign together: entry `e`, or entry `-1 - e` with `y` negated. -/
def FetchRel (N : Nat) (g : Nat → P521.F × P521.F) (a b : List P521.F) : Prop :=
  ∀ l < 4, ∀ e : ℤ, -(N : ℤ) ≤ e → e < N → a.getD l 0 = e →
    let i := (if e < 0 then -1 - e else e).toNat
    b.getD l 0 = (g i).1 ∧ b.getD (4 + l) 0 = if e < 0 then -(g i).2 else (g i).2

theorem tableSpec_sound {c : Int} {N : Nat} {g} (hN : N < 2 ^ 64) (hg : FixedOk (c • P521.G) N g)
    (h7 : Has I (E.base P521 P521.G) := by rfl) (hf : Has I fetched := by rfl) :
    (tableSpec c N).Sound I x (FetchRel N g) := by
  intro a k b P y ha hk hb hP _ hab pre _
  obtain rfl := List.length_eq_zero_iff.1 hk
  obtain ⟨B, rfl⟩ := List.length_eq_one_iff.1 hP
  obtain rfl : B = P521.G := by simpa [E.base, Lin.eval] using h7.elim (pre _ (List.mem_singleton_self _)) rfl rfl
  change a.length = 4 at ha
  refine ⟨[], rfl, fun f hm => ?_⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hm
  have hl := List.mem_range.1 hl
  refine hf.intro (Q' := c • P521.G) (by simp [Lin.eval]) (l' := [a.getD l 0, b.getD l 0, b.getD (4 + l) 0, N]) ?_
    fun e h1 h2 h3 => ?_
  · simp [Expr.eval, List.getD_eq_getElem?_getD, List.getElem?_append, ha, hl, show 8 + l - 4 = 4 + l by omega,
      show ¬8 + l < 4 by omega]
  · simp only [List.getD_cons_succ, List.getD_cons_zero, ZMod.val_natCast_of_lt (hN.trans (by decide +kernel : _ < P521.p))]
      at h1 h2 h3 ⊢
    obtain ⟨e1, e2⟩ := hab l hl e h1 h2 h3
    obtain ⟨u, w, h, -, r1, r2⟩ := hg (if e < 0 then -1 - e else e).toNat (by split <;> omega)
    rw [e1, e2, r1, r2, one_pow, one_pow, mul_one, mul_one]
    by_cases s : e < 0 <;> simp only [s, ite_true, ite_false] at h ⊢
    · rw [show 2 * e + 1 = -(2 * ((-1 - e).toNat : ℤ) + 1) by omega, neg_smul]; exact h.neg
    · rwa [show e = (e.toNat : ℤ) by omega]

/-- The number `e` of the digit `2 e + 1` in window `j` of `m` of `2 y + 1`; if `τ` the digit is negated, which takes `e` to `-1 - e`. -/
def word (τ : Bool) (y m j : Nat) : Int :=
  let e : Int := (y / 2 ^ (10 * j) % 1024 : Nat) - if j + 1 = m then 0 else 512
  if τ then -1 - e else e

/-- Variable `v` is the number of the lane's digit. -/
def slotPat (l : Lane) (v N : Nat) : Pat :=
  { rep := 63, bits := l.fixed.top :: l.fixed.low, args := [.var v, .const l.mark, .const N] }

theorem slot_holds {N : Nat} {τ c r p m j y s mark v P env} (hN : N < 2 ^ 64) (ht : ten x p j = y / 2 ^ (10 * j) % 1024)
    (hb : -(N : ℤ) ≤ word τ y m j ∧ word τ y m j < N) (hv : Expr.eval env (.var v) = (word τ y m j : P521.F))
    (hs : Has I slot := by rfl) : (slotPat ⟨s, fixedLook τ c r p m j, mark⟩ v N).Holds I x P env := by
  have d := (digit_place x _ _).symm.trans (fixedLook_digit (x := x) τ c r p m j)
  have w : 2 * word τ y m j + 1 = sgn τ * (2 * ten x p j - 1023 + if j + 1 = m then 1024 else 0) := by
    rw [ht, word]; cases τ <;> simp only [sgn] <;> split <;> simp <;> omega
  rw [← w] at d
  refine hs.intro rfl (l' := [(word τ y m j : P521.F), mark, N])
    (by simp only [slotPat, List.map_cons, List.map_nil, hv]; simp [Expr.eval]) ?_
  simp only [slot, slotPat, List.map_cons, List.headD_cons, List.tail_cons, place_eq, List.getD_cons_succ,
    List.getD_cons_zero, ZMod.val_natCast_of_lt (hN.trans (by decide +kernel : _ < P521.p))]
  generalize index x _ _ = i at d ⊢
  split at d <;> rename_i h
  · rw [ite_eq_left h, show word τ y m j = i by omega]; exact ⟨by omega, by simp⟩
  · rw [ite_eq_right h, show word τ y m j = -1 - i by omega]; exact ⟨by omega, by simp⟩

/-- The element is the number `k`. -/
def number (id k : Nat) : Entry P521 := { id := id, pred := fun _ _ a => a = [(k : P521.F)] }

/-- The number of a digit from ten bits `m`; `c` is 512, or 0 for the top digit, and `τ` negates the digit. -/
def turn (τ : Bool) (c m : Nat) : Int := if τ then -1 - ((m : ℤ) - c) else m - c

/-- Bits as for `slot`, elements `[m, N]`: `m < 1024` is a number, and `turn τ c m` is the number of the digit. -/
def ahead (id c : Nat) (τ : Bool) : Entry P521 :=
  { id := id, pred := fun b Q a => ∃ m < 1024, a.getD 0 0 = (m : ℕ) ∧ slot.pred b Q [(turn τ c m : P521.F), 0, a.getD 1 0] }

/-- From `m` and `τ` to the number of the digit; `n` signs. -/
def turnSpec (id n : Nat) (τ : Bool) : Link.Spec where
  nArg := 2
  nG := 1
  nOut := 1
  nBit := n
  pre := [{ rep := id, bits := bitVars 0 n, args := [.var 0, .var 2] }, { rep := 0, args := [.var 1, .const τ.toNat] }]
  post := [{ rep := 63, bits := bitVars 0 n, args := [.var 3, .const 0, .var 2] }]

/-- From ten bits and the bit `t` to `turn t c m`. -/
def TurnRel (c : Nat) (a b : List P521.F) : Prop :=
  ∀ (m : ℕ) (t : Bool), m < 1024 → a = [(m : P521.F), (t.toNat : P521.F)] → b = [(turn t c m : P521.F)]

theorem turnSpec_sound {id c n : Nat} {τ : Bool} (ha : Has I (ahead id c τ) := by rfl) (he : Has I (E.eq P521) := by rfl)
    (hs : Has I slot := by rfl) : (turnSpec id n τ).Sound I x (TurnRel c) := by
  intro a g b P y h hg _ _ _ hab pre _
  obtain ⟨u, t, rfl⟩ := List.length_eq_two.1 h
  obtain ⟨N, rfl⟩ := List.length_eq_one_iff.1 hg
  obtain ⟨p0, p1⟩ := List.forall_iff_forall_mem.2 pre
  obtain ⟨m, hm, e, q⟩ := ha.elim p0 rfl rfl
  have e' : t = ((τ.toNat : ℤ) : P521.F) := he.elim p1 rfl rfl
  obtain rfl := hab m τ hm (by rw [e', Int.cast_natCast]; exact congrArg (· :: _) e)
  exact ⟨[], rfl, List.forall_iff_forall_mem.1 (hs.intro rfl rfl q)⟩

/-- Whether `A = n - a`, and the bits of `A / 2` in groups of ten, the lowest first. -/
def tens (a : Nat) : List Nat :=
  (makeOdd params521.n a).2.toNat :: (List.range 52).map fun j => (makeOdd params521.n a).1 / 2 / 2 ^ (10 * j) % 1024

/-- What `tens a` says. -/
def digitsA (τ : Bool) : Link.Spec where
  nArg := 1
  nOut := 53
  abs := true
  pre := [{ rep := 65, args := [.var 0] }]
  post := { rep := 0, args := [.var 1, .const τ.toNat] } :: (List.range 52).map fun j =>
    { rep := if j = 51 then 74 else 73, bits := (lane2 τ j).fixed.top :: (lane2 τ j).fixed.low
      args := [.var (2 + j), .const 1024] }

theorem field_low {s y p n q : Nat} (h : p + n ≤ q) : (s + 2 ^ q * y) / 2 ^ p % 2 ^ n = s / 2 ^ p % 2 ^ n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_add, mul_assoc, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]

theorem field_high {s y p q : Nat} (h : s < 2 ^ q) : (s + 2 ^ q * y) / 2 ^ (q + p) = y / 2 ^ p := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h, Nat.zero_add]

theorem digitsB_sound {a b : Nat} {R : List P521.F → List P521.F → Prop}
    (hR : ∀ o, R [(b : P521.F)] o → o = (digits b).map Nat.cast)
    (h0 : Has I (scalar b) := by rfl) (he : Has I (E.eq P521) := by rfl) (hn : Has I (E.num P521) := by rfl) :
    (digitsSpec (makeShort 520 P521.n b).2 ((makeShort 520 P521.n b).1 % 2 == 0)).Sound I (mul2X a b) R := by
  intro i g o P y ha hg _ _ hy hab pre _
  replace hy := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 ha
  obtain rfl : s = b := by simpa [scalar, scalarFact, Expr.eval] using h0.elim (pre _ (List.mem_singleton_self _)) rfl rfl
  obtain rfl := hR o hab
  have odd : (((makeShort 520 P521.n b).1 % 2 : ℕ) : P521.F) =
      (((!((makeShort 520 P521.n b).1 % 2 == 0)).toNat : ℤ) : P521.F) := by
    generalize (makeShort 520 P521.n b).1 = K
    rcases Nat.mod_two_eq_zero_or_one K with h | h <;> simp [h]
  refine ⟨[], rfl, List.forall_mem_cons.2 ⟨he.intro rfl rfl (Int.cast_natCast _).symm,
    List.forall_mem_cons.2 ⟨he.intro rfl rfl odd, fun f hf => ?_⟩⟩⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
  have hj := List.mem_range.1 hj
  refine hn.intro rfl rfl ?_
  show Expr.eval _ (.var (3 + j)) = ((1 : ℤ) : P521.F) * (binary _ : P521.F)
  rw [binary_bits, hy, mul2X, field_low (by omega), pow_mul]
  simp only [digits]
  generalize signs b = x
  generalize makeShort 520 params521.n b = K
  simp [Expr.eval, Nat.add_comm 3, hj]

theorem word_big (τ : Bool) (y m j : Nat) : -(1024 : ℤ) ≤ word τ y m j ∧ word τ y m j < 1024 := by
  simp only [word]; split <;> split <;> omega

theorem digitsA_sound {a b : Nat} (hb : b < P521.n) {R : List P521.F → List P521.F → Prop}
    (hR : ∀ o, R [(a : P521.F)] o → o = (tens a).map Nat.cast) (h0 : Has I (number 65 a) := by rfl)
    (he : Has I (E.eq P521) := by rfl) (hs : Has I slot := by rfl)
    (h1 : Has I (ahead 73 512 (makeOdd P521.n a).2) := by rfl) (h2 : Has I (ahead 74 0 (makeOdd P521.n a).2) := by rfl) :
    (digitsA (makeOdd P521.n a).2).Sound I (mul2X a b) R := by
  intro i g o P y ha hg _ _ hy hab pre _
  replace hy := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 ha
  obtain rfl : s = a := by simpa [number, Expr.eval] using h0.elim (pre _ (List.mem_singleton_self _)) rfl rfl
  obtain rfl := hR o hab
  refine ⟨[], rfl, List.forall_mem_cons.2 ⟨he.intro rfl rfl (Int.cast_natCast _).symm, fun f hf => ?_⟩⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
  have hj := List.mem_range.1 hj
  have k1 := (makeShort_spec (t := 520) (n := P521.n) (by decide +kernel) hb).1
  have t : ten y 520 j = (makeOdd P521.n a).1 / 2 / 2 ^ (10 * j) % 1024 := by
    rw [ten, hy, mul2X, field_high (by rw [signs, pow_succ' 2 519] at *; omega)]
  have v : Expr.eval ([(a : P521.F)] ++ [] ++ (tens a).map Nat.cast ++ []) (.var (2 + j)) =
      (((makeOdd P521.n a).1 / 2 / 2 ^ (10 * j) % 1024 : ℕ) : P521.F) := by
    simp only [tens, show params521.n = P521.n from rfl]
    generalize makeOdd P521.n a = A
    simp [Expr.eval, Nat.add_comm 2, hj]
  generalize makeOdd P521.n a = A at *
  have q := hs.elim (slot_holds (P := []) (env := [(word A.2 (A.1 / 2) 52 j : P521.F)]) (v := 0) (N := 1024) (c := 1) (r := 1)
    (s := []) (mark := 0) (by norm_num) t (word_big ..) rfl hs) rfl rfl
  split
  · exact h2.intro rfl rfl ⟨_, Nat.mod_lt _ (by norm_num), v, by
      rwa [word, ite_eq_left (show j + 1 = 52 by omega)] at q⟩
  · exact h1.intro rfl rfl ⟨_, Nat.mod_lt _ (by norm_num), v, by
      rwa [word, ite_eq_right (show ¬j + 1 = 52 by omega)] at q⟩

/-- Stage 0 gives the digits of `b`, stages 1, 3 and 4 those of `a`, stage 2 reads the table. -/
def mul2Code (free pick : Nat) (steps : List Arith.Net.FStep) (res : List Arith.Net.Lin) (progs : List (Nat × Slp))
    (τ flip even : Bool) : Code :=
  { steps := steps, res := res, progs := progs
    init := [{ rep := 65, args := [.var 0] }, { rep := 60, args := [.var 1] }]
    extra := own free pick ++ [.real 0 (digitsSpec flip even), .real 1 (digitsA τ), .real 2 (tableSpec 1 1024),
      .real 3 (turnSpec 73 10 τ), .real 4 (turnSpec 74 11 τ)] }

/-- STATUS: P-521 on four AVX2 lanes, variable time: if the checker accepts the steps in the eight cases, the program stages run their
programs, stage 0 gives the digits of `b`, stages 1, 3 and 4 those of `a`, stage 2 reads a table `g` of the odd multiples of `G` and
stage `pick` chooses by its first argument (`free` is a number that no stage has; one list of steps serves all cases: the method
branches on the parity of `K`, and the list has both ways and a choice between them), then
for `a, b < n` and a finite point `P` the result has `Z = 0` or is `a G + b P` in Jacobian coordinates. -/
theorem mul2_rel {free pick steps res progs}
    (h : ∀ τ f e, mul2Check free (mul2Code free pick steps res progs τ f e) τ f e = true) (hf : 4 < free ∧ pick ≠ free)
    {R : Rel} (hp : ∀ e ∈ progs, ∀ a b, R e.1 a b → e.2.eval a = b) {a b : Nat} (ha : a < P521.n) (hb : b < P521.n)
    (h0 : ∀ o, R 0 [(b : P521.F)] o → o = (digits b).map Nat.cast)
    (h1 : ∀ o, R 1 [(a : P521.F)] o → o = (tens a).map Nat.cast)
    {g} (hg : FixedOk P521.G 1024 g) (h2 : ∀ a b, R 2 a b → FetchRel 1024 g a b)
    (h3 : ∀ a b, R 3 a b → TurnRel 512 a b) (h4 : ∀ a b, R 4 a b → TurnRel 0 a b) (hs : ∀ a b, R pick a b → PickRel a b)
    {Q : P521.Point} {u w X Y Z : P521.F} (hQ : IsAff Q u w)
    (hR : Arith.Net.Rel R steps res [(a : P521.F), b, u, w] [X, Y, Z]) (hz : Z ≠ 0) :
    Rep.jac (a • P521.G + b • Q) X Y Z := by
  refine mul2_sound ha hb (h _ _ _) rfl ⟨hf.2, fun id sp hm => ?_⟩
    (rest := [scalar b, number 65 a, ahead 73 512 (makeOdd P521.n a).2, ahead 74 0 (makeOdd P521.n a).2]) hp hs
    (List.forall_iff_forall_mem.1 ⟨digitsB_sound h0, digitsA_sound hb h1,
      Link.Spec.Sound.mono (tableSpec_sound (by norm_num) (by rw [one_smul]; exact hg)) h2,
      Link.Spec.Sound.mono turnSpec_sound h3, Link.Spec.Sound.mono turnSpec_sound h4⟩) hQ (fun f hm E => ?_) hR hz
  · simp only [List.mem_cons, Rule.real.injEq, List.not_mem_nil, or_false] at hm
    omega
  · simp only [mul2Code, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> rfl

/-! ## Four multiples of half the length -/

/-- The bits of `u` in groups of five, the lowest first, then the upper five signs of the idle place. -/
def groups (u k : Nat) : List Nat := (List.range 54).map (fun j => u / 32 ^ j % 32) ++ [16 * (k % 2)]

/-- What `groups` says of `k₀` (`r = 0`) or `k₁`. -/
def groupsSpec (r : Nat) : Link.Spec where
  nArg := 1
  nOut := 55
  abs := true
  pre := [{ rep := 67 + r, args := [.var 0] }]
  post := { rep := 3, bits := List.replicate 4 .zero ++ [.one], args := [.var 55, .const 1] } ::
    (List.range 54).map fun j => { rep := 3, bits := bitVars (270 * r + 5 * j) 5, args := [.var (1 + j), .const 1] }

/-- The numbers of the digits of `2 l + 1` (`r = 0`) or `2 h + 1`. -/
def wordsSpec (τ : Bool) (r : Nat) : Link.Spec where
  nArg := 2
  nOut := 27
  abs := true
  pre := [{ rep := 69 + r, args := [.var 0] }, { rep := 71, args := [.var 1] }]
  post := (List.range 27).map fun j => slotPat (laneHalf τ r j) (2 + j) (1024 / 2 ^ r)

/-- Whether the two points are negated. -/
def signsOf (σ₀ σ₁ : Bool) : Link.Spec :=
  { nArg := 1, nOut := 2, pre := [{ rep := 72, args := [.var 0] }]
    post := [{ rep := 0, args := [.var 1, .const σ₀.toNat] }, { rep := 0, args := [.var 2, .const σ₁.toNat] }] }

section
variable {τ : Bool} {k₀ k₁ l h : Nat} {R : List P521.F → List P521.F → Prop}

theorem groupsSpec_sound {r u k : Nat} (odd : k % 2 = 1)
    (hx : ∀ j < 54, x / 2 ^ (270 * r + 5 * j) % 2 ^ 5 = u / 2 ^ (5 * j) % 2 ^ 5)
    (hR : ∀ o, R [(k : P521.F)] o → o = (groups u k).map Nat.cast) (h0 : Has I (number (67 + r) k) := by rfl)
    (hn : Has I (E.num P521) := by rfl) : (groupsSpec r).Sound I x R := by
  intro i g o P y ha hg _ _ hy hab pre _
  obtain rfl := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 ha
  obtain rfl : s = k := by simpa [number, Expr.eval] using h0.elim (pre _ (List.mem_singleton_self _)) rfl rfl
  obtain rfl := hR o hab
  refine ⟨[], rfl, List.forall_mem_cons.2 ⟨hn.intro rfl rfl ?_, fun f hf => ?_⟩⟩
  · show ((16 * (k % 2) : ℕ) : P521.F) = ((1 : ℤ) : P521.F) * ((16 : ℕ) : P521.F)
    rw [odd, Int.cast_one, one_mul]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    have hj := List.mem_range.1 hj
    refine hn.intro rfl rfl ?_
    show Expr.eval _ (.var (1 + j)) = ((1 : ℤ) : P521.F) * (binary _ : P521.F)
    rw [binary_bits, hx j hj, pow_mul]
    simp [Expr.eval, groups, Nat.add_comm 1, List.getElem?_append_left, hj]

theorem wordsSpec_sound {r y : Nat} (hx : ∀ j < 27, ten x (540 + 270 * r) j = y / 2 ^ (10 * j) % 1024)
    (hb : ∀ j, -((1024 / 2 ^ r : ℕ) : ℤ) ≤ word τ y 27 j ∧ word τ y 27 j < (1024 / 2 ^ r : ℕ))
    (hR : ∀ o, R [(y : P521.F), (τ.toNat : P521.F)] o → o = (List.range 27).map fun j => (word τ y 27 j : P521.F))
    (h0 : Has I (number (69 + r) y) := by rfl) (h1 : Has I (number 71 τ.toNat) := by rfl) (hs : Has I slot := by rfl) :
    (wordsSpec τ r).Sound I x R := by
  intro i g o P z ha hg _ _ hy hab pre _
  obtain rfl := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨s, t, rfl⟩ := List.length_eq_two.1 ha
  obtain ⟨p0, p1⟩ := List.forall_iff_forall_mem.2 pre
  obtain rfl : s = y := by simpa [number, Expr.eval] using h0.elim p0 rfl rfl
  obtain rfl : t = τ.toNat := by simpa [number, Expr.eval] using h1.elim p1 rfl rfl
  obtain rfl := hR o hab
  refine ⟨[], rfl, fun f hf => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
  have hj := List.mem_range.1 hj
  exact slot_holds ((Nat.div_le_self ..).trans_lt (by norm_num)) (hx j hj) (hb j) (by simp [Expr.eval, Nat.add_comm 2, hj]) hs

theorem signsOf_sound {s : Nat} (hR : ∀ o, R [(s : P521.F)] o → o = [s % 2, s / 2 % 2].map Nat.cast)
    (h0 : Has I (number 72 s) := by rfl) (he : Has I (E.eq P521) := by rfl) :
    (signsOf (s % 2 = 1) (s / 2 % 2 = 1)).Sound I x R := by
  intro i g o P z ha hg _ _ _ hab pre _
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 ha
  obtain rfl : t = s := by simpa [number, Expr.eval] using h0.elim (pre _ (List.mem_singleton_self _)) rfl rfl
  obtain rfl := hR o hab
  have b : ∀ n : ℕ, ((n % 2 : ℕ) : P521.F) = (((decide (n % 2 = 1)).toNat : ℤ) : P521.F) := fun n => by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  exact ⟨[], rfl, List.forall_iff_forall_mem.1 ⟨he.intro rfl rfl (b s), he.intro rfl rfl (b (s / 2))⟩⟩

theorem ten_half (b₀ : k₀ < 2 ^ 270) (b₁ : k₁ < 2 ^ 270) (hl : l < 2 ^ 270) {j : Nat} (hj : j < 27) :
    ten (halfX k₀ k₁ l h) 540 j = l / 2 ^ (10 * j) % 1024 ∧ ten (halfX k₀ k₁ l h) 810 j = h / 2 ^ (10 * j) % 1024 := by
  have p : (2 : ℕ) ^ 270 = 2 * 2 ^ 269 := pow_succ' 2 269
  have c₀ : k₀ / 2 + 2 ^ 269 < 2 ^ 270 := by omega
  have c₁ : k₁ / 2 + 2 ^ 269 < 2 ^ 270 := by omega
  rw [ten, ten, halfX, show 540 + 10 * j = 270 + (270 + 10 * j) by omega,
    show 810 + 10 * j = 270 + (270 + (270 + 10 * j)) by omega, field_high c₀, field_high c₀, field_high c₁, field_high c₁,
    field_high hl]
  exact ⟨field_low (n := 10) (by omega), rfl⟩

theorem word_small (hh : h < 2 ^ 269) (j : Nat) : -(512 : ℤ) ≤ word τ h 27 j ∧ word τ h 27 j < 512 := by
  have : j = 26 → h / 2 ^ (10 * j) < 512 := fun e => e ▸ Nat.div_lt_of_lt_mul (hh.trans_eq (by decide +kernel))
  simp only [word]
  generalize h / 2 ^ (10 * j) = w at this
  clear hh
  split <;> split <;> omega

end

/-- The inputs are `l, h, τ, k₀, k₁`, the word of signs and the coordinates of the two points. -/
def halfCode (free pick : Nat) (steps : List Arith.Net.FStep) (res : List Arith.Net.Lin) (progs : List (Nat × Slp))
    (τ σ₀ σ₁ : Bool) : Code :=
  { steps := steps, res := res, progs := progs
    init := [69, 70, 71, 67, 68, 72].zipIdx.map fun e => { rep := e.1, args := [.var e.2] }
    extra := own free pick ++ [.real 0 (groupsSpec 0), .real 0 (groupsSpec 1), .real 1 (wordsSpec τ 0), .real 1 (wordsSpec τ 1),
      .real 2 (tableSpec 1 1024), .real 3 (tableSpec (2 ^ 260) 512), .real 4 (signsOf σ₀ σ₁)] }

/-- The coordinates of the two points with their signs. -/
def halfPoints (σ₀ σ₁ : Bool) : List Expr := [.var 6, .smul (sgn σ₀) (.var 7), .var 8, .smul (sgn σ₁) (.var 9)]

/-- STATUS: P-521 on four AVX2 lanes, variable time: if the checker accepts the steps in the eight cases, the program stages run their
programs, stage 0 gives `groups` for `k₀` and `k₁`, stage 1 the digits of `2 l + 1` and `2 h + 1`, stages 2 and 3 read tables of the odd
multiples of `G` and of `2 ^ 260 G`, stage 4 gives two bits of `s` and stage `pick` chooses by its first argument (`free` is a number
that no stage has), then for odd `k₀, k₁ < 2 ^ 270`, `l < 2 ^ 270`, `h < 2 ^ 269` and finite points the result has `Z = 0` or is
`±k₀ P₀ ± k₁ P₁ ± ((2 l + 1) G + (2 h + 1) 2 ^ 260 G)` in Jacobian coordinates,
minus where bit 0 of `s`, bit 1 of `s`, `τ` is set.  How `l`, `h`, `τ` come from two given numbers is not covered here. -/
theorem half_rel {free pick steps res progs}
    (ok : ∀ τ σ₀ σ₁, halfCheck free 10 (halfPoints σ₀ σ₁) (halfCode free pick steps res progs τ σ₀ σ₁) τ = true)
    (hf : 4 < free ∧ pick ≠ free) {R : Rel} (hp : ∀ e ∈ progs, ∀ a b, R e.1 a b → e.2.eval a = b) {τ : Bool}
    {k₀ k₁ l h s : Nat} (o₀ : k₀ % 2 = 1 ∧ k₀ < 2 ^ 270) (o₁ : k₁ % 2 = 1 ∧ k₁ < 2 ^ 270) (hl : l < 2 ^ 270)
    (hh : h < 2 ^ 269) (h0 : ∀ k ∈ [k₀, k₁], ∀ o, R 0 [(k : P521.F)] o → o = (groups (k / 2 + 2 ^ 269) k).map Nat.cast)
    (h1 : ∀ y ∈ [l, h], ∀ o, R 1 [(y : P521.F), (τ.toNat : P521.F)] o →
      o = (List.range 27).map fun j => (word τ y 27 j : P521.F))
    {g g'} (hg : FixedOk P521.G 1024 g) (hg' : FixedOk ((2 : ℤ) ^ 260 • P521.G) 512 g')
    (h2 : ∀ a b, R 2 a b → FetchRel 1024 g a b) (h3 : ∀ a b, R 3 a b → FetchRel 512 g' a b)
    (h4 : ∀ o, R 4 [(s : P521.F)] o → o = [s % 2, s / 2 % 2].map Nat.cast) (hs : ∀ a b, R pick a b → PickRel a b)
    {P₀ P₁ : P521.Point} {x₀ y₀ x₁ y₁ X Y Z : P521.F} (a₀ : IsAff P₀ x₀ y₀) (a₁ : IsAff P₁ x₁ y₁)
    (hR : Arith.Net.Rel R steps res [(l : P521.F), h, τ.toNat, k₀, k₁, s, x₀, y₀, x₁, y₁] [X, Y, Z]) (hz : Z ≠ 0) :
    Rep.jac (sgn (s % 2 = 1) • k₀ • P₀ + sgn (s / 2 % 2 = 1) • k₁ • P₁ +
      sgn τ • ((2 * l + 1) • P521.G + (2 * h + 1) • (2 : ℤ) ^ 260 • P521.G)) X Y Z := by
  have sg : ∀ (σ : Bool) {P : P521.Point} {x y : P521.F}, IsAff P x y → IsAff (sgn σ • P) x ((sgn σ : ℤ) * y) :=
    fun σ _ _ _ a => by
      cases σ
      · simpa [sgn] using a
      · simpa [sgn] using a.neg
  have p : (2 : ℕ) ^ 270 = 2 * 2 ^ 269 := pow_succ' 2 269
  have c : k₀ / 2 + 2 ^ 269 < 2 ^ 270 := by omega
  have t := fun j hj => ten_half (h := h) o₀.2 o₁.2 hl (j := j) hj
  have sw : ∀ (z : ℤ) (k : ℕ) (P : P521.Point), z • k • P = k • z • P := fun z k P => by
    rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm]
  rw [sw _ k₀, sw _ k₁]
  refine half_sound o₀ o₁ hl (by omega) (ok τ (s % 2 = 1) (s / 2 % 2 = 1))
    (extra := [.real 0 (groupsSpec 0), .real 0 (groupsSpec 1), .real 1 (wordsSpec τ 0), .real 1 (wordsSpec τ 1),
      .real 2 (tableSpec 1 1024), .real 3 (tableSpec (2 ^ 260) 512), .real 4 (signsOf (s % 2 = 1) (s / 2 % 2 = 1))])
    (by rw [halfCode]) ⟨hf.2, fun id sp hm => ?_⟩
    (rest := [number 69 l, number 70 h, number 71 τ.toNat, number 67 k₀, number 68 k₁, number 72 s]) hp hs
    (List.forall_iff_forall_mem.1 ⟨groupsSpec_sound o₀.1 (fun j hj => ?_) (h0 _ (by simp)),
      groupsSpec_sound o₁.1 (fun j hj => ?_) (h0 _ (by simp)),
      wordsSpec_sound (fun j hj => (t j hj).1) (word_big _ _ _) (h1 _ (by simp)),
      wordsSpec_sound (fun j hj => (t j hj).2) (word_small hh) (h1 _ (by simp)),
      Link.Spec.Sound.mono (tableSpec_sound (by norm_num) (by rw [one_smul]; exact hg)) h2,
      Link.Spec.Sound.mono (tableSpec_sound (by norm_num) hg') h3, signsOf_sound h4⟩)
    (a := [(l : P521.F), h, τ.toNat, k₀, k₁, s, x₀, y₀, x₁, y₁]) rfl (sg _ a₀) (sg _ a₁)
    (fun f hm E => ?_) hR hz
  · simp only [List.mem_cons, Rule.real.injEq, List.not_mem_nil, or_false] at hm
    omega
  · rw [halfX, Nat.mul_zero, Nat.zero_add, field_low (by omega)]
  · rw [halfX, Nat.mul_one, field_high c, field_low (by omega)]
  · simp only [halfCode, List.zipIdx, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end NistP.Models.P521Avx2.Vt
