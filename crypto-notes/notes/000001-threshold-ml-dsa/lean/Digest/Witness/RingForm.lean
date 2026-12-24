import Digest.Family.Proof.Decode
import Digest.Family.Proof.Members
import Digest.Family.Statement.Formats

/-!
# A witness and a control for the ring form

The hypotheses of decoding hold together for 1,008 indices, and decoding fails for 2,010.
-/

namespace Digest.Witness.RingForm

open Finset Matrix Digest.Family

abbrev p : Params := ring 1008

/-- A secret of ones, errors of 6, digits at their bounds, and remainders at the end that adds to the noise. -/
def K : Family.Trapdoor p := .of fun _ _ => .of fun _ => 1
def E : Matrix (Fin 1) (Fin 1) (Family.RZ p) := .of fun _ _ => .of fun _ => 6
def X : Family.Digits p := .of fun c g => .of fun u => (p.bound c g u : ℕ)
def τ : Matrix (Family.Row p) (Fin 1) (Family.RZ p) := fromRows (.of fun _ _ => .of fun _ => 25590) 0
variable (G : Matrix (Fin 1) (Fin 1) (Family.RP p))
def M {n : ℕ} (j i : Fin n) : Family.KeyMatrix p :=
  fromRows G (Family.red p K * G + Family.red p E + if i = j then Λ • 1 else 0)
def D {n : ℕ} (j : Fin n) : Family.Value p := ∑ i, M G j i * Family.red p X - Family.red p τ

theorem encrypts {n : ℕ} (j : Fin n) : Encrypts p (M G j) univ j K fun _ => E := fun i _ => by
  rw [M, toRows₁_fromRows, toRows₂_fromRows]

theorem opens {n : ℕ} (j : Fin n) : Family.Opens p (M G j) univ (D G j) fun _ => X := by
  refine ⟨fun _ _ c g u => by simp only [X, Matrix.of_apply, Poly.of_apply]; omega, fun t g u b hb => ?_⟩
  rcases t with t | r
  · obtain rfl := Option.some.inj hb
    exact ⟨25590, le_rfl, by simp [D, τ, Family.red]⟩
  · exact ⟨0, Nat.zero_le _, by simp [D, τ, Family.red]⟩

/-- A trapdoor and an opening exist together for 1,008 indices, under any upper block. -/
theorem full (j : Fin 1008) :
    Family.IsTrapdoor p (M G j) univ j K ∧ Family.Opens p (M G j) univ (D G j) fun _ => X :=
  ⟨⟨mem_univ _, by simp, fun _ _ _ => by simp [K], _, encrypts G j, fun _ _ _ _ _ => by simp [E]⟩, opens G j⟩

/-- Coefficient 4,080 holds a low digit. -/
def place : Fin 4096 := ⟨4080, by norm_num⟩

set_option maxRecDepth 100000 in
/-- The noise at this place. -/
theorem noise_worst (n : ℕ) :
    noise (univ : Finset (Fin n)) K (fun _ => E) (fun _ => X - Family.midDigits p) (τ - Family.midRest p) 0 0 place =
      n * 10399032 + 85566805 := by
  let b (v : ℕ) : ℕ := if v % 16 < 5 then 1654 else if v % 16 < 10 then 1022 else if v % 16 = 10 then 255 else 0
  have s0 : ∑ v : Fin 4096, (if v.val ≤ 4080 then 1 else -1) * (6 * ((b v : ℤ) - (half (b v) : ℕ))) = 10399032 := by
    decide +kernel
  have s1 : ∑ v : Fin 4096, (if v.val ≤ 4080 then 1 else -1) * (1 * ((25590 : ℤ) - (half 25590 : ℕ))) = 52024470 := by
    decide +kernel
  have h0 : (E 0 0 * (X - Family.midDigits p) 0 0) place = 10399032 :=
    (Poly.mul_apply _ _ _).trans ((sum_congr rfl fun _ _ => rfl).trans s0)
  have h1 : (K 0 0 * (τ - Family.midRest p) (.inl 0) 0) place = 52024470 :=
    (Poly.mul_apply _ _ _).trans ((sum_congr rfl fun _ _ => rfl).trans s1)
  have h2 : (τ - Family.midRest p) (.inr 0) 0 place = -33542335 := rfl
  simp only [noise, Poly.sub_apply, Poly.add_apply, Fin.sum_univ_one, h0, h1, h2, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Poly.natCast_mul_apply]
  ring

theorem decode_worst {n : ℕ} (j : Fin n) : Family.decode p K (∑ i, M G j i) (D G j) 0 0 place =
    (ZMod.val ((Λ * 1654 + (Λ / 2 : ℕ) + (n * 10399032 + 85566805) : ℤ) : ZMod P) / Λ : ℕ) :=
  (Family.decode_apply (X := fun _ => X) (τ := τ) (D := D G j) (mem_univ j) (encrypts G j) (sub_add_cancel _ _)
    (c := 0) (g := 0) (u := place) (by decide)).trans
    (congrArg (fun y : ℤ => ((ZMod.val ((Λ * 1654 + (Λ / 2 : ℕ) + y : ℤ) : ZMod P) / Λ : ℕ) : ℤ)) (noise_worst n))

/-- Control: with 2,010 indices every other clause of a trapdoor holds, and decoding fails. -/
theorem too_many (j : Fin 2010) : Family.decode p K (∑ i, M G j i) (D G j) ≠ X := by
  intro h
  have := decode_worst G j
  rw [h, show X 0 0 place = 1654 from rfl, Int.natCast_div, ZMod.val_intCast, Λ_eq, P_eq] at this
  norm_num at this

theorem mem_world (q : Params) (A : Type) [Fintype A] [DecidableEq A] (k : Fin q.width → Secret q)
    (y : A → Fin q.width → (Fin q.rank → Family.RP q) × (Fin q.width → Family.Coins q q.ηE)) :
    (.of fun r t => Family.small q (k r t), fun α => Family.stack q (fun c => (y α c).1) fun r c =>
      Family.lwe q (k r) (y α c).1 ((y α c).2 r)) ∈ (Family.world q A).support :=
  (PMF.mem_support_map_iff _ _ _).2 ⟨(k, y), PMF.mem_support_uniformOfFintype _, rfl⟩

/-- The relation does not read the limit. -/
theorem opens_limit {a b : ℕ} {ι : Type} {M s D X} (h : Family.Opens (ι := ι) (ring a) M s D X) :
    Family.Opens (ring b) M s D X :=
  ⟨h.1, fun t g u c hc => h.2 t g u c (by rcases t with t | t <;> exact hc)⟩

/-- Control for the tail bounds: the world in which every pair of coins gives 1 is not narrow. -/
theorem wide_world : ∃ w ∈ (Family.world (ring 4096) (Fin 2010)).support, ¬ Narrow (ring 4096) w.1 w.2 := by
  refine ⟨_, mem_world _ _ (fun _ _ _ _ => (true, false)) fun _ _ => (0, fun _ _ _ => (true, false)),
    fun narrow => too_many 0 0 ?_⟩
  have hK : (Matrix.of fun _ _ => Family.small (ring 4096) (η := 1) fun _ _ => (true, false)) = K := by
    ext r t u; simp [Family.small, K]
  have hE : Family.small (ring 4096) (η := 6) (fun _ _ => (true, false)) = E 0 0 := by
    ext u; simp [Family.small, E]
  have test := narrow 0 univ (mem_univ _) (by simp)
  have hM : ∀ i, Family.shift (ring 4096) (0 : Fin 2010) (fun _ => Family.stack (ring 4096) (fun _ => 0) fun _ _ =>
      Family.lwe (ring 4096) (fun _ _ _ => (true, false)) 0 fun _ _ => (true, false)) i = M 0 0 i := fun i => by
    ext1 t c
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rcases t with t | r
    · simp only [Family.shift, Equiv.coe_addRight, Pi.add_apply, Pi.single_apply, Family.stack, M, Matrix.add_apply,
        fromRows_apply_inl, Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply]
      split_ifs <;> simp only [fromRows_apply_inl, Matrix.zero_apply, add_zero]
    · obtain rfl : r = 0 := Subsingleton.elim _ _
      simp only [Family.shift, Equiv.coe_addRight, Pi.add_apply, Pi.single_apply, Family.stack, M, Matrix.add_apply,
        fromRows_apply_inr, Matrix.of_apply, Family.lwe, Pi.zero_apply, mul_zero, sum_const_zero, zero_add, hE,
        Family.red, Matrix.map_apply]
      split_ifs <;> simp only [fromRows_apply_inr, Matrix.zero_apply, add_zero]
  rw [funext hM, hK] at test
  exact Family.decodingNarrow (ring 4096) (Family.members.2 4096).1 _ _ _ _ _ _ test (opens_limit (opens 0 0))

/-- The same digits, trapdoor and remainders meet the hypotheses of the shown part at 355 indices. -/
theorem shown_full (j : Fin 355) : Family.IsTrapdoor (shown 355) (M G j) univ j K ∧
    Family.Opens (shown 355) (M G j) univ (D G j) fun _ => X :=
  ⟨⟨mem_univ _, by simp, fun _ _ _ => by simp [K], _, encrypts G j, fun _ _ _ _ _ => by simp [E]⟩,
    (opens G j).1, fun t g u b hb => by
      rcases t with t | r
      · obtain rfl := Option.some.inj hb
        obtain ⟨x, h1, h2⟩ := (opens G j).2 (.inl t) g u 25590 rfl
        exact ⟨x, h1.trans (by norm_num), h2⟩
      · have hb' : (if p.bound r g u = 0 then none else some 17173431230) = some b := hb
        have h0 : ¬ p.bound r g u = 0 := fun h => by rw [if_pos h] at hb'; cases hb'
        rw [if_neg h0] at hb'
        obtain rfl := Option.some.inj hb'
        obtain ⟨x, h1, h2⟩ := (opens G j).2 (.inr r) g u 67084670 (if_neg h0)
        exact ⟨x, h1.trans (by norm_num), h2⟩⟩

/-- Controls for Rounding: one more cleared bit passes an allowance of the shown part, at each block. -/
theorem more_bits : 64 * clear 17 131071 + 4195894 < 64 * 131071 ∧ Ω * clear 9 511 + 17173431230 < Ω * 511 := by
  decide

end Digest.Witness.RingForm
