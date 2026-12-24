import OneRound.Oracle
import Mathlib.LinearAlgebra.Lagrange

/-! For more than `2 f₀` servers a protocol meets the bound in the same game. -/

open scoped BigOperators Classical
open Finset Polynomial

namespace OneRound

variable {X : Type} (Y : X → Type) {Server D F : Type} [Fintype Server] [Field F] [Fintype F] (f₀ : ℕ)
  (encode : D ↪ F) (point : Server ↪ F)

/-- The polynomials of degree at most `f₀`. -/
noncomputable abbrev Poly (F : Type) [Field F] (f₀ : ℕ) := degreeLT F (f₀ + 1)

noncomputable instance : Fintype (Poly F f₀) := .ofEquiv _ (degreeLTEquiv F _).toEquiv.symm

/-- The Lagrange weight of server `k` for the value at 0. -/
noncomputable def weight (k : Server) : F := (Lagrange.basis univ point k).eval 0

/-- The set-up draws a polynomial `a` and a share `w k` for each server. The shares sum to the key plus `a(0) pw`.
The client shares its password by a polynomial `x`, and the replies sum to `∑ w k - a(0) x(0)`. -/
noncomputable def masked : Protocol Y Server D F where
  Pub := Unit
  State := F × F
  Msg := F
  Reply := F
  Mem := Unit
  Coins := Poly F f₀ × (Server → F)
  setup pw | (a, w) => .ret (∑ k, w k - a.1.eval 0 * encode pw, (), fun k => (a.1.eval (point k), w k))
  first pw _ | (c, _) => .ret (fun k => c.1.eval (point k) - c.1.eval 0 + encode pw, ())
  serve k | (a, w), x, _ => .ret (w - weight point k * a * x)
  finish _ replies := .ret (some (∑ k, replies k))

theorem masked_queries : (masked Y f₀ encode point).Queries 0 :=
  ⟨0, 0, 0, 0, by simp, fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial⟩

omit [Fintype F] in
theorem sum_weight {p : F[X]} (h : p.degree < Fintype.card Server) :
    ∑ k, weight point k * p.eval (point k) = p.eval 0 := by
  conv_rhs => rw [Lagrange.eq_interpolate (s := univ) point.injective.injOn h]
  simp [weight, eval_finsetSum, mul_comm]

omit [Fintype F] in
theorem Poly.natDegree_le (a : Poly F f₀) : a.1.natDegree ≤ f₀ :=
  natDegree_le_iff_degree_le.2 (Order.le_of_lt_succ (mem_degreeLT.1 a.2))

theorem masked_recovers (high : 2 * f₀ < Fintype.card Server) (pw : D) (ω) :
    (masked Y f₀ encode point).Recovers pw ω := by
  obtain ⟨O, ⟨a, w⟩, ⟨c, _⟩, r⟩ := ω
  have shift : (c.1 + C (encode pw - c.1.eval 0)).natDegree ≤ f₀ := by
    rw [natDegree_add_C]; exact Poly.natDegree_le _ c
  have low : (a.1 * (c.1 + C (encode pw - c.1.eval 0))).natDegree < Fintype.card Server := by
    have := Poly.natDegree_le _ a
    exact natDegree_mul_le.trans_lt (by omega)
  have := sum_weight point (degree_le_natDegree.trans_lt (Nat.cast_lt.2 low))
  simp only [eval_mul, eval_add, eval_C, add_sub_cancel] at this
  simp only [Protocol.Recovers, masked, Alg.run, Option.some.injEq]
  rw [← this, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

omit [Fintype Server] [Fintype F] in
theorem exists_vanishing (nonzero : ∀ k, point k ≠ 0) {M : Finset Server} (hM : M.card ≤ f₀) :
    ∃ φ : Poly F f₀, φ.1.eval 0 = 1 ∧ ∀ k ∈ M, φ.1.eval (point k) = 0 := by
  have ne : (Lagrange.nodal M point).eval 0 ≠ 0 := Lagrange.eval_nodal_not_at_node fun k _ => (nonzero k).symm
  have low : Lagrange.nodal M point ∈ Poly F f₀ := by
    rw [mem_degreeLT, Lagrange.degree_nodal]
    exact_mod_cast Nat.lt_succ_of_le hM
  exact ⟨((Lagrange.nodal M point).eval 0)⁻¹ • ⟨_, low⟩, by simp [ne], fun k hk => by
    simp [Lagrange.eval_nodal_at_node hk]⟩

variable {Y f₀ encode point} {M : Finset Server} (A : (masked Y f₀ encode point).Adversary M) (φ : Poly F f₀)

/-- The password, the independent key, the oracle and the coins. -/
abbrev Sample (Y : X → Type) (Server D F : Type) [Field F] (f₀ : ℕ) :=
  D × F × Oracle Y × (Poly F f₀ × (Server → F)) × (Poly F f₀ × (Server → F)) × (Server → Poly F f₀ × (Server → F))

/-- The key of the set-up. -/
noncomputable def key (encode : D ↪ F) : Sample Y Server D F f₀ → F
  | (pw, _, _, (a, w), _) => ∑ k, w k - a.1.eval 0 * encode pw

/-- The messages and the memory of the adversary on the challenge `κ`. -/
noncomputable def sent (κ : F) : Sample Y Server D F f₀ → (↥Mᶜ → F) × A.Mem
  | (pw, _, O, (a, w), (c, _), _) =>
    (A.send κ () (fun k => (a.1.eval (point k), w k)) fun k => c.1.eval (point k) - c.1.eval 0 + encode pw).run O

/-- The replies of the honest servers to the messages `x`. -/
noncomputable def replies (point : Server ↪ F) (x : ↥Mᶜ → F) : Sample Y Server D F f₀ → ↥Mᶜ → F
  | (_, _, _, (a, w), _), k => w k - weight point k * a.1.eval (point k) * x k

theorem accepts_iff (real : Bool) (ω : Sample Y Server D F f₀) : A.Accepts real ω ↔
    let κ := if real then key encode ω else ω.2.1
    (A.guess (sent A κ ω).2 (replies (F := F) point (sent A κ ω).1 ω)).run ω.2.2.1 = true := Iff.rfl

/-- The change of the share of `k` that keeps its reply to the adversary when `φ` is added to `a`. -/
noncomputable def offset (ω : Sample Y Server D F f₀) (k : Server) : F :=
  if h : k ∈ Mᶜ then weight point k * φ.1.eval (point k) * (sent A ω.2.1 ω).1 ⟨k, h⟩ else 0

/-- The password that the messages of the adversary test, in the game with the independent key. -/
noncomputable def tested (ω : Sample Y Server D F f₀) : F := ∑ k, offset A φ ω k

/-- The multiple of `φ` whose addition to `a` turns the key into the independent key. -/
noncomputable def step (ω : Sample Y Server D F f₀) : F := (ω.2.1 - key encode ω) / (tested A φ ω - encode ω.1)

/-- Exchanges the key and the independent key, and keeps what the adversary sees. -/
noncomputable def exchange (ω : Sample Y Server D F f₀) : Sample Y Server D F f₀ :=
  let (pw, _, O, (a, w), rest) := ω
  (pw, key encode ω, O, (a + step A φ ω • φ, w + step A φ ω • offset A φ ω), rest)

variable {φ} (one : φ.1.eval 0 = 1) (zero : ∀ k ∈ M, φ.1.eval (point k) = 0)

include one in
theorem key_exchange {ω} (good : tested A φ ω ≠ encode ω.1) : key encode (exchange A φ ω) = ω.2.1 := by
  have : step A φ ω * (tested A φ ω - encode ω.1) = ω.2.1 - key encode ω := div_mul_cancel₀ _ (sub_ne_zero.2 good)
  simp only [key, exchange, tested, sum_add_distrib, ← mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Submodule.coe_add, Submodule.coe_smul, eval_add, eval_smul, one] at this ⊢
  linear_combination this

include zero in
theorem sent_exchange (κ ω) : sent A κ (exchange A φ ω) = sent A κ ω := by
  have share (k : M) : offset A φ ω k = 0 := dite_eq_right (by simp)
  simp [sent, exchange, share, fun k : M => zero k k.2]

theorem replies_exchange (ω) :
    replies point (sent A ω.2.1 ω).1 (exchange A φ ω) = replies point (sent A ω.2.1 ω).1 ω := by
  funext k
  simp only [replies, exchange, offset, k.2, dite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Submodule.coe_add, Submodule.coe_smul, eval_add, eval_smul]
  ring

include one zero in
theorem accepts_exchange (ω) (good : tested A φ ω ≠ encode ω.1) :
    A.Accepts true (exchange A φ ω) ↔ A.Accepts false ω := by
  simp only [accepts_iff, ite_true, key_exchange A one good, sent_exchange A zero, replies_exchange]
  rfl

include one zero in
theorem exchange_injOn : Set.InjOn (exchange A φ) {ω | tested A φ ω ≠ encode ω.1} := by
  intro ω good ω' good' h
  have random : ω.2.1 = ω'.2.1 := by rw [← key_exchange A one good, h, key_exchange A one good']
  have offsets : offset A φ ω = offset A φ ω' := by
    unfold offset
    rw [← sent_exchange A zero, h, sent_exchange A zero, random]
  obtain ⟨pw, ρ, O, ⟨a, w⟩, rest⟩ := ω
  obtain ⟨pw', ρ', O', ⟨a', w'⟩, rest'⟩ := ω'
  simp only [exchange, Prod.mk.injEq] at h
  obtain ⟨rfl, keys, rfl, ⟨ha, hw⟩, rfl⟩ := h
  obtain rfl : ρ = ρ' := random
  simp only [step, tested, keys, offsets, add_left_inj] at ha hw
  rw [ha, hw]

variable [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] [Fintype D] [Nonempty D]

include one zero in
theorem Pr_tested : Pr (fun ω => tested A φ ω = encode ω.1) ≤ 1 / Fintype.card D := by
  obtain ⟨pw₀⟩ := ‹Nonempty D›
  refine Pr_guess_le encode _ (fun pw => (Equiv.refl _).prodCongr <| (Equiv.refl _).prodCongr <|
    (Equiv.refl _).prodCongr <| .prodCongr (.addRight ((encode pw - encode pw₀) • φ, 0)) (.refl _))
    (fun b => tested A φ (pw₀, b)) fun pw ⟨ρ, O, ⟨a, w⟩, ⟨c, _⟩, r⟩ => ?_
  have message (k : M) : (c + (encode pw - encode pw₀) • φ).1.eval (point k) - (c + (encode pw - encode pw₀) • φ).1.eval 0
      + encode pw = c.1.eval (point k) - c.1.eval 0 + encode pw₀ := by
    simp [one, zero k k.2]; ring
  simp only [tested, offset, sent, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.coe_addRight,
    Prod.mk_add_mk, message]

/-- If `T > 2 f₀`, `masked` always recovers the key, makes no query, and no adversary has advantage above
`1 / |D|` against it. Keys lie in a finite field that holds the passwords and a nonzero point for each server. -/
theorem tight {X : Type} (Y : X → Type) [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Server D F : Type} [Fintype Server] [Fintype D] [Nonempty D] [Field F] [Fintype F] {f₀ : ℕ}
    (high : 2 * f₀ < Fintype.card Server) (encode : D ↪ F) (point : Server ↪ F) (nonzero : ∀ k, point k ≠ 0) :
    (masked Y f₀ encode point).Queries 0 ∧ (∀ pw ω, (masked Y f₀ encode point).Recovers pw ω) ∧
      ∀ M : Finset Server, M.card ≤ f₀ → ∀ A : (masked Y f₀ encode point).Adversary M,
        A.advantage ≤ 1 / Fintype.card D := by
  refine ⟨masked_queries .., masked_recovers _ _ _ _ high, fun M hM A => ?_⟩
  obtain ⟨φ, one, zero⟩ := exists_vanishing f₀ point nonzero hM
  refine (abs_Pr_sub_le _ (exchange_injOn A one zero) (accepts_exchange A one zero)).trans ?_
  simpa using Pr_tested A one zero

end OneRound
