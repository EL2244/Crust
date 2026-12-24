import NonceChain
import CallSystem

/-! Instances of the hypotheses of the nonce chain and of the call system, at the page's sizes. -/
open Finset BigOperators FiniteOracles
namespace Chain
variable (M C : Type) [Fintype M] [DecidableEq M] [Fintype C] [Nonempty C]

/-- a name is a list of 1 to 200 messages -/
abbrev Name := Σ i : Fin 200, Fin (i + 1) → M
abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-- 200 rounds ground by 24 bits, with states of 90 bits; the parent of a name drops its last message -/
def sys : Sys (Name M) (Bits 66 × Bits 24) (fun _ => Bits 66) (fun _ => Bits 24) where
  par τ := Fin.cases (motive := fun i : Fin 200 => (Fin (i + 1) → M) → Option (Name M)) (fun _ => none)
    (fun j f => some ⟨j.castSucc, Fin.init f⟩) τ.1 τ.2
  lvl τ := τ.1
  hl := fun ⟨i, f⟩ => by induction i using Fin.cases <;> rfl
  e _ := Equiv.refl _
  st0 := 0

set_option synthInstance.maxSize 1024 in
/-- with bad sets of density 2^-108, the chain errs with probability at most t 2^-132 + t 2^-141 -/
theorem sys_sound (a : DT (Qu (Name M) (Bits 66 × Bits 24) fun _ => Bits 24) (An C fun _ => Bits 66)) (t : ℕ)
    (ht : ∀ ω : Or _ _ C _ _, (a.trace (ans ω)).length ≤ t)
    (h : ∀ ω : Or _ _ C _ _, ∀ q ∈ a.trace (ans ω), ⟨q.1, none⟩ ∈ a.trace (ans ω) ∧
      ∀ σ, (sys M).par q.1 = some σ → ⟨σ, none⟩ ∈ a.trace (ans ω))
    (Bad : Name M → List C → C → Prop) (hε : ∀ τ cs, 𝔼 c, χ (Bad τ cs c) ≤ 1 / 2 ^ 108)
    (D : Option (Name M) → List C → Prop) (D0 : D none [])
    (hD : ∀ τ cs c, D ((sys M).par τ) cs → ¬ Bad τ cs c → D (some τ) (c :: cs)) :
    𝔼 ω, χ (∃ V : Name M → Bits 66 × Bits 24 → Prop,
        (∀ τ s, V τ s → ⟨τ, some (.inr s)⟩ ∈ a.trace (ans ω) ∧
          ∀ σ, (sys M).par τ = some σ → V σ (back (sys M) ω τ s)) ∧
        ∃ τ s cs, V τ s ∧ Valid (sys M) ω (some τ) s cs ∧ ¬ D (some τ) cs) ≤
      1 / 2 ^ 132 * t + t / 2 ^ 141 :=
  chain_sound_short (sys M) a t (2 ^ 24) ht h Bad (fun _ => 1 / 2 ^ 108) _ hε (fun _ => by simp; norm_num)
    (by positivity) (fun τ => τ.1.2) (fun _ => by simp) (by simp) D D0 hD

/-- The event of sys_sound can happen: an adversary of two queries meets the hypotheses, and wins on an oracle
whose first challenge is the bad value c. -/
theorem sys_event (m : M) (c : C) :
    let τ : Name M := ⟨0, fun _ => m⟩
    let a : DT (Qu (Name M) (Bits 66 × Bits 24) fun _ => Bits 24) (An C fun _ => Bits 66) :=
      .ask ⟨τ, none⟩ fun _ => .ask ⟨τ, some (.inr 0)⟩ fun _ => .stop
    let D : Option (Name M) → List C → Prop := fun _ cs => c ∉ cs
    (∀ ω : Or _ _ C _ _, ∀ q ∈ a.trace (ans ω), ⟨q.1, none⟩ ∈ a.trace (ans ω) ∧
      ∀ σ, (sys M).par q.1 = some σ → ⟨σ, none⟩ ∈ a.trace (ans ω)) ∧
    D none [] ∧ (∀ σ cs c', D ((sys M).par σ) cs → ¬ c' = c → D (some σ) (c' :: cs)) ∧
    ∃ ω : Or _ _ C _ _, ⟨τ, some (.inr 0)⟩ ∈ a.trace (ans ω) ∧ Valid (sys M) ω (some τ) 0 [c] ∧ ¬ D (some τ) [c] := by
  intro τ a D
  refine ⟨fun ω q hq => ?_, by simp [D], fun σ cs c' x y => by simp [D, Ne.symm y, show c ∉ cs from x],
    fun _ => (0, fun _ => (0, c)), by simp [a, DT.trace], ?_, by simp [D]⟩
  · simp only [a, DT.trace, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl <;> exact ⟨.inl rfl, fun σ e => by cases e⟩
  · refine Valid.step (cs := []) ?_
    have : back (sys M) (fun _ => (0, fun _ => (0, c))) τ 0 = (sys M).st0 := by simp [back, pre, sys]
    rw [this]; exact .root
end Chain

namespace VirtualKeccak
/-- the layout that keccak24_system takes exists, with 3200 bits a call and the constant wire -/
theorem layout (N : ℕ) : Nonempty ((Fin (1 + 3200 * N) → K) ≃ₗ[K] K × (Fin N × Fin 2 → St)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  simp [Module.finrank_pi_fintype, ZMod.card]; ring

/-- two calls, the second starting from the output of the first -/
def twoCalls {V : Type} (k : V) : Calls 2 V := ⟨![none, some 0], by decide, fun _ => k⟩

/-- a call system of two chained calls is a sponge on two blocks -/
theorem twoCalls_out {V M : Type} [AddCommGroup V] (k : V) (f : V → V) (pad : M → V) (m : Fin 2 → M) :
    (twoCalls k).out f pad m 1 = f (f (k + pad (m 0)) + pad (m 1)) := by
  rw [Calls.out_eq, show (twoCalls k).start _ 1 = (twoCalls k).out f pad m 0 from rfl, Calls.out_eq]; rfl
end VirtualKeccak
#print axioms Chain.sys_sound
#print axioms Chain.sys_event
#print axioms VirtualKeccak.layout
