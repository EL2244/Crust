import Spec.KemApi
import Spec.DsaApi
import Spec.Real
/-! # The parts of their inputs that the contracts in Spec/ read

These theorems restate clauses of the contracts on strings that are put together from their parts. -/
namespace PQ.Witness.Places
open Spec

section
open MlKem Standards.Fips203

/-- The names go with the sizes of keys in table 3 of FIPS 203. -/
theorem sets (K t) : ∀ s ∈ [("512", [800, 1632]), ("768", [1184, 2400]), ("1024", [1568, 3168])],
    ∃ μ, api K t ("fastpq_mlkem" ++ s.1 ++ "_" ++ "keygen" ++ "_" ++ t) μ ∧ μ.sig.outSizes = s.2 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  unfold api
  simp only [List.mem_cons, exists_eq_or_imp, MlKem.functions]
  refine ⟨⟨_, .inl (.inl ⟨trivial, rfl⟩), ?_⟩, ⟨_, .inr (.inl (.inl ⟨trivial, rfl⟩)), ?_⟩, _, .inr (.inr (.inl (.inl ⟨trivial, rfl⟩))), ?_⟩
  all_goals decide +kernel

variable [Perm] {P : ParameterSet} {K : Keys}

/-- Key generation samples the matrix from d and shows its seed. -/
theorem generation {d z} (h : d.length = 32) : ∀ μ ∈ [keygen P, keygenPrepared P K],
    (μ.pre [d ++ z] ↔ Ends P (seed P d)) ∧ μ.shows [d ++ z] = [seed P d] := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, keygen, keygenPrepared, List.getElem!_cons_zero, List.take_left' h,
    and_self]

/-- The other functions on encoded keys sample it from the ρ of their key. -/
theorem keys {s t ρ r c m : Bytes} (hs : s.length = 384 * P.k) (ht : t.length = 384 * P.k) (h : ρ.length = 32) :
    ((encaps P).pre [t ++ ρ, m] ↔ Ends P ρ) ∧ ((prepareEk P K).pre [t ++ ρ] ↔ Ends P ρ) ∧
    ((decaps P).pre [c, s ++ (t ++ ρ) ++ r] ↔ Ends P ρ) ∧ ((prepareDk P K).pre [s ++ (t ++ ρ) ++ r] ↔ Ends P ρ) := by
  have a : ekOf P (s ++ (t ++ ρ) ++ r) = t ++ ρ := by rw [ekOf, slice, List.take_left' (by simp; omega), List.drop_left' hs]
  have b : seedOf P (t ++ ρ) = ρ := by rw [seedOf, slice, List.take_of_length_le (by simp; omega), List.drop_left' ht]
  simp only [encaps, prepareEk, decaps, prepareDk, List.getElem!_cons_zero, List.getElem!_cons_succ, a, b, and_self]
end

open MlDsa Standards.Fips204
variable [Perm] {P : ParameterSet} {sk μ rnd : Bytes}

attribute [local irreducible] InRange FullA FullC Rejected commitHash firstRefused attempt signMu mu

theorem count : (attempts P sk μ rnd).length = 1024 := by rw [attempts, List.length_map]; decide +kernel

/-- An attempt that is made shows its c̃; if the challenge can be sampled, also an index, and the signature only if it is accepted. -/
theorem shown {Â n} (hn : n < 1024) (e : ExpandA (fit _ (part sk 0 32)) = some Â) (a : InRange P sk) (b : FullA P (part sk 0 32))
    (made : ∀ m < n, Rejected P sk μ rnd Â m ∧ FullC P (commitHash P sk μ rnd Â m).toList) :
    let c := (commitHash P sk μ rnd Â n).toList
    let j := (Standards.Fips204.IntegerToBytes ((firstRefused P sk μ rnd Â n).getD 0) 1).toList
    (¬FullC P c → (attempts P sk μ rnd)[n]? = some c) ∧ (FullC P c → Rejected P sk μ rnd Â n → (attempts P sk μ rnd)[n]? = some (c ++ j)) ∧
      ∀ x σ, FullC P c → attempt P sk μ rnd Â n = some (some x) → signMu P sk μ rnd = some σ → (attempts P sk μ rnd)[n]? = some (c ++ (j ++ σ)) := by
  simp only [attempts, e, List.getElem?_map, List.getElem?_range hn, Option.map_some, Option.getD_some, Option.some.injEq]
  rw [ite_eq_left ⟨a, b, made⟩]
  exact ⟨fun f => by simp only [f, ite_false, List.append_nil], fun f r => by unfold Rejected at r; simp [f, r], fun _ _ f r s => by simp [f, r, s]⟩

/-- The matrix is sampled from the first 32 bytes of the key, and the challenge from c̃. -/
theorem reasons {ρ r c z : Bytes} (hρ : ρ.length = 32) (hc : c.length = lam / 4) :
    (Refuses P (ρ ++ r) μ rnd ↔ ¬InRange P (ρ ++ r) ∨ ¬FullA P ρ ∨ GivesUp P (ρ ++ r) μ rnd) ∧
    (Returns P (some true) (ρ ++ r) (c ++ z) 0 ↔ ¬FullA P ρ ∨ ¬FullC P c) := by
  simp only [Refuses, Returns, part, List.drop_zero, List.take_left' hρ, List.take_left' hc]
  simp

/-- Signing a message fails and shows its attempts as signing μ does, for μ computed from the tr of the key, unless the context is too long. -/
theorem message {ρ K tr r M ctx a b : Bytes} (hρ : ρ.length = 32) (hK : K.length = 32) (h : tr.length = 64) : let sk := ρ ++ K ++ (tr ++ r)
    ((signC P).fails [sk, M, a, ctx, b, rnd] ↔ 256 ≤ ctx.length ∨ (signMuC P).fails [sk, mu 0 tr ctx M, rnd]) ∧
    (ctx.length < 256 → attemptsOn P sk ctx M rnd = attempts P sk (mu 0 tr ctx M) rnd) ∧ (256 ≤ ctx.length → attemptsOn P sk ctx M rnd = []) := by
  have e : part (ρ ++ K ++ (tr ++ r)) 64 64 = tr := by rw [part, List.drop_left' (by simp [hρ, hK]), List.take_left' h]
  simp only [signC, signMuC, attemptsOn, List.getElem!_cons_zero, List.getElem!_cons_succ, e, true_and]
  exact ⟨fun c => by simp only [c, ite_true], fun c => by simp only [Nat.not_lt.2 c, ite_false]⟩

end PQ.Witness.Places
