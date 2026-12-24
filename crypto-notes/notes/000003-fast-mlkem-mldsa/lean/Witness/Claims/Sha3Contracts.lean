import Proof.Twin.Sha3
import Witness.Claims.Determined
/-! # The contracts of SHA-3 compose to the functions of FIPS 202, and the leakage does not depend on the message -/
namespace PQ.Sha3.Tight
open Spec Spec.Keccak

variable [Perm] {Is : Object} {k : Nat × Nat} {M m s c s' c' len out : Bytes} {n : Nat}

theorem absorbed (hk : k ∈ kinds) (h : Is k M none [s, c]) (l : little len = m.length) :
    (absorbing Is).pre [s, c, m, len] ∧ ¬(absorbing Is).fails [s, c, m, len] ∧ (absorbing Is).seen [s, c, m, len] = [len, c] ∧
      ∀ o, (absorbing Is).post [s, c, m, len] o → Is k (M ++ m) none o :=
  ⟨⟨⟨k, hk, M, h⟩, l⟩, id, rfl, fun _ p => p k hk M h⟩

theorem squeezed {given} (hk : k ∈ kinds) (h : Is k M given [s, c]) :
    (squeezing Is n).pre [s, c] ∧ ¬(squeezing Is n).fails [s, c] ∧ (squeezing Is n).seen [s, c] = [c] ∧
      ((squeezing Is n).post [s, c] [s', c', out] → Is k M (some (given.getD 0 + n)) [s', c'] ∧
        take (sponge k.1 (.ofNat 8 k.2) M) (given.getD 0) ++ out = take (sponge k.1 (.ofNat 8 k.2) M) (given.getD 0 + n)) :=
  ⟨⟨k, hk, M, given, h⟩, id, rfl, fun p => ⟨(p k hk M given h).1, by
    rw [show out = _ from (p k hk M given h).2, output_drop hk, take, take, ← List.map_append, List.range_eq_range', List.range_eq_range',
      ← List.range'_append_1, Nat.zero_add]⟩⟩

theorem hashed (ok : Proper Is) (hk : k ∈ kinds) (a : (absorbing Is).post (fresh k ++ [m, len]) [s, c])
    (q : (squeezing Is n).post [s, c] [s', c', out]) : out = take (sponge k.1 (.ofNat 8 k.2) m) n := by
  simpa [take] using ((squeezed (M := [] ++ m) hk (a k hk [] (ok.1 k hk))).2.2.2 q).2

/-- A new object, one call of absorb and one of squeeze give the digest. -/
theorem digests (ok : Proper Is) :
    (∀ d ∈ [28, 32, 48, 64], (absorbing Is).post (fresh (200 - 2 * d, 6) ++ [m, len]) [s, c] →
      (squeezing Is d).post [s, c] [s', c', out] → out = sha3 d m) ∧
    ((absorbing Is).post (fresh (168, 0x1f) ++ [m, len]) [s, c] → (squeezing Is n).post [s, c] [s', c', out] → out = take (shake128 m) n) ∧
    ((absorbing Is).post (fresh (136, 0x1f) ++ [m, len]) [s, c] → (squeezing Is n).post [s, c] [s', c', out] → out = take (shake256 m) n) :=
  ⟨fun d hd => hashed ok (by revert d; decide), hashed ok (by decide), hashed ok (by decide)⟩

omit [Perm] in
/-- Objects for messages of the same length show the same counters, under any two round functions. -/
theorem counters {M' given} {π π' : Perm} (ok : Proper Is) (hk : k ∈ kinds) (l : M.length = M'.length) (h : @Is π k M given [s, c])
    (h' : @Is π' k M' given [s', c']) : c = c' :=
  let ⟨_, e⟩ := ok.2
  (@e π k hk M given _ h).trans (l ▸ (@e π' k hk M' given _ h').symm)

/-- No hash may leak. -/
theorem unhashed {i} : ∀ μ ∈ [absorbing Is, squeezing Is n], μ.Lists i 0 fun _ => False := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨[], rfl, .refl, nofun⟩, [], rfl, .refl, nofun⟩

/-- The four bytes that name the target are not written, and nothing past the object. -/
theorem unwritten {p q v o} (hq : q.blk ≠ p.blk) (h : (squeezing Is n).sig.Writes [.ptr p, .ptr q, v] p.blk (p.off + o)) :
    o < 200 ∨ 204 ≤ o ∧ o < 220 := by
  obtain ⟨_, _, _, _, _, _, _, _, a, b, e, _, _⟩ := h
  simp only [squeezing, object, Param.output, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, Param.buffer.injEq,
    NistP.Edge.Val.ptr.injEq, List.not_mem_nil, reduceCtorEq, false_and, or_false] at a
  rcases a with ⟨⟨-, -, -, rfl, rfl, -⟩, rfl⟩ | ⟨-, rfl⟩
  · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at b
    rcases b with rfl | rfl <;> omega
  · exact absurd e.symm hq

theorem both {T} : api Is T ("fastpq_sha3_absorb_" ++ T) (absorbing Is) ∧
    ∀ n < 2 ^ 64, api Is T ("fastpq_sha3_squeeze_" ++ T) (squeezing Is n) :=
  ⟨.inl ⟨rfl, rfl⟩, fun n h => .inr ⟨rfl, n, h, rfl⟩⟩

end PQ.Sha3.Tight
