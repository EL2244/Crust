import LowerBounds.Aggregate.Witness.List
/-! # The false answer to the aggregator carries the bound

`trusting` lets the aggregator check each signature on the hash and send nothing if all pass, and its verifier accepts the
empty string with no call. A party that swaps a signature and passes all calls on to the true hash fails against it, so
the bound is false for that weaker party. The scheme holds no secret and is no secure aggregate. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset Common LowerBounds.Oracle

/-- The framing party of `Scheme.Framed` without its false answer: the aggregator runs on the true hash. -/
def Scheme.Swapped {K P Y W C S M D F : Type} {N L : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)
    (j : Fin N) (z : Coins A.Ω (D × W) C A.R Y F N L) : Prop :=
  ∃ s, A.sigOn G z j (A.digest z.ω j (pick z.f)) = some s ∧ pick z.f ≠ A.msg z.ω j ∧
    let a := A.out z (update (A.sigs G z) j (some s))
    (A.ver (A.st z) a).run z.H = true ∧ j ∈ A.named (A.st z) a

namespace MLDSA
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 1000
variable {N L : ℕ} {M : Type}

/-- Calls the hash at each listed point, and sends one bit if an answer differs from the listed value. -/
def vouch : List ((Dig × W1) × Seed) → Alg3 (Dig × W1) Seed (Rho × Rho × Dig) Dig (Dig × Fin L) Nonce (List Bool)
  | [] => .ret []
  | x :: xs => .hash x.1 fun a => if a = x.2 then vouch xs else .ret [false]

theorem vouch_spec (H T) : ∀ xs : List ((Dig × W1) × Seed),
    ((vouch (L := L) xs).eval H T = [] ↔ ∀ x ∈ xs, H x.1 = x.2) ∧ (vouch (L := L) xs).reads H T = [] ∧
      (asked H ((vouch (L := L) xs).fix T id)).length ≤ xs.length
  | [] => ⟨by simp [vouch, Alg3.eval], rfl, le_rfl⟩
  | x :: xs => by
    obtain ⟨h1, h2, h3⟩ := vouch_spec H T xs
    by_cases e : H x.1 = x.2
    · refine ⟨?_, ?_, ?_⟩
      · rw [List.forall_mem_cons, ← h1, and_iff_right e]; simp only [vouch, Alg3.eval, if_pos e]
      · simp only [vouch, Alg3.reads, if_pos e, h2]
      · simp only [vouch, Alg3.fix, asked, Tree.tr, if_pos e, List.length_map, List.length_cons] at h3 ⊢; omega
    · refine ⟨?_, ?_, ?_⟩
      · simp [vouch, Alg3.eval, e]
      · simp only [vouch, Alg3.reads, if_neg e]
      · simp [vouch, Alg3.fix, asked, Tree.tr, e]

/-- The points and hash values of the signatures handed in. -/
def claims (p : (Fin N → Pub) × (Fin N → Dig)) (σ : Fin N → Option Signature) : List ((Dig × W1) × Seed) :=
  List.ofFn fun j => (σ j).elim ((0, 0), 0) fun s => ((p.2 j, point (p.1 j) s), s.ct)

variable [Fintype M] (msg : Fin N → M)
/-- The aggregator checks, and the verifier believes it. -/
def trusting (L : ℕ) : Design M N L :=
  { points msg L with
    Pub := (Fin N → Pub) × (Fin N → Dig)
    shown := id
    agg := fun p _ σ => vouch (claims p σ)
    ver := fun _ a => .ret (decide (a = [])) }

theorem trusting_out (z : Coins (trusting msg L).scheme.Ω (Dig × W1) Seed (trusting msg L).scheme.R Nonce Rho N L) (σ) :
    (trusting msg L).scheme.out z σ =
      (vouch (claims (fun j => (z.ω.1.1.key j).pub, fun j => z.ω.1.1.digest j (msg j)) σ)).eval z.H z.ω.2 :=
  Alg3.run_fix z.H z.ω.2 id _

/-- **Control.** The honest run succeeds with no call of the verifier and no bit, the party that only swaps a signature
wins with chance at most `2^-170`, and the bound fails at each `p ≥ 1/8`, also if the verifier is allowed `N` calls. -/
theorem trusting_fails (hN : N ≤ 2 ^ 40) (h0 : 0 < N) {pick : Rho → M} (hp : Injective pick) {p : ℝ} (h8 : 1 / 8 ≤ p) :
    Stock (trusting msg 13107) (Equiv.refl _) ∧ (trusting msg 13107).Reads 0 ∧
      (1 - N / 2 ^ 53 ≤ Pr fun p : Coins (trusting msg 13107).scheme.Ω (Dig × W1) Seed (trusting msg 13107).scheme.R Nonce
        Rho N 13107 × (Fin N → Rho) => (trusting msg 13107).scheme.Succeeds signer N N 0 0
          ((trusting msg 13107).derive p.1 p.2 ((trusting msg 13107).scheme.mu p.1.ω))) ∧
      (∀ j, (Pr fun p : Coins (trusting msg 13107).scheme.Ω (Dig × W1) Seed (trusting msg 13107).scheme.R Nonce Rho N
        13107 × (Fin N → Rho) => (trusting msg 13107).scheme.Swapped signer pick j ((trusting msg 13107).derive p.1 p.2
          (update ((trusting msg 13107).scheme.mu p.1.ω) j ((trusting msg 13107).digest p.1.ω.1 j (pick p.1.f))))) ≤
        1 / 2 ^ 170) ∧
      ¬ Long N N 0 6140 p := by
  have st : Stock (trusting msg 13107) (Equiv.refl _) := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨st, fun ω T H H' r σ => ?_, (all_sign _ _ st hN).trans (Pr_mono fun p hs => ?_), fun j => ?_,
    fun h => by have := bytes (k := 0) h h0 h8 (by norm_num) (by omega); omega⟩
  · exact (congrArg List.length ((List.append_nil _).trans (vouch_spec H' T _).2.1)).le
  · generalize (trusting msg 13107).derive p.1 p.2 _ = z at hs ⊢
    choose s hs' using fun j => Option.isSome_iff_exists.1 (hs j)
    have e : (trusting msg 13107).scheme.out z ((trusting msg 13107).scheme.sigs signer z) = [] := by
      rw [trusting_out, (vouch_spec ..).1, claims, List.forall_mem_ofFn_iff]
      intro j
      rw [hs' j]
      exact hash_at (hs' j)
    refine ⟨⟨fun j _ => hs j, by rw [e]; rfl⟩, ?_, le_rfl, by rw [e]; exact le_rfl, (card_fin N).ge⟩
    exact (congrArg List.length (List.append_nil _)).trans_le ((vouch_spec ..).2.2.trans List.length_ofFn.le)
  · refine (Pr_mono fun p hz => ?_).trans (Pr_alike_hedged msg hN hp j)
    have key : ∀ z, (trusting msg 13107).scheme.Swapped signer pick j z → Alike msg pick j z := ?_
    · exact key _ hz
    rintro z ⟨s, h1, -, h3, -⟩
    refine ⟨s, h1, ?_⟩
    have e := of_decide_eq_true h3
    rw [trusting_out, (vouch_spec ..).1, claims, List.forall_mem_ofFn_iff] at e
    have := e j
    rwa [update_self] at this
end MLDSA
end LowerBounds.Aggregate
