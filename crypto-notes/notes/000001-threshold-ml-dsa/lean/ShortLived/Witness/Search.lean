import ShortLived.Main
import ShortLived.Witness.Refuted
import Common.Ladder.Witness.Search
/-! # The search among challenges forges within the caps on calls

A forger that opens no session fixes a challenge `c`, takes `z = 0`, no hint and the `w₁` that the verifier then finds, and tries
messages until `H` gives `c`. This works under every key, and against the stock signer too. The caps of `2^256` calls in `AtRows`
admit it, so from about `2^228` calls on, the lattice terms of that claim are large at this forger. -/
noncomputable section
namespace ShortLived.Witness
open Common Common.Ladder.Search Classical Function
open scoped ENNReal
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball sampleInBall

/-- The `w₁` that the verifier finds for `z = 0`, no hint and the challenge `c`. -/
def guessedPoint (k : PK) (c : Fin 256 → ℤ) : Vec 6 (ZMod 16) := fun i => useHint false ((k.A.app 0 - scale c (scaleUp k.t1)) i)
/-- One try: a uniform message, which is kept with its commitment hash if the challenge is `c`. -/
def tryMessage (k : PK) (tr : Bytes) (c : Fin 256 → ℤ) : Prg (Option (Bytes × Bytes)) := do
  let msg := take 64 (← sample (unif Out))
  let r ← challengeOf call (take 64 (← call (tr ++ msg))) (guessedPoint k c)
  pure (if r.2 = c then some (msg, r.1) else none)
/-- The search with `n` tries under the key `k`. -/
def search (k : PK) (c : Fin 256 → ℤ) (n : ℕ) : Prg (Bytes × List Sig) := do
  let r ← firstSome (tryMessage k (take 64 (← call k.encode)) c) n
  pure (r.elim ([], []) fun x => (x.1, [⟨x.2, 0, fun _ => false⟩]))
/-- The forger: it takes the key with no offset, and searches. -/
def searcher (S : Signer) (c : Fin 256 → ℤ) (n : ℕ) : Adversary S := fun a => do
  let t ← call (R := Move.Reply) (.key 0 0)
  (search (PK.of a (t.getD 0)) c n).via fun x => call (R := Move.Reply) (.hash x)
/-- With `3 n + 1` calls, one signature and no session, the forger wins with a chance of at least `1 - exp(-n/2^226)`. -/
def SearchWins : Prop := ∀ (S : Signer), ∀ c ∈ Ball, ∀ n ≤ 2 ^ 254,
  (∀ a, (searcher S c n a).Calls Move.isHash (3 * n + 1)) ∧ (∀ a, Leaves (fun r => r.2.length ≤ 1) (searcher S c n a)) ∧
  1 - Real.exp (-(n / 2 ^ 226)) ≤ chance S (searcher S c n)
/-- At each row and `2^232` calls, the right side of `AtRows` is at least 0.99 at this forger. -/
def CapsHoldSearch : Prop := ∀ w ∈ rows, ∀ cap ≤ w.cap, ∀ c ∈ Ball,
  let 𝒜 := searcher (w.signer cap) c (2 ^ 230)
  (∀ a, (𝒜 a).Calls Move.isHash (2 ^ 232)) ∧
  0.99 ≤ 1.004 * (max 0 (World.rom.mlwe65 (toKey w.widths 𝒜)) + World.rom.stmsis65 (toSis w.widths 𝒜)) + 1 / 2 ^ 720

theorem searchWins : SearchWins := fun S c hc n hn => by
  have one (k : PK) : Leaves (fun r => r.2.length ≤ 1) (search k c n) :=
    afterAny fun o => afterAny fun r => by cases r; exacts [Nat.zero_le 1, le_refl 1]
  refine ⟨fun a => ?_, fun a => afterAny fun t => passed (one _) _, ?_⟩
  · refine Prog.Calls.bind_le (Prog.Calls.call_zero rfl 0) (fun t => Prog.Calls.via (o := fun _ => true) (k := 1) (m := 3 * n + 1)
      (fun x => Prog.Calls.call_one _) ?_) (by omega)
    refine Prog.Calls.bind_le (Prog.Calls.call_one _) (fun o => Prog.Calls.bind_le (b := 0) (m := 3 * n)
      (Prog.Calls.firstSome (a := 3) ?_ n) (fun _ => Prog.Calls.pure _ 0) (by omega)) (by omega)
    exact Prog.Calls.sample_bind fun o => Prog.Calls.bind_le (Prog.Calls.call_one _) (fun _ => Prog.Calls.bind_le (m := 2)
      (Prog.Calls.challengeOf (k := 1) (fun x => Prog.Calls.call_one x) ..) (fun _ => Prog.Calls.pure _ 0) le_rfl) le_rfl
  rw [chance, pr_eq]
  refine sub_le_sub_left (rate hc n ?_) 1
  refine (miss_sample ..).trans_le (mean_le _ fun a _ => (miss_sample ..).trans_le (mean_le _ fun s _ => ?_))
  generalize ht : image a.2 (rotP 0 s) + 0 = t
  have run : (searcher S c n a).serve (step S a) ⟨s, none, 0, fun _ => none⟩ =
      (·, ⟨s, some t, 0, fun _ => none⟩) <$> search (PK.of a t) c n := by
    simp only [searcher, serve_seq, serve_call, step, pure_bind, Option.getD_some, ht, serve_via]
    rw [serve_still, via_self]
  rw [run]
  set k := PK.of a t with hk
  simp only [search, bind_map_left, LawfulMonad.bind_assoc, pure_bind]
  rw [miss_none rfl]
  refine mean_le _ fun o₀ _ => ?_
  refine loop (Inv := fun j T => T k.encode = some o₀ ∧ ∃ m, Holds T m ∧ m + 3 * j ≤ 2 ^ 257) ?_ n _
    ⟨update_self .., 0 + 1, Holds.update (by simp [Holds]) _ _, by omega⟩
  rintro j T B rest ⟨e₀, m, hT, hm⟩ ih
  simp only [tryMessage, LawfulMonad.bind_assoc, pure_bind]
  rw [miss_sample]
  refine (Within.mean (c := c) (loss := fun o => ind (take 64 o₀ ++ take 64 o ∈ {x | T x ≠ none}) + (1 / 32 + 1 / 32))
    (fun o => hop (loss := fun o₁ => ind (take 64 o₁ ++ w1Encode (guessedPoint k c) ∈
      {x | update T (take 64 o₀ ++ take 64 o) (some 0) x ≠ none}) + 1 / 32) ?_ fun o₁ f => ?_) ?_).2
  · rw [mean_add_const]
    exact add_le_add (seldom (hT.update _ 0) (by omega) (by norm_num) (by norm_num) (f := (· ++ w1Encode (guessedPoint k c)))
      (List.append_left_injective _)) le_rfl
  · have same (x) : update T (take 64 o₀ ++ take 64 o) (some 0) x ≠ none ↔ update T (take 64 o₀ ++ take 64 o) (some o₁) x ≠ none := by
      by_cases h : x = take 64 o₀ ++ take 64 o <;> simp [h]
    rw [Set.mem_setOf, ind_congr (same _)]
    refine twoCalls (hT.update _ o₁) (by omega) _ _ fun o₂ o₃ T' hT' keep e₂ e₃ => ?_
    have e₀' := keep _ _ (f.keeps e₀)
    have e₁ := keep _ _ (update_self ..)
    by_cases e : sampleInBall o₃ = c
    · rw [ind_neg (not_not.2 e), mul_zero]
      have pt : (fun i => useHint false ((k.A.app 0 - scale c fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)) = guessedPoint k c := rfl
      rw [if_pos e]
      simp only [Option.elim_some, bind_map_left, winsWith, points, List.mapM_cons, List.mapM_nil, accepts, verify, recompute, digest,
        LawfulMonad.bind_assoc, pure_bind, ← hk, miss_some e₀', miss_some e₁, miss_some e₃, e, pt, miss_some e₂, miss_pure]
      refine (ind_neg (not_not.2 ?_)).le
      have z : size (centred (0 : Vec 5 Fq)) < 524288 - 196 := by
        rw [size_lt_iff (by norm_num)]; intro i; simp [centred]
      simp [z, weight]
    · rw [ind_pos e, mul_one]
      simp only [if_neg e, Option.elim_none]
      exact ih T' ⟨e₀', m + 1 + 2, hT', by omega⟩
  · rw [mean_add_const]
    refine (add_le_add (seldom hT (by omega) (by norm_num) (by norm_num) (f := (take 64 o₀ ++ ·)) (List.append_right_injective _))
      le_rfl).trans ?_
    rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same, ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num

theorem capsHoldSearch : CapsHoldSearch := fun w hw cap hcap c hc => by
  obtain ⟨calls, out, wins⟩ := searchWins (w.signer cap) c hc (2 ^ 230) (by norm_num)
  have calls' (a) := (calls a).mono (show _ ≤ 2 ^ 232 by norm_num)
  refine ⟨calls', le_trans ?_ (wins.trans (atRows w hw cap hcap _ _ 1 (by norm_num) (by norm_num) calls' out))⟩
  have e : ((2 ^ 230 : ℕ) : ℝ) / 2 ^ 226 = (16 : ℕ) * 1 := by norm_num
  have two : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have big : (2 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ zero_le_two two 16
  have := inv_anti₀ (by positivity) big
  rw [e, Real.exp_neg, Real.exp_nat_mul]
  norm_num at this ⊢
  linarith
end ShortLived.Witness
