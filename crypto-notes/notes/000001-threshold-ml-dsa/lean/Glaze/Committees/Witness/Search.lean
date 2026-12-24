import Glaze.Committees.Statement.Rows
import Ogive.Proof.Core.Solves
import Common.Ladder.Witness.Search
/-! # The search among challenges lies within the cap on calls

A caller that starts no attempt fixes a challenge `c`, takes `z = 0`, no hint and the `w₁` that the verifier then finds, and tries messages
until the hash gives `c`. The cap of `2^256` calls in `InNumbers` admits it. At this caller the sum of the two advantages grows with the
calls, and at `2^227` calls each level that meets the premise of `InNumbers` makes its bound 1 or more. -/
noncomputable section
namespace Glaze.Committees.Witness
open Common Common.Ladder.Search Classical Function Ogive
open scoped ENNReal
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball sampleInBall

/-- The `w₁` that the verifier finds for `z = 0`, no hint and the challenge `c`. -/
def guessedPoint (k : PK) (c : Fin 256 → ℤ) : Vec 6 (ZMod 16) :=
  fun i => useHint false ((k.A.app 0 - scale c fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
/-- One try: a uniform message, which is kept with its commitment hash if the challenge is `c`. -/
def tryMessage (k : PK) (tr : Bytes) (c : Fin 256 → ℤ) : P (Option (Bytes × Bytes)) := do
  let msg := take 64 (← sample (unif Out))
  let r ← challengeOf call (take 64 (← call (tr ++ msg))) (guessedPoint k c)
  pure (if r.2 = c then some (msg, r.1) else none)
/-- The search with `n` tries under the key `k`. -/
def search (k : PK) (c : Fin 256 → ℤ) (n : ℕ) : P (Bytes × Sig) := do
  let r ← firstSome (tryMessage k (take 64 (← call k.encode)) c) n
  pure ((r.getD ([], [])).1, ⟨(r.getD ([], [])).2, 0, fun _ => false⟩)
/-- The caller: it deals the pieces zero, and searches under the key that the reply gives. -/
def searcher (Γ : Setting) (c : Fin 256 → ℤ) (n : ℕ) : Caller Γ := fun a => do
  let b ← call (Call.deal 0)
  (search (.of a (b.getD 0 + image a.2 ((Three.model Γ).rest (0 : Γ.Party → Pair)))) c n).via fun y => call (Call.hash y)
/-- With `3 n + 1` calls the caller makes the sum of both advantages at least `1 - exp(-n/2^226)`. -/
def SearchLevel : Prop := ∀ (Γ : Setting) τ, ∀ c ∈ Ball, ∀ n ≤ 2 ^ 254, (∀ a, Law.Calls Call.isHash (searcher Γ c n a) (3 * n + 1)) ∧
  1 - Real.exp (-(n / 2 ^ 226)) ≤ keyTerm τ (searcher Γ c n) + targetTerm τ (searcher Γ c n)
/-- On each row, with `2^227` calls, each level that meets the premise of `InNumbers` makes its last term 1 or more. -/
def CapHoldsSearch : Prop := ∀ r ∈ rows, ∀ Γ : Setting, ∀ c ∈ Ball, let B := searcher Γ c (2 ^ 225)
  (∀ a, Law.Calls Call.isHash (B a) (2 ^ 227)) ∧ ∀ x : ℝ, keyTerm r.test B + targetTerm r.test B ≤ x → 1 ≤ 2 ^ (r.lost / 1000 : ℝ) * x

theorem search_calls (k : PK) (c : Fin 256 → ℤ) (n : ℕ) : (search k c n).Calls (fun _ => true) (3 * n + 1) := by
  refine Prog.Calls.bind_le (Prog.Calls.call_one _) (fun o => Prog.Calls.bind_le (b := 0) (m := 3 * n)
    (Prog.Calls.firstSome (a := 3) ?_ n) (fun _ => Prog.Calls.pure _ 0) (by omega)) (by omega)
  exact Prog.Calls.sample_bind fun o => Prog.Calls.bind_le (Prog.Calls.call_one _) (fun _ => Prog.Calls.bind_le (m := 2)
    (Prog.Calls.challengeOf (k := 1) (fun x => Prog.Calls.call_one x) ..) (fun _ => Prog.Calls.pure _ 0) le_rfl) le_rfl
/-- The search fails to forge under `k` only if all tries fail. -/
theorem search_forges (k : PK) {c : Fin 256 → ℤ} {n : ℕ} (hn : n ≤ 2 ^ 254) :
    miss (search k c n >>= fun o => (· = true) <$> Core.forged call k [] o) (fun _ => none) ≤ (other c + 1 / 8 * ballLaw c) ^ n := by
  simp only [search, LawfulMonad.bind_assoc, pure_bind]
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
      simp only [Option.elim_some, Option.getD_some, bind_map_left, _root_.map_bind, map_pure, Core.forged, accepts, verify, recompute, digest,
        LawfulMonad.bind_assoc, pure_bind, miss_some e₀', miss_some e₁, miss_some e₃, e, pt, miss_some e₂, miss_pure]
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
/-- The reduction to MLWE runs the search under the key of its sample. -/
theorem toKey_searcher (Γ : Setting) (τ : Test) (c : Fin 256 → ℤ) (n : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) :
    Core.toKey (relayed τ (searcher Γ c n)) a b = let k := PK.of a (b + image a.2 ((Three.model Γ).rest (0 : Γ.Party → Pair)))
      search k c n >>= fun o => (· = true) <$> Core.forged call k [] o := by
  have one (m : Memo Γ) (p : P (Bytes × Sig)) : (p.via fun y => call (Call.hash y) : Prog (Call Γ) Call.Reply _).serve (relay τ a.2) m =
      (·, m) <$> p.via fun y => call (Core.Call.hash y) := by
    rw [serve_via, ← serve_still]
    exact congrArg (p.serve · m) (funext fun y => funext fun m => serve_call ..)
  have two (σ : Core.Sim.State (model Γ τ)) (h : σ.written = fun _ => none) (p : P (Bytes × Sig)) :
      (p.via fun y => call (Core.Call.hash y) : Prog (Core.Call (model Γ τ)) Core.Call.Reply _).serve (Core.Sim.answer a.2 call fun _ => b) σ =
        (·, σ) <$> p := by
    induction p using Prog.induction_do with
    | hp a => rfl
    | hs β l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
    | hc x k ih => simp only [via_bind, via_call, serve_seq, serve_call, Core.Sim.answer, Core.Sim.read, h, Option.elim_none, bind_map_left, _root_.map_bind, ih]
  simp only [Core.toKey, relayed, searcher, serve_seq, serve_call, serve_map, relay, one, _root_.map_bind, bind_map_left, Functor.map_map,
    Core.Sim.answer, Core.Sim.start, Option.isSome_none, Bool.false_eq_true, if_false, pure_bind, LawfulMonad.bind_assoc, Option.getD_some]
  erw [serve_seq, serve_call]
  simp only [Core.Sim.answer, Option.isSome_none, Bool.false_eq_true, if_false, pure_bind, Option.getD_some, id_map']
  erw [pure_bind, two _ rfl, bind_map_left]
  simp only [Option.elim_some, Bool.false_eq_true, not_false_eq_true, true_and]
  rfl

theorem searcher_calls (Γ : Setting) (c : Fin 256 → ℤ) (n : ℕ) (a : Rho × Mat) : (searcher Γ c n a).Calls Call.isHash (3 * n + 1) :=
  Prog.Calls.bind_le (Prog.Calls.call_zero rfl 0) (fun t => Prog.Calls.via (o := fun _ => true) (k := 1)
    (m := 3 * n + 1) (fun x => Prog.Calls.call_one _) (search_calls ..)) (by omega)

theorem searchLevel : SearchLevel := fun Γ τ c hc n hn => by
  refine ⟨fun a => (searcher_calls ..).law, ?_⟩
  have solved := Core.solves _ _ (relayed τ (searcher Γ c n))
  have real : 1 - Real.exp (-(n / 2 ^ 226)) ≤ World.rom.Pr (do
      let a ← sample (unif (Rho × Mat)); Core.toKey (relayed τ (searcher Γ c n)) a (image a.2 (← sample Γ.ρ.dist.exact))) := by
    refine le_of_le_of_eq (sub_le_sub_left (Ladder.Search.rate hc n ?_) 1) ((World.rom_pr _).trans (pr_eq _)).symm
    refine (miss_sample ..).trans_le (mean_le _ fun a _ => (miss_sample ..).trans_le (mean_le _ fun s _ => ?_))
    rw [toKey_searcher]
    exact search_forges _ hn
  exact real.trans (sub_le_iff_le_add'.1 (le_of_eq_of_le (sub_sub_cancel _ (Core.keyless (relayed τ (searcher Γ c n)))) solved))

theorem capHoldsSearch : CapHoldsSearch := fun r hr Γ c hc => by
  have level := (searchLevel Γ r.test c hc (2 ^ 225) (by norm_num)).2
  refine ⟨fun a => ((searcher_calls ..).mono (by norm_num)).law, fun x hx => ?_⟩
  have lost : 1602 ≤ r.lost := (by decide +kernel : ∀ r ∈ rows, 1602 ≤ r.lost) r hr
  have three : (3 : ℝ) ≤ 2 ^ (r.lost / 1000 : ℝ) := by
    have e : (8 / 5 : ℝ) ≤ r.lost / 1000 := by
      have : (1602 : ℝ) ≤ r.lost := by exact_mod_cast lost
      linarith
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two e)
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have e : ((2 ^ 225 : ℕ) : ℝ) / 2 ^ 226 = 1 / 2 := by norm_num
  have half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by have := Real.add_one_le_exp (1 / 2); linarith
  have := inv_anti₀ (by positivity) half
  have level := level.trans hx
  rw [e, Real.exp_neg] at level
  have third : (1 / 3 : ℝ) ≤ x := by norm_num at this level ⊢; linarith
  nlinarith
end Glaze.Committees.Witness
