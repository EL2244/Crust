import NistP.Protocol.UndecidedHalf

/-!
# Honest signatures of the Schnorr example seldom need the complete sum

Key, nonce and challenge come from three independent uniform hash values of `L + 32` bytes, reduced as the scheme does. A
random oracle gives such values on three new strings; that step is a remark here, not a theorem.
-/
namespace NistP.Vartime
open Finset Curve Curve.Schnorr
open scoped BigOperators
variable {C : Curve}

theorem wide_ratio : (1 / C.n + 1 / (256 ^ Exec.Schnorr.wide C.toParams : ℕ) : ℝ) * C.n ≤ 3 / 2 := by
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_prime.pos
  have h2 := wide_loss_le (C := C)
  have h3 : (C.n : ℝ) / 256 ^ Exec.Schnorr.wide C.toParams ≤ 1 / 2 ^ 256 := le_trans (by gcongr; linarith) h2
  have : (1 : ℝ) / 2 ^ 256 ≤ 1 / 2 := by gcongr; exact le_self_pow₀ one_le_two (by decide)
  rw [add_mul, one_div_mul_cancel hn.ne', one_div_mul_eq_div]
  push_cast; linarith

private def unitOf (h : Wide C) : (C.S)ˣ := Units.mk0 (reduceNz h) (nz_cast_ne_zero _)

private theorem pr_nz {β : Type} [Fintype β] (p : (C.S)ˣ × β → Prop) :
    pr (fun x : Wide C × β => p (unitOf x.1, x.2)) ≤ 3 * pr p := by
  have one (a : C.S) := pr_natCast_eq (N := 256 ^ Exec.Schnorr.wide C.toParams) (n := C.n) (by positivity) a
  refine (pr_through_le (unitOf (C := C)) (fun a => le_trans
    (pr_mono (q := fun h : Wide C => (h.val : C.S) = a ∨ (h.val : C.S) = 0) fun h e => ?_)
    ((ByteGame.pr_or_le _ _).trans (add_le_add (one _) (one _)))) p).trans
    (mul_le_mul_of_nonneg_right ?_ (pr_nonneg _))
  · rw [← e, show (unitOf h : C.S) = reduceNz h from rfl, reduceNz, Exec.Schnorr.scalar,
      beNat_beBytes h.2, Exec.Schnorr.nz]
    split
    · exact .inr ((ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero ‹_›))
    · exact .inl (ZMod.natCast_mod _ _).symm
  · have := wide_ratio (C := C)
    have h0 : (0 : ℝ) ≤ 1 / C.n + 1 / (256 ^ Exec.Schnorr.wide C.toParams : ℕ) := by positivity
    rw [card_units]
    linarith

private theorem pr_three {ok : C.S → Prop} {p : C.S → C.S → C.S → Prop} {ε η : ℝ} (h0 : 0 ≤ ε)
    (hη : pr (fun c : Wide C => ¬ ok c.val) ≤ η)
    (h : ∀ c, ok c → pr (fun x : (C.S)ˣ × (C.S)ˣ => p c x.1 x.2) ≤ ε) :
    pr (fun x : Wide C × Wide C × Wide C => p x.1.val (reduceNz x.2.1) (reduceNz x.2.2)) ≤ η + 9 * ε := by
  refine (pr_mono (q := fun x : Wide C × Wide C × Wide C => ¬ ok x.1.val ∨
    ok x.1.val ∧ p x.1.val (reduceNz x.2.1) (reduceNz x.2.2))
    fun x hx => (em' _).imp_right (⟨·, hx⟩)).trans ((ByteGame.pr_or_le _ _).trans ?_)
  refine add_le_add (pr_prod_le_of_left fun _ => hη) (pr_prod_le_of_right fun c => ?_)
  by_cases hc : ok c.val
  swap; · exact pr_le_of_false (fun _ e => hc e.1) (by positivity)
  have a := pr_nz fun x : (C.S)ˣ × Wide C => p c.val x.1 (reduceNz x.2)
  have b := pr_nz fun x : (C.S)ˣ × (C.S)ˣ => p c.val x.2 x.1
  rw [← pr_equiv (Equiv.prodComm _ _) fun x : (C.S)ˣ × Wide C => p c.val x.1 (reduceNz x.2)] at a
  rw [← pr_equiv (Equiv.prodComm _ _) fun x : (C.S)ˣ × (C.S)ˣ => p c.val x.2 x.1] at b
  exact (pr_mono fun _ => And.right).trans (le_trans a (le_trans (mul_le_mul_of_nonneg_left (le_trans b
    (mul_le_mul_of_nonneg_left (h _ hc) three_pos.le)) three_pos.le) (by linarith)))

/-- STATUS: Let key, nonce and challenge be made from three independent uniform hash values, reduced as the Schnorr example
does, and let the proposal for the short pair be right and fit for all challenges outside a share `η` of the hash values.
Under `RareSchnorr` with `ε`, the model of `schnorrCheck` accepts the signature whatever stands in for the complete
sum, except with probability at most `η + 9 ε`. -/
theorem RareSchnorr.scheme {g su fits} {ε η : ℝ} (H : RareSchnorr (C := C) g su fits ε) (h0 : 0 ≤ ε)
    (hint : C.S → Hint) (hη : pr (fun c : Wide C => ¬ ((hint c.val).Good (c.val : C.S) ∧ fits (hint c.val))) ≤ η) :
    pr (fun x : Wide C × Wide C × Wide C =>
      let c : C.S := x.1.val
      let a := reduceNz x.2.1
      let r := reduceNz x.2.2
      ∃ slow, schnorrCheck slow (Api.halfBits C.toParams) g (fun s e => su (hint e) s e) (some (a • C.G))
        (num (r + c * a)) (num c) (C.encodeC (r • C.G)) ≠ .ok) ≤ η + 9 * ε := by
  refine pr_three (ok := fun c => (hint c).Good c ∧ fits (hint c)) (p := fun c a r => ∃ slow,
    schnorrCheck slow (Api.halfBits C.toParams) g (fun s e => su (hint e) s e) (some (a • C.G)) (num (r + c * a))
      (num c) (C.encodeC (r • C.G)) ≠ .ok) h0 hη fun c hc => ?_
  have hs : C.scalar (num c) = c := scalar_be c
  have := H hint (num c) (by rw [hs]; exact hc.1) (by rw [hs]; exact hc.2)
  rwa [hs] at this

/-- STATUS: For a challenge from a uniform hash value, the proposal of Euclid's algorithm, which is not the reduction of the
code, is right, has at most `b` bits (`b` at least half the length of `n`) and is in lowest terms with a number from `2^w` on, except
with probability at most `2^(2 w + 2) / n`. -/
theorem euclidHint_share {b : ℕ} (hb : (C.bits + 1) / 2 ≤ b) (w : ℕ) :
    let hint := euclidHint (C := C) ((C.bits + 1) / 2)
    pr (fun c : Wide C => ¬ ((hint c.val).Good (c.val : C.S) ∧ (hint c.val).Fits b ∧ (hint c.val).Lowest w)) ≤
      2 ^ (2 * w + 2) / C.n := by
  obtain ⟨W, h1, h2⟩ := euclidHint_lowest hb w
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_prime.pos
  refine (pr_mono (q := fun c : Wide C => ∃ a ∈ W, (c.val : C.S) = a) fun c hc =>
    ⟨_, by_contra fun h => hc (h2 _ h), rfl⟩).trans
    ((pr_exists_finset_le W fun a _ => pr_natCast_eq (by positivity) a).trans ?_)
  have h3 : (#W : ℝ) ≤ 2 ^ (2 * w + 1) := by exact_mod_cast h1
  rw [le_div_iff₀ hn, mul_assoc, pow_succ _ (2 * w + 1)]
  exact mul_le_mul h3 (wide_ratio.trans (by norm_num)) (by positivity) (by positivity)

end NistP.Vartime
