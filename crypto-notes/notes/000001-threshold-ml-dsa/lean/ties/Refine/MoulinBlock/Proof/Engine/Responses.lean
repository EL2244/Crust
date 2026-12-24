import Refine.MoulinUnaided.Proof.Engine.Responses
import Refine.MoulinBlock.Proof.Engine.Verdict
/-! # src/engine/lattice.rs: responses and relations, value by value, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine
export Refine.MoulinUnaided.Engine (centred_eq coefs_on wide ask_ok ask_err pass_err later_get last_get ChIs.inside answered
  sums_range clog_le answered_le check_is shift_13 times_bound size_coefs in_elem coefs_elem)
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.long.lattice
variable {d n b : ℕ}

theorem short_elem (hd : Stride d) {l : List I64} {x} (h : Ints l (16384 / d * n) x) (small : ∀ i < 16384 / d * n, |x i| ≤ b) :
    Short l d n (elem d x) b := MoulinUnaided.Engine.short_elem hd h small
theorem took_at {D : Scene G} {l a n s} {f : Field G} (h : f.step = n) : (took D l a n s).V f = got D l a s f := if_pos h
variable [X : Ext]
theorem relation_spec (hd : Stride d) {r r' m τ β} (h : Holds r m d n τ) (h' : Holds r' m d n β) (hn : n ≤ 64)
    (gap bound rest : ring.int192.I192) {g : ℤ} {a e N : ℕ} (hg : m = .Q2 ∧ g = Γ ∧ N = QK ∨ m = .Q3 ∧ g = Θ ∧ N = Q0) (eg : big gap = g)
    (ea : big bound = a) (ee : big rest = e) (small : a < 2 ^ 62 ∧ e < 2 ^ 62) :
    relation r r' gap bound rest ⦃ o => let x (k : ℕ) := cen N (τ k + β k)
      (o.2 = true ↔ ∀ k < n, Splits g (x k) a e) ∧ (o.2 = true → Short o.1.val d n (fun k => rounded g (x k)) a) ⦄ := by
  rw [show relation = engine.lattice.relation by with_unfolding_all rfl]
  exact MoulinUnaided.Engine.relation_spec hd h h' hn gap bound rest hg eg ea ee small
theorem read_response_spec (f : moulin_core.pack.Vector) (T : Usize) (hT : T.val ≤ 128) (hn : n ≤ 16384)
    (hf : formOf f = ⟨n, 14 + Nat.clog 2 T, 0⟩) (y : Slice U8) (fit : Fits [formOf f] (bytes y.val)) :
    read_response f y T ⦃ r => Ints r.1.val n (answered T n (bytes y.val)) ∧
      (r.2 = true ↔ ∀ i < n, |answered T n (bytes y.val) i| ≤ (4600 * T.val : ℕ)) ⦄ := by
  rw [show read_response = engine.lattice.read_response by with_unfolding_all rfl]
  exact MoulinUnaided.Engine.read_response_spec f T hT hn hf y fit
end Refine.MoulinBlock.Engine
