import Moulin.Proof.Chain.WitLive
import MoulinHelped.Witness.Runs.RestWaveWalk
open Common.Hop Shared.Gauss Moulin Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each)
attribute [local irreducible] least sampleInBall first points each
variable {G : Setup} {g : Oracles} (t : Task G)

theorem steer_full (hH : ∀ y, g (Box.Ora.h y) = Chain.full) (r : Row) (A : Mat) (mu : Bytes) (wt : Digits) :
    Hop.eval g (pickOffset r hash A mu wt) = some ⟨least r A wt 0, take 48 Chain.full, 0⟩ := by
  have a : Hop.eval g (each 16 fun j => take 48 <$> hash (points r A mu wt j)) = fun _ => take 48 Chain.full := by
    rw [eval_each]; funext j; rw [eval_map]; exact congrArg (take 48) (hH _)
  have b : Hop.eval g (each 16 fun _ => sampleInBall <$> hash (take 48 Chain.full)) = fun _ => 0 := by
    rw [eval_each]; funext j; rw [eval_map]; exact (congrArg sampleInBall (hH _)).trans Chain.ball_full
  rw [pickOffset, eval_bind, a, eval_bind, b, eval_pure, Chain.first_zero]; rfl

attribute [local irreducible] pickOffset
theorem chalW_zero (hH : ∀ y, g (Box.Ora.h y) = Chain.full) (p : ReadyBatch) (mu : Bytes) (c : ℕ → Vals) :
    chalW g t p [0] mu c 0 = some 0 := by
  unfold chalW pickW Ask.at Ask.code
  rw [eval_map, eval_each]
  simp only [show (0 : ℕ) < 32 by norm_num, dif_pos, List.idxOf?_cons, beq_self_eq_true, if_true, Option.map_some,
    Option.elim, steer_full hH]

theorem liveW_zero (hH : ∀ y, g (Box.Ora.h y) = Chain.full) (p : ReadyBatch) (mu : Bytes) (c : ℕ → Vals) :
    liveW g t p [0] mu c = [0] := by
  have h : (pickW g t p [0] mu c 0).map (·.c) = some 0 := chalW_zero t hH p mu c
  unfold liveW
  rw [List.filter_cons_of_pos (by rw [h]; simp), List.filter_nil]

theorem byTry_one {V : Type} [Zero V] (a n : ℕ) (x : ℕ → ℕ → V) (k : ℕ) :
    byAttempt [a] n x k = if k / n = 0 then x a (k % n) else 0 := by
  unfold byAttempt
  rcases h : k / n with _ | u <;> simp

theorem gvPoint_zero (d : ℕ → Fp) (τ : ℕ) (o : OutputShares) : testShare t d 0 τ o = (o (.noise τ) 0).1 := by
  have h1 : ∀ k, slot (nth fun j => (((0 : Chal) j : ℤ) : Fp)) 0 k = 0 := fun k => by
    simp [slot, ntt, nth]
  have h2 : ∀ k, nth (times 0 (conj (0 : Chal))) k = 0 := fun k => by
    unfold nth; split_ifs
    · exact Chain.times_zero _ _
    · rfl
  simp only [testShare, h1, h2, mul_zero, zero_mul, sum_const_zero, Int.cast_zero, zero_add]

def gvOne (o : OutputShares) : Vals := ofP fun k => if k = 0 then (o (.noise 0) 0).1 else 0

theorem gvPoints_one (d : ℕ → Fp) {c : ℕ → Option Chal} (hc : c 0 = some 0) (o : OutputShares) :
    gvPoints t d c [0] o = gvOne o := by
  unfold gvPoints gvOne
  congr 1; funext k
  rw [byTry_one, hc, Option.getD_some, gvPoint_zero, Nat.div_one]

theorem lin_gvOne : Lin gvOne := .ofP fun _ => .ite _ (.fst _ _) .zero
theorem gvOne_reads (o : OutputShares) : gvOne o = gvOne (Pi.single (.noise 0) (o (.noise 0))) := by
  simp only [gvOne, Pi.single_eq_same]

theorem signW_reads (A : Mat) (o : OutputShares) : signW A [0] o = signW A [0] (Pi.single (.nonce 0) (o (.nonce 0))) := by
  have e : (Pi.single (.nonce 0) (o (.nonce 0)) : OutputShares) (.nonce 0) = o (.nonce 0) := Pi.single_eq_same _ _
  unfold signW
  refine congrArg ofQ (funext fun k => ?_)
  rw [byTry_one, byTry_one, e]

theorem accPoints_reads (gv : ℕ → Option Fp) (o : OutputShares) :
    accPoints t [0] gv o = accPoints t [0] gv (Pi.single (.noise 0) (o (.noise 0))) := by
  unfold accPoints
  congr 1; funext k
  simp only [byTry_one, Pi.single_eq_same]

theorem acc_one (v c : Vals) (hv : (v 0).1 = ((2 ^ 41 : ℕ) : Fp)) (hc : ∀ j, (c (1 + j)).1 = hotOf 0 j) :
    (accPoints t [0] (gvOf [0] v) (Pi.single (.noise 0) c) 0).1 = 1 := by
  have hg : (gvOf [0] v 0).getD 0 = ((2 ^ 41 : ℕ) : Fp) := by simp [gvOf, hv]
  have ha : Admitted t.row ((2 ^ 41 : ℕ) : Fp) 0 := by
    have := Chain.accepts0 (G.params t.committee)
    rwa [Accepts, ZMod.val_zero, Nat.zero_div] at this
  unfold accPoints ofP
  simp only [byTry_one, Nat.zero_div, if_true, hg, Pi.single_eq_same, hc]
  rw [sum_eq_single 0]
  · simp [hotOf]
  · intro j _ hj
    simp [hotOf, hj.symm]
  · intro h
    exact absurd (mem_filter.2 ⟨mem_range.2 (by norm_num), ha⟩) h
end MoulinHelped.Witness
