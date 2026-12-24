import Gyre.Async.Proof.Arith.Base
import Gyre.Async.Proof.Arith.CarryFinish
import Gyre.Async.Proof.Arith.Signs
import Gyre.Async.Proof.Arith.StrongAhead
import Gyre.Async.Proof.Circuit.AheadList
import Gyre.Async.Proof.Circuit.Plan
open Gyre.Async.Arith Common Common.Coin

noncomputable section
namespace Gyre.Async.Circuit.Early
open Classical
open Gyre.Async.Arith.Ahead (Late Good good_ret late_fresh late_hash late_reveal late_discard late_multiply late_product late_differ leaf_discard)
open Gyre.Async.Arith.StrongAhead (NoCoin ReadsRun noCoin_reveal noCoin_hash)

variable {α : Type} {A : Arith.Mat} {t d : Vec 6 Fq} {s1 : Vec 5 Fq} {m mu : Bytes} {v : View}

theorem late_pairs (b : ℕ → Vec 6 Fq) (j : ℕ) {f : (ℕ → Vec 6 Fq) → Circ Fq (Option α)} (h : ∀ w, Late (f w)) :
    Late (pairs b j >>= f) := by
  induction j generalizing f with
  | zero => exact h _
  | succ j ih =>
    simp only [pairs, bind_assoc, pure_bind]
    exact ih fun _ => late_product fun _ => (h _).good

theorem late_rounding (d u r4 : Vec 6 Fq) (ub b : ℕ → Vec 6 Fq) {f : Vec 6 Fq → Circ Fq (Option α)}
    (h : ∀ w, Good (f w)) : Late (rounding d u r4 ub b >>= f) := by
  unfold rounding
  simp only [bind_assoc, pure_bind]
  refine late_differ fun _ => (late_differ fun _ => (late_differ fun _ => (late_pairs _ _ fun _ => ?_).good).good).good
  iterate 13 refine late_product fun _ => Late.good ?_
  exact late_product fun _ => h _

theorem late_prepare (A : Arith.Mat) : Late (prepare (S := Fq) A) := by
  unfold prepare
  generalize @passing = pass
  revert pass
  as_aux_lemma =>
    refine fun pass => late_fresh fun a => late_fresh fun t => late_fresh fun l => late_multiply fun one => ?_
    dsimp only
    split
    · refine (late_fresh fun _ => late_fresh fun _ => late_multiply fun two => ?_).good
      split
      · refine (late_multiply fun test => ?_).good
        split
        · exact (late_reveal fun _ => (late_rounding _ _ _ _ _ fun _ => good_ret _).good).good
        · exact good_ret _
      · exact good_ret _
    · exact good_ret _

theorem late_finish (r : Ready Fq) : Late (finish A t s1 r mu) := by
  unfold finish
  refine late_reveal fun e => (late_hash fun _ => late_hash fun _ => late_reveal fun psi => ?_).good
  refine (late_reveal fun psi' => ?_).good
  split
  · exact (late_discard (good_ret _)).good
  · exact good_ret _

theorem late_shown (lam : Option (Vec 5 Fq)) : Late (shown d v lam) := by
  unfold shown
  refine late_discard (late_discard (late_discard ?_).good).good
  cases lam with
  | none => exact good_ret _
  | some lam => exact (late_discard (good_ret _)).good

theorem shown_void {lam : Option (Vec 5 Fq)} {w} (h : Leaf (whole Coin.call (shown d v lam)) w) : w.2 = none := by
  unfold shown at h
  obtain ⟨w1, h1, e1⟩ := leaf_discard h
  obtain ⟨w2, h2, e2⟩ := leaf_discard h1
  obtain ⟨w3, h3, e3⟩ := leaf_discard h2
  rw [e1, e2, e3]
  cases lam with
  | none => obtain rfl := leaf_pure.1 h3; rfl
  | some lam =>
    obtain ⟨w4, h4, e4⟩ := leaf_discard h3
    obtain rfl := leaf_pure.1 h4
    exact e4

theorem noCoin_finish (r : Ready Fq) : NoCoin (whole Coin.call (finish A t s1 r mu)) := by
  unfold finish
  refine noCoin_reveal (noCoin_hash fun _ => noCoin_hash fun _ => noCoin_reveal (noCoin_reveal ?_))
  split
  · exact NoCoin.map (p := pure _) trivial _
  · trivial

theorem noCoin_shown (lam : Option (Vec 5 Fq)) : NoCoin (whole Coin.call (shown d v lam)) := by
  unfold shown
  refine NoCoin.map (NoCoin.map (NoCoin.map ?_ _) _) _
  cases lam with
  | none => trivial
  | some lam => exact NoCoin.map (p := pure _) trivial _

def tested (t d : Vec 6 Fq) (c : Fin 256 → Fq) (v : View) (lam : Vec 5 Fq) : Attempt :=
  shown d v (if accepts t c v then some lam else none)

theorem whole_finish (xi lam : Vec 5 Fq) (x : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) :
    whole Coin.call (finish A t s1 ⟨xi, lam, x, digits d w1 + 1, d⟩ mu) = challenge mu w1 >>= fun ch =>
      whole Coin.call (tested t d ch.2 (w1, xi + 8 • Arith.scale ch.2 s1, x - 16 • Arith.scale ch.2 (t - A.app s1)) lam) := by
  have ht : (fun i => t i • (1 : Fq)) = t := funext fun i => by rw [smul_eq_mul, mul_one]
  simp only [finish, tested, shown, challenge, add_sub_cancel_right, whole_reveal, Carry.discard_bind, ht, bind_assoc,
    pure_bind]
  rw [Carry.whole_hash, map_bind, Carry.w1_back]
  refine bind_congr fun out => ?_
  rw [Carry.whole_hash, map_bind]
  refine bind_congr fun o => ?_
  rw [whole_reveal, whole_reveal]
  split <;> rfl

theorem gives_eq (c : Attempt) : gives A t d m mu c = ahead Coin.call c >>= fun a =>
    if a.2.2 = [] then pure [] else (fun f => [f]) <$> signature A t d m mu a.1 a.2.1 a.2.2 := by
  simp only [gives, ahead, bind_assoc, pure_bind]

theorem readsRun_gives : ReadsRun (gives A t) := readsRun_ahead _ fun _ _ _ c => gives_eq c

theorem gives_none : gives A t d m mu (shown d v none) = pure [] := rfl

theorem gives_some {lam : Vec 5 Fq} (hl : Within lam (-288) 287) :
    gives A t d m mu (shown d v (some lam)) = challenge mu v.1 >>= fun ch => pure [sigOf A t m ch.1 ch.2 v lam] := by
  have e : ahead Coin.call (shown d v (some lam)) = pure (List.ofFn (pack 308 5 16 (digits d v.1)), List.ofFn v.2.1,
      List.ofFn (pack 640 2 1024 (lam + const 288))) := rfl
  have hw (k : Fin (6 * 256)) := Signs.w1_back d v.1 k
  have hz (i : Fin (5 * 256)) := shifted_back (len := 640) (m := 2) (B := 1024) (a := 288) (v := lam)
    (fun i => let ⟨a, h0, h1, h⟩ := hl i; ⟨a, h0, by omega, h⟩) (by norm_num) (by norm_num) (by norm_num) i
  rw [add_sub_cancel_right] at hw
  rw [Int.cast_ofNat] at hz
  rw [gives_eq, e, pure_bind, if_neg (by simp only [List.ofFn_eq_nil_iff, OfNat.ofNat_ne_zero, not_false_eq_true])]
  simp only [signature, Signs.getD_ofFn, hw, hz, Carry.nth_val, map_bind, map_pure]
  rfl

theorem within_draws {lam : Vec 5 Fq} {lam' : Vec 6 Fq} {xi : Vec 5 Fq} {u : Vec 6 (ZMod 16)}
    (h : Leaf draws (lam, lam', xi, u)) : Within lam (-288) 287 := by
  obtain ⟨a, ha, h⟩ := leaf_bind.1 h
  obtain ⟨b, -, h⟩ := leaf_bind.1 h
  obtain ⟨c, -, h⟩ := leaf_bind.1 h
  obtain ⟨d, -, h⟩ := leaf_bind.1 h
  obtain rfl : lam = a := congrArg Prod.fst (leaf_pure.1 h)
  exact fun i => by simpa using leaf_box ha i

end Gyre.Async.Circuit.Early
