import Refine.PingoHelped.Proof.Dealt.DeskBase
import Refine.Glaze.Proof.Joined
/-! # The steering of a key for dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open glaze_helped.dealt.coordinator
open List (range)

theorem cells_inj : ∀ a b : List (Std.Array U16 256#usize), Glaze.cellsOf a = Glaze.cellsOf b → a = b
  | [], [], _ => rfl
  | [], y :: _, e | y :: _, [], e => by have := congrArg List.length e; simp [Glaze.cellsOf] at this
  | x :: a, y :: b, e => by
    obtain ⟨e1, e2⟩ := List.append_inj (show nats x.val ++ Glaze.cellsOf a = nats y.val ++ Glaze.cellsOf b from e) (by simp)
    rw [cells_inj a b e2, Std.Array.ext _ _ ((List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq) e1)]

theorem plain (S : Glaze.Steering.Key) (hS : S.file = none) (mu x T y) (e : Glaze.Steering.steer S mu x T = some y) : y.first = none ∧ y.offset.2 < 8 := by
  by_cases c : x.length = S.P.k * 256
  swap
  · rw [Glaze.Steering.steer, if_pos c] at e; cases e
  rw [Glaze.Steer.steer_placed _ _ _ _ c] at e
  obtain ⟨_, hz, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨ch, -, rfl⟩ := Option.map_eq_some_iff.1 hz
  exact ⟨by simp only [Glaze.Steering.placed, hS], (Glaze.Steer.placed_range S _).1.1⟩

theorem ownSteers : OwnSteers := by
  intro g G A hg hf hA h6 ht
  obtain ⟨-, -, -, hc, hd⟩ := group_facts hg
  have ec := hg.row.2.2.1; have ed := hg.row.1.dev2
  unfold glaze_helped.key.dealt.steering
  have eq : params.Q.val = 8380417 := by simp [params.Q]
  simp only [glaze_helped.rows.Plan.impl.row, bind_tc_ok]
  step as ⟨i, hi⟩
  refine spec_bind (IScalar.ShiftRight_spec i g.plan.row.cell (by simp; omega)) fun w ⟨hw, _⟩ => ?_
  have ew : w.val = (Common.q - 1) / 2 ^ G.cell := by
    rw [hw, hi, eq, ec, Int.shiftRight_eq_div_pow]; rfl
  refine spec_mono (Glaze.steers_at g.public .MlDsa65 hf A g.d.row.dev2 w hA ⟨h6, ht⟩ (by omega)
    (by rw [ew]; rcases hc with c | c <;> rw [c] <;> decide)) fun T hT => ?_
  rw [ed, ew] at hT
  set S := Glaze.Steering.keyOf .MlDsa65 A (g.public.t0.val.map Glaze.ip) G.row.dev2 ((Common.q - 1) / 2 ^ G.cell)
  let steer (mu : Bytes) (l : List ℕ) := epsilon fun r => ∃ m c, bytes m.val = mu ∧ Glaze.cellsOf c.val = l ∧ glaze.steer.steer T m c 25#usize = ok r
  have key (mu : Digest) (x : Slice (Std.Array U16 256#usize)) : glaze.steer.steer T mu x 25#usize = ok (steer (bytes mu.val) (Glaze.cellsOf x.val)) := by
    obtain ⟨r, e, -⟩ := spec_imp_exists (hT mu x 25#usize (by simp))
    obtain ⟨m, c, e1, e2, e3⟩ := epsilon_spec (p := fun r => ∃ m c, bytes m.val = bytes mu.val ∧ Glaze.cellsOf c.val = Glaze.cellsOf x.val ∧
      glaze.steer.steer T m c 25#usize = ok r) ⟨r, mu, x, rfl, rfl, e⟩
    obtain rfl : m = mu := Std.Array.ext _ _ (bytes_inj.1 e1)
    obtain rfl : c = x := Slice.ext _ _ (cells_inj _ _ e2)
    exact e3
  have same (mu : Digest) (x : Slice (Std.Array U16 256#usize)) :
      (steer (bytes mu.val) (Glaze.cellsOf x.val)).map Glaze.pickOf = Glaze.Steering.steer S (bytes mu.val) (Glaze.cellsOf x.val) 25 := by
    have := hT mu x 25#usize (by simp)
    rwa [key, spec_ok] at this
  refine ⟨steer, fun mu x hx _ => ?_, same⟩
  rw [key, spec_ok]
  refine ⟨rfl, fun c hc => ?_⟩
  have e := same mu x
  rw [show steer (bytes mu.val) (Glaze.cellsOf x.val) = some c from hc, Option.map_some] at e
  obtain ⟨⟨a1, -, a3, a4, -⟩, a5, -⟩ := Glaze.picks .MlDsa65 A _ _ _ none _ _ _ _ e.symm
  obtain ⟨b1, b2⟩ := plain S rfl _ _ _ _ e.symm
  refine ⟨Option.map_eq_none_iff.1 b1, (List.length_map _).symm.trans a3, a1, b2, fun v hv => ?_, ?_⟩
  swap
  · have l : c.w1.val.length = 6 := (List.length_map _).symm.trans a3
    have a6 : (bytes c.c_tilde.val).take 48 = Fips204.real.h (bytes mu.val ++ Fips204.w1Encode Fips204.ml65 (.ofFn fun k => (Glaze.pickOf c).w1[k.val]!)) 48 := by
      have q : Fips204.ml65.lambda / 4 = 48 := by decide
      rw [← q]; exact a5
    rw [a6]
    refine congrArg (fun w => Fips204.real.h (_ ++ Fips204.w1Encode _ w) 48) (Vector.ext fun k hk => ?_)
    simp only [Mldsa.vi, Glaze.pickOf, Vector.getElem_ofFn]
    rw [getElem!_pos _ k (by simpa [l] using hk), List.getElem_map, getElem!_pos c.w1.val k (by simpa [l] using hk)]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have := Glaze.Small.get (e := 1) (a := c.c) a4 j (by simpa using hj)
  rw [getElem!_pos c.c.val j hj] at this
  omega

end Refine.PingoHelped.Dealt
