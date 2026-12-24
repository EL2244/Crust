import Refine.Pingo.Proof.Steering.Moves
import Refine.Pingo.Proof.Steering.Ball
import Refine.Pingo.Proof.Steps.Answer.Check
/-! # The best of the choices -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Dig Fq)
open Refine.Mldsa (Gives read)
open _root_.JointTest (Rules Chal Fit polyMul conjugate)
namespace Ch

open Fips204 (real)
abbrev Held := Option (Usize × Std.Array U8 64#usize × Std.Array I64 256#usize)
def ballOf (m : Bytes) : Chal := Common.sampleInBall fun i => real.H (real.h m 48) i.val
variable (first : Bool) (M : ℕ → Bytes) (cost : Fin 64 → ℤ)
/-- The pick among the first n choices. -/
def chosen (n : ℕ) : Option (Fin 64) :=
  let l := ((List.finRange 64).take n).filter fun j : Fin 64 => decide (Fit (ballOf (M j.val)))
  if first then l.head? else l.argmin cost
theorem take_next (n : Fin 64) : (List.finRange 64).take (n + 1) = (List.finRange 64).take n ++ [n] := by
  rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact n.2), List.getElem_finRange]; rfl
theorem chosen_skip (n : Fin 64) (h : ¬ Fit (ballOf (M n))) : chosen first M cost (n + 1) = chosen first M cost n := by
  simp only [chosen, take_next, List.filter_append, List.filter_cons, decide_eq_false h, Bool.false_eq_true, if_false, List.filter_nil, List.append_nil]
theorem chosen_keep (n : Fin 64) (h : (chosen true M cost n).isSome) : chosen true M cost (n + 1) = chosen true M cost n := by
  simp only [chosen, if_true, take_next, List.filter_append, List.head?_append] at h ⊢
  obtain ⟨j, e⟩ := Option.isSome_iff_exists.1 h
  rw [e]; rfl
theorem chosen_first (n : Fin 64) (h : chosen true M cost n = none) (f : Fit (ballOf (M n))) : chosen true M cost (n + 1) = some n := by
  simp only [chosen, if_true, take_next, List.filter_append, List.head?_append, List.filter_cons, decide_eq_true f, List.head?_cons] at h ⊢
  rw [h]; rfl
theorem chosen_least (n : Fin 64) (f : Fit (ballOf (M n))) : chosen false M cost (n + 1) =
    (chosen false M cost n).elim (some n) fun j => if cost n < cost j then some n else some j := by
  simp only [chosen, Bool.false_eq_true, if_false, take_next, List.filter_append, List.filter_cons, decide_eq_true f, if_true, List.filter_nil,
    List.argmin_concat]
  cases List.argmin cost _ <;> rfl
theorem chosen_stays (n m : ℕ) (hm : n + m ≤ 64) (h : (chosen true M cost n).isSome) : chosen true M cost (n + m) = chosen true M cost n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have := chosen_keep M cost ⟨n + m, by omega⟩ (by rw [ih (by omega)]; exact h)
    exact this.trans (ih (by omega))
def Keeps (n : ℕ) (best : I64) (pick : Held) : Prop :=
  Option.Rel (fun (p : Usize × _) (j : Fin 64) => p.1.val = j.val ∧ Drawn p.2 (M j.val)) pick (chosen first M cost n) ∧
  if first then pick = none → best.val = 2 ^ 63 - 1 else best.val = (chosen first M cost n).elim (2 ^ 63 - 1) cost

variable {N : Fin 6 ↪ Place6} {lo t : Common.Vec 6 ℤ} {T : steer.Table} {dev : ℕ}
theorem total_lt (hd : dev ≤ 50000) (j c) : total dev N lo t j c < 2 ^ 63 - 1 :=
  (Finset.sum_le_card_nsmul _ _ (2 ^ 35) fun _ _ => (costOf_range (by omega) (by omega) _).2).trans_lt (by simp)
/-- What the search reads. -/
structure Scene (T : steer.Table) (dev : ℕ) (low : Std.Array (Std.Array I32 256#usize) 6#usize) (near : Near) (N : Fin 6 ↪ Place6)
    (lo t : Common.Vec 6 ℤ) : Prop where
  rows : LowRows T t dev
  dev : dev ≤ 50000
  small : ∀ x, |t x| ≤ 2 ^ 12
  low : LowIs low lo
  short : ∀ x, |lo x| ≤ 2 ^ 19
  near : NearIs near N

theorem better_spec (hw : Words64) {low near} (s : Scene T dev low near N lo t) (input : Std.Array Lanes 104#usize) (a : Usize) (ha : a.val + 4 ≤ 64)
    (hi : WordsAre input.val fun l => M (a.val + l)) (best pick)
    (h : Keeps first M (fun j => total dev N lo t j (ballOf (M j))) a.val best pick) :
    steer.better T low near input a first best pick ⦃ b p => Keeps first M (fun j => total dev N lo t j (ballOf (M j))) (a.val + 4) b p ⦄ := by
  generalize hc : (fun j : Fin 64 => total dev N lo t j (ballOf (M j))) = cost at h ⊢
  unfold steer.better steer.better_loop
  simp only [lift, bind_tc_ok]
  step with challenges_spec hw input.to_slice _ (by simpa using hi) as ⟨four, hf⟩
  rw [show stream.LANES = 4#usize by unfold stream.LANES; rfl]
  refine index_loop _ (fun l (y : Bool × I64 × Held) => y.1 = first ∧ Keeps first M cost (a.val + l) y.2.1 y.2.2) _ _ _ _ (by simp) ⟨rfl, h⟩ ?_ ?_
  · rintro l it it' ⟨f, b, p⟩ hl e ⟨rfl, k1, k2⟩
    have hl : l.val < 4 := hl
    dsimp only at k1 k2
    simp only [steer.better_loop.body, e, bind_tc_ok]
    refine spec_bind (Mldsa.read_spec four l hl) ?_
    rintro ⟨ct, x2⟩ e1
    refine spec_bind (Mldsa.read_spec four l hl) ?_
    rintro ⟨y1, c⟩ e2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (e1.trans e2.symm)
    have d := hf l.val hl
    rw [← e1] at d
    simp only [uncurry_apply_pair]
    let n : Fin 64 := ⟨a.val + l.val, by omega⟩
    have nx : a.val + (l.val + 1) = n.val + 1 := rfl
    have n0 : a.val + l.val = n.val := rfl
    rw [n0] at k1 k2 d
    have cs : ∀ k, |ballOf (M n) k| ≤ 1 := An.ball_small _
    step with terms_spec x2 (ballOf (M n)) d.2 as ⟨pl, hp⟩
    have adm := admissible_spec x2 _ d.2 cs pl.deref (by rw [deref_val]; exact hp)
    cases f
    · simp only [Bool.false_eq_true, if_false] at k2 ⊢
      step with adm as ⟨r, hr⟩
      split
      · rename_i c1
        have fit := hr.1 c1
        step as ⟨i, ei⟩
        step with cost_spec s.rows s.dev s.small low s.low s.short near s.near i _ cs pl.deref (by rw [deref_val]; exact hp) b as ⟨sc, g1, g2⟩
        have cn : total dev N lo t i.val (ballOf (M n)) = cost n := by rw [← hc, ei]
        have lt : cost n < 2 ^ 63 - 1 := cn ▸ total_lt s.dev _ _
        rw [cn] at g1 g2
        split
        · rename_i c2
          have c2 : sc.val < b.val := c2
          step as ⟨i1, e1'⟩
          have : chosen false M cost (n + 1) = some n := by
            rw [chosen_least M cost n fit]
            cases hq : chosen false M cost n with
            | none => rfl
            | some j => rw [hq] at k2; exact if_pos (by have := g1.1 c2; rwa [k2] at this)
          exact ⟨(_, _, _), rfl, rfl, by rw [nx, this]; exact .some ⟨e1', d⟩, by simp only [Bool.false_eq_true, if_false]; rw [nx, this]; exact g2 c2⟩
        · rename_i c2
          have c2 : ¬ cost n < b.val := fun w => c2 (g1.2 w)
          have : chosen false M cost (n + 1) = chosen false M cost n := by
            rw [chosen_least M cost n fit]
            cases hq : chosen false M cost n with
            | none => rw [hq] at k2; exact absurd (k2 ▸ lt) c2
            | some j => rw [hq] at k2; exact if_neg (by rwa [k2] at c2)
          exact (spec_ok _).2 ⟨(_, _, _), rfl, rfl, by rw [nx, this]; exact k1, by simp only [Bool.false_eq_true, if_false]; rw [nx, this]; exact k2⟩
      · rename_i c1
        have := chosen_skip false M cost n fun w => c1 (hr.2 w)
        exact (spec_ok _).2 ⟨(_, _, _), rfl, rfl, by rw [nx, this]; exact k1, by simp only [Bool.false_eq_true, if_false]; rw [nx, this]; exact k2⟩
    · simp only [if_true] at k2 ⊢
      cases p with
      | some p =>
        have := chosen_keep M cost n (by generalize chosen true M cost n = q at k1; cases k1; rfl)
        exact (spec_ok _).2 ⟨(_, _, _), rfl, rfl, by rw [nx, this]; exact k1, by simp⟩
      | none =>
        have q : chosen true M cost n = none := by generalize chosen true M cost n = q at k1; cases k1; rfl
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
        step with adm as ⟨r, hr⟩
        split
        · rename_i c1
          rw [if_pos (by have := k2 rfl; scalar_tac)]
          step as ⟨i, ei⟩
          exact ⟨(_, _, _), rfl, rfl, by rw [nx, chosen_first M cost n q (hr.1 c1)]; exact .some ⟨ei, d⟩, by simp⟩
        · rename_i c1
          have := chosen_skip true M cost n fun w => c1 (hr.2 w)
          exact (spec_ok _).2 ⟨(_, _, _), rfl, rfl, by rw [nx, this]; exact k1, by simpa using k2⟩
  · rintro it it' ⟨f, b, p⟩ e ⟨-, h⟩
    simp only [steer.better_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩

theorem search_spec (hw : Words64) {low near} (s : Scene T dev low near N lo t) (high other plain)
    (hm : ∀ a : Usize, a.val + 4 ≤ 64 → steer.moved_words plain (alloc.vec.Vec.deref high) near other a ⦃ r => WordsAre r.val fun l => M (a.val + l) ⦄) :
    steer.steer_loop0 T high low near other plain first core.num.I64.MAX none 0#usize ⦃ p =>
      Option.Rel (fun (p : Usize × _) (j : Fin 64) => p.1.val = j.val ∧ Drawn p.2 (M j.val)) p
        (chosen first M (fun j => total dev N lo t j (ballOf (M j))) 64) ⦄ := by
  unfold steer.steer_loop0
  have four : stream.LANES = 4#usize := by unfold stream.LANES; rfl
  refine loop.spec_decr_nat (fun x : Bool × I64 × Held × Usize => 64 - x.2.2.2.val) (fun x => x.1 = first ∧ x.2.2.2.val % 4 = 0 ∧ x.2.2.2.val ≤ 64 ∧
    Keeps first M (fun j => total dev N lo t j (ballOf (M j))) x.2.2.2.val x.2.1 x.2.2.1) _ _ _ ?_ ⟨rfl, rfl, by simp, ?_⟩
  · rintro ⟨f, b, p, a⟩ ⟨rfl, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [steer.steer_loop0.body, four]
    split
    · rename_i c1
      have ha : a.val + 4 ≤ 64 := by scalar_tac
      have go : (do
          let input ← steer.moved_words plain (alloc.vec.Vec.deref high) near other a
          let (best1, pick1) ← steer.better T low near input a f b p
          let from1 ← a + 4#usize
          ok (cont (f, best1, pick1, from1)) : Result (ControlFlow (Bool × I64 × Held × Usize) Held)) ⦃ r => ∃ x, r = cont x ∧ x.1 = f ∧
            x.2.2.2.val = a.val + 4 ∧ Keeps f M (fun j => total dev N lo t j (ballOf (M j))) x.2.2.2.val x.2.1 x.2.2.1 ⦄ := by
        step with hm a ha as ⟨input, hi⟩
        step with better_spec f M hw s input a ha hi b p h3 as ⟨b', p', hk⟩
        step as ⟨a', ea⟩
        exact ⟨_, rfl, rfl, ea, by rw [ea]; exact hk⟩
      cases f
      · refine spec_mono go ?_
        rintro _ ⟨x, rfl, g1, g2, g3⟩
        exact ⟨⟨g1, by omega, by omega, g3⟩, by omega⟩
      · cases p with
        | some p =>
          refine (spec_ok _).2 ?_
          have := chosen_stays M (fun j => total dev N lo t j (ballOf (M j))) a.val (64 - a.val) (by omega)
            (by have := h3.1; generalize chosen true M _ a.val = q at this; cases this; rfl)
          rw [show a.val + (64 - a.val) = 64 by omega] at this
          rw [this]; exact h3.1
        | none =>
          refine spec_mono go ?_
          rintro _ ⟨x, rfl, g1, g2, g3⟩
          exact ⟨⟨g1, by omega, by omega, g3⟩, by omega⟩
    · rename_i c1
      have : a.val = 64 := by scalar_tac
      rw [this] at h3
      exact (spec_ok _).2 h3.1
  · have : ∀ c, chosen first M c 0 = none := fun c => by cases first <;> rfl
    refine ⟨by rw [show (0#usize).val = 0 from rfl, this]; exact .none, ?_⟩
    rw [show (0#usize).val = 0 from rfl, this]
    cases first <;> simp [I64.rMax]

theorem last_spec {hi : Common.Vec 6 (ZMod 16)} (high : alloc.vec.Vec (Std.Array U32 256#usize)) (hh : HighIs high.val hi) (near : Near) (hN : NearIs near N)
    (other) (ho : OtherIs other hi lo N) (c : Usize) :
    steer.steer_loop1 ⟨0#usize, 6#usize⟩ high near other c ⦃ r => HighIs r.val fun i => hi i + (moveOf N lo c.val i : ZMod 16) ⦄ := by
  unfold steer.steer_loop1
  refine index_loop _ (fun n (v : alloc.vec.Vec (Std.Array U32 256#usize)) => HighIs v.val fun i => hi i + (moveTo N lo c.val n i : ZMod 16)) _ _ _ _ (by simp)
    (by simpa [moveTo] using hh) ?_ ?_
  · rintro n it it' v hn e ⟨h1, h2⟩
    have hn : n.val < 6 := hn
    obtain ⟨a1, a2⟩ := hN ⟨n.val, hn⟩
    dsimp only at a1 a2
    have bx := (N ⟨n.val, hn⟩).2
    simp only [steer.steer_loop1.body, e, bind_tc_ok, lift]
    step with bit_spec c n hn as ⟨i1, b1⟩
    split
    · rename_i c2
      have tb := b1.1 c2
      step with Mldsa.read_spec other n hn as ⟨o, eo⟩
      refine spec_bind (Mldsa.read_spec near n hn) ?_
      rintro ⟨x1, k, x3⟩ e1
      rw [← e1] at a1
      dsimp only [uncurry_apply_pair] at a1 ⊢
      step as ⟨a, back, ea, eb⟩
      refine spec_bind (Mldsa.read_spec near n hn) ?_
      rintro ⟨y1, y2, i⟩ e2
      rw [← e2] at a2
      dsimp only [uncurry_apply_pair] at a2 ⊢
      step as ⟨a', ea'⟩
      refine ⟨_, rfl, by simp [eb, h1], fun x => ?_⟩
      have kl : k.val < v.val.length := by omega
      rw [eb, alloc.vec.Vec.set_val_eq]
      by_cases ex : x = N ⟨n.val, hn⟩
      · subst ex
        dsimp only
        rw [← a1, ← a2, getElem!_pos _ k.val (by simpa using kl), List.getElem_set_self, ea', Mldsa.set_get _ _ _ _ (by simp; omega), if_pos rfl, eo,
          ho ⟨n.val, hn⟩, moveTo_new c.val ⟨n.val, hn⟩ tb]
        split_ifs <;> simp
      · dsimp only
        rw [moveTo_other c.val ⟨n.val, hn⟩ _ fun h => ex h.1.symm, ← h2 x]
        have xl := x.2
        by_cases ek : x.val / 256 = k.val
        · rw [ek, getElem!_pos _ k.val (by simpa using kl), List.getElem_set_self, ea', Mldsa.set_get _ _ _ _ (by simp; omega),
            if_neg fun h => ex (Fin.ext (by omega)), ea, getElem!_pos v.val k.val kl]
        · rw [getElem!_pos (v.val.set k.val a') _ (by simp; omega), List.getElem_set_ne (Ne.symm ek), getElem!_pos v.val _ (by omega)]
    · rename_i c2
      exact (spec_ok _).2 ⟨_, rfl, h1, fun x => by dsimp only; rw [moveTo_other c.val ⟨n.val, hn⟩ _ fun h => c2 (b1.2 h.2)]; exact h2 x⟩
  · intro it it' v e h
    simp only [steer.steer_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa only [show (6#usize).val = 6 from rfl, moveTo_six] using h⟩

end Ch

end Refine.Pingo
