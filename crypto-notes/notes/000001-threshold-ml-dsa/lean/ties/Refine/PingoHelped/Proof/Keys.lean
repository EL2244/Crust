import Refine.PingoHelped.Proof.Keys.Relay
import Refine.PingoHelped.Proof.Keys.Begin
import Refine.PingoHelped.Proof.Keys.Compare
import Refine.PingoHelped.Proof.Keys.Commit
import Refine.PingoHelped.Proof.Keys.Certify
/-! # Key generation -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (Crypto Obeys xor enrolled didOf context tagOf Reading Doing formed)
open pingo (Keys)
open ControlFlow
namespace Kg
open Refine.Pingo Refine.Pingo.Kg
variable {k : keygen.KeyGen} {s : Run}
theorem reply_runs [Keys] {C : Crypto} (hC : Obeys C) (hw : Words64) (h : Stands k s) (ho : s.k.x.line ∈ online) (x : Slice U8) : Runs (keygen.KeyGen.reply k x) (s.reply C (bytes x.val)).run (Res fun
    | .Send k' out, (.inl y, _) => Stands k' y.1 ∧ bytes out.val = y.2
    | .Certify record stored sig, (.inr y, _) => (bytes record.val, bytes stored.val.val, bytes sig.val) = y
    | _, _ => False) := by
  obtain ⟨r1, r2, r3⟩ := h.round
  have := hw.max
  have send (p : P (Run × Bytes)) (c : Result (core.result.Result (alloc.vec.Vec U8) Abort × keygen.KeyGen)) (hr : s.round < 4)
      (hp : Runs c (p (bytes x.val)).run fun r y => Res (fun o y => bytes o.val = y.1.2 ∧ r.2.round = k.round ∧
        ∀ i : U8, i.val = s.round + 1 → Stands { r.2 with round := i } { y.1.1 with round := s.round + 1 }) r.1 y) :
      Runs (do
        let (r, self1) ← c
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => do
          let i ← self1.round + 1#u8
          ok (core.result.Result.Ok (keygen.Next.Send { self1 with round := i } val))
        | .Break residual => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual keygen.Next (core.convert.FromSame Abort) residual)
      (((fun y => Sum.inl ({ y.1 with round := s.round + 1 }, y.2)) <$> p : P (Run × Bytes ⊕ Bytes × Bytes × Bytes)) (bytes x.val)).run (Res fun
        | .Send k' out, (.inl y, _) => Stands k' y.1 ∧ bytes out.val = y.2
        | .Certify record stored sig, (.inr y, _) => (bytes record.val, bytes stored.val.val, bytes sig.val) = y
        | _, _ => False) := by
    rw [run_map]
    refine Runs.map hp ?_
    rintro ⟨o | e, k'⟩ (e' | y) - q
    · exact q.elim
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      obtain ⟨q1, q2, q3⟩ := q
      dsimp only at q2
      step as ⟨i, hi⟩
      exact ⟨q3 i (by rw [hi, q2, r1]), q1⟩
    · cases (show e = e' from q); simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 rfl
    · exact q.elim
  unfold keygen.KeyGen.reply Run.reply
  split
  · rename_i c
    have c : s.round = 1 := by rw [← r1, c]; rfl
    rw [if_pos (by omega), if_pos c]
    refine send _ _ (by omega) ((compare_runs hC hw h.toFixed h.own x).mono ?_)
    rintro ⟨o | e, k'⟩ (e' | y) - q <;> first | exact q | skip
    obtain ⟨q1, f, v, z, a, g, rfl, lv, e⟩ := q
    have t := h.tossed
    rw [if_pos (by omega)] at t
    rw [e] at f
    exact ⟨q1, rfl, fun i hi => e ▸ ⟨⟨f.setup, f.i, f.lasting, f.held, f.seeds⟩, h.sent, h.own, ⟨hi, by simp, by simp [c]⟩,
      fun _ => ⟨rfl, by simpa [c] using lv, rfl⟩, by rw [if_pos (by simp [c])]; exact t⟩⟩
  · rename_i c
    have c : s.round = 2 := by rw [← r1, c]; rfl
    rw [if_pos (by omega), if_neg (by omega), if_pos c]
    refine send _ _ (by omega) ((commit_runs hw h ho c x).mono ?_)
    rintro ⟨o | e, k'⟩ (e' | y) - q <;> first | exact q | skip
    obtain ⟨q1, a, b, z, d, w, rfl, e⟩ := q
    exact ⟨q1, rfl, fun i hi => e ▸ ⟨⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩, h.sent, rfl, ⟨hi, by simp, by simp [c]⟩,
      fun _ => by simpa [c] using h.listed c.ge, by rw [if_neg (by simp [c])]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩⟩
  · rename_i c
    have c : s.round = 3 := by rw [← r1, c]; rfl
    have t := h.tossed
    rw [if_neg (by omega)] at t
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    refine send _ _ (by omega) ((open_runs h.toFixed h.own t.1 x).mono ?_)
    rintro ⟨o | e, k'⟩ (e' | y) - q <;> first | exact q | skip
    obtain ⟨q1, v, rfl, e, lv⟩ := q
    exact ⟨q1, rfl, fun i hi => e ▸ ⟨⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩, h.sent, h.own, ⟨hi, by simp, by simp [c]⟩,
      fun _ => ⟨rfl, by simpa [c] using lv, (h.listed (by omega)).2.2⟩, by rw [if_neg (by simp [c])]; exact t⟩⟩
  · rename_i c1 c2 c3
    have c : s.round = 4 := by
      have u (n : U8) (e : k.round.val = n.val) : k.round = n := UScalar.eq_equiv .. |>.2 e
      by_contra g
      rcases (by omega : s.round = 1 ∨ s.round = 2 ∨ s.round = 3) with e | e | e
      exacts [c1 (u _ (r1.trans e)), c2 (u _ (r1.trans e)), c3 (u _ (r1.trans e))]
    have t := h.tossed
    rw [if_neg (by omega)] at t
    rw [if_neg (by omega), run_map]
    refine Runs.map (certify_runs hC hw h.toFixed (by simpa [c] using h.listed (by omega)) t.2 x) ?_
    rintro (⟨kid, rec, sig⟩ | e) (e' | y) - q
    · exact q.elim
    · obtain ⟨q1, q2, q3, q4⟩ := q
      obtain ⟨-, -, l3, l4⟩ := h.toFixed.lens
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Refine.Pingo.Nm.full_index, Refine.Pingo.Mem.space_eq]
      dsimp only at q1 q2 q3 q4
      step with tag_spec kid k.i k.seeds.val.deref as ⟨tg, ht⟩
      step as ⟨a, _⟩
      step as ⟨b, _⟩
      step as ⟨c, _⟩
      step with number_spec k.i as ⟨w, ew⟩
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 h1 => ?_
      refine spec_bind (extend_spec _ _ (by simp [h1, q3]; omega)) fun o2 h2 => ?_
      refine spec_bind (extend_spec _ _ (by simp [h2, h1, q3, l3]; omega)) fun o3 h3 => ?_
      refine spec_bind (extend_spec _ _ (by simp [h3, h2, h1, q3, l3]; omega)) fun o4 h4 => (spec_ok _).2 ?_
      refine Prod.ext q1 (Prod.ext ?_ q2)
      rw [deref_val, h.seeds.1, h.i.1] at ht
      rw [q4, ← q1, ← ht, ← h.seeds.1, ← h.i.1, ← ew]
      simp [h4, h3, h2, h1]
    · cases (show e = e' from q); simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 rfl
    · exact q.elim
theorem stands_eq : Stands = IsRun := by
  funext k s
  refine propext ⟨fun h => ⟨⟨h.setup.1.plan.1, h.setup.1.plan.2, h.setup.1.n.1, h.i⟩, ⟨h.setup.1.did, h.setup.1.keys.1, h.setup.1.keys.2, h.lasting.1,
    h.lasting.2, h.own⟩, h.setup.2, ⟨h.held.1, h.held.2, h.seeds⟩, h.sent, h.round, h.listed, h.tossed⟩, fun h => ?_⟩
  obtain ⟨⟨p1, p2, p3, p4⟩, ⟨n1, n2, n3, n4, n5, n6⟩, d, ⟨s1, s2, s3⟩, a, b, c, e⟩ := h
  exact ⟨⟨⟨⟨⟨p1, p2⟩, ⟨p3, p2.small.row.2.2.1⟩, n1, n2, n3⟩, d⟩, p4, ⟨n4, n5⟩, ⟨s1, s2⟩, s3⟩, a, n6, b, c, e⟩
theorem generates : Generates := fun _ hC hw => stands_eq ▸ ⟨start_runs hC hw, fun _ _ x h ho => reply_runs hC hw h ho x⟩

end Kg

end Refine.PingoHelped
