import Refine.MoulinHelped.Core.Proof.Pick.Least
import Refine.MoulinHelped.Core.Proof.Pick.Moved
open Common Refine.Moulin.Steer Moulin.Proof
/-! # Scores and ranks -/
namespace Refine.Helped.Steer
open Rust moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP Shared.Games Finset moulin_core
variable {t : pick.OffsetTable} {A : Mat}

def Scored (A : Mat) (P : Digits) (k : ℕ) (x : U32) : Prop := ∀ h : k < 8192, x.val = scores A P ⟨k, h⟩
theorem add_scores_spec (ht : TableIs t A) (w : Slice U16) {P : Digits} (hw : Phased w.val P) (second : Usize)
    (h2 : second.val < 16) (s : alloc.vec.Vec U32) (hs : Filled (Scored A P) (512 * second.val) s.val) {shift : I32} (hf : shift.val = -390) :
    t.add_scores w second shift s ⦃ r => Filled (Scored A P) (512 * (second.val + 1)) r.val ⦄ := by
  unfold pick.OffsetTable.add_scores pick.OffsetTable.add_scores_loop
  refine spec_bind (added_spec ht w hw 1#usize second 1 rfl (by simp) (by omega)) fun base hb => ?_
  simp only [secret.Secret.new, bind_tc_ok]
  refine push_loop _ 512#usize (512 * second.val) _ _ hs ?_ ?_
  · intro i it it' v hi e hl
    have hi' : i.val < 512 := hi
    unfold pick.OffsetTable.add_scores_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (total_spec ht base.deref ((deref_val base).symm ▸ hb) i hi' hf) fun x hx => ?_
    step as ⟨v', hv⟩
    refine ⟨_, _, rfl, hv, fun h => ?_⟩
    rw [hx, scores, moved, add_right_comm]
    dsimp only
    rw [show (512 * second.val + i.val) / 512 = second.val by omega, show ((512 * second.val + i.val : ℕ) : ZMod 512) = i.val by
      rw [ZMod.natCast_eq_natCast_iff']; omega]
  · intro it v e
    unfold pick.OffsetTable.add_scores_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]; rfl
/-- The score of each offset. -/
theorem scores_spec (ht : TableIs t A) (w : Slice U16) {P : Digits} (hw : Phased w.val P) {near : I32} (hn : near.val = 122) :
    pick.scores t near w ⦃ r => Filled (Scored A P) 8192 r.val ⦄ := by
  unfold pick.scores pick.scores_loop
  have l : w.len = 1536#usize := UScalar.eq_of_val_eq hw.1
  simp only [OFFSETS_eq, LEN_K_eq, HALF_eq, l, massert, if_true, Std.lift, bind_tc_ok]
  have e : (UScalar.hcast .I32 512#u16).val = 512 := rfl
  step as ⟨shift, hf⟩
  rw [hn, e] at hf
  step as ⟨n, hn⟩
  refine span_all _ 16 (fun i (s : alloc.vec.Vec U32) => Filled (Scored A P) (512 * i) s.val) _ _ _ hn (by simp)
    (filled_nil _) ?_ ?_
  · intro i it it' s hi e h
    unfold pick.scores_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact spec_bind (add_scores_spec ht w hw i hi s h hf) fun s' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
  · intro it s e h
    unfold pick.scores_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem next_rank_spec (s : Slice U32) {P : Digits} (hs : Filled (Scored A P) 8192 s.val) (fl : U64) {j : ℕ}
    (hj : j < 8192) (hf : fl.val = floor (scores A P) j) :
    pick.next_rank s fl ⦃ r => r.val = rank (scores A P) (nth (scores A P) j) ⦄ := by
  unfold pick.next_rank pick.next_rank_loop
  refine span_all _ 8192 (fun i (x : U64) => (x.val = 2 ^ 64 - 1 ∨ ∃ k, fl.val ≤ rank (scores A P) k ∧ x.val = rank (scores A P) k) ∧
    ∀ k : Fin 8192, k.val < i → fl.val ≤ rank (scores A P) k → x.val ≤ rank (scores A P) k) _ _ _ (by simpa using hs.1)
    (by simp) ⟨.inl rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    unfold pick.next_rank_loop.body
    dsimp only; rw [e, OFFSETS_eq]; simp only [bind_tc_ok]
    refine spec_bind (slice_get s i (hs.1 ▸ hi)) fun y hy => ?_
    have ey : y.val = scores A P ⟨i, hi⟩ := hy ▸ hs.2 i hi hi
    have b := rank_lt A P ⟨i, hi⟩
    simp only [Std.lift, bind_tc_ok]
    have c1 : (UScalar.cast .U64 y).val = y.val := by scalar_tac
    have c2 : (UScalar.cast .U64 8192#usize).val = 8192 := by scalar_tac
    have c3 : (UScalar.cast .U64 i).val = i.val := by scalar_tac
    have eb : rank (scores A P) ⟨i, hi⟩ = y.val * 8192 + i.val := by rw [ey]; rfl
    step as ⟨a, ha⟩
    step as ⟨r, hr⟩
    have er : r.val = rank (scores A P) ⟨i, hi⟩ := by rw [hr, ha, c1, c2, c3, eb]
    have old (k : Fin 8192) (hk : k.val < i.val + 1) : k.val < i.val ∨ k = ⟨i, hi⟩ :=
      (Nat.lt_succ_iff_lt_or_eq.1 hk).imp_right Fin.ext
    split <;> rename_i c <;> simp only [UScalar.le_equiv] at c
    · split <;> rename_i d <;> simp only [UScalar.lt_equiv] at d <;> refine (spec_ok _).2 ⟨_, rfl, ?_, fun k hk hf => ?_⟩
      · exact .inr ⟨_, er ▸ c, er⟩
      · obtain o | rfl := old k hk
        · exact d.le.trans (h2 k o hf)
        · exact er.le
      · exact h1
      · obtain o | rfl := old k hk
        · exact h2 k o hf
        · omega
    · refine (spec_ok _).2 ⟨_, rfl, h1, fun k hk hf => ?_⟩
      obtain o | rfl := old k hk
      · exact h2 k o hf
      · omega
  · rintro it x e ⟨h1, h2⟩
    unfold pick.next_rank_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, next_eq _ hj (fun k => (rank_lt A P k).trans (by norm_num)) (hf ▸ h1)
      fun k => hf ▸ h2 k k.isLt⟩

theorem buckets_spec (w : Slice U16) {P : Digits} (hw : Below (2 ^ 14) w.val P) :
    pick.buckets w ⦃ r => Below 16 r.val (bucket P) ⦄ := by
  have hw := phased_of_below hw
  unfold pick.buckets pick.buckets_loop
  simp only [LEN_K_eq, bind_tc_ok]
  refine spec_mono (push_loop _ 1536#usize 0 (fun k (x : U8) => ∀ h : k < 6 * 256, x.val = (bucket P ⟨k, h⟩).val) _
    (filled_nil _) ?_ ?_) fun r hr => (map_ofFn _ _ _).2 ⟨hr.1, fun m => hr.2 m m.isLt m.isLt⟩
  · intro m it it' v hm e hl
    have hm' : m.val < 1536 := hm
    unfold pick.buckets_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (slice_get w m (hw.1 ▸ hm')) fun x hx => spec_bind (bucket_spec x) fun y hy => ?_
    step as ⟨v', hv⟩
    refine ⟨_, _, rfl, hv, fun h => ?_⟩
    simp only [Nat.zero_add] at h ⊢
    rw [← bucket_val P ⟨m, h⟩ x.val (hx ▸ hw.at ⟨m, h⟩), hy]
    omega
  · intro it v e
    unfold pick.buckets_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]; rfl
theorem widened_spec (w : Slice U8) {n : ℕ} {x : Fin n → ZMod 16} (hw : Below 16 w.val x) :
    pick.widened w ⦃ r => IntsAre r.val fun m => ((x m).val : ℤ) ⦄ := by
  have hw := (map_ofFn (fun x : U8 => x.val) _ _).1 hw
  unfold pick.widened pick.widened_loop
  refine spec_mono (push_loop _ w.len 0 (fun k (y : I64) => y.val = (w.val[k]!).val) _ (filled_nil _) ?_ ?_) fun r hr => ?_
  · intro m it it' v hm e hl
    unfold pick.widened_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    refine spec_bind (slice_get w m hm) fun x hx => ?_
    simp only [Std.lift, bind_tc_ok]
    have := w.property
    step as ⟨v', hv⟩
    refine ⟨_, _, rfl, hv, ?_⟩
    rw [Nat.zero_add, ← hx]
    simpa only [Std.lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)
  · intro it v e
    unfold pick.widened_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]; rfl
  · have l : 0 + w.len.val = n := (Nat.zero_add _).trans hw.1
    rw [l] at hr
    exact (map_ofFn _ _ _).2 ⟨hr.1, fun m => by rw [hr.2 m m.isLt, ← hw.2 m]⟩
end Refine.Helped.Steer
