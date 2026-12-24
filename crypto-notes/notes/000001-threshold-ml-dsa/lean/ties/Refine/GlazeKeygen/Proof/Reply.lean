import Refine.GlazeKeygen.Proof.Commit
import Refine.GlazeKeygen.Proof.Certify
/-! # start and reply -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (run_bind run_take run_orElse run_need run_pure run_done run_ends run_map branch_ok branch_err residual_err)
open Refine.Pingo.Sto (cell cell_set vget vmut sget aget grid_spec)
open Refine.Pingo.Kg (cut_slice same_list hashed_length digest64_spec finish_spec)
open Refine.Pingo.Nm (full_index)
open ControlFlow

/-- The result of reply. -/
def Replied : run.Next → Run × Bytes ⊕ Bytes × Bytes × Bytes → Prop
  | .Send x' out, .inl y => Stands x' y.1 ∧ bytes out.val = y.2
  | .Certify record stored sig, .inr y => bytes record.val = y.1 ∧ bytes stored.val.val = y.2.1 ∧ bytes sig.val = y.2.2
  | _, _ => False
set_option maxRecDepth 40000 in
theorem reply_does [pingo.Keys] {C} (hC : Obeys C) (hw : Words64) {x r} (h : Stands x r) (msg : Slice U8) {W} {I : Workers W} {w} (hI : Returns I w) :
    Does (run.KeyGen.reply I x msg w) (r.reply C) (bytes msg.val) Replied := by
  obtain ⟨r1, r2, r3⟩ := h.round
  have send (p : P (Run × Bytes)) (c : Result (core.result.Result (Vec U8) Abort × run.KeyGen)) (hr : r.round < 4)
      (hp : Runs c (p (bytes msg.val)).run (Stepped x r)) :
      Does (do
        let (y, self1) ← c
        let cf ← core.result.Result.Insts.CoreOpsTry.branch y
        match cf with
        | .Continue val => do
          let i ← self1.round + 1#u8
          ok (core.result.Result.Ok (run.Next.Send { self1 with round := i } val))
        | .Break residual => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual run.Next (core.convert.FromSame Abort) residual)
      ((fun y => Sum.inl ({ y.1 with round := r.round + 1 }, y.2)) <$> p : P (Run × Bytes ⊕ Bytes × Bytes × Bytes)) (bytes msg.val) Replied := by
    rw [Does, run_map]
    refine Runs.map hp ?_
    rintro ⟨o, k⟩ (e | y) - g
    · obtain rfl : o = .Err e := g
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 rfl
    · obtain ⟨out, (rfl : o = _), g1, (g2 : k.round = _), g3⟩ := g
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨i, hi⟩
      exact ⟨g3 i (by rw [hi, g2, r1]), g1⟩
  unfold run.KeyGen.reply Run.reply
  split
  · rename_i e
    have e : r.round = 1 := by rw [← r1, e]; rfl
    rw [if_pos (by omega), if_pos e]
    exact send _ _ (by omega) (compare_runs hw hC h e msg)
  · rename_i e
    have e : r.round = 2 := by rw [← r1, e]; rfl
    rw [if_pos (by omega), if_neg (by omega), if_pos e]
    exact send _ _ (by omega) (commit_runs hw h e msg hI)
  · rename_i e
    have e : r.round = 3 := by rw [← r1, e]; rfl
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    exact send _ _ (by omega) (open_runs hw h e msg)
  · rename_i n1 n2 n3
    have ne (k : U8) (n : x.round = k → False) : r.round ≠ k.val := fun e => n (UScalar.eq_of_val_eq (r1.trans e))
    have e : r.round = 4 := by
      have a : r.round ≠ 1 := ne _ n1
      have b : r.round ≠ 2 := ne _ n2
      have c : r.round ≠ 3 := ne _ n3
      omega
    rw [if_neg (by omega), Does, run_map]
    have := certify_does hw hC h e msg
    rw [Does] at this
    generalize (r.certify C (bytes msg.val)).run = z at this ⊢
    rcases z with _ | e | y
    · exact this
    · exact spec_mono this fun o g => by rcases o with _ | _ <;> exact g
    · refine spec_mono this ?_
      rintro (o | e) g
      · obtain ⟨a, b, c, rfl, g⟩ := g; exact g
      · exact g
theorem generates : Generates := fun C hC hw => ⟨Stands, fun seed i desc count fresh => start_does hw hC seed i desc count fresh,
  fun _ _ msg _ _ _ h hI => Runs.mono (reply_does hC hw h msg hI) fun a y _ g => by
    rcases a with (⟨_, _⟩ | ⟨_, _, _⟩) | _ <;> rcases y with _ | ⟨_ | _, _⟩ <;> exact g⟩

end Refine.GlazeKeygen
