import Refine.SeedEngine.Statement.RunCalls
import Refine.SeedEngine.Proof.Full.Firm
import Refine.SeedEngine.Proof.Full.Lists
import Refine.SeedEngine.Proof.Full.Later
import Refine.SeedEngine.Proof.Full.Dots
/-! # The calls of sections 2 and 10 -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}

theorem named_exists {f : Form} (hx : Named c f) (k : ℕ) (hk : 0 < k)
    (hc : (f.products.val.length + k) * ((head c f).count.val + 1) < 2 ^ 31) : Exists c f := by
  have := Nat.le_mul_of_pos_right (f.products.val.length + k) (show 0 < (head c f).count.val + 1 by omega)
  exact ⟨hx.2.1, fun w hw => (hx.2.2 w (Build.reads_none hx.1 ▸ hw)).1.1, by omega⟩
theorem plain_head (h : Firm c n) {f : Form} (hf : Exists c f) : FormRing (head c f).ring := (head_facts h hf).1.served.form
theorem open_eq (W : Words64) (h : Firm c n) {f : Form} (hf : Exists c f) (h0 : f.star = none) (U : U32) (t : Usize) (hc : t.val + 1 < 2 ^ 32) :
    Program.open c f U t = ok («open» f U t c) := by
  unfold Program.open
  simp only [Build.Code.Forms.ruled_eq rule_open_rows, bind_tc_ok,
    opened_eq W h hf (plain_head h hf) h0 (.inr fun _ => spans_plain h.plain _) U t 1 hc, unc, «open»]

theorem firstCalls_holds : FirstCalls := by
  refine fun W c => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    rename_i may <;> obtain ⟨n, h, o, m⟩ := may.firm <;> simp only [Call.cost, Build.Call.cost, Call.Ok] at o m
  · exact Build.Code.turnTo_eq o
  · exact Build.Code.output_eq o.1.1
  · exact source_eq W h _ o _ (by omega)
  · exact paired_eq W h _ (by omega)
  · exact given_eq h o.form ..
  · exact ofSet_eq W h ..
  · exact givenPublic_eq h ..
  · exact xor_eq h o.1.1.1 o.2.1.1
  · exact not_eq h o.1.1
  · exact withPublic_eq h o.1.1.1 o.2 _
  · exact withPublic_eq h o.1.1.1 o.2 _
  · exact concat_eq W h _ (fun x hx => ⟨(o x hx).1.1.1, (o x hx).2⟩) (by omega)
  · exact input_eq W h _ o.wire _ _ (by omega)
  · have x := named_exists o 2 (by omega) (by omega)
    exact keep_eq W h x (plain_head h x) o.1 (fun _ => spans_plain h.plain _) _ _ (by omega)
  · exact open_eq W h (named_exists o 2 (by omega) (by omega)) o.1 _ _ (by omega)
  · exact loose_eq W h o.wire _ _ _ _ (by omega)
  · exact sum_eq h ..
  · exact cut_eq W h _ _ _ _ (by omega)
  · exact claim_eq W h (named_exists o 1 (by omega) (by omega))
  · exact tie_eq h o.1.1
  · exact factors_eq h ..
  · exact numbers_eq h _ _ _ (fun b hb => (o.1 b hb).1.1) o.2 (by omega)
  · exact sourceInAll_eq W h _ (by omega)
  · exact sumOf_eq h _ _ o.1 fun x hx => (o.2 x hx).1.1
  · exact zeros_eq h _
  · exact note_eq h ..

theorem laterCalls_holds : LaterCalls := by
  refine fun W c => ⟨rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    rename_i may <;> obtain ⟨n, h, o, m⟩ := may.firm <;> simp only [Call.cost, Build.Call.cost, Call.Ok] at o m
  · exact picks_eq h ..
  · exact pick_eq h _ _ (fun x hx => (o.1 x hx).1.1) o.2.1
  · have x := named_exists o 2 (by omega) (by omega)
    exact keepIn_eq W h x (plain_head h x) o.1 (fun _ => spans_plain h.plain _) _ _ _ (by omega)
  · exact openParts_eq W h _ _ _ o.1 (fun x hx => (o.2 x hx).1.1) (by omega)
  · exact tieParts_eq h _ fun x hx => (o x hx).1.1
  · exact keepDot_eq W h _ _ _ ⟨o.1.1.1, o.2.1.1⟩ (by omega)
  · refine openDot_eq W h _ _ _ _ (fun w hw => ?_) (by omega)
    simp only [List.mem_cons, Option.mem_toList] at hw
    rcases hw with rfl | rfl | hw
    exacts [o.1.1.1.1, o.1.2.1.1, (o.2 w hw).1.1]

end Refine.SeedEngine.Batch.Full.Code
