import Refine.SeedEngineFirm.Proof.Builder.CodeFinish
import Refine.SeedEngineFirm.Proof.Builder.Growing
import Refine.SeedEngine.Proof.Full.Rules.Defs
import Refine.SeedEngine.Proof.Program.Seconds
/-! # The calls and finish on firm programs -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word set ruled vec snoc Makes most card need wire head told bare one addNode addShown addStep addLine Panel Starred Binary upto
  word_val word_eq vec_eq vec_val snoc_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq last_eq len_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq need_eq need_true need_need
  need_congr ext' ext'' nodeAt idxMut_last mem_at Forms.bind_eq)
open Full (Mode Firm FormRing WireRing room lone)
variable {c d : Program} {n m : ℕ}

open Full.Code (Exists)

/-- What the code asks of a program that calls have built. -/
structure Facts (c : Program) (n : ℕ) : Prop where
  firm : Firm c n
  small : n < 2 ^ 31
  hides : c.hides = false
  span : 0 < span c.plan
  ruled : Full.Ruled c
  batch : c.refused = false → c.plan.run = false → tallies c.plan = []
theorem Facts.steps (h : Facts c n) (x : c.refused = false) : ∀ s ∈ c.plan.steps.val,
    WireRing s.ring ∧ ∀ k ∈ s.packed, k.val < c.plan.terms.slots.val := fun s hs => by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨a, b, -⟩ := (h.ruled x).1.steps p hp
  have e : step c.plan p = c.plan.steps.val[p] := getElem!_pos c.plan.steps.val p hp
  have r := (h.firm.steps _ hs).1
  have := h.small
  obtain ⟨w, hw⟩ : ∃ w, ∀ k, (step c.plan p).ring = .L k → k = w := by
    cases (step c.plan p).ring <;> first | exact ⟨_, fun _ y => (Ring.L.inj y).symm⟩ | exact ⟨0#usize, nofun⟩
  have y := b (vec (List.replicate n (vec []))) w (by rw [vec_val (by simp; omega), List.length_replicate, e]; exact r) hw
  refine ⟨e ▸ a, fun k hk => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, y1, -, -, -, -, -, -, -, -, y2, -⟩ := y
  exact (y2 k (e ▸ hk)).1 ▸ y1
theorem Facts.ready (h : Facts c n) (x : c.refused = false) (y : c.plan.run = false) : Ready c ∧ c.plan.link = none := by
  obtain ⟨-, r, u⟩ := h.ruled x
  refine ⟨⟨h.steps x, fun z hz => ⟨(r.numbers z hz).1, fun k a e => ?_⟩, h.span, h.batch x y⟩, u.none.2⟩
  have := (r.numbers z hz).2.2.2.2
  rw [e] at this
  exact this.1
theorem has_lt {w : ℕ} (h : Has c w) : w < c.plan.nodes.val.length := h.1.1.1.1
theorem named_exists (h : Firm c n) {f : Form} (hx : Named c f) (k : ℕ) (hk : 0 < k)
    (hc : (f.products.val.length + k) * ((head c f).count.val + 1) < 2 ^ 31) : Exists c f ∧ FormRing (head c f).ring := by
  have := Nat.le_mul_of_pos_right (f.products.val.length + k) (show 0 < (head c f).count.val + 1 by omega)
  exact ⟨⟨hx.1, fun w hw => has_lt (hx.2 w hw), by omega⟩, h.form (hx.2 _ (Build.mem_reads (mem_at (List.length_pos_iff.2 hx.1)))).held⟩

variable (G : ∀ c n, Built c n → Facts c n)
include G
theorem may_firm {x : Call} (h : May c x) : ∃ n, Facts c n ∧ x.Ok c ∧ n + x.cost c < 2 ^ 31 := let ⟨n, b, y⟩ := h; ⟨n, G c n b, y⟩
open Full.Code in
theorem firstCalls_of : FirstCalls := by
  refine fun W c => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    rename_i may <;> obtain ⟨n, ⟨h, -⟩, o, m⟩ := may_firm G may <;> simp only [Call.cost, Full.Call.cost, Build.Call.cost, Call.Ok] at o m
  · exact Build.Code.turnTo_eq o
  · exact Build.Code.output_eq (has_lt o)
  · exact source_any W h _ o.form _ (by omega)
  · exact paired_eq W h _ (by omega)
  · exact given_eq h o.form ..
  · exact ofSet_eq W h ..
  · exact givenPublic_eq h ..
  · exact xor_eq h (has_lt o.1) (has_lt o.2)
  · exact not_eq h (has_lt o)
  · exact withPublic_eq h (has_lt o.1) o.2 _
  · exact withPublic_eq h (has_lt o.1) o.2 _
  · exact concat_eq W h _ (fun x hx => ⟨has_lt (o x hx).1, (o x hx).2⟩) (by omega)
  · exact input_eq W h _ o.form.wire _ _ (by omega)
  · have x := Code.named_exists h o 2 (by omega) (by omega)
    exact (keep_any W h x.1 x.2 _ _ (by omega)).trans (congrArg ok (starred_eq h.mode ..).symm)
  · have x := Code.named_exists h o 2 (by omega) (by omega)
    exact Code.open_eq W rfl h x.1 x.2 _ _ (by omega)
  · exact loose_eq W h o.form.wire _ _ _ _ (by omega)
  · exact sum_eq h ..
  · exact cut_eq W h _ _ _ _ (by omega)
  · exact claim_eq W h (Code.named_exists h o 1 (by omega) (by omega)).1
  · exact tie_eq h (has_lt o)
  · exact factors_eq h ..
  · exact numbers_eq h _ _ _ (fun b hb => has_lt (o.1 b hb)) o.2 (by omega)
  · exact sourceInAll_eq W h _ (by omega)
  · exact sumOf_eq h _ _ o.1 fun x hx => has_lt (o.2 x hx)
  · exact zeros_eq h _
  · exact note_eq h ..
  · exact Build.Code.checkRing_eq ..
  · exact low_eq h (has_lt o)
  · have x := Code.named_exists h o.1 2 (by omega) (by omega)
    exact Code.keepUnder_eq W rfl h x.1 x.2 _ _ _ (has_lt o.2) (by omega)
open Full.Code in
theorem laterCalls_of : LaterCalls := by
  refine fun W c => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rename_i may <;> obtain ⟨n, g, o, m⟩ := may_firm G may <;>
    have h := g.firm <;> simp only [Call.cost, Full.Call.cost, Build.Call.cost, Call.Ok, Call.adds, Full.Call.Ok] at o m
  · exact picks_eq h ..
  · exact pick_eq h _ _ (fun x hx => has_lt (o.1 x hx)) o.2.1
  · have x := Code.named_exists h o.1 2 (by omega) (by omega)
    exact (keepIn_any W h x.1 x.2 _ _ _ (by omega)).trans (congrArg ok (starred_eq h.mode ..).symm)
  · exact openParts_any W h _ _ _ o.1 (fun x hx => has_lt (o.2 x hx)) (h.form (o.2 _ (Build.Code.mem_at (List.length_pos_iff.2 o.1))).held) (by omega)
  · exact tieParts_eq h _ fun x hx => has_lt (o x hx)
  · exact (keepDot_any W h _ _ _ ⟨has_lt o.1, has_lt o.2⟩ (h.form o.1.held) (by omega)).trans (congrArg ok (spanned_eq h.mode ..).symm)
  · refine (openDot_any W h _ _ _ _ (fun w hw => ?_) (h.form o.1.1.held) (by omega)).trans (congrArg ok (spanned_eq h.mode ..).symm)
    simp only [List.mem_cons, Option.mem_toList] at hw
    rcases hw with rfl | rfl | hw
    exacts [has_lt o.1.1, has_lt o.1.2, has_lt (o.2 w hw)]
  · exact named_eq h ..
  · exact Code.tag_eq rfl h _
  · exact early_eq W h _ _ _ _ (by simpa using ⟨has_lt o.1, has_lt o.2.1.1, has_lt o.2.1.2, has_lt o.2.2⟩)
  · exact Code.late_eq W rfl h _ _ o (by omega)
  · exact Code.grow_eq W rfl h (firm_place h.settle) fun x s hs => (g.steps x s hs).1
theorem firmCalls_of : FirmCalls := by
  refine fun W c => ⟨?_, ?_, ?_, ?_, ?_, fun n k b => ?_⟩
  rotate_right
  · obtain ⟨F, e⟩ := Builder.firm_some (G c n b).firm
    have := (G c n b).small
    have y : ∀ x ∈ tallies c.plan, x.commit.val + 1 < 2 ^ 32 := fun x hx => by
      have := (((G c n b).firm.extra F e).tallies x (by rwa [tallies, e] at hx)).1; omega
    refine of_eq (Local.reveal_eq k y) (word_val ?_)
    cases z : (tallies c.plan)[k.val]? with
    | none => simp
    | some x => exact y x (List.mem_of_getElem? z)
  all_goals intros; rename_i may; obtain ⟨n, ⟨h, -⟩, o, m⟩ := may_firm G may; simp only [Call.cost, Call.adds, Call.Ok] at o m
  · exact sourceIn_eq W rfl h _ o.form.wire _ _ (by omega)
  · exact tieSum_eq rfl h (has_lt o.1) o.2.1 (has_lt o.2.2)
  · exact bare_eq W rfl h (has_lt o) (h.form o.held) _ _ (by omega)
  · exact Local.append_eq h.mode ..
  · exact tally_eq W rfl h _ _ ((Nat.add_assoc ..).trans_lt m)
theorem finishes_of : Finishes := fun W c n b hn => finish_eq W rfl (G c n b).firm hn (G c n b).hides (G c n b).ready

end Refine.SeedEngineFirm.Builder.Code
