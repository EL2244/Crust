import Refine.FrazilRobust.Proof.Case.Dispute
import Refine.FrazilRobust.Proof.Case.Check
/-! # All kinds, the last sheet and the own account -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof Finset
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.mirror (Mirror)
open seed_engine.program (Wire Plan)
open seed_engine.store (Data)
open frazil_robust.ahead (Ahead)
variable [X : Ext] {aes : Cipher} {sh : Share} {k : Keys}

theorem held_runs (S : Sound aes) (G : Programs) (N : Nonces) (D : DeadCases) (b more : Slice U8) {A} (l : Slice Usize) (H : Holds sh k)
    (hA : Recalls (degreeOf k.terms) A) (l32 : l.val.length ≤ 32) :
    Runs (· = ·) (case.held (sh, k) (b, more) l A) (heldSheets aes sh k (bytes b.val) (bytes more.val) (nats l.val) A) := by
  simp only [runs_iff, case.held, heldSheets]
  refine .step (below_spec l _) fun t ht => .test (fun c => ?_) fun c => by simp [mt ht.1 c]
  have hl (j) (m : j ∈ nats l.val) : j < 32 := (c j m).trans (Nat.lt_succ_of_le H.keys.1.valid.2.2.1)
  simp only [ht.2 c, if_true, core.slice.Slice.is_empty, bind_tc_ok]
  rcases e : b.val with _ | ⟨x, u⟩
  · exact .plainly (by simp [Slice.length, e])
  rw [if_neg (by simp [Slice.length, e])]
  refine .step (from_spec b 1#usize (by simp [e])) fun r hr => ?_
  have made {code : Result (Res (alloc.vec.Vec Sheet))} {y : Calling (List Sheet)} (h : Tracks code (Matches (·.val = ·)) y)
      {f : Res (alloc.vec.Vec Sheet) → Result (Res case.Sheets)} (hf : ∀ v, f (.Ok v) = ok (.Ok (.Made v))) (he : ∀ a, f (.Err a) = ok (.Err a)) :
      Tracks (code >>= f) (Matches (· = ·)) ((case.Sheets.Made ∘ vec) <$> y) :=
    .map (via h (fun a => by simp [he]) fun v _ _ e => .pure (by simp [hf, ← e]))
  rw [sat b 0#usize (by simp [e]), bind_tc_ok, show (bytes (x :: u)).tail = bytes r.val by simp [hr, e, bytes]]
  simp only [e, show (0#usize : Usize).val = 0 from rfl, List.getElem_cons_zero, show (bytes (x :: u)).head?.map Fin.val = some x.val by simp [bytes]]
  split
  · exact made (disputed_runs S G H r l l32 c) (by simp) (by simp)
  · exact made (summed_runs S H r l hl) (by simp) (by simp)
  · exact made (audited_runs S G N H r more hA l hl) (by simp) (by simp)
  · exact made (single_runs S H r l hl) (by simp) (by simp)
  · exact .map (via (checked_runs S G N H r more hA l hl) (by simp) fun v _ _ e => .pure (by simp [e]))
  · exact made (dead_runs S D H r l hl) (by simp) (by simp)
  · rename_i h1 h2 h3 h4 h5 h6
    split <;> try exact .plainly (by simp)
    all_goals have q := fun (y : U8) (e : _ = y.val) => UScalar.eq_of_val_eq ((Option.some.inj ‹some x.val = _›).trans e)
    exacts [(h1 (q _ rfl)).elim, (h2 (q _ rfl)).elim, (h3 (q _ rfl)).elim, (h4 (q _ rfl)).elim, (h5 (q _ rfl)).elim, (h6 (q _ rfl)).elim]
theorem rows_sheet {T : Type} (I) (R : case.Rows) (j k) (sent : T) : case.Rows.sheet I R j k sent = rowsSheet I R j k sent := by
  simp only [case.Rows.sheet, rowsSheet, lift, bind_tc_ok, sliceOf_list (s := (Array.make 1#usize [R.rid]).to_slice) (l := [R.rid]) (by simp)]
  refine congrArg _ (funext fun s => congrArg _ (funext ?_))
  rintro ⟨_ | _, _, _⟩ <;> simp [pure]
theorem last_eq (k : Keys) (S : case.Sheets) (j : Usize) : case.Sheets.last S j k = lastSheet k S j := by
  cases S with
  | Made all =>
    obtain ⟨⟨o, v⟩, e, h1, h2⟩ := spec_imp_exists (alloc.vec.Vec.pop_spec Global all)
    simp only [case.Sheets.last, lastSheet, e, bind_tc_ok, uncurry_apply_pair, ← show o = _ from h1, toVec_of (show v.val = _ from h2)]
    cases o <;> simp [core.option.Option.ok_or]
  | Due R => simp only [case.Sheets.last, lastSheet, rows_sheet]; rfl
theorem holding (G : Programs) (N : Nonces) (D : DeadCases) : Holding := fun aes S b more A => ⟨fun _ _ l H => held_runs S G N D b more l H, last_eq, fun h shadow x H hA e => by
  have one := held_runs S G N D b more (Array.make 1#usize [h.keys.me]).to_slice H hA (by simp)
  obtain ⟨y, ey, e⟩ := ok_of_bind e
  simp only [case.prove, lift, bind_tc_ok, last_eq, frazil.key.Share.impl.group]
  obtain ⟨a, u, rfl⟩ | ⟨s, u, v⟩ := bind_ok ey
  · cases ok_inj e
    exact spec_bind (one _ u) fun _ m => by cases matches_err' m; simp
  refine spec_bind (one _ u) fun _ m => ?_
  obtain ⟨_, rfl, rfl⟩ := matches_ok' m
  obtain ⟨r, v1, rfl⟩ := call_ok v
  obtain ⟨⟨r, s'⟩, v2, rfl⟩ := map_ok v1
  simp only [branch_ok, bind_tc_ok, v2, uncurry_apply_pair]
  rcases r with own | a
  · obtain ⟨⟨z, t⟩, w, e⟩ := ok_of_bind e
    cases ok_inj e
    rw [sliceOf_bytes] at w
    cases z <;> simp [w, toExcept, Except.map]
  · cases ok_inj e
    simp⟩

end Refine.FrazilRobust.Proof.Parts
