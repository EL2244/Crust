import Refine.FrazilRobust.Proof.Case.Shared
import Refine.FrazilRobust.Proof.Letter.Reader
import Refine.SeedEngineFirm.Proof.Tally.Names
/-! # The start and the end of a case -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Shadow
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.firm.account.sheet (Sheet)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Parts
open Refine.SeedEngineFirm (birthBytes)

theorem one_val {T : Type} (x : T) : (alloc.slice.Slice.into_vec (Array.make 1#usize [x] : Array T 1#usize).to_slice).val = [x] := by
  simp [alloc.slice.Slice.into_vec]
theorem head_spec (W : Words64) (kind : U8) (s : items.Source) (h : s.birth.body.val.length = 39) :
    case.head kind s ⦃ r => bytes r.val = headOf kind.val s ∧ r.val.length = 172 ⦄ := by
  have := huge W
  simp only [case.head, lift, bind_tc_ok]
  refine spec_bind ((SeedEngineFirm.Proof.births_holds W).2.1 _ (by omega)).1 fun v hv => ?_
  have lv : v.val.length = 171 := by simpa [birthBytes, h] using congrArg List.length hv
  refine spec_mono (extend_spec _ _ (by simp [one_val]; omega)) fun r hr => ?_
  simp [hr, one_val, headOf, hv, lv, le_one]
theorem body_length {g s} (h : IsSource g s) : s.birth.body.val.length = 39 := by
  simpa [bodyOf] using (congrArg List.length h.body.2).symm
/-- A new sheet is always there. -/
theorem new_returns (t : Terms) (j : Usize) (k) : ∃ s, Sheet.new t j k = ok s := by
  cases k <;> simp [Sheet.new, seed_engine.firm.account.sheet.owner, seed_engine.check.prove.Book.Insts.CoreDefaultDefault.default,
    seed_engine.check.prove.Rows.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
/-- A call that changes a sheet, and passes a refusal on. -/
theorem on_sheet {γ β : Type} {c : Result (Res Unit × Sheet)} {k : Sheet → Result (Res γ)} {Q : γ → β → Prop} {x : Calling Sheet} {f : Sheet → Calling β}
    (hc : Tracks c Took x) (h : ∀ t, Tracks (k t) (Matches Q) (f t)) :
    Tracks (do
      let (r, t) ← c
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => k t
      | .Break e => core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual γ (core.convert.FromSame Abort) e)
      (Matches Q) (x >>= f) := by
  refine .both hc ?_ ?_
  · rintro ⟨r, t⟩ a e
    obtain ⟨_, rfl, rfl⟩ := matches_ok' e
    simpa using h t
  · rintro ⟨r, t⟩ a e
    obtain rfl := matches_err' e
    simp
theorem sheetOn_eq {t : Terms} {j : Usize} {k s} (e : Sheet.new t j k = ok s) (l : List Entry) : sheetOn t j.val k l = l.foldlM Entry.on s :=
  calling_ext (by rw [sheetOn, word_self, run_of_ok (ask_run e)])
theorem foldlM_flat {α β : Type} (f : β → α → Calling β) (l : List (List α)) (b : β) : l.flatten.foldlM f b = l.foldlM (fun b x => x.foldlM f b) b := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => simp only [List.flatten_cons, List.foldlM_append, List.foldlM_cons, ih]
/-- Values that the streams give, one for each item. -/
theorem rich_each {α β γ δ ε : Type} {code : Result δ} {Q : δ → Except Abort ε → Prop} {f : α → Option β} {g : α → β → γ} (l : List α) {k : List γ → Calling ε}
    (h : ∀ v, List.Forall₂ (fun a c => ∃ b, f a = some b ∧ c = g a b) l v → Tracks code Q (k v)) :
    Tracks code Q ((l.mapM fun a => rich (f a) >>= fun b => pure (g a b)) >>= k) := by
  induction l generalizing k with
  | nil => simpa using h [] .nil
  | cons a l ih =>
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    exact .rich fun b e => ih fun v hv => h _ (.cons ⟨b, e, rfl⟩ hv)
theorem deg_eq {t : Terms} {p : Profile} (h : Serves t p) : degreeOf t = deg p := by rw [degreeOf, deg, h.1, h.2.2]

end Refine.FrazilRobust.Proof.Shadow
