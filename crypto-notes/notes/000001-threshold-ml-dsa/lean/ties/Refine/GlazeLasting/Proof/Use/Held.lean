import Refine.GlazeLasting.Statement.Held
import Refine.GlazeJoined.Proof.Sign.Base
/-! # Rules for steps, and what a held pool meets -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open glaze_lasting.error (Abort)
open Common (Bytes)
open Glaze (Runs Vec text)
open GlazeJoined (Setting Key)
open GlazeJoined.Sign (rb vec_at)
attribute [local irreducible] Glaze.Runs

section
variable {α β σ : Type}
@[simp] theorem lift_ok (a : α) (f : α → Run β) : ((liftM (Except.ok a : Except Abort α) : Run α) >>= f) = f a := rfl
@[simp] theorem lift_error (e : Abort) (f : α → Run β) : ((liftM (Except.error e : Except Abort α) : Run α) >>= f) = throw e := rfl
@[simp] theorem keep_throw (s : σ) (e : Abort) : keep s (throw e) = some (.error e, s) := rfl
@[simp] theorem keep_pure (s : σ) (x : Bytes × σ) : keep s (pure x) = some (.ok x.1, x.2) := rfl
theorem keep_option (s : σ) (x : Option β) (f : β → Run (Bytes × σ)) : keep s ((liftM x : Run β) >>= f) = x >>= fun y => keep s (f y) := by
  cases x <;> rfl
theorem keep_bind (s : σ) (x : Run β) (f : β → Run (Bytes × σ)) :
    keep s (x >>= f) = x.run >>= fun y => match y with | .ok y => keep s (f y) | .error e => some (.error e, s) := by
  rcases x with _ | _ | _ <;> rfl
theorem run_option (x : Option α) (f : α → Run β) : ((liftM x : Run α) >>= f).run = x >>= fun y => (f y).run := by cases x <;> rfl
theorem need_pos {p : Prop} (h : p) (e : Abort) : need p e = .ok () := if_pos h
theorem need_neg {p : Prop} (h : ¬ p) (e : Abort) : need p e = .error e := if_neg h
@[simp] theorem ok_bind (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
@[simp] theorem error_bind (e : Abort) (f : α → Except Abort β) : ((Except.error e : Except Abort α) >>= f) = .error e := rfl
@[simp] theorem after_ok (s : σ) (a : α) (f : α → Step σ) : after s (.ok a) f = f a := rfl
@[simp] theorem after_error (s : σ) (e : Abort) (f : α → Step σ) : after s (.error e) f = some (.error e, s) := rfl
@[simp] theorem residual (T : Type) (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem check_eq (e : Abort) (c : Bool) : error.check e c = ok (if c then .Ok () else .Err e) := by
  unfold error.check; cases c <;> simp [ct.open]
/-- A test of the code is the test p of the text. -/
theorem on_check {δ : Type} {e : Abort} {c : Bool} (p : Prop) (h : c = true ↔ p) {k : core.result.Result Unit Abort → Result β} {t : Option δ}
    {Q : β → δ → Prop} (bad : need p e = .error e → Runs (k (.Err e)) t Q) (good : p → need p e = .ok () → Runs (k (.Ok ())) t Q) :
    Runs (error.check e c >>= k) t Q := by
  rw [check_eq, bind_tc_ok]
  split
  · rename_i x; exact good (h.1 x) (need_pos (h.1 x) e)
  · rename_i x; exact bad (need_neg (mt h.2 x) e)
/-- A call whose result is read by f. -/
theorem on_outcome {γ δ : Type} {x : Result (core.result.Result α Abort)} {f : α → γ} {y : Except Abort γ} (h : x ⦃ r => outcome f r = y ⦄)
    {k : core.result.Result α Abort → Result β} {t : Option δ} {Q : β → δ → Prop} (bad : ∀ e, y = .error e → Runs (k (.Err e)) t Q)
    (good : ∀ a, y = .ok (f a) → Runs (k (.Ok a)) t Q) : Runs (x >>= k) t Q := by
  refine rb h fun r hr => ?_
  cases r
  · exact good _ hr.symm
  · exact bad _ hr.symm
end

variable {O : Relation.Fns} {Γ : Setting} {κ : Key} {p : sign.Pool} {P : Pool O.Part}
theorem block_lt {m b} (h : P.block m = .ok b) : b < P.state.length ∧ 12 ≤ m.length := by
  simp only [Pool.block, need] at h
  split_ifs at h with a c <;> simp only [ok_bind, error_bind, pure, Except.pure, Except.ok.injEq, reduceCtorEq] at h
  exact ⟨h ▸ c.2, a⟩
variable (G : PoolIs O Γ κ p P)
include G
theorem refused (e : Abort) : Runs (ok (.Err e, p)) (some (.error e, P)) (Gave O Γ κ) := Glaze.Runs.ok ⟨rfl, G⟩
theorem PoolIs.waits : p.waiting.isSome = P.waiting.isSome := by
  have := G.waiting
  generalize p.waiting = a at this; generalize P.waiting = b at this
  cases this <;> rfl
theorem PoolIs.records : p.run.record.isSome = P.run.record.isSome := by
  have := G.run.1.record
  generalize p.run.record = a at this; generalize P.run.record = b at this
  cases this <;> rfl
theorem PoolIs.len : p.state.val.length = P.state.length := G.blocks.1.trans G.blocks.2.symm
/-- The block at place b, with its reading. -/
theorem PoolIs.at {b : Usize} (h : b.val < P.state.length) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Block) p.state b ⦃ x =>
    x = p.state.val[b.val]'(G.len ▸ h) ∧ BlockIs O Γ P.run.ask b.val x P.state[b.val]! ⦄ :=
  spec_mono (vec_at _ b (G.len ▸ h)) fun _ e => ⟨e, e ▸ G.state _ _⟩
theorem PoolIs.tossed {b : ℕ} (h : b < P.state.length) (n : P.state[b]! ≠ .fresh) : P.run.toss ≠ none :=
  fun e => n (G.seeded e _ (by rw [getElem!_pos P.state b h]; exact List.getElem_mem h))
theorem PoolIs.recorded {b : ℕ} (h : b < P.state.length) (n : P.state[b]!.Late) : P.run.record ≠ none :=
  fun e => G.ready e _ (by rw [getElem!_pos P.state b h]; exact List.getElem_mem h) n
theorem PoolIs.put (v : Vec sign.Block) (b : ℕ) (x X) (h : v.val = p.state.val.set b x) (hx : BlockIs O Γ P.run.ask b x X) (ht : P.run.toss ≠ none)
    (hl : X.Late → P.run.record ≠ none) : PoolIs O Γ κ { p with state := v } (P.put b X) := by
  have l := G.len
  refine ⟨G.run, G.key, ⟨by simpa [h, Pool.put] using G.blocks.1, by simpa [Pool.put] using G.blocks.2⟩, fun c hc => ?_, G.called, G.waiting,
    fun e => absurd e ht, fun e y hy => ?_, G.stage, G.turn⟩
  · have hc' : c < p.state.val.length := by simpa [h] using hc
    simp only [h, Pool.put, List.getElem_set, getElem!_pos (P.state.set b X) c (by simpa [← l] using hc')]
    split
    · rename_i e; exact e ▸ hx
    · simpa only [getElem!_pos P.state c (l ▸ hc')] using G.state c hc'
  · rcases List.mem_or_eq_of_mem_set hy with c | rfl
    · exact G.ready e y c
    · exact fun z => hl z e

end Refine.GlazeLasting.Sign
