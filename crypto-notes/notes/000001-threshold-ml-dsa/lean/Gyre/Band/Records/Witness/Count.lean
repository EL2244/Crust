import Gyre.Records.Witness.Ten
import Gyre.Records.Proof.Frame
import Gyre.Engine.Proof.Natural
/-! # The count of attempts in a run follows from the transcripts -/
noncomputable section
namespace Gyre.Band.Records.Witness
open Common Classical Finset Gyre.Records Gyre.Records.Witness
open Gyre.Engine (Setup Party Plan Suite View)
open Gyre.Reshare (program size)
variable {p : Setup} {π : Primitives} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {enc : Text p π → Bytes}

variable (Γ H E) in
/-- The attempts that begin at a transcript, read off the program with no share. -/
def begun (sid : Batch p π) (V : Script p π) : ℕ :=
  ((program Γ H E (size (sid.1.task, sid.2) V.D) (0 : Vec 5 Fq) 0 sid.1.task.kind).run V.rest).1.front.2.2.length
theorem place_begun (G : Γ.Good) (s : State p π) {x : Proc p π} {V M} (hV : x.script = some V) (hM : x.members = some M) :
    (place Γ H E s x).1.front.2.2.length = begun Γ H E (x.job, M.1) V := by
  simp only [place, hV, hM, begun]
  generalize Option.getD _ _ = s1, Reshare.tape _ _ _ = τ, size _ _ = n
  have h := (Reshare.program_map H E (Engine.forget Fq) G n s1 τ x.job.task.kind).symm.trans
    (Reshare.program_map H E (Engine.forget Fq) G n 0 0 x.job.task.kind)
  have := congrArg (fun c => (c.run V.rest).1.front.2.2.length) h
  simpa only [Plan.run_map, Plan.front_map] using this
variable (Γ H E) in
/-- Each first release is listed with the attempts that begin there. -/
def Tallied (s : State p π) : Prop := ∀ e ∈ s.first, e.2.2 = begun Γ H E e.1 e.2.1
theorem step_tallied (G : Γ.Good) (n : ℕ) (x : Proc p π) {M} (hM : x.members = some M) (e mv) {s : State p π} (h : Tallied Γ H E s) :
    Leaves (fun y => Tallied Γ H E y.2) (step enc Γ H E n x (x.job, M.1) e mv s) := by
  have mark {V k c l} (hV : x.script = some V) (hp : place Γ H E s x = (c, l)) (hk : c.front.2.2.length = k) :
      ∀ e ∈ ((x.job, M.1), V, k) :: s.first, e.2.2 = begun Γ H E e.1 e.2.1 :=
    List.forall_mem_cons.2 ⟨by rw [← place_begun G s hV hM, hp, hk], h⟩
  unfold step
  rcases hp : place Γ H E s x with ⟨c, locked⟩
  dsimp only
  split
  · cases x.own.bind _ with
    | none => exact h
    | some w => exact lv_seq _ fun _ => lv_ite (fun _ => h) fun _ => lv_seq _ fun _ => h
  · exact lv_ite (fun _ => lv_map _ fun _ => h) fun _ => h
  · exact lv_ite (fun _ => h) fun _ => lv_map _ fun _ => h
  · exact lv_map _ fun _ => by split <;> exact h
  · exact lv_ite (fun _ => h) fun _ => lv_map _ fun _ => h
  · split
    · rename_i hV
      split
      · exact lv_ite (fun _ => lv_map _ fun _ => h) fun _ => h
      · refine lv_pure ?_; dsimp only; split <;> exact h
      · exact lv_map _ fun _ => h
      · exact lv_map _ fun _ => h
      · refine lv_map _ fun _ => ?_; dsimp only; split <;> exact h
      · exact h
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split; exacts [mark hV hp rfl, h]
      · split
        · refine lv_seq _ fun o => ?_
          split
          · refine lv_seq _ fun _ => lv_pure ?_; unfold Tallied; dsimp only; split; exacts [h, mark hV hp rfl]
          · exact h
        · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split; exacts [mark hV hp rfl, h]
      · refine lv_seq _ fun _ => lv_pure ?_; dsimp only; split
        · split <;> exact h
        · exact h
      · exact h
    · exact h
theorem drive_tallied (G : Γ.Good) (mv : Move p π) {s : State p π} (h : Tallied Γ H E s) :
    Leaves (fun y => Tallied Γ H E y.2) (drive enc Γ H E mv s) := by
  have steps (hm : mv.Steps) : Leaves (fun y => Tallied Γ H E y.2) (drive enc Γ H E mv s) := by
    rw [drive_steps enc Γ H E hm]
    cases s.procs[mv.proc]? with
    | none => exact h
    | some x =>
      rw [Option.elim_some]
      cases hM : x.members with
      | none => exact h
      | some M => exact step_tallied G _ x hM _ _ h
  cases mv with
  | enrol => exact lv_map _ fun _ => h
  | draw =>
    rw [drive_draw]; split
    · exact lv_seq _ fun _ => lv_seq _ fun _ => h
    · exact h
  | start i job links =>
    rw [drive_start]
    cases s.seeds.slot _ with
    | none => exact h
    | some b => exact lv_seq _ fun _ => lv_ite (fun _ => lv_seq _ fun _ => lv_seq _ fun _ => h) fun _ => h
  | receive j sid V =>
    rw [drive_receive]
    refine lv_map _ fun o => ?_
    rcases settle_cases s j sid V o with e | ⟨_, _, _, _, _, -, -, -, e⟩ <;> rw [e] <;> exact h
  | status n => obtain ⟨o, e⟩ := drive_status enc Γ H E n s; rw [e]; exact h
  | deal n =>
    rw [drive_deal]
    cases s.procs[n]? with
    | none => exact h
    | some x => exact lv_map _ fun _ => h
  | _ => exact steps trivial
theorem tallied (G : Γ.Good) {w : Scene p π} (c : Cfg w Γ H E) : Tallied Γ H E c.s := by
  have run (l : List (Move p π)) (s : State p π) (h : Tallied Γ H E s) :
      Leaves (fun y => Tallied Γ H E y.2) ((plays l).serve (answer w.enc Γ H E) s) := by
    induction l generalizing s with
    | nil => exact h
    | cons mv l ih =>
      show Leaves _ (drive w.enc Γ H E mv s >>= fun y => ((y.1 :: ·) <$> plays l).serve _ y.2)
      exact lv_bind (drive_tallied G mv h) fun y hy => by rw [serve_map]; exact lv_map' (ih _ hy)
  exact lawWith_leaves (run _ empty nofun) _ _ c.occurs
/-- After a release past the lock, the opening is listed. -/
theorem step_listed {w : Scene p π} {b} {B : Bat p π} {s : State p π} {n j U sd} (h : s.procs[n]? = some (B.proc w U sd j)) {v note k}
    (hp : place Γ H E s (B.proc w U sd j) = (.show v note k, true)) (v' : Party p → List Fq) (hv : v' j = v) :
    Ends w b (fun r _ => Moved {B.job} s n (B.proc w U (fun i => .shares ⟨B.D, B.heads w, U⟩ (v' i) :: sd i) j) [] r.2 ∧
      ∃ k, (B.sid, (⟨B.D, B.heads w, U⟩ : Script p π), k) ∈ r.2.first) (drive w.enc Γ H E (.release n) s) := by
  rw [drive_at h rfl rfl trivial]; unfold step
  simp only [hp]
  subst hv
  obtain ⟨τ, e⟩ := tags_end (w := w) (b := b) (B.proc w U sd j) B.sid (.shares ⟨B.D, B.heads w, U⟩ (v' j))
  refine e.bind (Ends.pure fun _ _ => ?_)
  dsimp only
  split <;> rename_i c
  exacts [⟨moved_mark .., _, List.mem_cons_self⟩, ⟨moved_set .., not_not.1 fun x => c ⟨trivial, x⟩⟩]
end Gyre.Band.Records.Witness
