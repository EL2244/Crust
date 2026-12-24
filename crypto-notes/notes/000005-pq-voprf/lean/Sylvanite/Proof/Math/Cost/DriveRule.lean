import Sylvanite.Spec.Math.Cost.DriveRule
import Sylvanite.Spec.Cost.Drive
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Proof.Math.Cost.Time
/-! Rules for the driver. -/
open Aeneas Aeneas.Std sylvanite_reduce
namespace Sylvanite.Cost
open Final Impl _root_.Sylvanite.Comp
variable {Q α β : Type} {R : Q → Type} (E : Env Q R) (P : Program)

/-- The code of one step. -/
abbrev Program.code (s : P.σ) (o : U8) (m : RMsg) (w : alloc.vec.Vec U64) : Code (P.σ × act.Act) :=
  Cost.code (P.step · s o m w) (P.stepTr · s o m w)

theorem Env.go_succ {n s b} {m : Msg} {ws m' w} (hm : toMsg m.2 = some m')
    (hw : toVec (u64s ws) = some w) :
    E.go P (n + 1) s b m ws = E.tick (size m.2 + ws.length) >>= fun _ =>
      Env.andThen (E.run b (P.code s m.1 m' w)) (E.next P n) := by
  rw [Env.go]; simp only [hm, hw]
  congr 1

@[simp] theorem bytesV_u8s (b : Bytes) : bytesV (u8s b) = b := by simp [u8s, bytesV, Function.comp_def]
@[simp] theorem wordsV_u64s (w : List Word) : wordsV (u64s w) = w := by simp [u64s, wordsV, Function.comp_def]
@[simp] theorem length_u8s (b : Bytes) : (u8s b).length = b.length := List.length_map _
@[simp] theorem length_u64s (w : List Word) : (u64s w).length = w.length := List.length_map _

theorem toVec_some {l : List α} (h : l.length < 2 ^ 31) : ∃ v, toVec l = some v ∧ v.val = l :=
  ⟨_, dif_pos h, by simp⟩

theorem toMsg_some {m : List Bytes} (h : Short m) : ∃ v, toMsg m = some v ∧ ofMsg v = m := by
  have : ∀ m : List Bytes, (∀ b ∈ m, b.length < 2 ^ 31) → ∃ l : List (alloc.vec.Vec U8),
      (m.mapM fun b => toVec (u8s b)) = some l ∧ l.map (fun v => bytesV v.val) = m := by
    intro m hm
    induction m with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons b m ih =>
      obtain ⟨l, h1, h2⟩ := ih fun x hx => hm x (by simp [hx])
      obtain ⟨v, e1, e2⟩ := toVec_some (l := u8s b) (by simpa [u8s] using hm b (by simp))
      exact ⟨v :: l, by simp [List.mapM_cons, e1, h1], by rw [List.map_cons, h2, e2, bytesV_u8s]⟩
  obtain ⟨l, h1, h2⟩ := this m h.2
  obtain ⟨v, e1, e2⟩ := toVec_some (l := l) (by rw [← h2] at h; simpa using h.1)
  exact ⟨v, by rw [toMsg, h1]; exact e1, by rw [ofMsg, e2, h2]⟩

theorem code_val {m : (Bytes → Block) → Result α} {t O a} (h : m O = .ok a) : (code m t O).val = some a := by
  simp [code, Run.of, h, Option.ofResult]

theorem code_total {m : (Bytes → Block) → Result α} {t} {p : (Bytes → Block) → α → Prop}
    (h : ∀ O, WP.spec (m O) (p O)) : (code m t).Total := fun O => by
  obtain ⟨a, e, -⟩ := WP.spec_imp_exists (h O); rw [code_val e]; rfl

section table
variable {X : Type} {RX : X → Type} {dec : List Bytes → Option X} {enc : ∀ x, RX x → List Bytes}
  (G : ∀ x, RX x)

@[simp] theorem runF_tick (n) (H : Fun2) :
    ((tableEnv P dec enc).tick n).run (semF G) H = PMF.pure ((), H) := run_ask ..
@[simp] theorem runG_tick (n) (t : Tabs) :
    ((tableEnv P dec enc).tick n).run (semG G) t = PMF.pure ((), t) := run_ask ..

theorem run_andThen {σ} (h : ∀ q, σ → PMF (R q × σ)) (c : Comp Q R (Option α))
    (k : α → Comp Q R (Option β)) (s : σ) : (Env.andThen c k).run h s =
      (c.run h s).bind fun o => (o.1.elim (Pure.pure none) k).run h o.2 := run_bind ..

/-- **One step under fixed functions.** -/
theorem runF_go {n s} {m : Msg} {ws m' w} (hm : toMsg m.2 = some m')
    (hw : toVec (u64s ws) = some w) (ht : (P.code s m.1 m' w).Total) (H : Fun2)
    (hn : (P.code s m.1 m' w H.1).asked.length ≤ Env.fuel) {r} (e : P.step H.1 s m.1 m' w = .ok r) :
    ((tableEnv P dec enc).go P (n + 1) s false m ws).run (semF G) H =
      ((tableEnv P dec enc).next P n r).run (semF G) H := by
  rw [Env.go_succ _ _ hm hw, run_bind, runF_tick, PMF.pure_bind, run_andThen]
  erw [Upper.runF_lift G (P.seq _ _ _ _) ht (O := H.1) (fun b => run_ask ..) hn]
  rw [PMF.pure_bind, code_val e]; rfl

end table

end Sylvanite.Cost
