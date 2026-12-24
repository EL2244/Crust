import Graupel.Adaptive.Keys.Proof.LiftMoves
import Graupel.Resets.Keys.Proof.Plan
import Graupel.Resets.Proof.MirrorAll
/-! # Graupel under copies, after influenced keys: the simulation after the change, at fixed tables -/
noncomputable section
namespace Graupel.Resets.After.Mirror
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Adaptive.After.Mirror (Shares Free Unshared)
open Graupel.Falls.Mirror (eval_mapM)
open Graupel.Resets.Mirror (Data Scene)
open Graupel.Resets.Wide (Dealt Memory)
open Graupel.Tamper (above)
variable {E : Evaluator} {α : Type} {F : Primitives E} {C : Finset Party} {h : Digest}

/-! ## No step hashes a sharing -/
theorem unshared_begin (s : State E) (x : Start) : Unshared (begin s x) := by
  unfold begin; dsimp only; split_ifs
  exacts [.bind .one fun _ => .bind .one fun _ => .bind .one fun _ => trivial, trivial]
theorem noting_named (p : Secrets) (x : Graupel.Call E) (u : Free x) : noting (named F h) C p x = noting F C p x := by
  rcases x with _ | y | _
  exacts [rfl, by cases y <;> first | rfl | exact (u trivial).elim, rfl]
/-- So the moves are answered alike under the hash with a named handle. -/
theorem host_named (x s) : Resets.host (named F h) C x s = Resets.host F C x s := by
  refine congrArg (_ <$> ·) ?_
  cases x with
  | start x => simp only [hosting]; rw [(unshared_begin ..).serve (noting_named _)]
  | feed p r x =>
    simp only [hosting]; split
    · rw [(Unshared.step ..).serve (noting_named _)]
    · rfl
  | _ => rfl
/-- No sharing is among the hashed inputs. -/
def Plain (n : Notes E) : Prop := ∀ y ∈ n.hashed, ¬ Shares y
theorem Plain.after {n : Notes E} (v : Plain n) {x : Graupel.Call E} (u : Free x) (y : x.Ans) : Plain (n.after x y) := by
  rcases x with z | _ | ⟨_, _ | _ | ⟨_, _, c, _⟩⟩
  · cases z <;> exact v
  · exact List.forall_mem_cons.2 ⟨u, v⟩
  · exact v
  · exact v
  · cases c <;> exact v
theorem Plain.serve {n : Notes E} (v : Plain n) {p : Code E α} (u : Unshared p) (g q) : Plain (eval g (p.serve (noting F C q) n)).2 := by
  induction p generalizing n with
  | ret a => exact v
  | draw q k ih => exact ih _ v (u _)
  | ask x k ih =>
    have e : eval g ((Prog.ask x k).serve (noting F C q) n) =
        eval g ((k (eval g (answers F C q x))).serve (noting F C q) (n.after x (eval g (answers F C q x)))) :=
      (eval_bind _ (noting F C q x n) _).trans (by rw [noting, eval_map])
    exact e ▸ ih _ (v.after u.1 _) (u.2 _)
theorem Plain.left (G : Scene E) (x) (s : Resets.Real E) (v : Plain s.notes) : Plain (G.left x s).2.notes := by
  cases x with
  | oracle z => exact v
  | start x =>
    simp only [Scene.left, Resets.host, hosting, eval_map]; split_ifs
    exacts [v, eval_map G.D.cell _ _ ▸ v.serve (unshared_begin ..) _ _]
  | copy p => simp only [Scene.left, Resets.host, hosting, eval_map, eval_pure]; cases s.world.procs[p]? <;> exact v
  | feed p r x =>
    simp only [Scene.left, Resets.host, hosting, eval_map]; split
    · split_ifs
      exacts [eval_map G.D.cell _ _ ▸ v.serve (Unshared.step ..) _ _, v]
    · exact v
theorem Plain.apart {n : Notes E} (v : Plain n) (a : Apart F n.hashed) : Apart (named F h) n.hashed := fun x u y w e => by
  have same (y) (n : ¬ Shares y) : (named F h).hash y = F.hash y := by cases y <;> first | rfl | exact (n trivial).elim
  exact a x u y w (by rwa [same x (v x u), same y (v y w)] at e)

/-! ## The last stage -/
/-- The state after the change of the keys to κ. -/
def late (κ : Keys) (s : Resets.Real E) : Real E := ⟨⟨true, true, κ, s.world⟩, s.notes, s.msgs⟩
theorem host_late (S N T κ x) (s : Resets.Real E) :
    host S F N C T (.inl (.inl x)) (late κ s) = (fun r => (r.1, late κ r.2)) <$> Resets.host F C x s := by
  simp only [host, answering, late, if_true, Resets.host, Functor.map_map]
  rcases x with _ | _ | _ | ⟨_, _, x⟩
  any_goals rfl
  cases x <;> rfl
variable (F C h) (T N : ℕ) (k : Count) (D : Data) (κ : Dealt)
/-- The two sides after the change. -/
abbrev scene : Scene E := ⟨named F h, T, N, C, k, D, κ⟩
/-- The verdict on the left. -/
def leftEnd (f : Bytes × Sig) (s : Resets.Real E) : Bool := eval D.cell (last F C (rule F C k.late) f (late (above κ.keys) s))
variable {F C h T N k D κ} {f : Bytes × Sig} {s : Resets.Real E}
theorem wins (w : leftEnd F C k D κ f s) (v : Plain s.notes) : let G := scene F C h T N k D κ
    Short (above κ.keys) ∧ G.Valid s.world.table.pk f ∧ weight f.2.h ≤ 55 ∧ ¬ rule F C k.late (above κ.keys) s.world f.1 ∧
      G.Alive s ∧ G.Lone s s.world.table.pk f.1 := by
  simp only [leftEnd, last, verdict, accepts, eval_bind, eval_map, eval_pure, eval_mapM, Bool.and_eq_true, decide_eq_true_eq] at w
  obtain ⟨⟨-, short, ⟨e, w⟩, n, c⟩, a, b, d, u⟩ := w
  exact ⟨short, (Scene.eval_verify ..).mp e, w, n, ⟨⟨v.apart a, b, d⟩, c⟩, u⟩
/-- The verdict on the left gives the verdict below, for any shares. -/
theorem ends {m l} (w : leftEnd F C k D κ f s) (v : Plain s.notes) (r : (scene F C h T N k D κ).Rel s m l) :
    (scene F C h T N k D κ).rightEnd f m := by
  obtain ⟨-, valid, hints, new, -, lone⟩ := wins (h := h) (T := T) (N := N) w v
  rw [r.sound.table] at valid lone
  refine r.low.forged valid hints fun u => new ?_
  have opens (u) : passed F C Tamper.Release.Opens (above κ.keys) s.world f.1 :=
    r.tested (test := fun _ => Tamper.Release.Opens (above κ.keys)) (fun _ _ _ => id) lone u
  cases k
  exacts [r.low.signed_opened lone u, opens u, opens u]
/-- The simulation from the change on. The right side wins only if the errors are short. -/
theorem simulated (fits : (scene F C h T N k D κ).Fits) (p : Prog Move Move.Reply (Bytes × Sig)) : let G := scene F C h T N k D κ
    val (fun x s => .pure (G.left x s)) (fun f s => indB (leftEnd F C k D κ f s)) p G.leftStart ≤
      val (fun x s => .pure (G.right x s)) (fun f s => if Short (above κ.keys) then indB (G.rightEnd f s.2) else 0) p ([], .start) := by
  refine Resets.Mirror.follows Resets.Mirror.stays (Resets.Mirror.keeps Resets.Mirror.one_order) Resets.Mirror.batch_steps
    Resets.Mirror.sign_steps _ fits (Plain ·.notes) (Plain.left _) nofun
    (fun f s v b => if_neg fun w => b (wins w v).2.2.2.2.1) (fun f s m l v r => ?_) p
  unfold indB
  by_cases w : leftEnd F C k D κ f s
  · rw [if_pos w, if_pos (wins (h := h) (T := T) (N := N) w v).1, if_pos (ends w v r)]
  · rw [if_neg w]; exact zero_le
end Graupel.Resets.After.Mirror
