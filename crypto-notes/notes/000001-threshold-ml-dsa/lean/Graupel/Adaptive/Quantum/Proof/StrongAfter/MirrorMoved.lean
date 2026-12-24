import Graupel.Adaptive.Quantum.Proof.Strong.Mirror
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Plan
/-! # The strong form after influenced keys: the real run under the named handle, and its simulation from related states -/
noncomputable section
namespace Graupel.Adaptive.After.Strong.Mirroring
open Classical Function Common Common.Hop Common.Threshold Graupel.Falls Graupel.Proof
open Graupel.Adaptive.After.Mirror (log carried moved move forth back Shares step_mem honest_eq enough_eq started_eq finished_eq others_eq
  protects_of val_moved host_moved host_free back_forth)
open Graupel.Adaptive.Strong (ReleasedOn Mark)
open Graupel.Adaptive.Strong.Mirroring (leftLast fixed_last pickedVal eventPoints Beats Spent last_le)
open Graupel.Falls.Mirror (Real World sign_steps' batch_steps' val_le_spoiled)
open Graupel.Falls.Mirror.World
open Graupel.Falls.Mirror.Steady (Cached)
open scoped ENNReal
variable {E : Evaluator} {F F' : Primitives E} {T N : ℕ} (w : Log (scheme F T N))
attribute [local irreducible] deal

/-! ## The picked points do not read the hash -/
theorem find_log {β : Type} {f : Event (scheme F' T N) → Option β} {f' : Event (scheme F T N) → Option β}
    (h : ∀ e, f (Mirror.renamed F F' T N e) = f' e) : (log F F' T N w).events.findSome? f = w.events.findSome? f' :=
  (List.findSome?_map ..).trans (congrArg (w.events.findSome? ·) (funext h))
theorem requestOf_log (c run) : Adaptive.Strong.requestOf F' T N (log F F' T N w) c run = Adaptive.Strong.requestOf F T N w c run :=
  find_log w fun e => by
  rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl
theorem bodiesOf_log (c rid) : Adaptive.Strong.bodiesOf F' T N (log F F' T N w) c rid = Adaptive.Strong.bodiesOf F T N w c rid := by
  refine congrArg₂ Option.bind (find_log w fun e => ?_) (funext fun run => find_log w fun e => ?_)
  · rcases e with ⟨_, _, _, _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ | _ <;> rfl
  · rcases e with ⟨_, _, _ | (_ | _ | _ | _ | _ | _ | _), _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ | _ <;> rfl
theorem releasedOn_log (l : List Mark) : ReleasedOn F' T N (log F F' T N w) l = ReleasedOn F T N w l := by
  have e (k) : Released F' T N k (log F F' T N w) = Released F T N k w := by
    funext y z c r; unfold Released; rw [finished_eq, started_eq]
  funext r o a z
  simp only [ReleasedOn, enough_eq, honest_eq, e]
theorem pickedVal_log (g l h msg) : pickedVal F' T N g (log F F' T N w) l h msg = pickedVal F T N g w l h msg := by
  refine congrArg List.flatten ((List.map_map ..).trans (List.map_congr_left fun e _ => ?_))
  rcases e with ⟨_, _, _ | (_ | _ | _ | _ | _ | _ | _), _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ | _
  any_goals rfl
  simp only [comp_apply, Mirror.renamed, eventPoints, requestOf_log, bodiesOf_log, releasedOn_log, honest_eq]
  rfl
/-- The verdict of the real game, lost if the packed signature has too many hints. -/
def strictLast (F : Primitives E) (T N : ℕ) (f : Forgery types) (s : Real F T N) : Prog Query Query.Ans Bool :=
  if Common.weight f.sig.h ≤ 55 then leftLast F T N f s else pure false
variable {h : Digest}
theorem last_moved (g) (f) (s : Real F T N) (u : ∀ y ∈ s.hashed, ¬ Shares y) : fixed g (strictLast F T N f s) true ≤
    fixed g (strictLast (named F h) T N f (carried F _ T N s)) true := by
  have same (y) (n : ¬ Shares y) : (named F h).hash y = F.hash y := by cases y <;> first | rfl | exact (n trivial).elim
  unfold strictLast
  split_ifs
  swap; · exact le_rfl
  rw [fixed_last, fixed_last]
  refine Falls.Mirror.pure_le ?_
  rintro ⟨⟨p, e, m, new⟩, apart, once, lone⟩
  exact ⟨⟨protects_of _ p, e, m, fun c => new (by rw [← pickedVal_log (F' := named F h)]; exact c)⟩,
    fun x a y b e => apart x a y b (by rwa [same x (u x a), same y (u y b)] at e), once,
    fun c => lone ((congrArg (_ ∈ List.map _ ·) (others_eq (F' := named F h) s.g.log f.msg)).mp c)⟩
/-- The real run lies below the same run under the hash with the named handle. -/
theorem real_moved (g) (κ p) (s : Real F T N) (u : ∀ y ∈ s.hashed, ¬ Shares y) :
    val (fun x s => fixed g (Mirror.host F T N κ x s)) (fun f s => fixed g (strictLast F T N f s) true) p s ≤
      val (fun x s => fixed g (Mirror.host (named F h) T N κ x s)) (fun f s => fixed g (strictLast (named F h) T N f s) true)
        (moved F _ T N p) (carried F _ T N s) := by
  rw [val_moved]
  refine val_le_rel (fun s t => t = carried F _ T N s ∧ ∀ y ∈ s.hashed, ¬ Shares y) ?_ ?_ p _ _ ⟨rfl, u⟩
  · rintro f s _ ⟨rfl, u⟩; exact last_moved g f s u
  · rintro x s _ G G' ⟨rfl, u⟩ l
    rw [host_moved, fixed_map, avg_map, avg_map]
    exact avg_le_avg fun r m => (l _ _ _ ⟨rfl, Falls.Mirror.leaves_fixed g (host_free κ x s u) r m⟩).trans_eq
      (congrArg (fun v => G' (v, _)) (back_forth x r.1).symm)

/-! ## The simulation -/
/-- The log shows the requests and the bodies. -/
abbrev Shown (s : Real F T N) : Prop := Adaptive.Strong.Mirroring.Kept s
variable {G : World E} {s : Real G.F G.T G.N}
theorem kept_lasts (k : Shown s) (g) (x) : ∀ r ∈ (fixed g (G.hosts x s)).support, Shown r.2 := fun r u => by
  rw [hosts, After.Mirror.host, fixed_map] at u
  obtain ⟨y, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
  have w := Adaptive.Strong.Mirroring.Kept.move k g x
  rw [Falls.Mirror.host, fixed_map] at w
  have z : Adaptive.Strong.Mirroring.Shows y.2.1.log (fun i => (y.2.1.state i).1) y.2.2 := w _ ((PMF.mem_support_map_iff ..).2 ⟨y, v, rfl⟩)
  exact id (α := Adaptive.Strong.Mirroring.Shows y.2.1.log (fun i => (y.2.1.state i).1) y.2.2) z
theorem simulated {h m γ v} (r : G.Rel s h m γ) (held : Cached G m v) (kept : Shown s) (p) :
    val (fun x s => fixed G.D.query (G.hosts x s)) (fun f s => fixed G.D.query (strictLast G.F G.T G.N f s) true) p s ≤
      val (Falls.Mirror.Steady.right G.F G.T G.N G.rel G.D G.κ) (fun f s => ind (Beats G (Spent G s.2.1)
        (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) s.2)) p (h, m, γ, v) := by
  have steps : Falls.Mirror.Followed fun _ _ => True := fun E G s h m γ i run x₀ x z S _ =>
    (Classical.em (Falls.Mirror.Signing ((h.state i).run run) x)).elim
      (sign_steps' E G s h m γ i run x₀ x z S) (batch_steps' E G s h m γ i run x₀ x z S)
  have lost : (fixed G.D.query (pure false : Prog Query Query.Ans Bool)) true = 0 := PMF.pure_apply_of_ne _ _ (by decide)
  refine val_le_spoiled (fun s t => (G.Rel s t.1 t.2.1 t.2.2.1 ∧ Cached G t.2.1 t.2.2.2) ∧ Shown s) Spoiled (fun x _ => spoiled_lasts _ x)
    (fun f s b => ?_) ?_ ?_ p _ _ ⟨⟨r, held⟩, kept⟩
  · unfold strictLast; split_ifs
    · rw [fixed_last, decide_eq_false fun c => b ⟨c.2.1, c.2.2.1⟩]; simp
    · exact lost
  · rintro f s ⟨h, m, γ, v⟩ r
    by_cases c : Common.weight f.sig.h ≤ 55
    · rw [strictLast, if_pos c]; exact last_le r.1.1 r.2 v f c
    · rw [strictLast, if_neg c]; exact lost.trans_le zero_le
  · rintro x s ⟨h, m, γ, v⟩ F F' r good dead next
    refine le_trans (avg_le_avg (F' := fun y => if Shown y.2 then F y else 0) fun y u => (if_pos (kept_lasts r.2 _ x y u)).ge)
      (Falls.Mirror.Steady.moves r.1.1 r.1.2 steps good x _ F' (fun y s' b => ?_) fun y s' t' u => ?_)
    · rw [dead y s' b, ite_self]
    · dsimp only; split_ifs with c
      exacts [next y s' t' ⟨u, c⟩, zero_le]
end Graupel.Adaptive.After.Strong.Mirroring
