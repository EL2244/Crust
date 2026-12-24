import Graupel.Adaptive.Whole.Proof.MirrorTop
import Graupel.Resets.Proof.MirrorLast
import Graupel.Resets.Proof.MirrorReplyLow
import Graupel.Resets.Proof.MirrorWiden
/-! # Graupel under copies: the simulation at fixed tables, move by move -/
noncomputable section
namespace Graupel.Resets.Mirror
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Mirror (go go_map go_pure val_le_spoiled)
open Graupel.Resets.Wide (Memory Grows)
variable {E : Evaluator} {α β : Type} {R : α → β → Prop}

/-! ## Lists that are related entry by entry -/
theorem related_at {a b} (h : List.Forall₂ R a b) (i : ℕ) :
    (a[i]? = none ∧ b[i]? = none) ∨ ∃ u v, a[i]? = some u ∧ b[i]? = some v ∧ R u v := by
  induction h generalizing i with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons h _ ih => cases i; exacts [.inr ⟨_, _, rfl, rfl, h⟩, ih _]
theorem related_set {a b u v} (h : List.Forall₂ R a b) (e : R u v) (i : ℕ) : List.Forall₂ R (a.set i u) (b.set i v) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h t ih => cases i; exacts [.cons e t, .cons h (ih _)]

/-! ## The lists of calls -/
/-- The lists of n lie in those of n'. -/
def Inside (n n' : Notes E) : Prop := n.hashed ⊆ n'.hashed ∧ n.sealed ⊆ n'.sealed
theorem Inside.trans {n n' n'' : Notes E} (a : Inside n n') (b : Inside n' n'') : Inside n n'' :=
  ⟨List.Subset.trans a.1 b.1, List.Subset.trans a.2 b.2⟩
theorem inside_after (n : Notes E) (x : Call E) (y : x.Ans) :
    Inside n (n.after x y) ∧ Inside (Notes.after ⟨[], [], []⟩ x y) (n.after x y) := by
  rcases x with z | _ | ⟨_, _ | _ | ⟨_, _, u, _⟩⟩
  · cases z <;> simp [Inside, Notes.after]
  · simp [Inside, Notes.after]
  · simp [Inside, Notes.after]
  · simp [Inside, Notes.after]
  · cases u <;> simp [Inside, Notes.after]
namespace Scene
variable {G : Scene E} {s : Real E} {m : Memory E} {l : List (Thin E)}
/-- The code of party j gives its value at the tables, and the lists take up its calls. -/
theorem eval_noting (j : Party) (p : Code E α) (n : Notes E) : let r := eval G.D.cell (p.serve (noting G.F G.C (G.sec j)) n)
    r.1 = eval (G.code j) p ∧ Inside n r.2 ∧ ∀ z ∈ asked (G.code j) p, Inside (Notes.after ⟨[], [], []⟩ z (G.code j z)) r.2 := by
  induction p generalizing n with
  | ret a => exact ⟨rfl, ⟨List.Subset.refl _, List.Subset.refl _⟩, nofun⟩
  | draw q k ih => exact ih _ n
  | ask x k ih =>
    have e : eval G.D.cell ((Prog.ask x k).serve (noting G.F G.C (G.sec j)) n) =
        eval G.D.cell ((k (G.code j x)).serve (noting G.F G.C (G.sec j)) (n.after x (G.code j x))) :=
      (eval_bind _ (noting G.F G.C (G.sec j) x n) _).trans (by rw [noting, eval_map]; rfl)
    obtain ⟨a, b, c⟩ := ih (G.code j x) (n.after x (G.code j x))
    rw [e]
    refine ⟨a, (inside_after ..).1.trans b, fun z u => ?_⟩
    rcases List.mem_append.1 u with u | u
    · exact c z u
    · cases List.mem_singleton.1 u; exact (inside_after ..).2.trans b

/-! ## A start -/
theorem eval_begin {x : Start} (n : x.party ∉ G.C)
    (c : x.party ∈ x.task.signers ∧ G.T ≤ #x.task.signers ∧ ∀ k ∈ x.task.signers, k.val < G.N) :
    eval (G.code x.party) (begin (G.dealt x.party) x) = (.coinCommitment (G.commit x),
      (G.dealt x.party).put 0 (.coinCommitted x.task x.string (G.P.tid x.task) (G.opC x) (G.commit x))) := by
  have e : eval (G.code x.party) (coins (G.sec x.party) x.string .coinOpener ⟨G.P.tid x.task, 0, 0⟩) = G.opC x := by
    show eval G.D.cell (keyed G.F G.C (fun c => call (R := Cell.Ans) (Sum.inr c)) (G.sec x.party) x.party
      (.coins x.party x.string .coinOpener ⟨G.P.tid x.task, 0, 0⟩)) = _
    rw [keyed, if_neg n]
    exact if_pos (Prod.ext (min_self _) (max_self _))
  unfold begin
  dsimp only
  erw [if_pos c, eval_bind, eval_bind, e]
  rfl
theorem link_start {x : Start} {no} (e : m.slot x = some ⟨no, G.commit x⟩) : G.Link s m
    ⟨x, (G.dealt x.party).put 0 (.coinCommitted x.task x.string (G.P.tid x.task) (G.opC x) (G.commit x)), []⟩
    ⟨x, (Resets.dealt G.F G.T G.N G.P.T 0 0 x.party).put 0 (.coinCommitted x.task x.string (G.P.tid x.task) 0 (G.commit x)),
      [], none, fun _ => none⟩ := by
  have run (r : ℕ) (ρ : Run E) : update (fun _ => Run.idle) 0 ρ r = .idle ∨ r = 0 ∧ update (fun _ => Run.idle) 0 ρ r = ρ := by
    by_cases c : r = 0
    exacts [.inr ⟨c, c ▸ update_self ..⟩, .inl (update_of_ne c ..)]
  refine ⟨rfl, ?_, rfl, fun r _ _ _ _ _ u => ?_, fun r _ _ _ _ _ u => ?_, nofun, nofun, fun r _ _ _ _ _ _ u => ?_, fun r _ _ _ _ u => ?_,
    fun r u => ⟨by cases r; exacts [rfl, False.elim u], fun _ => rfl⟩⟩
  · refine congrArg (State.mk _ · _) (funext fun r => ?_)
    cases r <;> rfl
  all_goals rcases run r _ with q | ⟨-, q⟩ <;> cases q.symm.trans u
  exact ⟨rfl, rfl, rfl, no, e⟩

/-! ## One move -/
theorem Rel.move (stays : Stays) (keeps : Keeps) (steps : Stepped fun _ _ => True) (fits : G.Fits) (r : G.Rel s m l) (x : Move)
    (alive : G.Alive (G.left x s).2) : (G.right x (l, m)).1 = (G.left x s).1 ∧
      G.Rel (G.left x s).2 (G.right x (l, m)).2.2 (G.right x (l, m)).2.1 := by
  obtain ⟨sound, ext, hs, sl, ms, -⟩ := stays E G s x r.sound
  have low := r.low.widen ext hs sl ms
  have links {m'} (g : Grows m m') : List.Forall₂ (G.Link (G.left x s).2 m') s.world.procs l := r.links.imp fun _ _ h => h.widen g hs ms
  have same {out} (a : (G.left x s).1 = out) (b : (G.left x s).2.world.procs = s.world.procs) (c : G.right x (l, m) = (out, l, m)) :
      (G.right x (l, m)).1 = (G.left x s).1 ∧ G.Rel (G.left x s).2 (G.right x (l, m)).2.2 (G.right x (l, m)).2.1 := by
    rw [c]; exact ⟨a.symm, sound, low, b ▸ links (.refl m)⟩
  cases x with
  | oracle z => exact same (out := G.D.oracle z) rfl rfl (by cases z <;> rfl)
  | start x =>
    by_cases n : x.party ∈ G.C
    · refine same (out := .refused) ?_ ?_ ?_
      · simp only [left, host, hosting, if_pos n, eval_map, eval_pure]
      · simp only [left, host, hosting, if_pos n, eval_map, eval_pure]
      · simp only [right, fronting, n, not_true, false_and, if_false, go_pure]
    obtain ⟨v, -⟩ := eval_noting (G := G) x.party (begin (G.dealt x.party) x) s.notes
    by_cases c : x.party ∈ x.task.signers ∧ G.T ≤ #x.task.signers ∧ ∀ k ∈ x.task.signers, k.val < G.N
    swap
    · have e : begin (G.dealt x.party) x = pure (.refused, G.dealt x.party) := if_neg c
      refine same (out := .refused) ?_ ?_ ?_
      · simp only [left, host, hosting, if_neg n, eval_map, r.sound.dealt, e]; rfl
      · simp only [left, host, hosting, if_neg n, eval_map, r.sound.dealt, e]
        exact congrArg World.procs (if_pos rfl)
      · simp only [right, fronting, c, and_false, if_false, go_pure]
    rw [eval_begin n c] at v
    have out : (G.left (.start x) s).1 = .coinCommitment (G.commit x) := by
      simp only [left, host, hosting, if_neg n, eval_map, r.sound.dealt, v]
    have procs : (G.left (.start x) s).2.world.procs = s.world.procs ++ [⟨x, (G.dealt x.party).put 0
        (.coinCommitted x.task x.string (G.P.tid x.task) (G.opC x) (G.commit x)), []⟩] := by
      simp only [left, host, hosting, if_neg n, eval_map, r.sound.dealt, v, reduceCtorEq, if_false]
    have low' := keeps E G _ m (.coin x) fits sound alive low ⟨_, procs ▸ List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    obtain ⟨reply, no, slot⟩ := low.reply_coin ⟨mem_sdiff.2 ⟨c.1, n⟩, c.2.1⟩ low'.calm
    have e : G.right (.start x) (l, m) = (.coinCommitment (G.commit x), l ++ [⟨x, (Resets.dealt G.F G.T G.N G.P.T 0 0 x.party).put 0
        (.coinCommitted x.task x.string (G.P.tid x.task) 0 (G.commit x)), [], none, fun _ => none⟩], (G.ask (.coin x) m).2) := by
      simp only [right, fronting, if_pos (And.intro n c), go_map]
      erw [show (go G.below (wide (.coin x)) m).1 = some (G.commit x) from reply]
      rfl
    rw [e]
    exact ⟨out.symm, sound, low', procs ▸ List.rel_append (links (low.good.grows (G.ask_step m _))) (.cons (link_start slot) .nil)⟩
  | copy p =>
    rcases related_at (links (.refl m)) p with ⟨a, b⟩ | ⟨u, v, a, b, link⟩
    · refine same (out := .refused) ?_ ?_ ?_
      · simp only [left, host, hosting, a, eval_map, eval_pure, Option.elim_none]
      · simp only [left, host, hosting, a, eval_map, eval_pure, Option.elim_none]
      · simp only [right, fronting, b, go_pure, Option.elim_none]
    have out : (G.left (.copy p) s).1 = .done := by simp only [left, host, hosting, a, eval_map, eval_pure, Option.elim_some]
    have procs : (G.left (.copy p) s).2.world.procs = s.world.procs ++ [u] := by
      simp only [left, host, hosting, a, eval_map, eval_pure, Option.elim_some]
    have e : G.right (.copy p) (l, m) = (.done, l ++ [v], m) := by simp only [right, fronting, b, go_pure, Option.elim_some]
    rw [e]
    exact ⟨out.symm, sound, low, procs ▸ List.rel_append (links (.refl m)) (.cons link .nil)⟩
  | feed p n x =>
    rcases related_at (links (.refl m)) p with ⟨a, b⟩ | ⟨u, v, a, b, link⟩
    · refine same (out := .refused) ?_ ?_ ?_
      · simp only [left, host, hosting, a, eval_map, eval_pure]
      · simp only [left, host, hosting, a, eval_map, eval_pure]
      · simp only [right, fronting, b, go_pure]
    by_cases c : Takes v.used n x
    swap
    · have c' : ¬ Takes (u.past.map (·.run)) n x := link.used ▸ c
      refine same (out := .refused) ?_ ?_ ?_
      · simp only [left, host, hosting, a, if_neg c', eval_map, eval_pure]
      · simp only [left, host, hosting, a, if_neg c', eval_map, eval_pure]
      · simp only [right, fronting, b, if_neg c, go_pure]
    have c' : Takes (u.past.map (·.run)) n x := link.used ▸ c
    have sec : u.state.secrets = G.sec v.start.party := by rw [link.state]; rfl
    obtain ⟨y, -, noted⟩ := eval_noting (G := G) v.start.party (step u.state n x) s.notes
    have out : (G.left (.feed p n x) s).1 = (eval (G.code v.start.party) (step u.state n x)).1 := by
      simp only [left, host, hosting, a, if_pos c', eval_map, sec, y]
    have procs : (G.left (.feed p n x) s).2.world.procs =
        s.world.procs.set p (u.after n x (eval (G.code v.start.party) (step u.state n x))) := by
      simp only [left, host, hosting, a, if_pos c', eval_map, sec, y]
    have notes : (G.left (.feed p n x) s).2.notes =
        (eval G.D.cell ((step u.state n x).serve (noting G.F G.C (G.sec v.start.party)) s.notes)).2 := by
      simp only [left, host, hosting, a, if_pos c', eval_map, sec]
    obtain ⟨o, low', g, link'⟩ := steps keeps E G _ m u v n x fits sound alive low link c
      (procs ▸ List.mem_set (List.getElem?_eq_some_iff.1 a).1 _) (notes ▸ noted)
      (by rintro S rid I msg rfl; simp only [left, host, eval_map, List.mem_cons, true_or]) trivial
    have e : G.right (.feed p n x) (l, m) = let y := go G.below (thin G.P v n x) m; (y.1.1, l.set p y.1.2, y.2) := by
      simp only [right, fronting, b, if_pos c, go_map]
    rw [e]
    exact ⟨o.trans out.symm, sound, low', procs ▸ related_set (links g) link' p⟩
theorem rel_start : G.Rel G.leftStart .start [] :=
  ⟨⟨rfl, rfl, nofun, nofun, nofun, nofun⟩, ⟨Wide.good_start, nofun, nofun, nofun, nofun, nofun, nofun, fun _ _ _ _ h => (nomatch h), nofun, nofun,
    nofun, nofun, nofun, nofun, ⟨∅, rfl, nofun⟩, ⟨∅, rfl, nofun⟩, nofun, nofun⟩, .nil⟩
end Scene

/-- The simulation at fixed tables for any two verdicts, where the moves keep Inv on the left. The left side has lost once
it is sound and not alive. -/
theorem follows (stays : Stays) (keeps : Keeps) (batch : Stepped fun r x => ¬ Signing r x) (sign : Stepped Signing) (G : Scene E)
    (fits : G.Fits) (Inv : Real E → Prop) (inv : ∀ x s, Inv s → Inv (G.left x s).2) (start : Inv G.leftStart)
    {fin : α → Real E → ENNReal} {fin' : α → List (Thin E) × Memory E → ENNReal} (lost : ∀ f s, Inv s → ¬ G.Alive s → fin f s = 0)
    (ends : ∀ f s m l, Inv s → G.Rel s m l → fin f s ≤ fin' f (l, m)) (p : Prog Move Move.Reply α) :
    val (fun x s => .pure (G.left x s)) fin p G.leftStart ≤ val (fun x s => .pure (G.right x s)) fin' p ([], .start) := by
  have steps : Stepped fun _ _ => True := fun k E G s m p q r x a b c d e f g h i _ =>
    (Classical.em (Signing (q.state.run r) x)).elim (sign k E G s m p q r x a b c d e f g h i) (batch k E G s m p q r x a b c d e f g h i)
  refine val_le_spoiled (fun s t => Inv s ∧ G.Rel s t.2 t.1) (fun s => Inv s ∧ G.Sound s ∧ ¬ G.Alive s) (fun x s b r hr => ?_)
    (fun f s b => lost f s b.1 b.2.2) (fun f s t r => ends f s _ _ r.1 r.2) (fun x s t F F' r _ dead next => ?_) p _ _
    ⟨start, Scene.rel_start⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨inv x s b.1, (stays E G s x b.2.1).1, fun a => b.2.2 ((stays E G s x b.2.1).2.2.2.2.2 a)⟩
  · rw [avg_pure, avg_pure]
    by_cases alive : G.Alive (G.left x s).2
    · obtain ⟨o, r'⟩ := r.2.move stays keeps steps fits x alive
      exact (next _ _ _ ⟨inv x s r.1, r'⟩).trans_eq (congrArg (fun y => F' (y, _)) o.symm)
    · exact (dead _ _ ⟨inv x s r.1, (stays E G s x r.2.sound).1, alive⟩).trans_le zero_le
/-- The simulation at fixed tables, from its parts. -/
theorem simulated_of (stays : Stays) (keeps : Keeps) (batch : Stepped fun r x => ¬ Signing r x) (sign : Stepped Signing)
    (ends : Ends) : Simulated := fun E G p fits shared => by
  refine follows stays keeps batch sign G fits (fun _ => True) (fun _ _ => id) trivial
    (fun f s _ b => if_neg fun w => b (Scene.wins w).2.2.2.1) (fun f s m l _ r => ?_) p
  unfold indB
  by_cases w : G.leftEnd f s
  · rw [if_pos w, if_pos (ends E G s _ _ f fits shared r w)]
  · rw [if_neg w]; exact zero_le
end Graupel.Resets.Mirror
