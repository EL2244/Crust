import Rime.BoundSessions.Proof.KeyGeneration.ShellOneBase
import Rime.BoundSessions.Proof.KeyGeneration.ShellRunOps
import Rime.Proof.KeyGeneration.ShellOneRun
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Late)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (bind_test ite_eq ite_ite some_unit)
end Rime.BoundSessions.Keygen.Shell
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (Open eo_bind ev)
end Rime.BoundSessions.Keygen.Shell.On
namespace Rime.BoundSessions.Keygen.Shell.One
export Rime.Keygen.Shell.One (ev_eval)
end Rime.BoundSessions.Keygen.Shell.One
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell.One
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.On
variable {G : Setting} {T : Signer G} {α β ι : Type} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {m : ℕ}
  {b b' : Box' T} {σ rs : Dig}
theorem wr_run {p : W T α} {a : α} (h : wr g C' ld p b = some (a, b')) : run g C' ld p.run b = (some a, b') := by
  unfold wr at h
  rcases e : ev g (p.run.serve (answer C' ld 0) b) with _ | ⟨_ | x, t⟩ <;> rw [e] at h <;> cases h
  exact ev_eval e
theorem run_text {p : Y T α} (h : Pub p.run) : run g C' ld (text i m p).run b = (Hop.eval (reads g i) p.run, b) := by
  have key (q : X T (Option α)) (h : Pub q) : run g C' ld (q.via (route i m)) b = (Hop.eval (reads g i) q, b) := by
    induction q with
    | ret b => rfl
    | draw => exact h.elim
    | ask z k ih =>
      rw [show (Prog.ask z k).via (route i m) = route i m z >>= fun r => (k r).via (route i m) from rfl, run_bind, route_pub h.1,
        run_pub, ih _ (h.2 _), eval_ask, reads_pub h.1]
  exact key p.run h
theorem text_coin (o : Open b) (h : On.Has g b m σ rs) (n : b.mine ≠ some m) (k : Dig) :
    wr g C' ld (text i m (H (.dealDraw k .coin))) b = some (at' g (.dealDraw rs .coin), b) :=
  text_via (g := g) (C' := C') (ld := ld) (i := i) (m := m) (x := .dealDraw k .coin)
    (y := .deal m .coin) (r := (at' g (.dealDraw rs .coin), b)) o (by simp [act, eo_dealOf h, Late, n, must]) (fun v => v.getD 0) rfl
theorem op_ek (o : Open b) (h : On.Has g b m σ rs) (k : b.kem m = none) (V : Dig) :
    wr g C' ld (OptionT.mk (call (Op.ek m V))) b =
      some ((G.W.kem.gen (at' g (.draw σ V .kem))).1, { b with kem := update b.kem m (some V) }) := by
  refine wr_op o (.ek m V) (r := (_, _)) ?_ rfl
  have := eo_kemOf (s := { b with kem := update b.kem m (some V) }) h (V := V) (by simp)
  obtain ⟨a, x, pid, h1, -⟩ := h
  simp only [act, eo_bind]
  rw [eo_must g ⟨k, by simp [h1]⟩, Option.bind_some, this]; rfl
theorem op_toss (o : Open b) (h : On.Has g b m σ rs) (k : b.toss = none) (n : b.mine = some m) (V cs ds) :
    wr g C' ld (OptionT.mk (call (Op.toss V cs ds))) b =
      some (at' g (.dealDraw rs .coin), { b with toss := some (at' g (.dealDraw rs .coin), V, cs, ds) }) := by
  refine wr_op o (.toss V cs ds) (r := (_, _)) ?_ rfl
  simp only [act, eo_bind, Nat.reduceLeDiff, if_false, coinOf]
  rw [eo_must g k, Option.bind_some, eo_got, n, Option.bind_some, eo_dealOf h]; rfl
theorem op_star (o : Open b) {ms : Party G → ℕ} (h : b.star = none ∧ b.mine = some (ms G.W.h) ∧
    ∀ a, Honest a → ms a ∉ b.past ∧ (b.made (ms a)).map (·.1) = some a) :
    wr g C' ld (OptionT.mk (call (Op.star ms))) b = some ((), { b with star := ms }) := by
  refine wr_op o (.star ms) (r := (_, _)) ?_ rfl
  simp only [act, eo_bind]; rw [eo_must g h]; rfl
theorem op_watch (o : Open b) (f : ι → Key) (l : List ι) :
    wr g C' ld (l.forM fun j => OptionT.mk (call (Op.watch (f j)))) b = some ((), { b with watched := (l.map f).reverse ++ b.watched }) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    have : wr g C' ld (OptionT.mk (call (Op.watch (f a)))) b = some ((), { b with watched := f a :: b.watched }) :=
      wr_op o (.watch (f a)) (r := (_, _)) rfl rfl
    rw [show (a :: l).forM (fun j => (OptionT.mk (call (Op.watch (f j))) : W T Unit)) =
      OptionT.mk (call (Op.watch (f a))) >>= fun _ => l.forM fun j => OptionT.mk (call (Op.watch (f j))) from rfl,
      wr_then this, ih (b := { b with watched := f a :: b.watched }) o]
    simp
theorem run_sign (o : Open b) (h : On.Has g b m σ rs) (V : Dig) (x : SecondEntry G) :
    run g C' ld (text i m do identitySign 0 "round" (← H (.round V 2 (number i) (← H (.entry (.two x))))) (← H (.draw 0 V .sig))).run b =
    (sigOf (reads g i) 0 "round" (flightOf (reads g i) V i x) (at' g (.draw σ V .sig)), b) := by
  rw [text_bind, run_then g C' ld (wr_run (text_H (x := .entry _) trivial)), text_bind,
    run_then g C' ld (wr_run (text_H (x := .round ..) trivial)), text_bind,
    run_then g C' ld (wr_run (text_sig o h 0 V)), identitySign, text_bind, run_then g C' ld (wr_run (text_host o 0)),
    run_text (pub_obind (pub_need _) fun _ => pub_obind (pub_test _) fun _ => pub_pure _)]
  exact congrArg (·, b) (eval_hostSign (reads g i) 0 "round" _ _)
theorem run_test (p : Description G) (mine : FirstEntry) (e : Party G → FirstEntry) : run g C' ld (text i m do
      let pid ← H (.description p)
      test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
      all (parties G) fun j => all ((above j).filter (sent j · = [])) fun k => do test ((e j).deal j k = some (← H (.dealDigest pid j k [])))
      view pid 1 fun j => .one (e j)).run b =
    (if Test₁ (reads g i) p i mine e then some (view₁ (reads g i) p e) else none, b) := by
  rw [run_text (pub_obind (pub_H (x := .description p) trivial) fun _ => pub_obind (pub_test _) fun _ => pub_obind
    (pub_all fun _ => pub_all fun _ => pub_obind (pub_H (x := .dealDigest ..) trivial) fun _ => pub_test _) fun _ => pub_view ..)]
  congr 1
  simp only [eval_optionBind, eval_H, eval_test, eval_all, eval_view, Option.bind_some, bind_test, ite_ite, some_unit]
  refine ite_eq ?_ fun _ => rfl
  simp [Test₁, parties]
theorem run_replyOne {p : Description G} {u : Up T} {mine : FirstEntry} {e : Party G → FirstEntry} (o : Open b) (h : On.Has g b m σ rs) (k : b.kem m = none)
    (t : Test₁ (reads g i) p i mine e) {run' : Option (Run G)}
    (c : let V := view₁ (reads g i) p e
      run g C' ld (if u.mine = some m then Keygen.found i m u V e else (·, u.run) <$> text i m (H (.dealDraw 0 .coin))).run
        { b with kem := update b.kem m (some V) } = (some (at' g (.dealDraw rs .coin), run'), b'))
    (o' : Open b') (h' : On.Has g b' m σ rs) :
    let V := view₁ (reads g i) p e; let x := secondOf (reads g i) σ rs V
    run g C' ld (replyOne p i m u mine e).run b =
      ((sigOf (reads g i) 0 "round" (flightOf (reads g i) V i x) (at' g (.draw σ V .sig))).map fun s =>
        (x, s, V, run'.map fun R => if R.ms i = m then { R with two := update R.two i (some x) } else R), b') := by
  intro V x
  have a := run_test (g := g) (C' := C') (ld := ld) (i := i) (m := m) (b := b) p mine e
  rw [if_pos t] at a
  rw [replyOne, run_then g C' ld a, run_then g C' ld (wr_run (op_ek o h k _))]
  have s := run_sign (C' := C') (ld := ld) (i := i) o' h' V x
  have fin : ∀ run', run g C' ld (do
      let sig ← text i m do identitySign 0 "round" (← H (.round V 2 (number i) (← H (.entry (.two x))))) (← H (.draw 0 V .sig))
      pure (x, sig, V, Option.map (fun R : Run G => if R.ms i = m then { R with two := update R.two i (some x) } else R) run') : W T _).run b' =
      ((sigOf (reads g i) 0 "round" (flightOf (reads g i) V i x) (at' g (.draw σ V .sig))).map fun s =>
        (x, s, V, Option.map (fun R : Run G => if R.ms i = m then { R with two := update R.two i (some x) } else R) run'), b') := by
    intro run'
    cases z : sigOf (reads g i) 0 "round" (flightOf (reads g i) V i x) (at' g (.draw σ V .sig)) <;> rw [z] at s
    · exact run_stop g C' ld s
    · exact run_then g C' ld s
  by_cases n : u.mine = some m
  · simp only [if_pos n] at c ⊢; exact (run_then g C' ld c).trans (fin run')
  · simp only [if_neg n] at c ⊢; exact (run_then g C' ld c).trans (fin run')
theorem run_fails {p : Description G} {u : Up T} {mine : FirstEntry} {e : Party G → FirstEntry} (t : ¬ Test₁ (reads g i) p i mine e) :
    run g C' ld (replyOne p i m u mine e).run b = (none, b) := by
  have a := run_test (g := g) (C' := C') (ld := ld) (i := i) (m := m) (b := b) p mine e
  rw [if_neg t] at a
  rw [replyOne]; exact run_stop g C' ld a
end Rime.BoundSessions.Keygen.Shell.One
