import MoulinUnaided.Requests.Tries.Proof.Board
/-! # The exchange moves into the adversary, and one table is two -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Tries
open MoulinUnaided.Lists (τ' rounds' State lists model' protocol')
open Active hiding Ora inner
open Active (Ora)
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open IdealSigner (Oracle)
open Suite
open OneKey (seat collision_eq)
open EngineWire (Limits Read)
open EngineWire.Apart (Sides Cut marking)
open Crossed (Side)
variable {G : ℕ} {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α : Type}
theorem right_eq (B : Beside (heard G Q T L n) T.suite (fun _ : Side (plan T) => Unit) (Forgery τ')) :
    Prod.fst <$> (aside (fun _ => unif T.suite.Stream) (Channels.Apart.game (board G Q T L n) C (watched G Q T L n)
      fun x => Prod.fst <$> (B x).serve (within (τ := τ') doubled) ())).serve early' (.init, fun _ => none) =
    ((readGame (board G Q T L n) C (logged ((board G Q T L n).bearing.unanswered 4)) B).serve right (⊥, fun _ => none, .init, fun _ => none)).bind
      fun r => .ret (r.1 ∧ ¬ r.2.2.2.1.late) := by
  unfold aside Channels.Apart.game
  rw [serve_map, serve_map, serve_map, lower_eq _ (⊥, fun _ => none, .init, fun _ => none),
    show watched G Q T L n = fun a w => logged ((board G Q T L n).bearing.unanswered 4) a w >>= _ from rfl, read_then (τ := τ'), ← read_serve (τ := τ'), serve_seq, serve_map,
    serve_serve_pair]
  generalize readGame (board G Q T L n) C (logged ((board G Q T L n).bearing.unanswered 4)) B = N
  simp only [Functor.map_map, bind_map_left, _root_.map_bind]
  rw [← serve_abs (fun u : Rhs T => ((), u)) (h := right) (fun _ _ => by rw [right, Functor.map_map]) N (⊥, fun _ => none, .init, fun _ => none), bind_map_left]
  rfl
theorem split_le (B : Beside (heard G Q T L n) T.suite (fun _ : Side (plan T) => Unit) (Forgery τ'))
    (hB : (readGame (board G Q T L n) C (logged ((board G Q T L n).bearing.unanswered 4)) B).Calls stray 0) :
    (Env.random Oracle.law).Pr (aside (fun _ => unif Stream) (Crossed.apart
      ((readGame (board G Q T L n) C (logged ((board G Q T L n).bearing.unanswered 4)) B).via sides))) ≤
    (env _).Pr (aside (fun _ => unif T.suite.Stream) (Channels.Apart.game (board G Q T L n) C (watched G Q T L n)
      fun x => Prod.fst <$> (B x).serve (within (τ := τ') doubled) ())) := by
  rw [env_pr, left_eq, right_eq]
  generalize readGame (board G Q T L n) C (logged ((board G Q T L n).bearing.unanswered 4)) B = N at hB ⊢
  exact Prog.Le.pr _ (half_serve (Rel := Tied) tied_step _ hB ⟨fun _ _ => by simp, fun _ _ => by simp [Sides.init], fun _ _ => False.elim, id, fun _ _ => rfl, fun _ _ => rfl⟩
    _ _ fun r r' e => .ret fun w => ⟨e.1 ▸ w.1, fun l => w.2 (e.2.late l)⟩)
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each in
theorem read_fits (hF : EngineWire.Forgets) {X : Type} {RX : X → Type} (B : Beside (heard G Q T L n) T.suite RX (Forgery τ'))
    (hB : ∀ w, (B w).Calls (Sum.elim (realMoves (τ := τ') (fun y => stray (T := T) (.inl (.inl y))) false fun _ => false) fun _ => false) 0) :
    (readGame (board G Q T L n) C (logged ((board G Q T L n).bearing.unanswered 4)) B).Calls
      (Sum.elim (Sum.elim (fun y => stray (T := T) (.inl (.inl y))) fun _ => false) fun _ => false) 0 := by
  let o : Ora (Z.setup C R) → Bool := fun y => stray (T := T) (.inl (.inl y))
  have inn {β : Type} (p : Prog Oracle Oracle.Answer β) : (Active.inner (G := Z.setup C R) p).Calls o 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
  refine read_calls (τ := τ') (o := o) _ C _ _ ?_ (fun a w => ?_) (fun i k x c s => ?_) (fun bad c y z => ?_) hB
  · refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ _ => trivial) fun _ => trivial
    exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> first | trivial | exact fun _ => trivial) (.none _ 0)
  · exact Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) (inn _) fun _ => trivial) fun _ => trivial
  · exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)
  · rcases y with _ | _ | _ | y
    · exact (inn _).map
    · trivial
    · trivial
    · refine .ite trivial (Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (fun x w => ?_) (hF _ _ _ _ _ _ _ y _).2 _))
      rcases x with x | x
      exacts [inn _, ⟨(one_mul _).ge, fun _ => trivial⟩]
variable {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32)
variable (G) in
def declaring (A : Player Q T L n κ σ X α) : Beside (heard G Q T L n) T.suite (fun _ : Side (plan T) => Unit) α := fun x =>
  sample drawAll >>= fun w => Prod.fst <$> (upward G A x).serve (within (dealer party F₀ w)) (fun _ => none, fun _ => none)
theorem judged_same (win) (A : Player Q T L n κ σ X α) : (Crossed.judged party F₀ (game win A)).Same
    ((readGame (board G Q T L n) C (logged win) (declaring G party F₀ A)).via sides) := by
  refine .trans (.of_eq ?_) ((read_draw (board G Q T L n) C (logged win) drawAll fun w x => Prod.fst <$>
    (upward G A x).serve (within (dealer party F₀ w)) (fun _ => none, fun _ => none)).via sides)
  rw [via_bind, via_sample]
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  rw [← read_serve (τ := τ'), via_map, via_serve, game, serve_map, serve_serve_pair, serve_via, Functor.map_map, Functor.map_map,
    show ((fun _ => none, fun _ => none) : _ × _) = Prod.swap ((fun _ => none, fun _ => none) : Dealt T κ σ X) from rfl,
    ← serve_abs Prod.swap (h := fun x s => (beneath (dealer party F₀ w) x s).via sides), Functor.map_map]
  rintro (((z | (_ | _) | ⟨i, x⟩) | y | ⟨s, a, u, c⟩) | ⟨i, h, x⟩) ⟨U, V⟩
  iterate 4 rfl
  · simp only [beneath, dealer, via_map, public_via', Functor.map_map]
    simp only [Prog.serve, Crossed.judge, KeyChain.siding, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left, Prod.swap]
  · simp only [beneath, dealer, Prog.serve, Crossed.judge, Prod.swap]
    split_ifs
    iterate 2
      simp only [Prog.serve, KeyChain.siding, KeyChain.publicSide, Prog.pure_eq, Prog.bind_ret_left, *, if_true, if_false]
      simp only [Prog.map_eq, Prog.via, Prog.bind, Prog.serve, sides, KeyChain.siding]
      congr!
    rfl
  · rfl
theorem alone_eq (A : Player Q T L n κ σ X (Forgery τ')) :
    alone G party F₀ A = fun x => Prod.fst <$> (declaring G party F₀ A x).serve (within (τ := τ') doubled) () := by
  funext x
  rw [alone, declaring, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  dsimp only
  rw [serve_map, serve_serve_pair, upward, serve_via, Functor.map_map, Functor.map_map,
    ← serve_abs (·, ()) (h := passing G party F₀ w), Functor.map_map]
  rintro (x | y | ⟨s, a, u, c⟩) U
  · rcases x with _ | _ | _ | _ <;> rfl
  · simp only [Prog.serve, passing, within, dealer, via_map, public_via', serve_map, KeyChain.public_serve, Functor.map_map]
    simp only [Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
  · simp only [passing, within, dealer, Prog.serve]
    split_ifs <;> rfl
variable (A : Player Q T L n κ σ X (Forgery τ'))
theorem clash_le : collision (.random IdealSigner.Oracle.law) (fun x => pure (flat T x)) (Crossed.toClash (flat T)
    (Crossed.apart (Crossed.judged party F₀ (game ((board G Q T L n).bearing.unanswered 4) A)))
    (.inr (.pad, 0, 0, (.inl ⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))) ≤ collisions G party F₀ A := by
  rw [collisions, collision_eq, collision_eq, toHash, Functor.map_map]
  refine Env.pr_mono_map _ _ fun x _ h => ?_
  have ex := clash h.1 h.2
  rw [dif_pos ex]
  exact ex.choose_spec.2.2
attribute [local irreducible] readGame in
theorem no_stray (hR : Readers) (hF : EngineWire.Forgets) :
    (readGame (board G Q T L n) C (logged ((board G Q T L n).bearing.unanswered 4)) (declaring G party F₀ A)).Calls stray 0 := by
  refine (Prog.Calls.or (read_fits hF (declaring G party F₀ A) fun w => ?_) ((hR τ' _ _ _ _ _ _ _ _ _ C _).2 _)).of_le (by rintro ((_ | _) | _) <;> simp [stray])
  refine .sample_bind fun v => Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0)
    (o := Sum.elim (realMoves (τ := τ') (fun y => stray (T := T) (.inl (.inl y))) false fun _ => false) fun _ => false) (fun y U => ?_)
    (Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => ?_) (.none _ 0)) _)
  · rcases y with y | (_ | _ | ⟨j, c, x⟩) | ⟨s, a, u, c⟩
    · exact ⟨(one_mul _).ge, fun _ => trivial⟩
    · trivial
    · trivial
    · simp only [within, dealer, via_map, public_via', KeyChain.publicSide, byOrigin, Suite.lookup]
      cases Channels.slotOf (fun s => (v.2 s).1) j c none; · trivial
      simp only [Option.elim]; split; exacts [trivial, fun _ => trivial]
    · simp only [within, dealer]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial]
  · rcases y with (_ | _ | _ | ⟨_, _ | _⟩) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
end MoulinUnaided.Requests.Tries
