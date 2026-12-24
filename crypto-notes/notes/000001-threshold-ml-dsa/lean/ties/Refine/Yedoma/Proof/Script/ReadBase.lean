import Refine.Yedoma.Statement.Script
import Refine.Yedoma.Proof.Request
import Refine.Yedoma.Proof.Sorting.Shapes
/-! # Replies as the code reads them, and the pieces -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma Classical
open _root_.seed_engine.program (Wire Public)
open Refine.SeedEngine (Words64 bit)
open Common (Bytes Vec Fq q)
variable [X : Engine] {S : Type}

theorem shown_run (r : X.Run) : shownBy seed_engine.run.Run.Insts.YedomaSignShown r = replies r := rfl
theorem shown_relay (c : X.Relay) : shownBy seed_engine.relay.Relay.Insts.YedomaSignShown c = relayed c := rfl
namespace Read
omit X in
theorem shown_bits {I : sign.Shown S} {x : S} {p : Public} {l : List U64} (h : (shownBy I x).bits p = some l) :
    ∃ s, I.bits x p = ok s ∧ s.val = l ∧ l.length < lanes := by
  obtain ⟨s, e, e'⟩ := Option.bind_eq_some_iff.1 h
  unfold someWords at e'
  split_ifs at e' with hs
  cases e'
  exact ⟨s, returns_eq_some.1 e, rfl, hs⟩
omit X in
theorem shown_residues {I : sign.Shown S} {x : S} {p : Public} {m : ℕ} {l : List ℕ} (h : (shownBy I x).residues m p = some l) :
    ∃ s, I.residues x p = ok s ∧ nats s.val = l ∧ s.val.length < lanes ∧ ∀ a ∈ l, a < m := by
  obtain ⟨s, e, e'⟩ := Option.bind_eq_some_iff.1 h
  unfold someUnder at e'
  split_ifs at e' with hs
  cases e'
  refine ⟨s, returns_eq_some.1 e, rfl, hs.1, fun a ha => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  exact hs.2 y hy

omit X in
/-- A fold in Option is a fold of steps on no state. -/
theorem lift_foldlM {α γ : Type} (f : α → γ → Option α) (l : List γ) (a b : α) (h : l.foldlM f a = some b) :
    l.foldlM (m := Does Unit) (fun a c u => (f a c).map (·, u)) a () = some (b, ()) := by
  induction l generalizing a with
  | nil => simpa using h
  | cons c l ih =>
    obtain ⟨a', e, e'⟩ := Option.bind_eq_some_iff.1 h
    exact run_foldlM_cons.2 ⟨a', (), by simp [e], ih a' e'⟩
omit X in
theorem lift_mapM {α γ : Type} (f : γ → Option α) (l : List γ) (m : List α) (h : l.mapM f = some m) :
    l.mapM (m := Does Unit) (fun c u => (f c).map (·, u)) () = some (m, ()) := by
  induction l generalizing m with
  | nil => simpa using h
  | cons c l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, e, m', e', rfl⟩ := h
    exact run_mapM_cons.2 ⟨a, (), by simp [e], m', (), ih m' e', rfl⟩

theorem run_get (s : Script) : (get : Script.Grows Script) s = some (s, s) := rfl
theorem run_attempt {a : ℕ} {s : Script} {r} : Script.attempt a s = some r ↔ ∃ h : a < s.tries.length, r = (s.tries[a], s) := by
  simp [Script.attempt, run_get]
theorem run_places {a part : ℕ} {s : Script} {r} : Script.places a part s = some r ↔
    ∃ h : a < s.tries.length, ∃ h' : part < s.tries[a].parts.length, r = (s.tries[a].parts[part], s) := by
  simp only [Script.places, run_bind, run_attempt, run_entry]
  constructor
  · rintro ⟨t, s', ⟨h, e⟩, h', rfl⟩; cases e; exact ⟨h, h', rfl⟩
  · rintro ⟨h, h', rfl⟩; exact ⟨_, _, ⟨h, rfl⟩, h', rfl⟩
theorem run_reply {α : Type} {o : Option α} {s : Script} {r} : Script.reply o s = some r ↔ ∃ a, o = some a ∧ r = (a, s) := by
  simp [Script.reply, eq_comm]
theorem run_setTry (a : ℕ) (t : Try) (s : Script) : Script.setTry a t s = some ((), { s with tries := s.tries.set a t }) := rfl
omit X in
theorem forM_as_fold {σ γ : Type} (f : γ → Does σ Unit) (l : List γ) : l.forM f = l.foldlM (fun _ c => f c) () := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [List.forM_eq_forM, List.forM_cons, List.foldlM_cons] at ih ⊢; rw [ih]

end Read
open Read

theorem opened_follows (I : sign.Shown S) (c : sign.Script) (x : S) :
    Tells (sign.Script.opened I c x) ((Script.of c).opened (shownBy I x)) (nats ·.val = ·) := by
  intro b hb
  unfold Script.opened at hb
  split_ifs at hb with hl
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hb
  have hl : c.pieces.val.length ≤ 32 := hl
  unfold sign.Script.opened sign.Script.opened_loop
  refine map_follows _ _ c.pieces.val (fun out y _ => nats out.val = y.flatten ∧ out.val.length ≤ y.length * lanes) _ _ _ (by simp)
    (lift_mapM _ _ _ hm) (by simp [nats]) ?_ ?_
  · rintro i it it' out y t z u hi e hy ⟨h1, h2⟩ hz
    obtain ⟨z', hz', e'⟩ := Option.map_eq_some_iff.1 hz
    cases e'
    obtain ⟨s, es, rfl, hs, -⟩ := shown_residues hz'
    simp only [sign.Script.opened_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    rw [hp, es, bind_tc_ok]
    have : y.length * lanes ≤ 32 * lanes := Nat.mul_le_mul_right _ (by omega)
    have big := usize_big
    simp only [lanes] at this hs h2
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) out s (by omega) as ⟨o, ho⟩
    try refine ⟨_, rfl, ?_⟩
    refine ⟨by rw [ho, List.flatten_append, ← h1]; simp [nats], ?_⟩
    simp only [ho, List.length_append, List.length_singleton, lanes]; omega
  · rintro it it' out e ⟨h1, -⟩
    simp [sign.Script.opened_loop.body, e, h1]

end Refine.Yedoma.Sign
