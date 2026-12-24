import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries.LinksCalls
/-! # The cell of h and the game that holds the move apart: the run of h in the engine -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry.Link
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Moulin.Engine (Crs Trapdoor FirstDraws)
open Net (Seat Base World)
open Rounds (Joint Calm moves tags tested)
set_option exponentiation.threshold 600

/-! ## Results on the supports -/
section
variable {Q α β σ : Type} {R : Q → Type}
def Ends (G : α → Prop) : Prog Q R α → Prop
  | .ret a => G a
  | .draw l k => ∀ a ∈ l.support, Ends G (k a)
  | .ask _ k => ∀ r, Ends G (k r)
theorem Ends.bind {G : α → Prop} {G' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (e : Ends G p) (k : ∀ a, G a → Ends G' (f a)) :
    Ends G' (p >>= f) := by
  induction p with
  | ret a => exact k a e
  | draw l g ih => exact fun a m => ih a (e a m)
  | ask x g ih => exact fun r => ih r (e r)
theorem ends_all (p : Prog Q R α) : Ends (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l g ih => exact fun a _ => ih a
  | ask x g ih => exact ih
theorem Ends.then {G' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (k : ∀ a, Ends G' (f a)) : Ends G' (p >>= f) :=
  (ends_all p).bind fun a _ => k a
theorem Ends.ite {G : α → Prop} {c : Prop} [Decidable c] {p p' : Prog Q R α} (e : Ends G p) (e' : Ends G p') : Ends G (if c then p else p') := by
  split_ifs <;> assumption
theorem Ends.law {G : α → Prop} {g : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} (e : Ends G p) (s) : ∀ r ∈ (lawWith g p s).support, G r.1 := by
  induction p generalizing s with
  | ret a => intro r m; rwa [mem_lawWith_pure.1 m]
  | draw l k ih => intro r m; obtain ⟨a, q, m'⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih a (e a q) s r m'
  | ask x k ih => intro r m; obtain ⟨a, -, m'⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih a.1 (e _) _ r m'
end
variable {T N : ℕ} {J : Joint N} {E : Evaluator} {F : Primitives E} (h : Seat N) (s : Crs (Base N)) (π : Trapdoor (Base N))

/-! ## The run of h -/
/-- h has one run at most, and a run that has ended waits for nothing. -/
def Sane (w : World N) : Prop := (w.runs h).length ≤ 1 ∧ ∀ a ∈ w.runs h, a.kept.isSome → a.wait = none
def Shape (w w' : World N) : Prop := (Sane h w → Sane h w') ∧ ∀ a, w.runs h = [a] → a.wait = none → w'.runs h = [a]
variable {h s π}
theorem Shape.of_runs {w w' : World N} (e : w'.runs h = w.runs h) : Shape h w w' := ⟨fun q => by rwa [Sane, e], fun _ q _ => e.trans q⟩
theorem settle_runs {w : World N} {j i z p r} (m : r ∈ (NetBack.settle w j i z p).support) :
    ∃ x : Net.Run N, (x.kept.isSome → x.wait = none) ∧ r.2.runs = update w.runs j ((w.runs j).set i x) := by
  obtain ⟨⟨(_ | _) | _, _⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exacts [⟨⟨z, none, none⟩, fun _ => rfl, rfl⟩, ⟨⟨z, none, _⟩, fun _ => rfl, rfl⟩, ⟨⟨z, _, none⟩, fun m => (Bool.false_ne_true m).elim, rfl⟩]
theorem goes_shape {w : World N} {j i a c x r} (run : (w.runs j)[i]? = some a) (live : a.wait ≠ none)
    (m : r ∈ (NetBack.goes N j i c x a w).support) : Shape h w r.2 := by
  obtain ⟨z, good, e⟩ := settle_runs m
  by_cases q : h = j
  swap
  · exact .of_runs (e ▸ update_of_ne q ..)
  subst q
  have e' : r.2.runs h = (w.runs h).set i z := e ▸ update_self ..
  refine ⟨fun v => ⟨by rw [e', List.length_set]; exact v.1, fun b l => ?_⟩, fun b one none => ?_⟩
  · rw [e'] at l; exact (List.mem_or_eq_of_mem_set l).elim (v.2 b) fun l => l ▸ good
  · rw [one] at run; exact (live (List.mem_singleton.1 (List.mem_of_getElem? run) ▸ none)).elim
theorem begin_runs {w : World N} {j r} (empty : w.runs j = []) (m : r ∈ (NetBack.begin N s j 0 (w.fresh j)).support) :
    ∃ x : Net.Run N, (x.kept.isSome → x.wait = none) ∧ r.2.2.runs = update w.runs j [x] := by
  obtain ⟨⟨_ | _, t⟩, -, m₁⟩ := (PMF.mem_support_bind_iff ..).1 m
  · obtain ⟨z, m₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₁
    obtain ⟨x, good, e⟩ := settle_runs m₂
    exact ⟨x, good, e.trans (by simp only [World.fresh, update_self, update_idem, empty, List.nil_append, List.set_cons_zero])⟩
  · rw [(PMF.mem_support_pure_iff ..).1 m₁]
    exact ⟨⟨[], none, none⟩, fun _ => rfl, by simp only [World.fresh, empty, List.nil_append]⟩

/-! ## The reading of h -/
variable (h s π) in
def reading (a : Net.Run N) (f : List (Option (FirstDraws (Base N)))) : Option Keygen.Whole.Held :=
  NetBack.total s π (· = h) ⟨fun _ => [a], [], fun _ => [], false⟩ (fun _ => f) ∅ a.dg
theorem total_eq {w : World N} {a} (one : w.runs h = [a]) {C : Finset Party} (safe : h.party ∉ C) (f) :
    NetBack.total s π (· = h) w f C a.dg = reading h s π a (f h) := by
  unfold reading NetBack.total
  refine congrArg (List.findSome? · _) (funext fun j => ?_)
  by_cases q : j = h
  · subst q; simp only [one, safe, notMem_empty]
  · simp only [q, false_and, guard, if_false, failure, Option.bind_eq_bind, Option.bind_none, Option.bind_fun_none]

/-! ## The moves that call tosses and tags alone -/
variable (s) (w : World N)
theorem calm_tags (l i e z x) : Calm Aside (fun _ => True) (tags (near T F J s w).tag l i e z x) :=
  .each fun _ => .ite ⟨trivial, fun _ => trivial⟩ trivial
theorem calm_tested (C l i e z x t) : Calm Aside (fun _ => True) (tested (near T F J s w).tag C l i e z x t) :=
  .map (.each fun _ => .ite ⟨trivial, fun _ => trivial⟩ trivial) fun _ => trivial
theorem calm_toss (x) : Calm Aside (fun _ => True) ((near T F J s w).toss x) := ⟨trivial, fun _ => trivial⟩
theorem calm_emit (u j i l ns z y) : Calm Aside (·.2.went = u.went) (Rounds.emit (near T F J s w) u j i l ns z y) := by
  unfold Rounds.emit
  exact .bind (.elim trivial fun _ => .map (calm_toss ..) fun _ => trivial) fun x => .bind (.elim trivial fun _ => calm_tags ..) fun _ => rfl
/-- Neither a call of the later rounds, nor a start, nor a pass. -/
def Inner : Rounds.Move T J F → Prop | .late _ | .start _ | .pass .. => False | _ => True
theorem calm_moves (C) (x : Rounds.Move T J F) (u) (m : Inner x) : Calm Aside (·.2.went = u.went) (moves 1 (near T F J s w) C x u) := by
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨s, j⟩ <;> try exact m.elim
  · exact .ite rfl (.bind (calm_toss s w (.commit ..)) fun _ => .bind (calm_toss s w (.commit ..)) fun _ =>
      .bind (calm_toss s w (.commit ..)) fun _ => Eq.refl u.went)
  · refine .elim rfl fun ⟨y, e, ns⟩ => .ite rfl (.bind (.elim trivial fun _ => calm_tested ..) fun ok => .ite rfl
      (.bind (.elim trivial fun _ => ⟨trivial, fun _ => trivial⟩) fun x => .elim rfl fun x y => ?_))
    exact calm_emit ..
  · exact ⟨trivial, fun _ => rfl⟩
  · exact .ite ⟨trivial, fun _ => rfl⟩ rfl
  · rfl
  · exact .ite ⟨trivial, fun _ => rfl⟩ rfl
theorem ends_moves (C) (x : Rounds.Move T J F) (u : Rounds.Front J) (m : Inner x) :
    Ends (fun r => Shape h u.world r.2.world) (moves 1 (near T F J s w) C x u) := by
  have same : Shape h u.world u.world := .of_runs rfl
  rcases x with x | j | ⟨j, i, ns⟩ | ⟨j, i, r, held, t, names⟩ | ⟨j, i, t⟩ | x | z | j | ⟨s, j⟩ <;> try exact m.elim
  · exact .ite same fun _ _ _ => same
  · show Ends _ (Option.elim _ _ _)
    rcases run : (u.world.runs j)[i]? with _ | a
    · exact same
    rcases live : a.wait with _ | y
    · rw [Option.bind_some, live]; exact same
    rw [Option.bind_some, live, Option.bind_some]
    cases (u.lines j i).nonces
    · exact same
    refine .ite same (.then _ fun ok => .ite same (.then _ fun x => ?_))
    cases x
    · exact same
    intro z q
    show Ends _ (Rounds.emit _ u j i _ _ _ z)
    unfold Rounds.emit
    exact .then _ fun _ => .then _ fun _ => goes_shape run (live ▸ nofun) q
  · exact fun _ => same
  · exact .ite (fun _ => same) same
  · exact same
  · exact .ite (fun _ => same) same
end Graupel.Adaptive.Keygen.RoundsBack.Carry.Link
