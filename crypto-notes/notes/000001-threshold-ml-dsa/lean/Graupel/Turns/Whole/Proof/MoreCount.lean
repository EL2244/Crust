import Graupel.Proof.UpCountLate
import Graupel.Turns.Whole.Proof.CountControl
/-! Graupel with tokens: the calls of the layer toHanded, counted. -/
open Common.Hop
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens
open Classical Finset Function Graupel.Proof.Games Common
open Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Up (Counts calls_lot calls_opens calls_test calls_then calls_digest calls_steer calls_streams steps_of unmarked)
open Common (Layer onBelow Nothing)
open Common.Hop (Weigh)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters)
variable {E : Engine} {S : Setup E} (R : Rosters S) (N : Links S) (C : Caps) (α : Type) {d a w : ℕ}

attribute [local irreducible] Late.look
theorem calls_looking {c : Held.Ask S → Bool} (s : Late C S) (st y) : Law.Calls (onBelow c) (s.look st y) 0 := by
  rcases Classical.em (∃ x h, s.lots.stage h = .opened st (y, x)) with h | h
  · rw [Late.look, dif_pos h]; trivial
  · rw [Late.look, dif_neg h]; exact calls_call _ le_rfl
/-- The calls that send nothing below: oracle calls and tests of openers. -/
def Op.light : Op C S → Bool | .ora _ | .test .. => true | _ => false
theorem host_toHanded {c : Held.Ask S → Bool}
    (sent : ∀ x : Held.Ask S, ¬ x.isOra → Law.Calls (onBelow c) (call (Sum.inl x) : Lower C S _) a) (T) (x : Op C S) (s)
    (hx : ¬ x.isOra) : Law.Calls (onBelow c) (imitating R N T x s) (2 * a * (!x.light).toNat) := by
  have le : a ≤ 2 * a * 1 := by omega
  have looks (s : Late C S) (P st L) : Law.Calls (onBelow c) (s.looks P st L) 0 := by
    unfold Late.looks; exact calls_each (n := 0) fun k => calls_ite (calls_looking C s _ _) trivial
  have opening (s : Late C S) (h x) : Law.Calls (onBelow c) (s.opening h x) 0 := Law.calls_map.2 (calls_opens ..)
  have sum (U) (x : Up.Tokens.Sums.Call) (hx : ¬ x.isOra) : Law.Calls (onBelow c) (summed (C := C) (S := S) U x) a :=
    sent (.sum x ..) hx
  rcases x with z | ⟨r, j, U⟩ | ⟨r, j, U, L⟩ | _ | ⟨t, B⟩ | ⟨t, W, m⟩ | _ | _ | _ | x
  · exact (hx rfl).elim
  all_goals simp only [imitating]
  · cases Option.filter _ (handle (C := C) (E := E) none r)
    exacts [trivial, calls_then (calls_lot ..) (Nat.zero_le _)]
  · cases handle (C := C) (E := E) none r
    · trivial
    · refine calls_le (n := a) (calls_ite ?_ (Law.calls_map.2 (calls_sample _))) (fun _ => opening ..) le
      exact calls_le (looks ..) (fun _ => calls_add (m := 0) (sum _ _ Bool.false_ne_true) fun _ _ _ => trivial) (by omega)
  · exact calls_then (calls_test _ (fun _ => by exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) ..) (Nat.zero_le _)
  · cases t.handle (C := C)
    exacts [trivial, calls_then (calls_lot ..) (Nat.zero_le _)]
  · cases t.handle (C := C)
    · trivial
    · refine calls_le (n := a) (calls_ite ?_ (calls_sample _)) (fun _ => opening ..) le
      exact calls_le (looks ..) (fun _ => calls_add (m := 0) (sum _ _ Bool.false_ne_true) fun _ => trivial) (by omega)
  · exact Law.calls_map.2 (calls_ite (calls_then (sum _ _ Bool.false_ne_true) le) (calls_sample _))
  · exact Law.calls_map.2 (calls_ite (calls_then (sum _ _ Bool.false_ne_true) le) (calls_sample _))
  · exact calls_le (m := a) (calls_ite (sum _ _ Bool.false_ne_true) (Law.calls_map.2 (sent (.token ..) Bool.false_ne_true)))
      (fun _ => calls_ite (Law.calls_map.2
      (calls_ite (Law.calls_map.2 (sum _ _ Bool.false_ne_true)) (calls_sample _))) trivial) (show a + a ≤ 2 * a * 1 by omega)
  · exact calls_then (sent _ (by cases x <;> exact Bool.false_ne_true)) le
theorem steps_toHanded {c : Held.Ask S → Bool}
    (up : ∀ z, Law.Calls (onBelow c) (call (Sum.inl (Held.Ask.sum (.ora z) 0 0)) : Lower C S _) d)
    (sent : ∀ x : Held.Ask S, ¬ x.isOra → Law.Calls (onBelow c) (call (Sum.inl x) : Lower C S _) a) (room : 2 * a + 3 * d ≤ w) :
    (toHanded R N C α).Steps Op.isOra (onBelow c) (fun _ => True) w := by
  refine steps_of (fun _ => ?_) (fun x s hx => calls_then (host_toHanded R N C sent _ x _ hx) ?_) fun _ _ => trivial
  · exact calls_le (up _) (fun _ => calls_add (up _) fun _ => calls_add (m := 0) (up _) fun _ => trivial) (by omega)
  · have := x.light.not.toNat_le; nlinarith
theorem counts_toHanded : Counts (toHanded R N C α) Op.isOra Held.Ask.isOra (max · 2) 3 2 where
  some := ⟨(Classical.arbitrary _, ⟨.start _, 0, [], 0, 0, fun _ _ => none, fun _ _ _ => none, 0, fun _ => none, []⟩)⟩
  profile x s hx := by
    rcases x with (z | y) | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try cases hx
    · exact ⟨call (Sum.inl (Held.Ask.sum (.ora z) 0 0)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
    · refine ⟨s.2.lots.read cell y.1 y.2, Functor.map_map .., fun k => weigh_mono (n := 2) ?_ (le_max_right ..)⟩
      unfold Commit.State.read; cases s.2.lots.place y.1 y.2
      exacts [trivial, ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]
  calls := steps_toHanded R N C α (d := 1) (a := 0) (fun _ => calls_one _) (fun _ hx => calls_call _ (unmarked hx)) le_rfl
  sends := steps_toHanded R N C α (d := 0) (a := 1) (fun _ => calls_call _ le_rfl) (fun _ _ => calls_one _) le_rfl
/-- A layer that sends w messages for each message above, and none in its other steps. -/
theorem sends_run {I Q α I' Q' α' : Type} {V : Q → Type} {V' : Q' → Type} (L : Layer I V α I' V' α') {o : Q → Bool} {o' : Q' → Bool}
    (first : ∀ i, Law.Calls (onBelow (!o' ·)) (L.first i) 0)
    (host : ∀ x s, Law.Calls (onBelow (!o' ·)) (L.host x s) (w * (!o x).toNat))
    (last : ∀ a s, Law.Calls (onBelow (!o' ·)) (L.last a s) 0) {A M} (u : Sends o A M) : Sends o' (L.run A) (w * M) := by
  have all (p : Prog Q V α) : ∀ (s : L.σ) n, Law.Calls (!o ·) p n →
      Law.Calls (onBelow (!o' ·)) ((p.serve L.host s).bind fun r => L.last r.1 r.2) (w * n) := by
    induction p with
    | ret b => exact fun _ _ _ => Law.calls_mono (last ..) (Nat.zero_le _)
    | draw p f ih => exact fun s n u b hb => ih b s n (u b hb)
    | ask x f ih =>
      intro s n u
      rw [show (Prog.ask x f).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl, Law.bind_assoc]
      exact calls_le (host x s) (fun r => ih _ _ _ (u.2 _)) (by rw [← Nat.mul_add, Nat.add_sub_cancel' u.1])
  intro i
  rw [Layer.run, aside, serve_keeps, Law.calls_map, Law.calls_iff]
  exact spends_down L.ν (Law.calls_iff.1 (calls_le (first i) (fun y => all _ _ _ (u _)) (Nat.zero_add _).le)) _
theorem light_control {A M} (m : Sends Call.isOra A M) : Sends (Op.light C) ((control R N C α).run A) (1 * M) := by
  have up (z) : Law.Calls (onBelow (!Op.light C ·)) (asking (C := C) (S := S) z) 0 := calls_call _ le_rfl
  have tests (P st L x) : Law.Calls (onBelow (!Op.light C ·)) (tested (C := C) (S := S) P st L x) 0 :=
    Law.calls_map.2 (calls_each (n := 0) fun _ => calls_ite (calls_call _ le_rfl) trivial)
  refine sends_run (control R N C α) (fun _ => trivial) (fun x s => Law.calls_map.2 ?_) (fun _ _ => trivial) m
  cases x
  case pass x => cases x <;> exact calls_ite (Law.calls_map.2 (calls_one _)) trivial
  all_goals simp only [answer]
  case ora => exact Law.calls_map.2 (calls_call _ le_rfl)
  case b1 => exact calls_ite (Law.calls_map.2 (calls_one _)) trivial
  case b2 => split; exacts [calls_ite (Law.calls_map.2 (calls_one _)) trivial, trivial]
  case b3 =>
    split
    · refine calls_le (m := 0) (tests ..) (fun y => ?_) (Nat.zero_le _)
      cases y
      · trivial
      · exact calls_add (n := 0) (m := 0) (up _) fun _ => calls_add (n := 0) (m := 0) (calls_streams up ..) fun _ => trivial
    · trivial
  case b4 =>
    split
    · split; exacts [Law.calls_map.2 (calls_one _), trivial]
    · trivial
  case bind => trivial
  case ready => trivial
  case w1 => split; exacts [calls_ite (calls_then (calls_digest up ..) (Nat.zero_le _)) trivial, trivial]
  case steer =>
    split
    · refine calls_le (m := 0) (tests ..) (fun y => ?_) (Nat.zero_le _)
      cases y; exacts [trivial, Law.calls_map.2 (calls_steer up ..)]
    · trivial
  all_goals split; exacts [Law.calls_map.2 (calls_one _), trivial]
theorem light_toHanded {B M} (m : Sends (Op.light C) B M) : Sends Held.Ask.isOra ((toHanded R N C α).run B) (2 * M) := by
  refine sends_run (toHanded R N C α) (fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩)
    (fun x s => Law.calls_map.2 ?_) (fun _ _ => trivial) m
  by_cases hx : x.isOra
  · obtain ⟨f, e, k⟩ := (counts_toHanded R N C α).profile x s hx
    exact Law.calls_map.1 (e ▸ Law.calls_map.2 (Law.calls_mono (Common.Hop.Pass.weigh_silent (k 0)) (Nat.zero_le _)))
  · exact host_toHanded R N C (a := 1) (fun _ _ => calls_one _) _ x _ hx
theorem through : Through := fun C E S R N α A u M b m => by
  have k := counts_control R N C α; have k' := counts_toHanded R N C α
  exact ⟨k'.gains (k.sent m) le_rfl (k.gains m le_rfl b), fun i =>
    Law.calls_mono (light_toHanded R N C α (light_control R N C α m) i) (by unfold tests; omega)⟩
end Graupel.Proof.Two.Whole.Wide.Tokens
