-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.Play`.
import MoulinMajority.Adaptive.Counted.Proof.Code.Rep
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {G : Setup} {α γ γ' O Q A : Type} {R : Q → Type} {β : ℕ} {E : Library} {get : (x : Q) → A → R x} {t : Task G} {o : O}
  {rQ : _root_.Cost.Rep Q} {rA : _root_.Cost.Rep A} {v : Val} {c c' c'' : Code} {a b k m n : ℕ} {r : _root_.Cost.Rep γ} {r' : _root_.Cost.Rep γ'}

theorem play_done (h : List (Event G A)) (x : γ) : play get h (.done x : PartySteps G O Q R γ) = (.done x, h) := by
  rcases h with _ | ⟨_ | _, _⟩ <;> rfl
theorem play_fail (h : List (Event G A)) : play get h (.fail : PartySteps G O Q R γ) = (.fail, h) := by
  rcases h with _ | ⟨_ | _, _⟩ <;> rfl
theorem play_nil (p : PartySteps G O Q R γ) : play get [] p = (p, []) := by cases p <;> rfl
theorem play_bind (f : γ → PartySteps G O Q R γ') : ∀ (h : List (Event G A)) (p : PartySteps G O Q R γ), play get h (p.bind f) =
    match play get h p with | (.done x, h') => play get h' (f x) | (p', h') => (p'.bind f, h')
  | h, .done x => by rw [play_done]; rfl
  | h, .fail => by rw [play_fail]; exact play_fail h
  | [], .send .. => rfl | [], .ask .. => rfl
  | .reply x l :: h, .send _ k => play_bind f h (k x l) | .answer _ :: _, .send .. => rfl
  | .answer y :: h, .ask x k => play_bind f h (k (get x y)) | .reply .. :: _, .ask .. => rfl
theorem play_append (h' : List (Event G A)) : ∀ (h : List (Event G A)) (p : PartySteps G O Q R γ),
    play get (h ++ h') p = play get ((play get h p).2 ++ h') (play get h p).1
  | [], p => by rw [play_nil]
  | _ :: _, .done x => by rw [play_done, play_done, play_done]
  | _ :: _, .fail => by rw [play_fail, play_fail, play_fail]
  | .reply x l :: h, .send _ k => play_append h' h (k x l) | .answer _ :: _, .send .. => rfl
  | .answer y :: h, .ask x k => play_append h' h (k (get x y)) | .reply .. :: _, .ask .. => rfl
def Within : PartySteps G O Q R γ → ℕ → Prop
  | .send _ k, n => 0 < n ∧ ∀ x l, Within (k x l) (n - 1) | .ask _ k, n => 0 < n ∧ ∀ y, Within (k y) (n - 1) | _, _ => True
theorem Within.mono : ∀ {p : PartySteps G O Q R γ} {m n : ℕ}, Within p m → m ≤ n → Within p n
  | .done _, _, _, _, _ => trivial | .fail, _, _, _, _ => trivial
  | .send .., _, _, h, e => ⟨h.1.trans_le e, fun x l => (h.2 x l).mono (by omega)⟩
  | .ask .., _, _, h, e => ⟨h.1.trans_le e, fun y => (h.2 y).mono (by omega)⟩
theorem Within.bind {f : γ → PartySteps G O Q R γ'} (hf : ∀ x, Within (f x) n) : ∀ {p : PartySteps G O Q R γ} {m : ℕ}, Within p m →
    Within (p.bind f) (m + n)
  | .done x, _, _ => (hf x).mono (by omega) | .fail, _, _ => trivial
  | .send .., _, h => ⟨by have := h.1; omega, fun x l => (Within.bind hf (h.2 x l)).mono (by have := h.1; omega)⟩
  | .ask .., _, h => ⟨by have := h.1; omega, fun y => (Within.bind hf (h.2 y)).mono (by have := h.1; omega)⟩

namespace Plays
variable {p q : PartySteps G O Q R γ}
theorem mono {s : _root_.Cost.Rep γ} (h : Plays β E get t o rQ rA v p r c m) (hr : ∀ x w, r x w → s x w) (hm : m ≤ n) :
    Plays β E get t o rQ rA v p s c n := ⟨fun l w e => (h.out l w e).mono (fun u g => ⟨g.1, by
      have := g.2; revert this; cases (play get l p).1 <;> simp only [imp_self]; exact fun g => ⟨g.1, hr _ _ g.2⟩⟩) hm⟩
theorem le (h : Plays β E get t o rQ rA v p r c m) (hm : m ≤ n) : Plays β E get t o rQ rA v p r c n := h.mono (fun _ _ => id) hm
theorem left {x : α} {s : _root_.Cost.Rep α} {w : Val} (h : Ev E v x s c m) : Ev E (pair v w) x s (.comp c .fst) (1 + m + 1) :=
  Ev.comp (e := ()) (r := fun _ u => u = v) ⟨v, 1, rfl, rfl, le_rfl⟩ fun _ e => e ▸ h
abbrev stay (j : ℕ) (c : Code) : Code := .pair (.pair (.num j) (.comp c .fst)) .snd
theorem stays {x : α} {s : _root_.Cost.Rep α} {w : Val} (j : ℕ) (hj : j < 4) (h : Ev E v x s c m) :
    Ev E (pair v w) x (fun x u => u.snd = w ∧ u.fst.fst = num j ∧ s x u.fst.snd) (stay j c) (m + 8) := by
  have h0 : Ev E (pair v w) () (fun _ u => u = num j) (.num j) 3 :=
    ⟨_, _, rfl, rfl, Nat.succ_le_succ (Nat.size_le.2 hj)⟩
  have h1 : Ev E (pair v w) () (fun _ u => u = w) .snd 1 := ⟨_, _, rfl, rfl, le_rfl⟩
  refine (((h0.two (left h)).two h1).as ?_).le (by omega)
  rintro _ ⟨_, _, rfl, ⟨_, _, rfl, rfl, g⟩, rfl⟩; exact ⟨rfl, rfl, g⟩
theorem done {x : γ} (h : Ev E v x r c m) : Plays β E get t o rQ rA v (.done x) r (stay 0 c) (m + 8) :=
  ⟨fun l w e => play_done (O := O) (get := get) l x ▸ (stays 0 (by omega) h).as fun _ g => ⟨g.1 ▸ e, g.2⟩⟩
theorem fail : Plays β E get t o rQ rA v (.fail : PartySteps G O Q R γ) r (stay 1 .id) 9 :=
  ⟨fun l w e => play_fail (O := O) (γ := γ) (get := get) l ▸
    (stays (x := ()) (s := any) 1 (by omega) ⟨_, _, rfl, trivial, le_rfl⟩).as fun _ g => ⟨g.1 ▸ e, g.2.1⟩⟩
theorem on {x : α} {s : _root_.Cost.Rep α} (h : Ev E v x s c m) (h' : ∀ u, s x u → Plays β E get t o rQ rA u p r c' n) :
    Plays β E get t o rQ rA v p r (.comp c' (.pair (.comp c .fst) .snd)) (m + n + 5) := ⟨fun l w e =>
  (((left h).two (y := ()) (r' := fun _ u => u = w) ⟨_, _, rfl, rfl, le_rfl⟩).comp fun _ ⟨u, _, g, g', g''⟩ => by
    subst g; subst g''; exact (h' u g').out l _ e).le (by omega)⟩
theorem once {x : α} {s : _root_.Cost.Rep α} (h : Ev E v x s c m) (h' : ∀ u, s x u → Plays β E get t o rQ rA (pair v u) p r c' n) :
    Plays β E get t o rQ rA v p r (.comp c' (.pair (.comp (.pair .id c) .fst) .snd)) (m + n + 7) :=
  (on ((show Ev E v () (fun _ u => u = v) .id 1 from ⟨_, _, rfl, rfl, le_rfl⟩).two h) fun _ ⟨_, u, g, g', g''⟩ =>
    g ▸ g' ▸ h' u g'').le (by omega)
theorem branch {P : Prop} {x : α} {s : _root_.Cost.Rep α} (h : Ev E v x s c m) (hx : ∀ w, s x w → (w = num 0 ↔ ¬ P))
    (h' : P → Plays β E get t o rQ rA v p r c' a) (h'' : ¬ P → Plays β E get t o rQ rA v p r c'' b) :
    Plays β E get t o rQ rA v p r (.ite (.comp c .fst) c' c'') (m + max a b + 3) :=
  ⟨fun l w e => ((left h).branch hx (fun g => (h' g).out l w e) fun g => (h'' g).out l w e).le (by omega)⟩
theorem ite {P : Prop} {d : Decidable P} (h : Ev E v P (sized k) c m) (h' : P → Plays β E get t o rQ rA v p r c' a)
    (h'' : ¬ P → Plays β E get t o rQ rA v q r c'' b) :
    Plays β E get t o rQ rA v (@_root_.ite _ P d p q) r (.ite (.comp c .fst) c' c'') (m + max a b + 3) :=
  branch h (fun _ => test_zero) (fun g => by rw [if_pos g]; exact h' g) fun g => by rw [if_neg g]; exact h'' g
theorem elim {x : Option α} {s : _root_.Cost.Rep α} {f : α → PartySteps G O Q R γ} (h : Ev E v x (maybe s) c m)
    (h' : x = none → Plays β E get t o rQ rA v p r c' a)
    (h'' : ∀ y u, x = some y → s y u → Plays β E get t o rQ rA (pair v u) (f y) r c'' b) :
    Plays β E get t o rQ rA v (x.elim p f) r (.comp (.ite (.comp (.comp .fst .snd) .fst)
      (.comp c'' (.pair (.comp (.pair .fst (.comp .snd .snd)) .fst) .snd)) (.comp c' (.pair (.comp .fst .fst) .snd)))
      (.pair (.comp (.pair .id c) .fst) .snd)) (m + max a b + 23) :=
  (once h fun u g => branch (P := x.isSome) (x := ()) (s := fun _ w => w = u.fst) (m := 3) ⟨_, _, rfl, rfl, le_rfl⟩
    (by rintro _ rfl; cases x; · rw [show u = num 0 from g]; simp [Val.fst]
        · rw [g.1]; simp)
    (fun e => by
      obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 e
      exact on (x := ()) (s := fun _ w => w = pair v u.snd) (m := 5) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => e ▸ h'' y _ rfl g.2)
    fun e => by
      obtain rfl := Option.not_isSome_iff_eq_none.1 e
      exact on (x := ()) (s := fun _ w => w = v) (m := 1) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => e ▸ h' rfl).le (by omega)
abbrev next (c : Code) : Code := .comp c (.pair (.pair .fst (.comp .snd (.comp .fst .snd))) (.comp .snd .snd))
theorem cons {x : Event G A} {l w} (e : events β rA (x :: l) w) : event β rA x w.fst ∧ events β rA l w.snd ∧ w ≠ num 0 := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  refine ⟨e3, ⟨by simp at e1; omega, ?_, e4⟩, by rw [e5]; simp⟩
  rw [e5] at e2; simpa [Val.rounds] using e2
theorem nil {w} (e : events (G := G) β rA [] w) : w = num 0 := by
  have := e.2.1; cases w <;> simp_all [Val.rounds]
theorem ev_next {w} {x : α} {s : _root_.Cost.Rep α} (h : Ev E (pair (pair v w.fst.snd) w.snd) x s c m) : Ev E (pair v w) x s (next c) (m + 12) :=
  (Ev.comp (e := ()) (r := fun _ u => u = pair (pair v w.fst.snd) w.snd) (m := 11) ⟨_, _, rfl, rfl, le_rfl⟩
    fun _ e => e ▸ h).le (by omega)
abbrev head (x y : ℕ) : Code := .ite .snd (.ite (.comp .fst (.comp .fst .snd)) (.num y) (.num x)) (.num 0)
theorem ev_head {l : List (Event G A)} {w} (x y : ℕ) (hx : x < 2) (hy : y < 2) (e : events β rA l w) : Ev E (pair v w) ()
    (fun _ u => u = num (match l with | [] => 0 | .reply .. :: _ => x | .answer _ :: _ => y)) (head x y) 10 := by
  have n2 : ∀ j < 2, Ev E (pair v w) () (fun _ u => u = num j) (.num j) 2 := fun j hj =>
    ⟨_, _, rfl, rfl, Nat.succ_le_succ (Nat.size_le.2 hj)⟩
  have s1 : Ev E (pair v w) () (fun _ u => u = w) .snd 1 := ⟨_, _, rfl, rfl, le_rfl⟩
  have s2 : Ev E (pair v w) () (fun _ u => u = w.fst.fst) (.comp .fst (.comp .fst .snd)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
  rcases l with _ | ⟨⟨x, y⟩ | y, l⟩
  · exact (s1.branch (p := False) (m' := 0) (fun _ g => by simp [g, nil e]) False.elim fun _ => n2 0 (by omega)).le (by omega)
  · obtain ⟨e1, -, e3⟩ := cons e
    exact (s1.branch (p := True) (m'' := 0) (fun _ g => by simp [g, e3]) (fun _ => s2.branch (p := False) (m' := 0)
      (fun _ g => by simp [g, e1.1]) False.elim fun _ => n2 _ hx) fun g => (g trivial).elim).le (by omega)
  · obtain ⟨e1, -, e3⟩ := cons e
    exact (s1.branch (p := True) (m'' := 0) (fun _ g => by simp [g, e3]) (fun _ => s2.branch (p := True) (m'' := 0)
      (fun _ g => by simp [g, e1.1]) (fun _ => n2 _ hy) fun g => (g trivial).elim) fun g => (g trivial).elim).le (by omega)
theorem fly {s : Outgoing G O} {f : Broadcast G → (Party G → Vals) → PartySteps G O Q R γ} (h : Ev E v s (sent t o) c m)
    (h' : ∀ z : Held (_root_.Cost.both (common β) (sparse 0 vals) : _root_.Cost.Rep (Broadcast G × (Party G → Vals))),
      Plays β E get t o rQ rA (pair v z.w) (f z.a.1 z.a.2) r c' n) :
    Plays β E get t o rQ rA v (.send s f) r (.ite (head 1 0) (next c') (stay 2 c)) (max m n + 23) := ⟨fun l w e => by
  have st := (stays (w := w) 2 (by omega) h).as (e' := ((.send s f : PartySteps G O Q R γ), l))
    (r' := front β t o rQ rA r) fun _ g => ⟨g.1 ▸ e, g.2⟩
  have hd := ev_head (E := E) (v := v) 1 0 (by omega) (by omega) e
  rcases l with _ | ⟨⟨x, y⟩ | y, l⟩
  · exact (hd.branch (p := False) (m' := 0) (by simp) False.elim fun _ => st).le (by omega)
  · obtain ⟨e1, e2, -⟩ := cons e
    exact (hd.branch (p := True) (m'' := 0) (by simp) (fun _ => ev_next ((h' ⟨(x, y), _, e1.2⟩).out l _ e2))
      fun g => (g trivial).elim).le (by omega)
  · exact (hd.branch (p := False) (m' := 0) (by simp) False.elim fun _ => st).le (by omega)⟩
theorem ask {x : Q} {f : R x → PartySteps G O Q R γ} (h : Ev E v x rQ c m)
    (h' : ∀ z : Held rA, Plays β E get t o rQ rA (pair v z.w) (f (get x z.a)) r c' n) :
    Plays β E get t o rQ rA v (.ask x f) r (.ite (head 0 1) (next c') (stay 3 c)) (max m n + 23) := ⟨fun l w e => by
  have st := (stays (w := w) 3 (by omega) h).as (e' := ((.ask x f : PartySteps G O Q R γ), l))
    (r' := front β t o rQ rA r) fun _ g => ⟨g.1 ▸ e, g.2⟩
  have hd := ev_head (E := E) (v := v) 0 1 (by omega) (by omega) e
  rcases l with _ | ⟨⟨x, y⟩ | y, l⟩
  · exact (hd.branch (p := False) (m' := 0) (by simp) False.elim fun _ => st).le (by omega)
  · exact (hd.branch (p := False) (m' := 0) (by simp) False.elim fun _ => st).le (by omega)
  · obtain ⟨e1, e2, -⟩ := cons e
    exact (hd.branch (p := True) (m'' := 0) (by simp) (fun _ => ev_next ((h' ⟨y, _, e1.2⟩).out l _ e2))
      fun g => (g trivial).elim).le (by omega)⟩
abbrev after (c : Code) : Code := .ite (.comp .fst (.comp .fst .snd)) .snd (next c)
theorem bind {f : γ → PartySteps G O Q R γ'} (h : Plays β E get t o rQ rA v p r c m)
    (h' : ∀ z : Held r, Plays β E get t o rQ rA (pair v z.w) (f z.a) r' c' n) :
    Plays β E get t o rQ rA v (p.bind f) r' (.comp (after c') (.pair .fst c)) (m + n + 21) := ⟨fun l w e => by
  refine (((show Ev E (pair v w) () (fun _ u => u = v) .fst 1 from ⟨_, _, rfl, rfl, le_rfl⟩).two (h.out l w e)).comp
    (m' := n + 18) fun _ ⟨_, u, g, g', g''⟩ => ?_).le (by omega)
  subst g; rw [g', play_bind]
  have s1 : Ev E (pair v u) () (fun _ x => x = u) .snd 1 := ⟨_, _, rfl, rfl, le_rfl⟩
  have s2 : Ev E (pair v u) () (fun _ x => x = u.fst.fst) (.comp .fst (.comp .fst .snd)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
  generalize play get l p = y at g''
  obtain ⟨_ | _ | _ | _, l'⟩ := y
  · exact (s2.branch (p := False) (m' := 0) (fun _ g => by simp [g, g''.2.1]) False.elim fun _ =>
      ev_next ((h' ⟨_, _, g''.2.2⟩).out l' _ g''.1)).le (by omega)
  · exact (s2.branch (p := True) (m'' := 0) (fun _ g => by simp [g, show u.fst.fst = _ from g''.2])
      (fun _ => s1.as fun _ g => g ▸ ⟨g''.1, g''.2⟩) fun g => (g trivial).elim).le (by omega)
  all_goals exact (s2.branch (p := True) (m'' := 0) (fun _ g => by simp [g, g''.2.1])
      (fun _ => s1.as fun _ g => g ▸ ⟨g''.1, g''.2⟩) fun g => (g trivial).elim).le (by omega)⟩
theorem map {g : γ → γ'} (h : Plays β E get t o rQ rA v p r c m) (h' : ∀ z : Held r, Ev E (pair v z.w) (g z.a) r' c' n) :
    Plays β E get t o rQ rA v (g <$> p) r' (.comp (after (stay 0 c')) (.pair .fst c)) (m + n + 29) :=
  (bind (f := fun x => .done (g x)) h fun z => done (h' z)).le (by omega)
theorem require {P : Prop} (h : Ev E v P (sized k) c m) : Plays β E get t o rQ rA v (MoulinMajority.Adaptive.require P : PartySteps G O Q R Unit)
    (fun _ _ => P) (.ite (.comp c .fst) (stay 0 .id) (stay 1 .id)) (m + 12) :=
  (ite h (fun g => done (m := 1) ⟨_, _, rfl, g, le_rfl⟩) fun _ => fail).le (by omega)
theorem guard {P : Prop} {f : Unit → PartySteps G O Q R γ} (h : Ev E v P (sized k) c m) (h' : P → Plays β E get t o rQ rA v (f ()) r c' n) :
    Plays β E get t o rQ rA v ((MoulinMajority.Adaptive.require P : PartySteps G O Q R Unit).bind f) r (.ite (.comp c .fst) c' (stay 1 .id)) (m + n + 12) :=
  (branch h (fun _ => test_zero) (fun g => by rw [MoulinMajority.Adaptive.require, if_pos g]; exact h' g)
    fun g => by rw [MoulinMajority.Adaptive.require, if_neg g]; exact fail).le (by omega)
theorem option {x : Option γ} (h : Ev E v x (maybe r) c m) : Plays β E get t o rQ rA v (x.elim .fail .done : PartySteps G O Q R γ) r
    (.comp (.ite (.comp (.comp .fst .snd) .fst) (.comp (stay 0 .snd) (.pair (.comp (.pair .fst (.comp .snd .snd)) .fst) .snd))
      (.comp (stay 1 .id) (.pair (.comp .fst .fst) .snd))) (.pair (.comp (.pair .id c) .fst) .snd)) (m + 32) :=
  (elim h (fun _ => fail) fun _ _ _ g => done (m := 1) ⟨_, _, rfl, g, le_rfl⟩).le (by omega)
theorem fitted {s : Finset (Party G)} {f : ℕ} {l : Party G → Vals} {r : _root_.Cost.Rep (ℕ → Vals)} (h : Ev E v (fit G.point s f l) (maybe r) c m) :
    Plays β E get t o rQ rA v (MoulinMajority.Adaptive.fitted s f l : PartySteps G O Q R _) r
    (.comp (.ite (.comp (.comp .fst .snd) .fst) (.comp (stay 0 .snd) (.pair (.comp (.pair .fst (.comp .snd .snd)) .fst) .snd))
      (.comp (stay 1 .id) (.pair (.comp .fst .fst) .snd))) (.pair (.comp (.pair .id c) .fst) .snd)) (m + 32) := option h
end Plays
end MoulinMajority.Adaptive.Code
