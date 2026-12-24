-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.ProgJudge`.
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgGo
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
namespace MoulinMajority.Adaptive.Code.Replay
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Function
open Cost.Data (code)
variable {α β γ : Type} {E : Library} {v u u' : Val} {c c' c'' : Code} {m m' m'' n d d' N N' : ℕ}

def tape (N : ℕ) : _root_.Cost.Rep Tape := fun s w =>
  _root_.Cost.both (table (sized 21)) (many claim (2 ^ 19)) s w ∧ (∀ i, s.1 i ≤ N) ∧ s.2.length ≤ N
abbrev halt (r : _root_.Cost.Rep α) (N : ℕ) : _root_.Cost.Rep (Halt α) := maybe (_root_.Cost.both (maybe (_root_.Cost.both r (upto 64))) (tape N))
abbrev known : _root_.Cost.Rep ((ℕ → ℕ → Fp × Fp) × ℕ) := _root_.Cost.both replies (upto 64)
abbrev input (N : ℕ) : _root_.Cost.Rep (((ℕ → ℕ → Fp × Fp) × ℕ) × ℕ × Tape) := _root_.Cost.both known (_root_.Cost.both (upto 64) (tape N))
class Lifted (E : Library) (v : Val) (p : Program Fp α) (r : outParam (_root_.Cost.Rep α)) (c : outParam Code) (n d : outParam ℕ) : Prop where
  out : ∀ N, N + d ≤ 2 ^ 19 → ∀ z : Held (input N),
    Ev E (pair v z.w) (go z.a.1.1 z.a.1.2 p z.a.2.1 z.a.2.2) (halt r (N + d)) c n

theorem tape.le {s w} (h : tape N s w) (e : N ≤ N') : tape N' s w := ⟨h.1, fun i => (h.2.1 i).trans e, h.2.2.trans e⟩
theorem halt.mono {r r' : _root_.Cost.Rep α} (hr : ∀ x w, r x w → r' x w) (e : N ≤ N') : ∀ {x w}, halt r N x w → halt r' N' x w
  | none, _, h => h
  | some (none, _), _, h => ⟨h.1, h.2.1, h.2.2.le e⟩
  | some (some _, _), _, h => ⟨h.1, ⟨h.2.1.1, hr _ _ h.2.1.2.1, h.2.1.2.2⟩, h.2.2.le e⟩
theorem Lifted.mono {p : Program Fp α} {r r' : _root_.Cost.Rep α} (h : Lifted E v p r c m d) (hr : ∀ x w, r x w → r' x w) (e : m ≤ n)
    (e' : d ≤ d') : Lifted E v p r' c n d' :=
  ⟨fun N g z => (h.out N (by omega) z).mono (fun _ => halt.mono hr (by omega)) e⟩
theorem Lifted.le {p : Program Fp α} {r : _root_.Cost.Rep α} (h : Lifted E v p r c m d) (e : m ≤ n) (e' : d ≤ d') : Lifted E v p r c n d' :=
  h.mono (fun _ _ => id) e e'
theorem Ev.shift {e : α} {r : _root_.Cost.Rep α} (h : run E c u = pure (u', m)) (h' : Ev E u' e r c' n) :
    Ev E u e r (.comp c' c) (m + n + 1) :=
  Ev.comp (e := ()) (r := fun _ t => t = u') ⟨_, _, h, rfl, le_rfl⟩ fun _ t => t ▸ h'
abbrev fs : Code := .comp .fst .snd
abbrev ss : Code := .comp .snd .snd
abbrev ff : Code := .comp .fst .fst
abbrev sf : Code := .comp .snd .fst

theorem Lifted.keep {x : β} {s : _root_.Cost.Rep β} {f : β → Program Fp α} {r : _root_.Cost.Rep α} (h : Ev E v x s c m)
    (h' : ∀ z : Held s, Lifted E (pair v z.w) (f z.a) r c' n d) :
    Lifted E v (f x) r (.comp c' (.pair (.pair .fst (.comp c .fst)) .snd)) (m + n + 7) d := ⟨fun N g z => by
  obtain ⟨w, j, h1, h2, h3⟩ := h.out
  refine (Ev.shift (u' := pair (pair v w) z.w) (m := 1 + (1 + j + 1) + 1 + 1 + 1) ?_ ((h' ⟨x, w, h2⟩).out N g z)).le (by omega)
  simp only [run]; show (((run E c v).bind _).bind _).bind _ = _; rw [h1]; rfl⟩
theorem Lifted.call {x : β} {s : _root_.Cost.Rep β} {p : Program Fp α} {r : _root_.Cost.Rep α} (h : Ev E v x s c m)
    (h' : ∀ w, s x w → Lifted E w p r c' n d) : Lifted E v p r (.comp c' (.pair (.comp c .fst) .snd)) (m + n + 5) d := ⟨fun N g z => by
  obtain ⟨w, j, h1, h2, h3⟩ := h.out
  refine (Ev.shift (u' := pair w z.w) (m := 1 + j + 1 + 1 + 1) ?_ ((h' w h2).out N g z)).le (by omega)
  simp only [run]; show ((run E c v).bind _).bind _ = _; rw [h1]; rfl⟩
theorem Lifted.branch {p : Prop} {x : Program Fp α} {r : _root_.Cost.Rep α} {k} (h : Ev E v p (sized k) c m) (h' : p → Lifted E v x r c' m' d)
    (h'' : ¬ p → Lifted E v x r c'' m'' d) : Lifted E v x r (.ite (.comp c .fst) c' c'') (m + max m' m'' + 3) d :=
  ⟨fun N g z => (h.inRound.branch (fun _ => test_zero) (fun e => (h' e).out N g z) fun e => (h'' e).out N g z).le (by omega)⟩
theorem Lifted.done {b : α} {r : _root_.Cost.Rep α} (h : Ev E v b r c m) : Lifted E v (pure b) r
    (.pair (.num 1) (.pair (.pair (.num 1) (.pair (.comp c .fst) (.comp .fst ss))) (.comp .snd ss))) (m + 20) 0 :=
  ⟨fun N g z => by
    obtain ⟨w, j, h1, h2, h3⟩ := h.out
    refine ⟨pair (num 1) (pair (pair (num 1) (pair w z.w.snd.fst)) z.w.snd.snd), 2 + (2 + (1 + j + 1 + 5 + 1) + 1 + 5 + 1) + 1,
      ?_, ⟨rfl, ⟨rfl, h2, z.ok.2.1⟩, z.ok.2.2⟩, by omega⟩
    simp only [run]; show (((((run E c v).bind _).bind _).bind _).bind _).bind _ = _; rw [h1]; rfl⟩
theorem Lifted.fail {r : _root_.Cost.Rep α} : Lifted E v .fail r (.num 0) 1 d := ⟨fun _ _ _ => evNone⟩
theorem Lifted.need {p : Prop} {k} (h : Ev E v p (sized k) c m) : Lifted E v (MoulinMajority.Adaptive.need p) any (.ite (.comp c .fst)
    (.pair (.num 1) (.pair (.pair (.num 1) (.pair (.comp .id .fst) (.comp .fst ss))) (.comp .snd ss))) (.num 0)) (m + 24) 0 :=
  (branch h (fun e => by rw [MoulinMajority.Adaptive.need, if_pos e]; exact done (ev_id trivial))
    fun e => by rw [MoulinMajority.Adaptive.need, if_neg e]; exact Lifted.fail).le (by simp) le_rfl

abbrev nextCode (c c' : Code) : Code := onSome c (.num 0) (onSome fs (.pair (.num 1) (.pair (.num 0) ss))
  (.comp c' (.pair (.pair (.comp .fst (.comp .fst .fst)) fs)
    (.pair (.comp .fst (.comp .snd (.comp .fst .fst))) (.pair ss (.comp .snd sf))))))
theorem Lifted.bind {p : Program Fp α} {f : α → Program Fp β} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} (h : Lifted E v p r c m d)
    (h' : ∀ z : Held r, Lifted E (pair v z.w) (f z.a) r' c' m' d') : Lifted E v (p >>= f) r' (nextCode c c') (m + m' + 60) (d + d') :=
  ⟨fun N g z => by
    rw [go_bind]
    refine (Ev.caseOption (fun x : Halt α => x.next _) (h.out N (by omega) z) evNone (m'' := m' + 49) fun y => ?_).le (by omega)
    refine (Ev.caseOption (fun x : Option (α × ℕ) => x.elim (some (none, y.a.2)) fun a => go _ _ (f a.1) a.2 y.a.2)
      (⟨_, 3, rfl, y.ok.1, le_rfl⟩ : Ev E (pair (pair v z.w) y.w) y.a.1 _ fs 3)
      ⟨_, 8, rfl, ⟨rfl, rfl, y.ok.2.le (by omega)⟩, le_rfl⟩ (m'' := m' + 35) fun a => ?_).le (by omega)
    exact (Ev.shift (m := 27) rfl (Nat.add_assoc N d d' ▸ (h' ⟨a.a.1, a.w.fst, a.ok.1⟩).out (N + d) (by omega)
      ⟨(z.a.1, a.a.2, y.a.2), pair z.w.fst (pair a.w.snd y.w.snd), z.ok.1, a.ok.2, y.ok.2⟩)).le (by omega)⟩
theorem Lifted.map {p : Program Fp α} {f : α → β} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} (h : Lifted E v p r c m d)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) r' c' m') : Lifted E v (f <$> p) r' (nextCode c (.pair (.num 1)
      (.pair (.pair (.num 1) (.pair (.comp c' .fst) (.comp .fst ss))) (.comp .snd ss)))) (m + m' + 80) d :=
  (h.bind (f := fun a => pure (f a)) fun z => done (h' z)).le (by omega) le_rfl

abbrev meetCode (c : Code) : Code := onSome fs (.num 0) (onSome (.comp .snd sf) (.num 0)
  (.pair (.num 1) (.pair (.comp c (.pair (.comp .fst ff) (.pair (.comp .fst sf) fs)))
    (.comp max_made.code (.pair (.comp .snd sf) ss)))))
theorem ev_meet {g : α → β → γ} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} {r'' : _root_.Cost.Rep γ}
    (h : ∀ z : Held (_root_.Cost.both r r'), Ev E (pair v z.w) (g z.a.1 z.a.2) r'' c m)
    (z : Held (_root_.Cost.both (maybe (_root_.Cost.both r (upto 64))) (maybe (_root_.Cost.both r' (upto 64))))) :
    Ev E (pair v z.w) (meet g z.a.1 z.a.2) (maybe (_root_.Cost.both r'' (upto 64))) (meetCode c) (m + 100) := by
  refine (Ev.caseOption (fun x => meet g x z.a.2) (⟨_, 3, rfl, z.ok.1, le_rfl⟩ : Ev E (pair v z.w) z.a.1 _ fs 3) evNone
    (m'' := m + 80) fun a => ?_).le (by omega)
  refine (Ev.caseOption (fun x => meet g (some a.a) x) (⟨_, 5, rfl, z.ok.2, le_rfl⟩ : Ev E (pair (pair v z.w) a.w) z.a.2 _ _ 5)
    evNone (m'' := m + 60) fun b => ?_).le (by omega)
  have h1 : Ev E (pair (pair (pair v z.w) a.w) b.w) _ _ (.comp c (.pair (.comp .fst ff) (.pair (.comp .fst sf) fs))) _ :=
    Ev.shift (m := 15) rfl (h ⟨(a.a.1, b.a.1), pair a.w.fst b.w.fst, a.ok.1, b.ok.1⟩)
  have h2 : Ev E (pair (pair (pair v z.w) a.w) b.w) _ _ (.comp max_made.code (.pair (.comp .snd sf) ss)) _ :=
    Ev.shift (m := 9) rfl (max_made.spec 8 8 E a.a.2 b.a.2 _ _ (sized_le (by decide +kernel) (upto_sized a.ok.2))
      (sized_le (by decide +kernel) (upto_sized b.ok.2)))
  have h3 := h2.upto (max_le a.ok.2.2 b.ok.2.2)
  exact (inferInstance : Ev E _ (some (g a.a.1 b.a.1, max a.a.2 b.a.2)) (maybe (_root_.Cost.both r'' (upto 64))) _ _).le (by omega)
abbrev besideCode (c c' : Code) : Code := onSome .snd (.num 0) (onSome
  (.comp c (.pair (.comp .fst ff) (.pair (.comp .fst (.comp .snd ff)) (.pair (.comp .snd (.comp .snd ff)) ss)))) (.num 0)
  (.pair (.num 1) (.pair (.comp (meetCode c') (.pair (.comp .fst (.comp .fst ff)) (.pair (.comp .fst sf) fs))) ss)))
theorem ev_beside {g : α → β → γ} {q : Program Fp β} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} {r'' : _root_.Cost.Rep γ} (hq : Lifted E v q r' c m d)
    (h : ∀ z : Held (_root_.Cost.both r r'), Ev E (pair v z.w) (g z.a.1 z.a.2) r'' c' m') (hN : N + d ≤ 2 ^ 19)
    (k : Held (_root_.Cost.both known (upto 64))) (x : Held (halt r N)) :
    Ev E (pair (pair v k.w) x.w) (Halt.beside g x.a (go k.a.1.1 k.a.1.2 q k.a.2)) (halt r'' (N + d)) (besideCode c c')
      (m + m' + 200) := by
  refine (Ev.caseOption (fun x : Halt α => x.beside g _) (ev_snd x.ok) evNone (m'' := m + m' + 180) fun y => ?_).le (by omega)
  refine (Ev.caseOption (fun x : Halt β => x.map fun z => (meet g y.a.1 z.1, z.2)) (Ev.shift (m := 25) (u := pair (pair (pair v k.w) x.w) y.w)
    (c := .pair (.comp .fst ff) (.pair (.comp .fst (.comp .snd ff)) (.pair (.comp .snd (.comp .snd ff)) ss))) rfl (hq.out N hN
    ⟨(k.a.1, k.a.2, y.a.2), pair k.w.fst (pair k.w.snd y.w.snd), k.ok.1, k.ok.2, y.ok.2⟩)) (m' := 1) evNone (m'' := m' + 130)
    fun z => ?_).le (n := m + m' + 180) (by omega)
  have h1 : Ev E (pair (pair (pair (pair v k.w) x.w) y.w) z.w) _ _
      (.comp (meetCode c') (.pair (.comp .fst (.comp .fst ff)) (.pair (.comp .fst sf) fs))) _ :=
    Ev.shift (m := 17) rfl (ev_meet h ⟨(y.a.1, z.a.1), pair y.w.fst z.w.fst, y.ok.1, z.ok.1⟩)
  have h2 : Ev E (pair (pair (pair (pair v k.w) x.w) y.w) z.w) z.a.2 (tape (N + d)) ss 3 := ⟨_, _, rfl, z.ok.2, le_rfl⟩
  exact (Ev.tag 1 (h1.two h2) fun _ ⟨_, _, e, p, p'⟩ => ⟨rfl, e ▸ ⟨p, p'⟩⟩).le (by simp; omega)
theorem Lifted.par {p : Program Fp α} {q : Program Fp β} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} (h : Lifted E v p r c m d) (h' : Lifted E v q r' c' m' d') :
    Lifted E v (p.par q) (_root_.Cost.both r r') (.comp (besideCode c' .snd) (.pair (.pair .fst (.pair fs (.comp .fst ss))) c))
          (m + m' + 220) (d + d') := ⟨fun N g z => by
  rw [go_par]
  obtain ⟨w, j, h1, h2, h3⟩ := (h.out N (by omega) z).out
  refine (Ev.shift (m := 11 + j + 1) ?_ (Nat.add_assoc N d d' ▸ ev_beside h' (fun z => ev_snd z.ok) (by omega)
    ⟨(z.a.1, z.a.2.1), pair z.w.fst z.w.snd.fst, z.ok.1, z.ok.2.1⟩ ⟨_, w, h2⟩)).le (by omega)
  simp only [run]; show (run E c (pair v z.w)).bind _ = _; rw [h1]; rfl⟩
end MoulinMajority.Adaptive.Code.Replay
