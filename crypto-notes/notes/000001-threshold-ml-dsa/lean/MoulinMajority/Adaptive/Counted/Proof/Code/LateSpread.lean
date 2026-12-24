-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.LateSpread`.
import MoulinMajority.Adaptive.Counted.Proof.Code.LateBase
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}
variable {t : Task G} {i : Party G} {o : OutputShares}

theorem var (j : ℕ) {x : α} {r : _root_.Cost.Rep α} (h : r x (place j w)) : Var w x r (placeCode j) (2 * j + 1) :=
  ⟨fun _ => ⟨_, _, run_place j w, h, le_rfl⟩⟩
scoped instance : Ev E v () any (.num 0) 1 := ⟨_, _, rfl, trivial, le_rfl⟩
theorem calls {x : α} {e : γ} {r r₁ : _root_.Cost.Rep α} {r' : _root_.Cost.Rep γ} (H : ∀ w, r₁ x w → Ev E w e r' c' n) [h : Ev E v x r c m] [s : _root_.Cost.Sub r r₁] :
    Ev E v e r' (.comp c' c) (m + n + 1) := h.comp fun u g => H u (s.out _ _ g)
theorem evHave {x : α} {e : γ} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep γ} (h : Ev E v x r c m) (h' : Ev E v x r c m → Ev E v e r' c' n) : Ev E v e r' c' n := h' h
theorem playHave {x : α} {s : _root_.Cost.Rep α} {p : PostCommit G γ} {r : _root_.Cost.Rep γ} (h : Ev E v x s c m) (h' : Ev E v x s c m → PlaysLate β E t o v p r c' n) :
    PlaysLate β E t o v p r c' n := h' h
theorem playOn {x : α} {s r₁ : _root_.Cost.Rep α} {p : PostCommit G γ} {r : _root_.Cost.Rep γ} (H : ∀ u, r₁ x u → PlaysLate β E t o u p r c' n) [h : Ev E v x s c m]
    [e : _root_.Cost.Sub s r₁] : PlaysLate β E t o v p r (.comp c' (.pair (.comp c .fst) .snd)) (m + n + 5) := Plays.on h fun u g => H u (e.out _ _ g)
theorem playThen {p : PostCommit G α} {f : α → PostCommit G γ} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep γ} (h : PlaysLate β E t o v p r c m)
    (h' : ∀ z : Held r, PlaysLate β E t o (pair v z.w) (f z.a) r' c' n) :
    PlaysLate β E t o v (p >>= f) r' (.comp (Plays.after c') (.pair .fst c)) (m + n + 21) := Plays.bind h h'
theorem playAsk {x : Ask} {f : x.Ans → PostCommit G γ} {r : _root_.Cost.Rep γ} (h : Ev E v x (asked β o) c m)
    (h' : ∀ z : Held answer, PlaysLate β E t o (pair v z.w) (f (Answer.get x z.a)) r c' n) :
    PlaysLate β E t o v (ask x >>= f) r (.ite (Plays.head 0 1) (Plays.next c') (Plays.stay 3 c)) (max m n + 23) := Plays.ask h h'
theorem playGuard {P : Prop} {f : Unit → PostCommit G γ} {r : _root_.Cost.Rep γ} (h : Ev E v P (sized a) c m) (h' : P → PlaysLate β E t o v (f ()) r c' n) :
    PlaysLate β E t o v (require P >>= f) r (.ite (.comp c .fst) c' (Plays.stay 1 .id)) (m + n + 12) := Plays.guard h h'
theorem playOnce {x : α} {s : _root_.Cost.Rep α} {p : PostCommit G γ} {r : _root_.Cost.Rep γ} (h : Ev E v x s c m)
    (h' : ∀ u [Has s x u], PlaysLate β E t o (pair v u) p r c' n) :
    PlaysLate β E t o v p r (.comp c' (.pair (.comp (.pair .id c) .fst) .snd)) (m + n + 7) := Plays.once h fun u g => @h' u ⟨g⟩

theorem ev_fit [Lends E G k β π] {s : Finset (Party G)} {f ρ : ℕ} {l : Party G → Vals} (e : s ⊆ G.members ρ) (e' : f + 1 ≤ #s)
    [h : Want E v (s, f, l) (_root_.Cost.both seatSet (_root_.Cost.both (upto 63) (sparse 0 vals))) c m] :
    Ev E v (fit G.point s f l) (maybe (lower 1 vals)) (.comp (fit_made k).code c) (m + (201 * 2 ^ 38 + 2 ^ 21 + 256 * π) + 1) :=
  h.out.comp fun u g => (fit_made k).spec E β π ρ ⟨(s, f, l), u, g⟩ e e'
theorem ev_fitFront [Lends E G k β π] {s : Finset (Party G)} {f ρ : ℕ} {l : Party G → Vals} (e : s ⊆ G.members ρ) (e' : f + 1 ≤ #s)
    [h : Want E v (s, f, l) (_root_.Cost.both seatSet (_root_.Cost.both (upto 63) (sparse 0 vals))) c m] :
    Ev E v (fit G.point s f l) (maybe (fronts f)) (.comp (fitFront_made k).code c) (m + (206 * 2 ^ 38 + 512 * π) + 1) :=
  h.out.comp fun u g => (fitFront_made k).spec E β π ρ ⟨(s, f, l), u, g⟩ e e'
theorem ev_low {x : ℕ → Vals} [h : Want E v x (lower 1 vals) c m] :
    Ev E v (x 0) vals (ap .get c (.num 0)) (m + 1 + 1 + 2 * 1 + 1) := ev_at h.out (ev_num 0 1) one_pos
theorem opened_made (k : Kit G) : Made (2 ^ 17) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (x : OutputShares → Vals) (st : Step), t.Ok → ∀ w, _root_.Cost.both seen (_root_.Cost.both vals (_root_.Cost.both step any)) (see t i, x o, st, ()) w →
    PlaysLate β E t o w (openChecked t i x st) vals c (201 * 2 ^ 38 + 2 ^ 22 + 256 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o x st ht w h => ?_, ?_⟩
  · have := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1
    apply Plays.le
    · apply playThen (Plays.listing Ev.wantCode (fun _ => h1.out E) Ev.want old_seats (h2.out E)); intro l
      apply playThen (Plays.fitted (ev_fit ht.1 (f_old ht))); intro z
      exact Plays.done ev_low
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem sorted [Fair G] {s : Finset (Party G)} (h : Ev E v s seatSet c m) : Ev E v (s.sort (· ≤ ·)) (many (sized 257) 256) c m :=
  h.as fun _ u => u.1 ▸ (many_code fun j _ => ⟨rfl, seat_size j⟩).le (by simpa using u.2)
theorem ev_entries [Fair G] {s : Finset (Party G)} {g : Party G → Vals} (hs : Ev E v s seatSet c m)
    (h : ∀ j : Held (sized 257 : _root_.Cost.Rep (Party G)), Ev E (pair v j.w) (g j.a) vals c' m') :
    Ev E v (fun j => if j ∈ s then g j else 0) (mostly vals)
      (.pair (.num 0) (walk c (.num 0) (ap .put (.comp .snd .fst) (.pair .snd (.pair (.num 1) (atCell c')))))) (m + 256 * (m' + 600) + 20) := by
  let I (d : List (Party G)) (T : Val) : Prop := T.size ≤ d.length * (2 ^ 30 + 2 ^ 11) + 1 ∧ ∀ j : Party G,
    (j ∈ d → ∃ u, T.get (code j).path = pair (num 1) u ∧ vals (g j) u) ∧ (j ∉ d → T.get (code j).path = num 0)
  have h1 := (sorted hs).walk (e := ()) (s₁ := fun _ => I (s.sort (· ≤ ·))) I (evEnd (E := E) (v := v))
    (fun _ e => e ▸ ⟨by simp [Val.size], fun j => ⟨by simp, fun _ => get_zero _⟩⟩) (m'' := m' + 540)
    (fun d y _ _ u T g1 g2 => (Ev.op (k := 514) .put (Ev.soFar (e := ()) (s := fun _ x => x = T) rfl)
      ((ev_snd g1).two ((h ⟨y, u, g1⟩).atCell.tag 1 (y := ()) (r' := fun _ x => ∃ u, x = pair (num 1) u ∧ vals (g y) u) fun u e => ⟨u, rfl, e⟩))
      (by
        rintro T _ rfl ⟨_, _, rfl, ⟨rfl, g3⟩, x, rfl, g4⟩
        refine ⟨⟨?_, fun j => ?_⟩, Nat.mul_le_mul_left 2 g3⟩
        · have := size_put (pair (num 1) x) (code y).path T; have := length_path (code y); have := g4.1.2; have := g2.1
          simp only [Op.run, Val.fst, Val.snd, Val.size, List.length_append, List.length_singleton, Nat.size_one] at *; omega
        · simp only [Op.run, Val.fst, Val.snd, get_put, (Inj.out (α := Party G)).eq_iff, List.mem_append, List.mem_singleton]
          by_cases e : j = y
          · subst e; simp [g4]
          · simpa [e] using g2.2 j)).le (by simp only [Nat.size_one]; omega)) fun _ => id
  refine ((evEnd.two h1).as ?_).le (by rw [show Nat.size 256 = 9 by decide +kernel]; omega)
  rintro _ ⟨_, T, rfl, rfl, g1, g2⟩
  refine ⟨?_, fun j => ?_⟩
  · have := Nat.mul_le_mul_right (2 ^ 30 + 2 ^ 11) (sorted hs).long
    simp only [Val.size, Nat.size_zero]; omega
  · by_cases e : j ∈ s
    · obtain ⟨u, e1, e2⟩ := (g2 j).1 (by simpa using e); simpa [Val.snd, e1, e] using e2
    · simpa [Val.snd, Val.fst, (g2 j).2 (by simpa using e), e] using vals_zero
theorem symbols_made : Made (2 ^ 12) fun c => ∀ E (f : ℕ) (x : Vals) (s : ℕ), (∀ j, most ≤ j → x j = 0) → ∀ w,
    _root_.Cost.both (upto 63) (_root_.Cost.both vals (_root_.Cost.both (upto 128) any)) (f, x, s, ()) w → Ev E w (codeword f x s) vals c (2 ^ 35) := by
  apply Exists.intro
  refine ⟨fun E f x s e0 w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    have e (g : ℕ) : codeword f x s g = ∑ k ∈ range (f + 1), (s : Twin) ^ k * x ((f + 1) * g + k) := by
      unfold codeword curve; rw [Finset.sum_apply]; rfl
    have h3 : Ev E w (fun k : ℕ => (s : Twin) ^ k) (lower 65 twin) _ _ := ev_lower (N := 65) Ev.want fun _ _ => ev_cell
    apply Ev.le
    · apply h3.keep; intro u p
      apply ev_valsTo most
      · intro g
        rw [e]
        generalize hp : (fun k : ℕ => (s : Twin) ^ k) = pw at p
        simp only [show ∀ k, (s : Twin) ^ k = pw k from fun k => congrFun hp k]
        have : Has _ pw u := ⟨p⟩
        exact ev_cell
      · intro g l
        rw [e]; exact sum_eq_zero fun k _ => by rw [e0 _ (by nlinarith), mul_zero]
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Late
