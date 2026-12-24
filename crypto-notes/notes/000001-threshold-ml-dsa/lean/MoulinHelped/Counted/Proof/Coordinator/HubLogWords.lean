import MoulinHelped.Counted.Proof.Coordinator.FormSum
import MoulinHelped.Counted.Proof.Coordinator.HubRep
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {X Y : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' n β π : ℕ}

abbrev overCode (c c' : Code) : Code := Cost.walk c (.num 0) (ap .put (.comp .snd .fst) (.pair .snd (atCell c')))
theorem evOver {l : List (Party G)} {f : Party G → X} {r : Cost.Rep X} (h : Ev E v l (many seat n) c m)
    (h' : ∀ z : Cost.Held (seat (G := G)), z.a ∈ l → Ev E (pair v z.w) (f z.a) r c' m') :
    Ev E v f (fun f w => ∀ j ∈ l, r (f j) (w.get (code j).path)) (overCode c c') (m + n * (m' + n.size + 600) + 17) :=
  (h.walk (x := ()) (s₀ := fun _ s => s = num 0) (m'' := m' + 577) (fun d s => ∀ j ∈ d, r (f j) (s.get (code j).path)) evEnd
    (fun _ _ => by simp) (fun d y t e u s g g' => (Ev.op (z := ()) (r'' := fun _ s' => ∀ j ∈ d ++ [y], r (f j) (s'.get (code j).path)) (k := 514) .put
      (Ev.soFar (e := ()) (s := same s) rfl) ((ev_snd g).two (h' ⟨y, u, g⟩ (by simp [e])).atCell) (by
        rintro s' _ rfl ⟨x', x, rfl, p, q⟩
        refine ⟨fun j hj => ?_, Nat.mul_le_mul_left 2 p.2⟩
        change r _ ((s'.put x'.path x).get _)
        rw [show x' = code y from p.1, get_put]
        by_cases e' : j = y
        · rw [e', if_pos rfl]; exact q
        · rw [if_neg fun g => e' (Inj.out g)]; exact g' j (by simpa [e'] using hj))).le (by omega)) fun _ => id).le (by ring_nf; omega)
theorem evGet [Data X] {f : X → Y} {x : X} {r : Cost.Rep Y} (h : Ev E v f (table r) c m) (h' : Ev E v x (sized b) c' m') :
    Ev E v (f x) r (ap .get c c') (m + m' + 2 * b + 2) := (Wire.evRead h h').le (by omega)
theorem evOr {x d : X} {r : Cost.Rep X} (h : Ev E v x (withDefault d r) c m) (h' : Ev E v d r c' m') :
    Ev E v x r (onSome c c' .snd) (m + max m' 1 + 11) := by
  obtain ⟨u, i, h1, ⟨o, h2, e⟩, h3⟩ := h.out
  exact e ▸ Ev.caseOption (·.getD d) ⟨u, i, h1, h2, h3⟩ h' fun z => ev_snd z.ok
theorem evNoBytes (e : 2 ≤ a) : Ev E v ([] : Bytes) (sized a) (.num 1) 2 := ⟨_, _, rfl, ⟨rfl, e⟩, by decide⟩
theorem atOlds {t : Task G} {f : Party G → X} {r : Cost.Rep X} (e : t.receivers = ∅) (p : ∀ j ∈ t.partyList, r (f j) (w.get (code j).path)) : atSeats t r f w :=
  fun j hj => p j (by simpa [seats, Task.receiverList, e] using hj)

def postTag : Post G → ℕ | .loading => 0 | .wave _ _ _ _ _ s => if s then 2 else 1
theorem evShort {b : Turn G} {o : Post G} (h : Ev E v o (post β b) c m) : Ev E v o.short flag (ap .eq (.comp .fst c) (.num 2)) (m + 20) := by
  have A : Ev E v (postTag o) (sized 4) (.comp .fst c) (m + 1 + 1) := h.comp fun u p => ⟨_, 1, rfl, by
    have : u.fst = num (postTag o) := by cases o; exacts [p, p.1]
    rw [show u.fst = _ from this]; exact ⟨rfl, by rcases o with _ | ⟨_, _, _, _, _, _ | _⟩ <;> simp only [postTag] <;> decide⟩, le_rfl⟩
  have B : Ev E v 2 (sized 4) (.num 2) 4 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
  exact ((inferInstance : Ev E v (postTag o = 2) (sized 2) _ _).bool (by rcases o with _ | ⟨_, _, _, _, _, _ | _⟩ <;> simp [Post.short, postTag])).le (by omega)
abbrev shortCode : Code := ap .eq (.comp .fst (.comp (placeCode 1) .snd)) (.num 2)
theorem short_ev {b : Turn G} {l : Link G} {o : After G} (h : after β b l o w) :
    Ev E w o.short flag (Cost.pick .fst [.num 0, .num 0, shortCode, shortCode] 0) 100 := by
  have tag (i : ℕ) (e : w.fst = num i) : run E .fst w = pure (num i, 1) := e ▸ rfl
  have no : Ev E w false flag (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩
  cases o
  · exact (Ev.pick (tag 0 h.1) rfl no).le (by decide)
  · exact (Ev.pick (tag 1 h.1) rfl no).le (by decide)
  · exact (Ev.pick (tag 2 h.1) rfl (evShort (m := 5) ⟨_, _, rfl, h.2.1.2.1, le_rfl⟩)).le (by decide)
  · exact (Ev.pick (tag 3 h.1) rfl (evShort (m := 5) ⟨_, _, rfl, h.2.1.2.1, le_rfl⟩)).le (by decide)
theorem crowd_sub {s : Bool} {t : Task G} {i : Party G} (h : i ∈ (crowd s t).partyList) : i ∈ t.partyList := by
  unfold crowd at h; split_ifs at h; swap; · exact h
  cases t <;> first | exact h | exact (mem_sort _).2 (signers_sub _ ((mem_sort _).1 h))
theorem heardAt.crowd {s : Bool} {t : Task G} {y : Heard G} (h : heardAt (Coordinator.crowd s t) y w) : heardAt t y w :=
  ⟨h.1, fun i e => h.2 i fun g => e (crowd_sub g)⟩
theorem crowd_made (k : Kit G) : Made (2 ^ 12) fun g => ∀ E β π [Lends E G k β π] (b : Turn G) t l o wl wo, along β b t l wl → after β b l o wo →
    Ev E (pair wl wo) (crowd o.short l.task).partyList (many seat 128) g (2 ^ 23 + 2 ^ 8 * π) := by
  apply Exists.intro; refine ⟨fun E β π _ b t l o wl wo h h' => ?_, ?_⟩
  · have T : Ev E (pair wl wo) l.task task (.comp (placeCode 1) .fst) 5 := ⟨_, _, rfl, h.1.1.1.1.2.1, le_rfl⟩
    have K : Ev E (pair wl wo) l.task.signers seatSet _ _ := inferInstance
    refine (((ev_snd (r := same wo) (x := ()) rfl).comp fun _ e => e ▸ short_ev h').branch (p := o.short = true) (fun _ => test_bool)
      (fun e => K.as fun _ q => ?_) fun e => (inferInstance : Ev E _ l.task.partyList (many seat 128) _ _).as fun _ q => ?_).le (Lin.le π (by decide +kernel))
    · obtain ⟨S, key, z, g⟩ := h.1.1.2.1
      have := seatSet_sort q (card_signers' T.ok).2
      rw [crowd, if_pos e]; rwa [g] at this ⊢
    · rwa [crowd, if_neg e]
  · exact Sized.out.trans (by decide +kernel)
theorem only_made (k : Kit G) : Made (2 ^ 12) fun c => ∀ E β π [Lends E G k β π] (t : Task G) y wt wy, task t wt → t.receivers = ∅ → words β t y wy →
    Ev E (pair wt wy) (Form.onlyOf t.signers y) (words β t) c (2 ^ 26 + 2 ^ 8 * π) := by
  apply Exists.intro; refine ⟨fun E β π _ t y wt wy ht hn hy => ?_, ?_⟩
  · have T : Ev E (pair wt wy) t task .fst 1 := ⟨_, _, rfl, ht, le_rfl⟩
    apply Ev.le
    · apply (inferInstance : Ev E _ t.signers seatSet _ _).keep; intro u hu
      have : Has _ _ u := ⟨hu⟩
      refine' (evOver (f := Form.onlyOf t.signers y) (r := maybe (sized (β + 2 ^ 38)))
        (inferInstance : Ev E (pair wt wy) t.partyList (many seat 128) _ _).inRound fun x hx => ?a).as fun _ => atOlds hn
      have J := ev_snd (E := E) (v := pair (pair wt wy) u) x.ok
      exact Safe.evIte (P := x.a ∈ t.signers) Ev.wantCode (fun _ => Ev.op (z := y x.a) (k := 514) .get
        (⟨_, 5, rfl, rfl, le_rfl⟩ : Ev E (pair (pair (pair wt wy) u) x.w) () (same wy) (.comp .snd (.comp .fst .fst)) 5) J (by
          rintro _ _ rfl q
          exact ⟨q.1 ▸ hy x.a (List.mem_append_left _ hx), Nat.mul_le_mul_left 2 q.2⟩)) fun _ => evNone
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem words_proved (k : Kit G) : Made (2 ^ 12) fun c => ∀ E β π [Lends E G k β π] z m (a : ByteBlame.CorruptReply G) (t : Task G) y wa wt wy, m + 2 ^ 30 ≤ β →
    act z m a wa → task t wt → t.receivers = ∅ → heardAt t y wy →
    Ev E (pair wa (pair wt wy)) (wordsOf a y) (words β t) c (2 ^ 24 + 2 ^ 8 * π) := by
  apply Exists.intro; refine ⟨fun E β π _ z m a t y wa wt wy e ha ht hn hy => ?_, ?_⟩
  · obtain ⟨_, -, ha, -⟩ := ha
    have T : Ev E (pair wa (pair wt wy)) t task (.comp .fst .snd) 3 := ⟨_, _, rfl, ht, le_rfl⟩
    refine' ((evOver (f := wordsOf a y) (r := maybe (sized (β + 2 ^ 38))) (m' := 2000 + π) (inferInstance : Ev E _ t.partyList (many seat 128) _ _) fun x hx => ?a).as
      fun _ => atOlds hn).le ?c
    case c => simp only [sizes]; ring_nf; omega
    have J := ev_snd (E := E) (v := pair wa (pair wt wy)) x.ok
    have M : Ev E (pair (pair wa (pair wt wy)) x.w) a.mute asSet (.comp (placeCode 1) (.comp .fst .fst)) 7 := ⟨_, _, rfl, ha.2.1, le_rfl⟩
    have S : Ev E (pair (pair wa (pair wt wy)) x.w) a.said (table (withDefault [] (sized (β + 2 ^ 38)))) (.comp .fst (.comp .fst .fst)) 5 :=
      ⟨_, _, rfl, fun j => let ⟨o, p, q⟩ := ha.1 j; ⟨o, by cases o; exacts [p, ⟨p.1, sized_le (by omega) p.2⟩], q⟩, le_rfl⟩
    have H : Ev E (pair (pair wa (pair wt wy)) x.w) y (table (Cost.both (sized (2 ^ 38)) cnt)) (.comp .snd (.comp .snd .fst)) 5 :=
      ⟨_, _, rfl, hy.1, le_rfl⟩
    exact (Safe.evIte (evMem (h := M) (h' := J)) (fun _ => evNone) fun _ => Safe.evIte (evCorrupt (h := J))
      (fun _ => (evOr (evGet S J) (evNoBytes (by omega))).tag (y := some (a.said x.a)) 1 fun _ p => holds_some p) fun _ => (evGet H J).comp (c' := .fst) fun _ p =>
        ⟨_, 1, rfl, Sub.out (r := sized (β + 2 ^ 38)) _ _ (sized_le (by omega) p.1), le_rfl⟩).le (by simp only [sizes]; omega)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Coordinator
