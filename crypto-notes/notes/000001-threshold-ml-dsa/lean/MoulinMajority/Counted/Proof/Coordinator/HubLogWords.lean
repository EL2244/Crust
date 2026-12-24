import MoulinMajority.Counted.Proof.Coordinator.HubRep
import MoulinMajority.Counted.Proof.Programs.GameTab
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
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
end MoulinMajority.Counted.Cheaters.Coordinator
