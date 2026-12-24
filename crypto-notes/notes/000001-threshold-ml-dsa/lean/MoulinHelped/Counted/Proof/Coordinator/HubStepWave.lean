import MoulinHelped.Counted.Proof.Coordinator.HubStepOpen
import MoulinHelped.Counted.Proof.Programs.GameWave
open Common Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.Counted.Programs.Safe (exLe exMap exPure)
variable {G : Setup} {k : Kit G} {E : Library} {δ : ENNReal} {φ : Fees} {v w : Val} {c c' : Code} {a m m' n j β π : ℕ} {b : Turn G}

theorem opens_made : Made (2 ^ 10) fun c => ∀ E β (p : ReadyBatch) (y : List ℕ × Bytes) wp wy, β < 2 ^ 257 → pool p wp → sized β y wy →
    Ev E (pair wp wy) (Opens p y) (sized 2) c (2 ^ 17 + 2 ^ 7 * β) :=
  ⟨_, fun E β p y wp wy L h₂ h₃ => by
    have : Has _ p wp := ⟨h₂⟩
    have q : many (sized β) β y.1 wy.fst := h₃.1 ▸ (many_of_code y.1 (le_pair (h₃.1 ▸ h₃.2)).1).1
    have g : Ev E (pair wp wy) y.1 (many (sized β) β) (.comp .fst .snd) 3 := ⟨_, _, rfl, q, le_rfl⟩
    have g₀ : Ev E (pair wp wy) (y.1.drop 32 = []) (sized 2) _ _ := ev _
    clear g
    refine' ((g₀.andThen (p' := (∀ τ ∈ y.1, ¬ p.image τ = none) ∧ ¬ y.1 = [] ∧ y.1.Pairwise (· < ·)) fun e => ?x₁).test ?x₂).le ?x₃
    case x₁ =>
      have g : Ev E (pair wp wy) y.1 (many (sized β) 32) (.comp .fst .snd) 3 := ⟨_, _, rfl, q.le (by simpa using e), le_rfl⟩
      have : ∀ w, Ev E (pair (pair wp wy) w) p.image (table (maybe vecQ)) _ _ := fun w => ev_image (ev p)
      have g₁ : Ev E (pair wp wy) (∀ τ ∈ y.1, ¬ p.image τ = none) (sized 2) _ _ := Ev.want
      clear g
      refine' g₁.andThen fun e' => ?x₄
      case x₄ =>
        have g : Ev E (pair wp wy) y.1 (many (sized 9) 32) (.comp .fst .snd) 3 := ⟨_, _, rfl, (many_imp q fun x hx u r =>
          ⟨r.1, r.1 ▸ size_le_of_lt (d := 8) ((image_lt h₂ (e' x hx)).trans (by decide))⟩).le (by simpa using e), le_rfl⟩
        have : ∀ w, Ev E (pair (pair wp wy) w) y.1 (many (sized 9) 32) _ _ := fun w => g.inRound
        exact Ev.want (r := sized 2)
    case x₂ => exact ⟨fun u => ⟨u.2.2.1, u.2.2.2, u.2.1⟩, fun u => ⟨by simpa using few_tries u.2.1 fun τ e => image_lt h₂ (u.2.2 τ e),
      u.2.2, u.1, u.2.1⟩⟩
    case x₃ => simp only [sizes, wd_eq]; omega, Sized.out.trans (by decide +kernel)⟩
theorem signing_light (t : Task G) (i : Party G) (p ts m) (lim : ℕ) :
    Closes (hubKind β G).ok ((hubKind β G).P lim) ((Start.signing p ts m).flow t i) :=
  Calls.map ((calls_ask trivial).seq fun _ => (calls_flight _).seq fun _ => (calls_spread _ _ _ _ _ _).seq fun _ => (calls_ask trivial).seq fun _ =>
    (calls_require _).seq fun _ => (calls_opened _ _ _ _).seq fun _ => (calls_opened _ _ _ _).seq fun _ => (calls_require _).seq fun _ _ _ => trivial)
    fun _ => trivial
theorem short_light (t : Task G) (i : Party G) (p ts m) (lim : ℕ) :
    Closes (hubKind β G).ok ((hubKind β G).P lim) ((Start.short p ts m).flow t i) :=
  Calls.map (calls_short _ _ _ _ _ (fun _ _ _ => trivial) fun _ _ _ _ => trivial) fun _ => trivial
theorem start_light (t : Task G) (i : Party G) (s p y) (lim : ℕ) : Closes (hubKind β G).ok ((hubKind β G).P lim) ((startOf s p y).flow t i) := by
  cases s; exacts [signing_light .., short_light ..]
theorem evKindOf {s : Bool} (h : Ev E v s flag c m) : Ev E v (kindOfWave s) (sized 10) (.ite c (.num 257) (.num 258)) (m + 11) :=
  (h.branch (p := s = true) (m' := 10) (m'' := 10) (fun _ => test_bool) (fun e => ⟨_, _, rfl, by subst e; exact ⟨congrArg num (by decide +kernel), by decide⟩, by decide⟩)
    fun e => ⟨_, _, rfl, by obtain rfl := Bool.eq_false_iff.2 e; exact ⟨congrArg num (by decide +kernel), by decide⟩, by decide⟩).le (by simp)
def opening (β : ℕ) : _root_.Cost.Rep (List ℕ × Bytes) := _root_.Cost.both tries (sized (β - 2 ^ 30))
theorem four_size {x y z : Bytes} (s : Bool) (hx : (code x).size ≤ 520) (hy : y.length ≤ 33) (hz : (code z).size ≤ a) :
    (code [x, y, z, kindOfWave s]).size ≤ a + 2 ^ 10 := by
  have := size_short hy; have := size_short (y := kindOfWave s) (Byte.le_length 1 _).le
  simp only [size_cons, show (code ([] : List Bytes)).size = 1 from rfl]; omega
theorem evEncode {l : List Bytes} {d : ℕ} (L : β < 2 ^ 257) (h : Ev E v l coded c m) (e : (code l).size + n * 275 + 1 ≤ d) (e' : d ≤ β + 2 ^ 12)
    (g : l.length ≤ n) : Ev E v (encode l) (sized d) (.comp encode_made.code c) (m + (n * (144 * (β + 2 ^ 12) + 2 ^ 12) + 32) + 1) :=
  h.comp fun u q => by
    have s : strings (code l).size n l u := ⟨⟨q, (congrArg Val.size q).le⟩, g⟩
    have : (code l).size.size ≤ 258 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul_left n (show wd (code l).size + 16 ≤ 275 by rw [wd_eq]; omega)
    have := encode_bits s
    refine (encode_made.spec E _ n d l u s (by omega)).le (Nat.add_le_add_right (Nat.mul_le_mul_left n ?_) _)
    clear * - e e'; omega
theorem evBy (x y : ℕ) {s : Bool} (h : Ev E v s flag c m) (e : x < 8 ∧ y < 8 := by decide) :
    Ev E v () (fun _ w => w = num (if s then x else y)) (.ite c (.num x) (.num y)) (m + 5) :=
  (h.branch (p := s = true) (m' := 4) (m'' := 4) (fun _ => test_bool)
    (fun g => ⟨_, _, rfl, by rw [if_pos g], size_le_of_lt (d := 3) e.1⟩) fun g => ⟨_, _, rfl, by rw [if_neg g], size_le_of_lt (d := 3) e.2⟩).le (by simp)
theorem evUnseen {t : Task G} : Ev E v ({} : ByteBlame.View G) (seen t) (.pair (.num 1) (.num 0)) 4 :=
  ⟨_, _, rfl, ⟨⟨⟨rfl, by decide⟩, fun _ => (get_zero _).symm ▸ ⟨none, rfl, rfl⟩⟩, fun _ _ => rfl⟩, le_rfl⟩
variable (k)
theorem wave_plans : Plans k (2 ^ 13) (fun β j (x : Turn G × (Bytes × Bool) × Waving G × List ℕ × Bytes) =>
      _root_.Cost.both (turn β j) (_root_.Cost.both (_root_.Cost.both dig flag) (_root_.Cost.both (waving β x.1) (opening β))) x)
    (fun x => waveStep x.1 x.2.1.1 x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2.1 x.2.2.1.2.2.2.1 x.2.2.1.2.2.2.2 x.2.1.2 x.2.2.2) (fun β j _ => entry β j)
    ⟨2 ^ 23, 2 ^ 10 + 2 ^ 9, 0, 0, 0, 0, 1, 0⟩ := by
  apply Exists.intro; refine ⟨fun E β π L δ φ j x w h => ?_, ?_⟩
  · obtain ⟨b, ⟨rid, κ⟩, ⟨l, c, n, p, s⟩, ts, m⟩ := x; dsimp only at h ⊢
    have hl := h.2.2.1.1
    have : Has (turn β j) b w.fst := ⟨h.1⟩; have : Has dig rid w.snd.fst.fst := ⟨h.2.1.1⟩; have : Has flag κ w.snd.fst.snd := ⟨h.2.1.2⟩
    have : Has (trails β b) l w.snd.snd.fst.fst := ⟨hl.1⟩; have : Has spots c w.snd.snd.fst.snd.fst := ⟨hl.2.1⟩
    have : Has left n w.snd.snd.fst.snd.snd.fst := ⟨hl.2.2.1⟩; have : Has pool p w.snd.snd.fst.snd.snd.snd.fst := ⟨hl.2.2.2.1⟩
    have : Has flag s w.snd.snd.fst.snd.snd.snd.snd := ⟨hl.2.2.2.2⟩
    have : Has (many (sized 9) 32) ts w.snd.snd.snd.fst := ⟨h.2.2.2.1.1⟩; have : Has (sized (β - 2 ^ 30)) m w.snd.snd.snd.snd := ⟨h.2.2.2.2⟩
    have e := h.1.wide; have e' := L.large.2.2
    have hm : (code m).size ≤ β - 2 ^ 30 := h.2.2.2.2.1 ▸ h.2.2.2.2.2
    have ht : (counted ts).length ≤ 33 := by
      have := h.2.2.2.1.1.1; simp [counted, List.length_flatMap, Byte.le_length] at this ⊢; omega
    apply exLe
    · refine' Ex.from (x := ()) (r := same (pair w.fst (pair (nest 1 w.snd.fst) (pair (nest 4 w.snd.snd.fst) (nest 1 w.snd.snd.snd))))) (n := 56)
        (c := .pair .fst (.pair (.comp (nestCode 1) (.comp .fst .snd)) (.pair (.comp (nestCode 4) (.comp .fst (.comp .snd .snd)))
        (.comp (nestCode 1) (.comp .snd (.comp .snd .snd)))))) ⟨_, _, rfl, rfl, by decide⟩ ?a
      case' a => rintro _ rfl
      simp only [nest]
      have hd : (code l.digest).size ≤ 520 := let g := hl.1.1.1.1.1.2.2.2.2.2.2.2.2.1; g.1 ▸ g.2
      have hr : (code l.sid).size ≤ 520 := let g := hl.1.1.1.1.1.2.2.2.2.2.2.2.1; g.1 ▸ g.2
      unfold waveStep
      apply exMap (exHash (evEncode (n := 5) (d := β) e' (codeCons (y := label "sign") Ev.wantCode (codeCons (ev l.digest)
        (codeCons (y := counted ts) Ev.wantCode (codeCons (ev m) (codeCons (evKindOf (ev κ)) codeNil))))) (by
          have := four_size κ hd ht hm; have := size_short (y := label "sign") (n := 30) (by decide +kernel); rw [size_cons]; omega)
        (by omega) le_rfl) (by unfold big; omega))
      intro d
      have : Has dig d.a d.w := ⟨d.ok.1⟩
      refine' Ev.tag 3 (ev_pair (ev b) (ev_pair (ev rid) (ev_pair (x := .wave l c n (taking p ts) s κ) (r := post β b) ?ho
        (ev_pair (x := (startOf κ p (ts, m)).flow l.task l.party)
        (r := going β (hubKind β G) ⟨b.task.afterCommit, []⟩ b.i 3) ?hf
        (ev_pair (x := { l with digest := d.a, start := l.n, attempts := ts.length, fast := κ }) (r := trails β b) ?hl (ev_pair (x := {}) (r := seen b.task) ?hv
        (ev_pair (x := .wave c (encode [l.sid, counted ts, m, kindOfWave κ])) (r := hand β) ?hx (ev_pair (x := true) (r := flag) ?htt (ev_pair (ev c) evNone))))))))) ?hz
      case hl =>
        exact evKind (l := { l with digest := d.a, start := l.n, attempts := ts.length }) (evTries (l := { l with digest := d.a, start := l.n })
          (x := ts.length) h.2.2.1.2.1 (evStart (l := { l with digest := d.a }) (x := l.n) (evDg (l := l) (x := d.a) Ev.want Ev.want) Ev.want)
          Ev.want) (ev κ)
      case ho =>
        exact Ev.as ((evBy 2 1 (ev κ)).two (ev_pair (Ev.want (e := l) (r := trails β b)) (ev_pair (ev c) (ev_pair (ev n) (ev_pair (use2 (ev p) (ev ts) fun _ _ g g' =>
          leftOf_made.spec E p ts _ _ g ⟨g', h.2.2.2.1.2⟩) (ev s)))))) fun _ ⟨_, _, e, q, g⟩ => e ▸ ⟨q, g, h.2.2.1.2⟩
      case hf =>
        rw [show l.task = b.task.afterCommit from hl.1.1.2, show l.party = b.i from hl.1.2.1]
        exact going.start (K := hubKind β G) (d := ⟨b.task.afterCommit, []⟩) 16 (p := (startOf κ p (ts, m)).flow b.task.afterCommit b.i)
          (Ev.as (r' := fun q w => ∃ s : Start, q = s.flow b.task.afterCommit b.i ∧ start β b.task.afterCommit s w)
            ((evBy 4 2 (ev κ)).two (ev_three (ev p) (ev ts) (ev m))) (by
          rintro _ ⟨_, _, rfl, rfl, _, _, _, rfl, g, g', g''⟩
          refine ⟨startOf κ p (ts, m), rfl, ?_⟩
          cases κ <;> exact ⟨_, _, _, rfl, g, And.intro g' h.2.2.2.1.2, sized_le (Nat.sub_le ..) g''⟩)) (late_within ..) (by decide) (by simp)
          (by decide) (start_light ..) (late_asks ..)
      case hv => exact evUnseen
      case hx =>
        exact Ev.tag 3 (ev_pair (ev c) (evEncode (n := 4) (d := β - 2 ^ 10) e' (codeCons (ev l.sid) (codeCons (y := counted ts) Ev.wantCode
          (codeCons (ev m) (codeCons (evKindOf (ev κ)) codeNil)))) (by have := four_size κ hr ht hm; omega) (by omega) le_rfl)) fun _ g => ⟨rfl, g⟩
      case htt => exact (⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩ : Ev E _ true flag (.num 1) 2)
      case hz =>
        have := h.2.2.1.2
        exact fun _ ⟨q₀, q₁, q₂, q₃, q₄⟩ => ⟨rfl, ⟨q₀, q₁, q₂, ⟨⟨[], q₃⟩, (late_within l.task l.party (startOf κ p (ts, m))).mono (by change 16 ≤ 128 - l.n; dsimp only at this; omega)⟩, q₄⟩,
          this.1, this.2.trans (by decide : 64 ≤ 128)⟩
    · exact Programs.paid E (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Cheaters.Coordinator
