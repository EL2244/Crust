import MoulinMajority.Counted.Proof.Programs.GameFlat
import MoulinMajority.Counted.Proof.Programs.GameKey
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {α γ H O Q A : Type} {R : Q → Type} {β π : ℕ} {E : Library} {v w : Val} {c c' c'' : Code}
  {a b m m' m'' n : ℕ} {K : Kind G O Q R γ A} {d : Transcript G} {j : Party G}

theorem sizes' : Nat.size 3 = 2 ∧ Nat.size 5 = 3 ∧ Nat.size 6 = 3 ∧ Nat.size 7 = 3 ∧ Nat.size 8 = 4 ∧ Nat.size 9 = 4 ∧ Nat.size 10 = 4 ∧
    Nat.size long = 23 ∧ max long long = long ∧ Nat.size 16 = 5 ∧ Nat.size 31 = 5 ∧ Nat.size 33 = 6 ∧ Nat.size (2 ^ 256) = 257 := by decide +kernel

namespace Game
section
variable {t : Task G} {x : Outgoing G O × Message G} [h : Ev E v x (flown t) c m]
scoped instance : Ev E v x.2 body (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ ⟨_, ⟨_, _, _, e, u⟩, g⟩ => e ▸ g ▸ u.1
scoped instance : Ev E v x.1.echo seatSet (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ ⟨_, ⟨_, _, _, e, u⟩, g⟩ => e ▸ u.2.1
scoped instance : Ev E v x.1.lists (sized 2) (.comp (placeCode 2) c) (m + 6) :=
  h.place 2 fun _ ⟨_, ⟨_, _, _, e, u⟩, g⟩ => e ▸ ⟨rfl, Small.out (α := Bool) _⟩
scoped instance : Ev E v x.1.spread (sized 2) (.comp (placeCode 3) c) (m + 8) :=
  h.place 3 fun _ ⟨_, ⟨_, _, _, e, u⟩, g⟩ => e ▸ ⟨rfl, Small.out (α := Bool) _⟩
scoped instance : Ev E v x.1.step step (.comp (placeCode 4) c) (m + 10) := h.place 4 fun _ ⟨_, ⟨_, _, _, e, u⟩, g⟩ => e ▸ u.2.2.2
end
theorem flown_echo {t : Task G} {x : Outgoing G O × Message G} (h : flown t x w) : ∀ j ∈ x.1.echo, j ∈ seats t :=
  let ⟨_, ⟨_, _, _, _, u⟩, _⟩ := h; u.2.2.1
scoped instance {x : Message G} [h : Ev E v x body c m] : Ev E v x.entry (mostly vals) (.comp (placeCode 2) c) (m + 6) :=
  h.place 2 fun _ ⟨_, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.1
scoped instance {x : Broadcast G} [h : Ev E v x (common β) c m] : Ev E v x.list (sparse 0 vals) (.comp (placeCode 2) c) (m + 6) :=
  h.place 2 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.2.2.1
scoped instance {x : Broadcast G} [h : Ev E v x (common β) c m] : Ev E v x.word vals (.comp (placeCode 1) c) (m + 4) :=
  h.place 1 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.2.1
scoped instance {x : Broadcast G} [h : Ev E v x (common β) c m] : Ev E v x.sid (sized 520) (.comp (placeCode 4) c) (m + 10) :=
  h.place 4 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ ⟨u.2.2.2.2.1, u.2.2.2.2.1 ▸ (Small.out (α := Dig) _).trans (by decide)⟩
theorem ev_cell {f : Party G → Vals} (h : Ev E v f (sparse 0 vals) c m) (h' : Ev E v j (sized b) c' m') :
    Ev E v (f j) vals (ap .get (.comp .snd c) c') (m + m' + 2 * b + 4) :=
  (table.get (f := f) (h.comp fun _ ⟨_, _, u⟩ => ⟨_, 1, rfl, u.2.1, le_rfl⟩) h').le (by omega)
theorem ev_quiet : Ev E v (Response.quiet : Response G) said (.pair (.num 0) (.num 0)) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
theorem ev_blame (h : Ev E v j (sized b) c m) : Ev E v (Response.complaint j) said (.pair (.num 2) c) (m + 4) :=
  (h.tag 2 fun _ u => ⟨rfl, u.1⟩).le (by simp only [sizes]; omega)
theorem ev_sent {x : Message G} (h : Ev E v x body c m) : Ev E v (Response.sent x) said (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => ⟨rfl, u⟩).le (by simp only [sizes]; omega)
end Game
open MoulinMajority.Counted.Programs.Game

theorem event_made (G : Setup) : Made 256 fun c => ∀ E β (A : Type) (rA : _root_.Cost.Rep A) (h : List (Event G A)) x wp wx, events β rA h wp.snd →
    event β rA x wx → h.length < 64 → Ev E (pair wp wx) () (fun _ u => u.fst = wp.fst ∧ events β rA (h ++ [x]) u.snd) c (2 ^ 13) :=
  ⟨_, fun E β A rA h x wp wx e e' g => by
    have : Has _ x wx := ⟨e'⟩
    have h₁ : Ev E (pair wp wx) h (many (event β rA) 64) (.comp .snd .fst) 3 := ⟨_, _, rfl, e, le_rfl⟩
    have h₀ : Ev E (pair wp wx) () (same wp.fst) (.comp .fst .fst) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    refine' ((h₀.two (inferInstance : Ev E _ (h ++ [x]) (many _ _) _ _)).as ?a).le ?b
    case a => rintro _ ⟨_, _, rfl, rfl, p⟩; exact ⟨rfl, p.le (by simp; omega)⟩
    case b => decide +kernel, Sized.out.trans (by decide +kernel)⟩
theorem going.reply {s : Outgoing G O} {f} {r : Broadcast G} {l : Party G → Vals} (h : Ev E v (.send s f) (going β K d j n) c m)
    (h' : Ev E v r (common β) c' m') (h'' : Ev E v l (sparse 0 vals) c'' m'') : Ev E v (f r l) (going β K ⟨d.task, r :: d.past⟩ j 3)
      (.comp (event_made G).code (.pair c (.pair (.num 0) (.pair c' c'')))) (m + m' + m'' + 2 ^ 13 + 5) :=
  (use2 h ((ev_pair h' h'').tag (y := Event.reply (A := A) r l) (r' := event β K.rA) 0 fun _ u => ⟨rfl, u⟩)
    fun wp wx ⟨p₀, t, i, lim, e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ p =>
      ((event_made G).spec E β A K.rA t _ wp wx e₁ p (by have := e₃.1; omega)).as fun u ⟨g, g'⟩ =>
        ⟨p₀, _, i - 1, lim, g ▸ e₀, g', by rw [play_append, e₂]; exact play_nil (get := K.get) _, e₃.2 r l, by have := e₃.1; simp; omega,
          by have := e₃.1; simp; omega, e₆, e₇ r l, e₈ r l⟩).le (by simp only [sizes]; omega)
theorem going.answer {x : Q} {f} {z : A} (h : Ev E v (.ask x f) (going β K d j (n + 1)) c m) (h' : Ev E v z K.rA c' m') :
    Ev E v (f (K.get x z)) (going β K d j n) (.comp (event_made G).code (.pair c (.pair (.num 1) c'))) (m + m' + 2 ^ 13 + 5) :=
  (use2 h (h'.tag (y := Event.answer (G := G) z) (r' := event β K.rA) 1 fun _ u => ⟨rfl, u⟩)
    fun wp wx ⟨p₀, t, i, lim, e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ p =>
      ((event_made G).spec E β A K.rA t _ wp wx e₁ p (by have := e₃.1; omega)).as fun u ⟨g, g'⟩ =>
        ⟨p₀, _, i - 1, lim, g ▸ e₀, g', by rw [play_append, e₂]; exact play_nil (get := K.get) _, e₃.2 _, by have := e₃.1; simp; omega,
          by omega, e₆, e₇.2 _, e₈.2 _⟩).le (by simp only [sizes]; omega)
theorem going.room {s : Outgoing G O} {f} (h : going β K d j n (.send s f) w) : d.past.length < 44 :=
  let ⟨_, _, _, _, _, _, _, e₃, _, e₅, e₆, _⟩ := h; by have := e₃.1; omega
theorem going.fly {s : Outgoing G O} {f} (h : going β K d j n (.send s f) w) : going β K d j 3 (.send s f) w := h
theorem going.start {p : PartySteps G O Q R γ} (lim : ℕ) (h : Ev E v p (K.starts d.task j) c m) (e : Within p a) (e' : a ≤ 64)
    (g : d.past.length + a ≤ lim) (g' : lim ≤ 44) (u : Closes K.ok (K.P lim) p) (u' : Asks 3 p 3) :
    Ev E v p (going β K d j 3) (.pair c (.num 0)) (m + 2) :=
  (h.two evEnd).as fun _ ⟨_, _, e₀, q, q'⟩ => e₀ ▸ q' ▸ ⟨p, [], a, lim, q, many_nil.2 rfl, play_nil p, e, by simpa using e', g, g', u, u'⟩

theorem send_made (k : Kit G) : Made (2 ^ 13) fun c => ∀ E β π [Lends E G k β π] (H O Q : Type) (R : Q → Type) (γ A : Type)
    (K : Kind G O Q R γ A) rH rK (x : Run G H O Q R γ) y f tags n wx ws wf wt, running β K rH rK x wx → K.idle x.result →
    flown x.transcript.task y ws → going β K x.transcript x.party n (.send y.1 f) wf → tagged tags wt →
    Ev E (pair (pair wx ws) (pair wf wt)) (x.send y.1 y.2 f tags) (_root_.Cost.both (running β K rH rK) tagged) c (168 * 2 ^ 38 + 2 ^ 20 + 356 * π) :=
  ⟨_, fun E β π _ H O Q R γ A K rH rK x y f tags n wx ws wf wt h₀ e h₁ h₂ h₃ => by
    have : Has _ x wx := ⟨h₀⟩; have : Has _ y ws := ⟨h₁⟩; have : Has _ tags wt := ⟨h₃⟩
    have : Has _ (PartySteps.send y.1 f) wf := ⟨h₂.fly⟩
    refine' (ev_pair (ev_running (x := { x with wait := some f, log := y :: x.log }) h₀.1.1 (fun _ => ⟨by simp, e⟩)
      (Ev.want (e := x.party)) (Ev.want (e := x.transcript)) (Ev.want (e := x.own)) (Ev.want (e := some y))
      (Ev.want (e := some (PartySteps.send y.1 f))) (Ev.want (e := x.result))) ((Ev.want (e := x.party ∈ y.1.echo) (r := sized 2)).branch (fun _ => test_zero)
        (fun g => ?a) fun g => ?b)).le ?c
    case a => rw [if_pos g]; exact use2 Ev.want Ev.want ((tag_made k).spec E β π tags _)
    case b => rw [if_neg g]; exact Ev.want
    case c => omega, Sized.out.trans (by decide +kernel)⟩

variable (x : Run G H O Q R γ)
def listOf (y : Outgoing G O × Message G) (r : Broadcast G) (p : Private G) : Party G → Vals := if y.1.spread then p.received false else r.list
def judge (i : Party G) (y : Outgoing G O × Message G) (l : Party G → Vals) (bad : Finset (Party G)) (more : Party G → Prop) : Option (Response G) :=
  if y.1.lists ∧ l i ≠ y.2.entry i then some .quiet else
    (((y.1.echo.erase i).sort (· ≤ ·)).find? fun j => decide (j ∈ bad ∨ j ∉ G.corrupt ∧ more j)).map .complaint
def takeBy (more : (Party G → Vals) → Party G → Prop) (r : Broadcast G) (p : Private G) : Option (Response G ⊕ PartySteps G O Q R γ) :=
  x.wait.bind fun f => x.log.head?.map fun y => let l := listOf y r p; (judge x.party y l p.spoiled (more l)).elim (.inr (f r l)) .inl
theorem min_filter [Fair G] (S : Finset (Party G)) (P : Party G → Prop) {i : DecidablePred P} :
    ((S.filter P).min : Option (Party G)) = (S.sort (· ≤ ·)).find? fun j => decide (P j) := by
  rw [min_eq_head, sort_eq_of (l := (S.sort (· ≤ ·)).filter fun j => decide (P j)) ((sortedLT_sort S).pairwise.filter _) (by simp),
    List.head?_filter]
def untagged (tags : List (Tag G)) (l : Party G → Vals) (j : Party G) : Prop := ¬ (tagParts tags x.transcript).2 (j, x.party, l j)
theorem take_eq [Fair G] (tags apart r p) : x.take tags apart r p = takeBy x (fun l j => apart j ∨ untagged x tags l j) r p := by
  unfold Run.take takeBy
  cases x.wait <;> cases x.log.head? <;> try rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def, listOf, untagged, tagParts, not_exists, not_and, judge]
  rw [← min_filter]
  split_ifs <;> first | rfl | (generalize @Finset.min (Party G) _ _ = o; cases o <;> rfl)
theorem heard_eq [Fair G] (r p) : x.heard r p = takeBy x (fun _ _ => False) r p := by
  rw [Run.heard, take_eq, takeBy, takeBy]
  congr; funext f; congr; funext y
  have : ∀ j, ¬ untagged x (univ.toList.flatMap fun j => [(j, x.transcript, fun _ => r.list j), (j, x.transcript, fun _ => p.received false j)])
      (listOf y r p) j := fun j => not_not.2 <| by
    unfold listOf; split_ifs
    · exact ⟨(j, x.transcript, fun _ => p.received false j), List.mem_flatMap.2 ⟨j, by simp, by simp⟩, rfl, rfl, rfl⟩
    · exact ⟨(j, x.transcript, fun _ => r.list j), List.mem_flatMap.2 ⟨j, by simp, by simp⟩, rfl, rfl, rfl⟩
  simp only [this, or_self]
variable (β K) in
def took (r : Broadcast G) : _root_.Cost.Rep (Option (Response G ⊕ PartySteps G O Q R γ)) := fun y w =>
  maybe (either said (going β K ⟨x.transcript.task, r :: x.transcript.past⟩ x.party 3)) y w ∧ (y.isSome → x.transcript.past.length < 44 ∧ K.idle x.result)
theorem many_in {r : _root_.Cost.Rep α} {P : α → Prop} : ∀ {l : List α} {w}, many r n l w → (∀ y ∈ l, P y) → many (fun y u => r y u ∧ P y) n l w
  | [], _, h, _ => many_nil.2 (many_nil.1 h)
  | y :: l, _, h, e => by
    obtain ⟨u, t, rfl, g, g'⟩ := h.split
    exact (many.cons ⟨g, e y (by simp)⟩ (many_in g' fun z q => e z (by simp [q]))).le h.1
theorem judge_made (k : Kit G) (T : Code) : Made (2 ^ 12 + T.size) fun c => ∀ E β π [Lends E G k β π] (O : Type) t (i : Party G)
    (y : Outgoing G O × Message G) l bad more u nT wi wy wl wb, cnt i wi → flown t y wy → sparse 0 vals l wl → seatSet bad wb →
    (∀ j ∈ seats t, Ev E (pair u (pair wl (code j))) (more j) (sized 2) T nT) →
    Ev E (pair u (pair (pair wi wy) (pair wl wb))) (judge i y l bad more) (maybe said) c (2 ^ 32 + 256 * π + 256 * nT) :=
  ⟨_, fun E β π _ O t i y l bad more u nT wi wy wl wb h₀ h₁ h₂ h₃ hT => by
    have : Has _ i wi := ⟨h₀⟩; have : Has _ y wy := ⟨h₁⟩; have : Has _ l wl := ⟨h₂⟩; have : Has _ bad wb := ⟨h₃⟩
    have q₀ := ev_cell (E := E) (v := pair u (pair (pair wi wy) (pair wl wb))) (f := l) (j := i) Ev.want Ev.wantCode
    have q₁ := ev_entry (E := E) (v := pair u (pair (pair wi wy) (pair wl wb))) (e := y.2.entry) (j := i) Ev.want Ev.wantCode
    have q₂ : Ev E (pair u (pair (pair wi wy) (pair wl wb))) ((y.1.echo.erase i).sort (· ≤ ·))
        (many (fun j w => seat j w ∧ j ∈ seats t) 256) _ _ :=
      (Ev.want (r := many seat 256)).as fun _ q => many_in q fun j e => flown_echo h₁ j (mem_of_mem_erase ((mem_sort _).1 e))
    have q₃ : ∀ z : Held (fun j w => seat j w ∧ j ∈ seats t), Ev E (pair (pair u (pair (pair wi wy) (pair wl wb))) z.w)
        (decide (z.a ∈ bad ∨ z.a ∉ G.corrupt ∧ more z.a)) (sized 2) _ _ := fun z =>
      have g : Ev E (pair (pair u (pair (pair wi wy) (pair wl wb))) z.w) z.a seat .snd 1 := ev_snd z.ok.1
      have : Ev E (pair (pair u (pair (pair wi wy) (pair wl wb))) z.w) (more z.a) (sized 2)
          (.comp T (.pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd (.comp .snd .fst))) .snd))) (13 + nT + 1) :=
        Ev.comp (e := ()) (r := same (pair u (pair wl z.w))) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => e ▸ z.ok.1.1 ▸ hT _ z.ok.2
      Ev.want
    refine' ((Ev.want (r := sized 2) (e := y.1.lists = true ∧ ¬ l i = y.2.entry i)).branch (fun _ => test_zero) (fun q => ?a)
      fun q => ?b).le ?c
    case a => rw [judge, if_pos q]; exact ev_quiet.tag 1 fun _ q => ⟨rfl, q⟩
    case b =>
      rw [judge, if_neg q]
      exact Ev.caseOption (r := fun j w => seat j w ∧ j ∈ seats t) (·.map Response.complaint) Ev.want evNone fun z =>
        (ev_blame (ev_snd z.ok.1)).tag 1 fun _ q => ⟨rfl, q⟩
    case c => simp only [sizes, sizes', long]; omega,
  by have : Sized T T.size := ⟨le_rfl⟩; exact Sized.out.trans (by simp only [sizes, sizes']; omega)⟩
def heeded : _root_.Cost.Rep (Private G) := fun p w => seatSet p.spoiled (place 2 w) ∧
  ∀ y ∈ x.log.head?, x.wait.isSome → y.1.spread → sparse 0 vals (p.received false) (place 1 w).fst
theorem heeded_late {p : Private G} (h : priv p w) : heeded x p w := let ⟨_, _, _, e, u⟩ := h; e ▸ ⟨u.2.2, fun _ _ _ _ => u.2.1.1⟩
theorem heeded_early {a : PrepRun G} {p : Private G} {u : Val} (g : earlyRun β a u) (h : privE p w) : heeded a p w := by
  obtain ⟨_, _, _, rfl, q⟩ := h
  refine ⟨q.2.2, fun y e e' s => ?_⟩
  obtain ⟨f, e'⟩ := Option.isSome_iff_exists.1 e'
  have := g.2.2.2.2.2.1; rw [waiting, e', show a.log.head? = some y from e] at this
  rw [this.2.unspread] at s; cases s
theorem takingBy_made (k : Kit G) (T : Code) : Made (2 ^ 13 + T.size) fun c => ∀ E β π [Lends E G k β π] (H O Q : Type) (R : Q → Type)
    (γ A : Type) (K : Kind G O Q R γ A) rH rK (x : Run G H O Q R γ) more r p u nT wx wr wp, running β K rH rK x wx →
    common β r wr → heeded x p wp → (∀ l wl j, sparse 0 vals l wl → j ∈ seats x.transcript.task → Ev E (pair u (pair wl (code j))) (more l j) (sized 2) T nT) →
    Ev E (pair u (pair wx (pair wr wp))) (takeBy x more r p) (took β K x r) c (2 ^ 33 + 256 * π + 256 * nT) :=
  ⟨_, fun E β π _ H O Q R γ A K rH rK x more r p u nT wx wr wp h₀ h₁ h₂ hT => by
    have : Has _ x wx := ⟨h₀⟩; have : Has _ r wr := ⟨h₁⟩; have : Has (same u) () u := ⟨rfl⟩
    refine' ((Ev.want (e := (waiting x).isSome) (r := sized 2)).branch (p := x.wait.isSome) ?a (fun g => ?b) fun g => ?c).le ?d
    case a =>
      intro _ e; rw [test_bool e]; have := h₀.1.2; unfold waiting
      cases e : x.wait <;> cases e' : x.log <;> simp_all
    case c => exact evEnd.as fun _ e => by cases e' : x.wait <;> simp_all [takeBy, took, maybe]
    case b =>
      obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 g
      obtain ⟨y, t, e'⟩ := List.exists_cons_of_ne_nil (h₀.1.2 g).1
      have hy := h₀.2.2.2.2.1; have hf := h₀.2.2.2.2.2.1; unfold waiting at hf
      simp only [e, e', List.head?_cons, Option.bind_some, Option.map_some] at hf hy
      have gy : Ev E (pair u (pair wx (pair wr wp))) y (flown x.transcript.task) (.comp (.comp .snd (placeCode 3)) (.comp .fst .snd)) 13 :=
        ⟨_, _, rfl, hy.2, le_rfl⟩
      have gf : ∀ w w', Ev E (pair (pair (pair u (pair wx (pair wr wp))) w) w') (.send y.1 f) (going β K x.transcript x.party 3)
          (.comp (.comp .snd (placeCode 4)) (.comp .fst (.comp .snd (.comp .fst .fst)))) 19 := fun _ _ => ⟨_, _, rfl, hf.2, le_rfl⟩
      have gl : Ev E (pair u (pair wx (pair wr wp))) (if y.1.spread then p.received false else r.list) (sparse 0 vals) _ _ :=
        (ev y.1.spread).branch (p := y.1.spread = true) (c' := .comp (.comp .fst (placeCode 1)) (.comp .snd (.comp .snd .snd))) (m' := 11) (fun _ => test_bool)
          (fun s => ⟨_, _, rfl, by rw [if_pos s]; exact h₂.2 y (by simp [e']) g s, le_rfl⟩) fun s => (ev r.list).as fun _ q => by rwa [if_neg s]
      have gb : ∀ w, Ev E (pair (pair u (pair wx (pair wr wp))) w) p.spoiled seatSet (.comp (placeCode 2) (.comp .snd (.comp .snd (.comp .snd .fst)))) 13 :=
        fun _ => ⟨_, _, rfl, h₂.1, le_rfl⟩
      simp only [takeBy, e, e', List.head?_cons, Option.bind_some, Option.map_some]
      refine' Ev.keep (x := listOf y r p) gl fun wl hl => ?e
      case e =>
        generalize listOf y r p = l at hl ⊢
        have : Has _ l wl := ⟨hl⟩
        refine' (use2 (Ev.want (e := ()) (r := same u)) (((ev x.party).two gy.inRound).two ((ev_snd hl).two (gb _)))
          (s := maybe said) (e := judge x.party y l p.spoiled (more l)) ?f).keep fun wj hj => ((ev_snd (r := same wj) (x := ()) rfl).branch
            (p := (judge x.party y l p.spoiled (more l)).isSome) ?g (fun q => ?h) fun q => ?i).tag 1
              (r := either said (going β K ⟨x.transcript.task, r :: x.transcript.past⟩ x.party 3)) fun _ q => ⟨⟨rfl, q⟩, fun _ => ⟨hf.2.room, (h₀.1.2 g).2⟩⟩
        case f =>
          rintro _ _ rfl ⟨_, _, rfl, ⟨_, _, rfl, p₀, p₁⟩, _, _, rfl, p₂, p₃⟩
          exact (judge_made k T).spec E β π O x.transcript.task _ y l _ _ _ nT _ _ _ _ p₀ p₁ p₂ p₃ fun j e => hT l _ j p₂ e
        case g =>
          generalize judge x.party y l p.spoiled (more l) = o at *
          rintro _ rfl; cases o
          · simpa [maybe] using hj
          · simp; rintro rfl; simpa [Val.fst] using hj.1
        case h =>
          generalize judge x.party y l p.spoiled (more l) = o at *
          obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 q
          exact Ev.tag 0 (r := said) (c := .comp .snd .snd) (m := 3) ⟨_, _, rfl, hj.2, le_rfl⟩ fun _ q => ⟨rfl, q⟩
        case i =>
          generalize judge x.party y l p.spoiled (more l) = o at *
          obtain rfl := Option.not_isSome_iff_eq_none.1 q
          exact (going.reply (gf wl wj) Ev.want Ev.want).tag 1 fun _ q => ⟨rfl, q⟩
    case d => simp only [sizes]; omega,
  by have : Sized T T.size := ⟨le_rfl⟩; exact Sized.out.trans (by simp only [sizes, sizes']; omega)⟩
theorem taking_made (k : Kit G) (T : Code) : Made (2 ^ 13 + T.size) fun c => ∀ E β π [Lends E G k β π] (H O Q : Type) (R : Q → Type)
    (γ A : Type) (K : Kind G O Q R γ A) rH rK (x : Run G H O Q R γ) more r p u nT wx wr wp, running β K rH rK x wx →
    common β r wr → priv p wp → (∀ l wl j, sparse 0 vals l wl → j ∈ seats x.transcript.task → Ev E (pair u (pair wl (code j))) (more l j) (sized 2) T nT) →
    Ev E (pair u (pair wx (pair wr wp))) (takeBy x more r p) (took β K x r) c (2 ^ 33 + 256 * π + 256 * nT) :=
  ⟨_, fun E β π _ H O Q R γ A K rH rK x more r p u nT wx wr wp h₀ h₁ h₂ =>
    (takingBy_made k T).spec E β π H O Q R γ A K rH rK x more r p u nT wx wr wp h₀ h₁ (heeded_late x h₂), Sized.out⟩
theorem untagged_made (G : Setup) : Made (2 ^ 10) fun g => ∀ E [Fair G] (H O Q : Type) (R : Q → Type) (γ : Type)
    (x : Run G H O Q R γ) tags l j wt wi wl, tagsAt x.transcript (tagParts tags x.transcript) wt → cnt x.party wi → x.party ∈ seats x.transcript.task →
    sparse 0 vals l wl → Ev E (pair (pair wt wi) (pair wl (code j))) (untagged x tags l j) (sized 2) g (5 * 2 ^ 30 + 2 ^ 12) :=
  ⟨_, fun E _ H O Q R γ x tags l j wt wi wl h₀ h₁ e h₂ => by
    have : Has _ x.party wi := ⟨h₁⟩; have : Has _ l wl := ⟨h₂⟩; have : Has seat j (code j) := ⟨rfl, seat_size j⟩
    have g : Ev E (pair (pair wt wi) (pair wl (code j))) (l j) vals _ _ := ev_cell (ev l) (ev j)
    have g' : Ev E (pair (pair wt wi) (pair wl (code j))) ((tagParts tags x.transcript).2 (j, x.party, l j)) (sized 2) _ _ :=
      keyedBy.get (c := .comp .snd (.comp .fst .fst)) (m := 5) ⟨_, _, rfl, h₀.2, le_rfl⟩ (ev_ekey (ev j) (ev x.party) g) ⟨e, g.fact fun _ u => u.2⟩
    exact (ev (¬ (tagParts tags x.transcript).2 (j, x.party, l j))).le (by omega), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Programs
