import MoulinHelped.Counted.Proof.Programs.AlgKeep
import MoulinHelped.Counted.Proof.Programs.GameTab
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {β π : ℕ} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n : ℕ}

theorem keep_zero : keep 0 (num 0) := ⟨by decide, fun _ _ => (get_zero _).symm ▸ vals_zero⟩

theorem ev {α : Type} (x : α) {r : _root_.Cost.Rep α} [h : Ev E v x r c m] : Ev E v x r c m := h
theorem _root_.Cost.Ev.some {α : Type} {x : α} {r : _root_.Cost.Rep α} (h : Ev E v x r c m) : Ev E v (some x) (maybe r) (.pair (.num 1) c) (m + 3) :=
  inferInstance

def reown (x : OnlineRun G) (o : OutputShares) : OnlineRun G := { x with own := (x.own.1, o) }
theorem reown_made (G : Setup) : Made 128 fun g => ∀ E β (x : OnlineRun G) o u w, lateRun β x u → keep o w →
    Ev E (pair u w) (reown x o) (lateRun β) g 128 :=
  ⟨_, fun E β x o u w h h' => by
    have : Has (lateRun β) x u := ⟨h⟩; have : Has keep o w := ⟨h'⟩
    have e : Ev E (pair u w) x.own (_root_.Cost.both cnt keep) _ _ := inferInstance
    exact (ev_running (x := reown x o) h.1.1 h.1.2 (ev x.party) (ev x.transcript)
      (ev (x.own.1, o)) (ev x.log.head?)
      (ev (waiting x)) (ev x.result)).le (by decide),
  Sized.out.trans (by decide +kernel)⟩
def addedIn (adds : ℕ → ℕ → OutputShares) (tests : ℕ → Party G → Vals) (u : Val) : Prop :=
  table (table keep) adds (place 3 u) ∧ table (table vals) tests (place 5 u)
theorem grown_made : Made (2 ^ 11 + 2 ^ 10) fun g => ∀ E (o : OutputShares) (y : Vals) u w, keep o u → vals y w →
    Ev E (pair u w) (update o .tagTest (o .tagTest + y)) keep g (2 ^ 32 - 2 ^ 20) :=
  ⟨_, fun E o y u w h h' => by
    have : Has _ o u := ⟨h⟩; have : Has _ y w := ⟨h'⟩
    exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem added_made (k : Kit G) : Made (2 ^ 12) fun g => ∀ E β π [Lends E G k β π] adds tests (x : OnlineRun G) u w, addedIn adds tests u →
    lateRun β x w → Ev E (pair u w) (added adds tests x) keep g (2 ^ 32 + π) :=
  ⟨_, fun E β π _ adds tests x u w h h' => by
    have : Has (lateRun β) x w := ⟨h'⟩
    have e : Ev E (pair u w) x.own (_root_.Cost.both cnt keep) _ _ := inferInstance
    have e' : Ev E (pair u w) (G.point x.party) (sized 9) _ _ := Ev.want
    have f₀ := table.get (table.get (⟨_, _, rfl, h.1, le_rfl⟩ : Ev E (pair u w) adds _ (.comp (placeCode 3) .fst) 9) (x := x.own.1) (b := 301)
      inferInstance) e'
    have f₁ := table.get (table.get (⟨_, _, rfl, h.2, le_rfl⟩ : Ev E (pair u w) tests _ (.comp (placeCode 5) .fst) 13) (x := x.own.1) (b := 301)
      inferInstance) (ev x.party)
    exact (use2 f₀ f₁ (grown_made.spec E _ _)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem less_made (k : Kit G) : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] adds tests (x : OnlineRun G) u w, addedIn adds tests u →
    lateRun β x w → Ev E (pair u w) (less adds tests x) (lateRun β) g (46 * 2 ^ 33 + 2 ^ 32 + 2 ^ 11 + π) :=
  ⟨_, fun E β π _ adds tests x u w h h' => by
    have : Has (lateRun β) x w := ⟨h'⟩
    have e : Ev E (pair u w) x.own (_root_.Cost.both cnt keep) _ _ := inferInstance
    exact (use2 (ev_snd h') (call2 (f := (· - ·)) (subK.spec E) (ev x.own.2)
      ((added_made k).spec E β π adds tests x u w h h')) ((reown_made G).spec E β x _)).le (by omega), Sized.out.trans (by decide +kernel)⟩
def more (adds : ℕ → ℕ → OutputShares) (tests : ℕ → Party G → Vals) (x : OnlineRun G) : OnlineRun G := reown x (x.own.2 + added adds tests x)
theorem more_less (adds tests) (x : OnlineRun G) : more adds tests (less adds tests x) = x := by simp [more, less, reown, added]
theorem more_made (k : Kit G) : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] adds tests (x : OnlineRun G) u w, addedIn adds tests u →
    lateRun β x w → Ev E (pair u w) (more adds tests x) (lateRun β) g (45 * 2 ^ 33 + 2 ^ 32 + 2 ^ 11 + π) :=
  ⟨_, fun E β π _ adds tests x u w h h' => by
    have : Has (lateRun β) x w := ⟨h'⟩
    have e : Ev E (pair u w) x.own (_root_.Cost.both cnt keep) _ _ := inferInstance
    exact (use2 (ev_snd h') (call2 (f := (· + ·)) (addK.spec E) (ev x.own.2)
      ((added_made k).spec E β π adds tests x u w h h')) ((reown_made G).spec E β x _)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem lastStep_made (G : Setup) : Made 64 fun g => ∀ E β (x : OnlineRun G) w, lateRun β x w → Ev E w (lastStep x) step g 64 :=
  ⟨_, fun E β x w h => by
    have : Has (lateRun β) x w := ⟨h⟩
    exact (Ev.caseOption (fun o : Option (Outgoing G OutputShares × Message G) => o.elim Step.other (·.1.step)) (o := x.log.head?) inferInstance ev_other
      fun z => (ev_snd z.ok).place 4 fun _ ⟨_, _, _, _, e, g⟩ => e ▸ g.2.2.2.1).le (by decide), Sized.out.trans (by decide +kernel)⟩

theorem part {α : Type} {x : α} {r : _root_.Cost.Rep α} {u : Val} (i : ℕ) (h : r x (place i u)) (e : Ev E v () (same u) c m) :
    Ev E v x r (.comp (placeCode i) c) (m + (2 * i + 1) + 1) := e.place i fun _ g => (show _ = u from g) ▸ h
theorem here {u : Val} [h : Var v () (same u) c m] : Ev E v () (same u) c m := h.out E
theorem has_same (u : Val) : Has (same u) () u := ⟨rfl⟩
theorem lateAt_proved (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] b (l : List (OnlineRun G)) (i : ℕ) wl wi,
    lates β l wl → sized b i wi → Ev E (pair wl wi) l[i]? (maybe (lateRun β)) c (46 * 2 ^ 33 + π + 2 * b) :=
  ⟨_, fun E β π _ b l i wl wi ⟨adds, tests, h₀, h₁, h₂, h₃, h₄, h₅⟩ hi => by
    have f₁ : ∀ u, Ev E (pair wl u) () (same wl) .fst 1 := fun _ => ⟨_, _, rfl, rfl, le_rfl⟩
    have e : l[i]? = (l[i]?.map (less adds tests)).map (more adds tests) := by cases l[i]? <;> simp [more_less]
    rw [e]
    exact (Ev.caseOption (Option.map (more adds tests)) (table.get (part 1 h₁ (f₁ wi)) (ev_snd hi)) evNone fun z =>
      (use2 (f₁ wi).inRound (ev_snd z.ok) fun _ _ p => (more_made k).spec E β π adds tests z.a _ _ ((show _ = wl from p) ▸ ⟨h₃, h₅⟩)).some).le
      (by omega), Sized.out.trans (by decide +kernel)⟩
theorem firstAt_map {α γ : Type} (f : α → γ) {l l' : List α} (e : l.map f = l'.map f) : firstAt' f l = firstAt' f l' := by
  have g : ∀ (l : List α) x, firstAt' f l x = (l.map f).findIdx? fun y => y = x := fun l x => by
    rw [firstAt', List.findIdx?_map]; rfl
  funext x; rw [g, g, e]
theorem lateSet_proved (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (l : List (OnlineRun G)) (i : ℕ) a wl wi wa,
    lates β l wl → cnt i wi → lateRun β a wa → (∃ a₀ ∈ l[i]?, placeOf a = placeOf a₀) →
    Ev E (tuple [wl, wi, wa]) (l.set i a) (lates β) c (47 * 2 ^ 33 + π) :=
  ⟨_, fun E β π _ l i a wl wi wa ⟨adds, tests, h₀, h₁, h₂, h₃, h₄, h₅⟩ hi ha ⟨a₀, e₀, e₁⟩ => by
    have f₁ : Ev E (tuple [wl, wi, wa]) () (same wl) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have f₂ : Ev E (tuple [wl, wi, wa]) i cnt (placeCode 1) 3 := ⟨_, _, run_place 1 _, hi, le_rfl⟩
    have f₃ : Ev E (tuple [wl, wi, wa]) a (lateRun β) (placeCode 2) 5 := ⟨_, _, run_place 2 _, ha, le_rfl⟩
    have lt : i < l.length := (List.getElem?_eq_some_iff.1 e₀).1
    have e₂ : (l.set i a).map placeOf = l.map placeOf := by
      rw [List.map_set, e₁]; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 e₀; rw [← List.map_set, List.set_getElem_self]
    refine (ev_six (part (r := fun _ u => u = num l.length) (x := ()) 0 h₀ f₁)
      (table.put (f' := fun c : ℕ => (l.set i a)[c]?.map (less adds tests)) (part 1 h₁ f₁) f₂
        ((use2 f₁ f₃ fun _ _ p => (less_made k).spec E β π adds tests a _ _ ((show _ = wl from p) ▸ ⟨h₃, h₅⟩)).some) (by simp [lt]) fun z g => by
          rw [List.getElem?_set_ne g.symm])
      (part 2 h₂ f₁) (part 3 h₃ f₁)
      (table.put (f' := fun c : ℕ => (l.set i a)[c]?.elim .other lastStep) (part 4 h₄ f₁) f₂ (f₃.comp ((lastStep_made G).spec E β a))
        (by simp [lt]) fun z g => by rw [List.getElem?_set_ne g.symm]) (part 5 h₅ f₁)
      fun _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅ => ⟨adds, tests, g₀.trans (by simp), g₁, firstAt_map placeOf e₂ ▸ g₂, g₃, g₄, g₅⟩).le
      (by omega), Sized.out.trans (by decide +kernel)⟩
theorem latePush_proved (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (l : List (OnlineRun G)) a wl wa,
    lates β l wl → lateRun β a wa → l.length < 2 ^ 300 → Ev E (pair wl wa) (l ++ [a]) (lates β) c (47 * 2 ^ 33 + π) :=
  ⟨_, fun E β π _ l a wl wa ⟨adds, tests, h₀, h₁, h₂, h₃, h₄, h₅⟩ ha lt => by
    have f₁ : Ev E (pair wl wa) () (same wl) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have f₂ : Ev E (pair wl wa) l.length cnt _ _ := part 0 (h₀ ▸ cnt_of lt) f₁
    have : Has (lateRun β) a wa := ⟨ha⟩
    have e : Ev E (pair wl wa) a.own (_root_.Cost.both cnt keep) _ _ := inferInstance
    have f₃ : Ev E (pair wl wa) (placeOf a) (sized (301 + 301 + 1)) _ _ := codePair (h := ev a.party) (h' := ev a.own.1)
    have g := @ledger_append' _ _ placeOf l a
    refine (ev_six (x₀ := l.length + 1) (inferInstance : Ev E _ _ (sized _) _ _)
      (table.put (f' := fun c : ℕ => (l ++ [a])[c]?.map (less adds tests)) (part 1 h₁ f₁) f₂
        ((use2 f₁ (ev_snd ha) fun _ _ p => (less_made k).spec E β π adds tests a _ _ ((show _ = wl from p) ▸ ⟨h₃, h₅⟩)).some) (by simp) fun z g => by
          rcases lt_or_gt_of_ne g with g | g
          · rw [List.getElem?_append_left g]
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)])
      (table.put (f' := firstAt' placeOf (l ++ [a])) (y := some ((firstAt' placeOf l (placeOf a)).getD l.length)) (part 2 h₂ f₁) f₃
        ((Ev.caseOption (·.getD l.length) (table.get (part 2 h₂ f₁) f₃) f₂ fun z => ev_snd z.ok).some)
        ((congrFun (congrArg (·.2.2) g) _).trans (by dsimp only; rw [@update_self _ _ (_)]; rfl)) fun z e => (congrFun (congrArg (·.2.2) g) _).trans (by dsimp only; rw [@update_of_ne _ _ (_) _ _ e]; rfl))
      (part 3 h₃ f₁)
      (table.put (f' := fun c : ℕ => (l ++ [a])[c]?.elim .other lastStep) (part 4 h₄ f₁) f₂ ((ev_snd ha).comp ((lastStep_made G).spec E β a))
        (by simp) fun z g => by
          rcases lt_or_gt_of_ne g with g | g
          · rw [List.getElem?_append_left g]
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]) (part 5 h₅ f₁)
      fun _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅ => ⟨adds, tests, g₀.1.trans (by simp [code]), g₁, g₂, g₃, g₄, g₅⟩).le
      (by omega), Sized.out.trans (by decide +kernel)⟩
theorem find_first {α γ : Type} (f : α → γ) (x : γ) (p : α → Bool) (e : ∀ y, p y ↔ f y = x) :
    ∀ l : List α, l.find? p = (firstAt' f l x).bind (l[·]?)
  | [] => rfl
  | y :: l => by
    have := find_first f x p e l
    by_cases g : f y = x
    · simp [firstAt', List.findIdx?_cons, g, (e y).2 g]
    · have g' : p y = false := by rw [← Bool.not_eq_true, e]; exact g
      simp only [firstAt'] at this
      simp only [List.find?_cons, g', firstAt', List.findIdx?_cons, g, decide_false, Bool.false_eq_true, if_false, this]
      cases List.findIdx? _ l <;> simp
theorem ownAt_proved (k : Kit G) : Made (2 ^ 17) fun c => ∀ E β π [Lends E G k β π] n (s : State G) (j : Party G) (no : ℕ) ws wn,
    state β n s ws → cnt no wn → Ev E (tuple [ws, code j, wn])
      ((s.runs.find? fun b => b.party = j ∧ b.own.1 = no).elim 0 (·.own.2)) keep c (46 * 2 ^ 33 + 2 ^ 13 + π) :=
  ⟨_, fun E β π _ n s j no ws wn hs hn => by
    have f₁ : Ev E (tuple [ws, code j, wn]) s.runs (lates β) (.comp (placeCode 0) .fst) 3 := ⟨_, _, rfl, hs.2.1, le_rfl⟩
    have f₂ : Ev E (tuple [ws, code j, wn]) j (sized 257) (placeCode 1) 3 := ⟨_, _, run_place 1 _, ⟨rfl, seat_size j⟩, le_rfl⟩
    have f₃ : Ev E (tuple [ws, code j, wn]) no cnt (placeCode 2) 5 := ⟨_, _, run_place 2 _, hn, le_rfl⟩
    rw [find_first placeOf (j, no) _ fun y => by simp [placeOf]]
    have f₄ : Ev E _ (firstAt' placeOf s.runs (j, no)) (maybe cnt) _ _ :=
      table.get (f₁.place 2 fun _ ⟨_, _, u⟩ => u.2.2.1) (codePair (h := f₂) (h' := f₃))
    have f₅ := Ev.caseOption (fun o : Option ℕ => o.bind (s.runs[·]?)) f₄ evNone fun z =>
      use2 f₁.inRound (ev_snd z.ok) ((lateAt_proved k).spec E β π _ s.runs z.a)
    exact (Ev.caseOption (fun o : Option (OnlineRun G) => o.elim 0 (·.own.2)) f₅ ⟨_, _, rfl, keep_zero, le_rfl⟩ (c' := .num 0) fun z =>
      ((ev_snd z.ok).place 2 (r' := _root_.Cost.both cnt keep) fun _ u => u.2.2.2.1).comp (c' := .snd) fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩).le
      (by simp only [Nat.size_zero]; omega), Sized.out.trans (by decide +kernel)⟩
theorem added_eq (adds tests) (x : OnlineRun G) :
    added adds tests x = adds x.own.1 (G.point x.party) + Pi.single .tagTest (tests x.own.1 x.party) := funext fun y => by
  by_cases e : y = .tagTest
  · subst e; simp [added]
  · simp [added, e]
def shifted (s : State G) (no : ℕ) (g : ℕ → OutputShares) : State G :=
  { s with runs := s.runs.map fun b => if b.own.1 = no then { b with own := (no, b.own.2 + g (G.point b.party)) } else b }
theorem shift_proved (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] n (s : State G) (no : ℕ) g ws wn wg,
    state β n s ws → cnt no wn → lower 129 keep g wg →
    Ev E (tuple [ws, wn, wg]) (shifted s no g) (fun s' w => state β n s' w ∧ Kin s s') c (23 * 2 ^ 41) :=
  ⟨_, fun E β π _ n s no g ws wn wg hs hn hg => by
    obtain ⟨adds, tests, h₀, h₁, h₂, h₃, h₄, h₅⟩ := hs.2.1
    have f₀ : Ev E (tuple [ws, wn, wg]) s (state β n) .fst 1 := ⟨_, _, rfl, hs, le_rfl⟩
    have f₁ : Ev E (tuple [ws, wn, wg]) () (same (place 0 ws)) (.comp (placeCode 0) .fst) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    have f₂ : Ev E (tuple [ws, wn, wg]) no cnt (placeCode 1) 3 := ⟨_, _, run_place 1 _, hn, le_rfl⟩
    have f₃ : Ev E (tuple [ws, wn, wg]) g (lower 129 keep) (placeCode 2) 5 := ⟨_, _, run_place 2 _, hg, le_rfl⟩
    let u (b : OnlineRun G) : OnlineRun G := if b.own.1 = no then { b with own := (no, b.own.2 + g (G.point b.party)) } else b
    let row (p : ℕ) : OutputShares := if p < 129 then adds no p + g p else 0
    have f₄ : Ev E (tuple [ws, wn, wg]) row (table keep) _ _ := ev_table (n := 129) (N := 129) (j := 9) (d := .num 129)
      ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩ (fun i e =>
        have q : Ev E (pair (tuple [ws, wn, wg]) i.w) i.a (sized 9) .snd 1 :=
          ev_snd ⟨i.ok.1, i.ok.1 ▸ size_le_of_lt (d := 8) (by omega)⟩
        (call2 (f := (· + ·)) (addK.spec E) (table.get (table.get (part 3 h₃ f₁) f₂).inRound q) (ev_at f₃.inRound q e)).as
          fun _ p => by simp only [row, if_pos e]; exact p) fun i e => by simp only [row, if_neg (not_lt.2 e)]; exact keep_zero
    have e₁ (b : OnlineRun G) : less (update adds no row) tests (u b) = less adds tests b := by
      have := point_le b.party
      by_cases e : b.own.1 = no
      · simp only [u, if_pos e, less, added_eq, update_self, row, if_pos (Nat.lt_succ_of_le this), e]; congr 2; abel
      · simp only [u, if_neg e, less, added, update_of_ne e]
    have e₂ (b : OnlineRun G) : placeOf (u b) = placeOf b ∧ lastStep (u b) = lastStep b ∧ ((u b).party, (u b).transcript, (u b).wait, (u b).result) = (b.party, b.transcript, b.wait, b.result) := by
      by_cases e : b.own.1 = no <;> simp [u, e, placeOf, lastStep]
    have f₅ : Ev E (tuple [ws, wn, wg]) (s.runs.map u) (lates β) _ _ :=
      ev_six (part (r := fun _ u => u = num s.runs.length) (x := ()) 0 h₀ f₁) (part 1 h₁ f₁) (part 2 h₂ f₁)
        (table.put (f' := update adds no row) (part 3 h₃ f₁) f₂ f₄ (update_self ..) fun _ e => update_of_ne e ..) (part 4 h₄ f₁) (part 5 h₅ f₁)
        fun _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅ => ⟨update adds no row, tests, g₀.trans (by simp), by
          simp only [List.getElem?_map, Option.map_map, comp_def, e₁]; exact g₁,
          firstAt_map placeOf (l := s.runs.map u) (l' := s.runs) (by simp [e₂]) ▸ g₂, g₃, fun c => by
            have e : (s.runs.map u)[c]?.elim .other lastStep = s.runs[c]?.elim .other lastStep := by
              rw [List.getElem?_map]; cases s.runs[c]? <;> simp [e₂]
            exact (congrArg (step · _) e).mpr (g₄ c), g₅⟩
    have kin : Kin s (shifted s no g) := ⟨by change (s.runs.map u).map _ = _; simp [e₂], rfl⟩
    exact ((ev_state (s := shifted s no g) (by simpa [shifted] using hs.1.1) hs.1.2 f₅ (ev s.tags) (ev s.stored) (ev s.reports)
      (ev s.sessions) (ev s.attemptsSpent) ((ev s.fast).as fun _ p => p.kin kin)).as fun _ p => ⟨p, kin⟩).le
      (by simp only [show Nat.size 129 = 8 from rfl]; omega), Sized.out.trans (by decide +kernel)⟩
def retested (s : State G) (no : ℕ) (S : Finset (Party G)) (g : Party G → Vals) : State G :=
  { s with runs := s.runs.map fun b => if b.own.1 = no ∧ b.party ∈ S then { b with own := (no, b.own.2 + Pi.single .tagTest (g b.party)) } else b }
theorem retest_proved (G : Setup) : Made (2 ^ 12) fun c => ∀ E [Fair G] β n (s : State G) (no : ℕ) S g ws wn wS wg,
    state β n s ws → cnt no wn → seatSet S wS → (∀ j ∈ S, vals (g j) (wg.get (code j).path)) →
    Ev E (pair (pair ws wn) (pair wS wg)) (retested s no S g) (fun s' w => state β n s' w ∧ Kin s s') c (2 ^ 40) :=
  ⟨_, fun E _ β n s no S g ws wn wS wg hs hn hS hg => by
    obtain ⟨adds, tests, h₀, h₁, h₂, h₃, h₄, h₅⟩ := hs.2.1
    have : Has _ S wS := ⟨hS⟩
    have f₀ : Ev E (pair (pair ws wn) (pair wS wg)) s (state β n) (.comp .fst .fst) 3 := ⟨_, _, rfl, hs, le_rfl⟩
    have f₁ : Ev E (pair (pair ws wn) (pair wS wg)) () (same (place 0 ws)) (.comp (placeCode 0) (.comp .fst .fst)) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
    have f₂ : Ev E (pair (pair ws wn) (pair wS wg)) no cnt (.comp .snd .fst) 3 := ⟨_, _, rfl, hn, le_rfl⟩
    have f₃ : Ev E (pair (pair ws wn) (pair wS wg)) g (keyedBy (· ∈ S) code fun _ => vals) (.comp .snd .snd) 3 := ⟨_, _, rfl, hg, le_rfl⟩
    have f₅ := table.get (part 5 h₅ f₁) f₂
    let u (b : OnlineRun G) : OnlineRun G := if b.own.1 = no ∧ b.party ∈ S then { b with own := (no, b.own.2 + Pi.single .tagTest (g b.party)) } else b
    let row (j : Party G) : Vals := if j ∈ S then tests no j + g j else tests no j
    have f₄ : Ev E (pair (pair ws wn) (pair wS wg)) row (table vals) _ _ :=
      Ev.walk (l := S.sort (· ≤ ·)) (fun d => table vals fun j => if j ∈ d then tests no j + g j else tests no j) inferInstance f₅
        (fun _ q => by simpa using q) (fun d y t e w s' q p =>
          have hy : Ev E (pair (pair (pair (pair ws wn) (pair wS wg)) s') w) y seat .snd 1 := ev_snd q
          have a₀ := table.get f₅.inRound.inRound hy
          have a₁ := keyedBy.get f₃.inRound.inRound hy ((mem_sort (· ≤ ·)).1 (show y ∈ S.sort (· ≤ ·) by simp [e]))
          (table.put (Ev.soFar p) hy (Ev.want (e := tests no y + g y) (r := vals)) (by simp) fun z e => by simp [e]).as fun _ => id)
        fun _ q => by simpa [row] using q
    have e₁ (b : OnlineRun G) : less adds (update tests no row) (u b) = less adds tests b := by
      by_cases e : b.own.1 = no
      · by_cases e' : b.party ∈ S
        · simp only [u, if_pos (And.intro e e'), less, added_eq, update_self, row, if_pos e', e, Pi.single_add]; congr 2; abel
        · simp only [u, if_neg fun q : _ ∧ _ => e' q.2, less, added, e, update_self, row, if_neg e']
      · simp only [u, if_neg fun q : _ ∧ _ => e q.1, less, added, update_of_ne e]
    have e₂ (b : OnlineRun G) : placeOf (u b) = placeOf b ∧ lastStep (u b) = lastStep b ∧ ((u b).party, (u b).transcript, (u b).wait, (u b).result) = (b.party, b.transcript, b.wait, b.result) := by
      simp only [u]; split_ifs with e <;> simp [e, placeOf, lastStep]
    have f₆ : Ev E (pair (pair ws wn) (pair wS wg)) (s.runs.map u) (lates β) _ _ :=
      ev_six (part (r := fun _ u => u = num s.runs.length) (x := ()) 0 h₀ f₁) (part 1 h₁ f₁) (part 2 h₂ f₁) (part 3 h₃ f₁) (part 4 h₄ f₁)
        (table.put (f' := update tests no row) (part 5 h₅ f₁) f₂ f₄ (update_self ..) fun _ e => update_of_ne e ..)
        fun _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅ => ⟨adds, update tests no row, g₀.trans (by simp), by
          simp only [List.getElem?_map, Option.map_map, comp_def, e₁]; exact g₁,
          firstAt_map placeOf (l := s.runs.map u) (l' := s.runs) (by simp [e₂]) ▸ g₂, g₃, fun c => by
            have e : (s.runs.map u)[c]?.elim .other lastStep = s.runs[c]?.elim .other lastStep := by
              rw [List.getElem?_map]; cases s.runs[c]? <;> simp [e₂]
            exact (congrArg (step · _) e).mpr (g₄ c), g₅⟩
    have kin : Kin s (retested s no S g) := ⟨by change (s.runs.map u).map _ = _; simp [e₂], rfl⟩
    exact ((ev_state (s := retested s no S g) (by simpa [retested] using hs.1.1) hs.1.2 f₆ (ev s.tags) (ev s.stored) (ev s.reports)
      (ev s.sessions) (ev s.attemptsSpent) ((ev s.fast).as fun _ p => p.kin kin)).as fun _ p => ⟨p, kin⟩).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Programs
