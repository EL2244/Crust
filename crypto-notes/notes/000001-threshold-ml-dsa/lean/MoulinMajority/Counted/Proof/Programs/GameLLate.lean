import MoulinMajority.Counted.Proof.Programs.AlgKeep
import MoulinMajority.Counted.Proof.Programs.GameTab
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
def added (adds : ℕ → ℕ → OutputShares) (x : OnlineRun G) : OutputShares := adds x.own.1 (G.point x.party)
theorem added_made (k : Kit G) : Made 128 fun g => ∀ E β π [Lends E G k β π] adds (x : OnlineRun G) u w, table (table keep) adds u →
    lateRun β x w → Ev E (pair u w) (added adds x) keep g (2 ^ 10 + π) :=
  ⟨_, fun E β π _ adds x u w h h' => by
    have : Has (lateRun β) x w := ⟨h'⟩
    have e : Ev E (pair u w) x.own (_root_.Cost.both cnt keep) _ _ := inferInstance
    have e' : Ev E (pair u w) (G.point x.party) (sized 9) _ _ := Ev.want
    exact (table.get (table.get (⟨_, _, rfl, h, le_rfl⟩ : Ev E (pair u w) adds _ .fst 1) (x := x.own.1) (b := 301) inferInstance) e').le
      (by omega), Sized.out.trans (by decide +kernel)⟩
theorem less_made (k : Kit G) : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] adds (x : OnlineRun G) u w, table (table keep) adds u →
    lateRun β x w → Ev E (pair u w) (less adds x) (lateRun β) g (46 * 2 ^ 33 + 2 ^ 11 + π) :=
  ⟨_, fun E β π _ adds x u w h h' => by
    have : Has (lateRun β) x w := ⟨h'⟩
    have e : Ev E (pair u w) x.own (_root_.Cost.both cnt keep) _ _ := inferInstance
    exact (use2 (ev_snd h') (call2 (f := (· - ·)) (subK.spec E) (ev x.own.2)
      ((added_made k).spec E β π adds x u w h h')) ((reown_made G).spec E β x _)).le (by omega), Sized.out.trans (by decide +kernel)⟩
def more (adds : ℕ → ℕ → OutputShares) (x : OnlineRun G) : OnlineRun G := reown x (x.own.2 + added adds x)
theorem more_less (adds) (x : OnlineRun G) : more adds (less adds x) = x := by simp [more, less, reown, added]
theorem more_made (k : Kit G) : Made (2 ^ 13) fun g => ∀ E β π [Lends E G k β π] adds (x : OnlineRun G) u w, table (table keep) adds u →
    lateRun β x w → Ev E (pair u w) (more adds x) (lateRun β) g (45 * 2 ^ 33 + 2 ^ 11 + π) :=
  ⟨_, fun E β π _ adds x u w h h' => by
    have : Has (lateRun β) x w := ⟨h'⟩
    have e : Ev E (pair u w) x.own (_root_.Cost.both cnt keep) _ _ := inferInstance
    exact (use2 (ev_snd h') (call2 (f := (· + ·)) (addK.spec E) (ev x.own.2)
      ((added_made k).spec E β π adds x u w h h')) ((reown_made G).spec E β x _)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem lastStep_made (G : Setup) : Made 64 fun g => ∀ E β (x : OnlineRun G) w, lateRun β x w → Ev E w (lastStep x) step g 64 :=
  ⟨_, fun E β x w h => by
    have : Has (lateRun β) x w := ⟨h⟩
    exact (Ev.caseOption (fun o : Option (Outgoing G OutputShares × Message G) => o.elim Step.other (·.1.step)) (o := x.log.head?) inferInstance ev_other
      fun z => (ev_snd z.ok).place 4 fun _ ⟨_, ⟨_, _, _, e, g⟩, _⟩ => e ▸ g.2.2.2).le (by decide), Sized.out.trans (by decide +kernel)⟩

theorem part {α : Type} {x : α} {r : _root_.Cost.Rep α} {u : Val} (i : ℕ) (h : r x (place i u)) (e : Ev E v () (same u) c m) :
    Ev E v x r (.comp (placeCode i) c) (m + (2 * i + 1) + 1) := e.place i fun _ g => (show _ = u from g) ▸ h
theorem here {u : Val} [h : Var v () (same u) c m] : Ev E v () (same u) c m := h.out E
theorem has_same (u : Val) : Has (same u) () u := ⟨rfl⟩
theorem lateAt_proved (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] b (l : List (OnlineRun G)) (i : ℕ) wl wi,
    lates β l wl → sized b i wi → Ev E (pair wl wi) l[i]? (maybe (lateRun β)) c (45 * 2 ^ 33 + 2 ^ 12 + π + 2 * b) :=
  ⟨_, fun E β π _ b l i wl wi ⟨adds, h₀, h₁, h₂, h₃, h₄⟩ hi => by
    have f₁ : ∀ u, Ev E (pair wl u) () (same wl) .fst 1 := fun _ => ⟨_, _, rfl, rfl, le_rfl⟩
    have e : l[i]? = (l[i]?.map (less adds)).map (more adds) := by cases l[i]? <;> simp [more_less]
    rw [e]
    exact (Ev.caseOption (Option.map (more adds)) (table.get (part 1 h₁ (f₁ wi)) (ev_snd hi)) evNone fun z =>
      (use2 (part 3 h₃ (f₁ wi)).inRound (ev_snd z.ok) ((more_made k).spec E β π adds z.a)).some).le
      (by omega), Sized.out.trans (by decide +kernel)⟩
theorem firstAt_map {α γ : Type} (f : α → γ) {l l' : List α} (e : l.map f = l'.map f) : firstAt' f l = firstAt' f l' := by
  have g : ∀ (l : List α) x, firstAt' f l x = (l.map f).findIdx? fun y => y = x := fun l x => by
    rw [firstAt', List.findIdx?_map]; rfl
  funext x; rw [g, g, e]
theorem lateSet_proved (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (l : List (OnlineRun G)) (i : ℕ) a wl wi wa,
    lates β l wl → cnt i wi → lateRun β a wa → (∃ a₀ ∈ l[i]?, placeOf a = placeOf a₀) →
    Ev E (tuple [wl, wi, wa]) (l.set i a) (lates β) c (46 * 2 ^ 33 + 2 ^ 13 + π) :=
  ⟨_, fun E β π _ l i a wl wi wa ⟨adds, h₀, h₁, h₂, h₃, h₄⟩ hi ha ⟨a₀, e₀, e₁⟩ => by
    have f₁ : Ev E (tuple [wl, wi, wa]) () (same wl) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have f₂ : Ev E (tuple [wl, wi, wa]) i cnt (placeCode 1) 3 := ⟨_, _, run_place 1 _, hi, le_rfl⟩
    have f₃ : Ev E (tuple [wl, wi, wa]) a (lateRun β) (placeCode 2) 5 := ⟨_, _, run_place 2 _, ha, le_rfl⟩
    have lt : i < l.length := (List.getElem?_eq_some_iff.1 e₀).1
    have e₂ : (l.set i a).map placeOf = l.map placeOf := by
      rw [List.map_set, e₁]; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 e₀; rw [← List.map_set, List.set_getElem_self]
    refine (ev_five (part (r := fun _ u => u = num l.length) (x := ()) 0 h₀ f₁)
      (table.put (f' := fun c : ℕ => (l.set i a)[c]?.map (less adds)) (part 1 h₁ f₁) f₂
        ((use2 (part 3 h₃ f₁) f₃ ((less_made k).spec E β π adds a)).some) (by simp [lt]) fun z g => by
          rw [List.getElem?_set_ne g.symm])
      (part 2 h₂ f₁) (part 3 h₃ f₁)
      (table.put (f' := fun c : ℕ => (l.set i a)[c]?.elim .other lastStep) (part 4 h₄ f₁) f₂ (f₃.comp ((lastStep_made G).spec E β a))
        (by simp [lt]) fun z g => by rw [List.getElem?_set_ne g.symm])
      fun _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ => ⟨adds, g₀.trans (by simp), g₁, firstAt_map placeOf e₂ ▸ g₂, g₃, g₄⟩).le
      (by omega), Sized.out.trans (by decide +kernel)⟩
theorem latePush_proved (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (l : List (OnlineRun G)) a wl wa,
    lates β l wl → lateRun β a wa → l.length < 2 ^ 300 → Ev E (pair wl wa) (l ++ [a]) (lates β) c (46 * 2 ^ 33 + 2 ^ 13 + π) :=
  ⟨_, fun E β π _ l a wl wa ⟨adds, h₀, h₁, h₂, h₃, h₄⟩ ha lt => by
    have f₁ : Ev E (pair wl wa) () (same wl) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have f₂ : Ev E (pair wl wa) l.length cnt _ _ := part 0 (h₀ ▸ cnt_of lt) f₁
    have : Has (lateRun β) a wa := ⟨ha⟩
    have e : Ev E (pair wl wa) a.own (_root_.Cost.both cnt keep) _ _ := inferInstance
    have f₃ : Ev E (pair wl wa) (placeOf a) (sized (301 + 301 + 1)) _ _ := codePair (h := ev a.party) (h' := ev a.own.1)
    have g := @ledger_append' _ _ placeOf l a
    refine (ev_five (x₁ := l.length + 1) (inferInstance : Ev E _ _ (sized _) _ _)
      (table.put (f' := fun c : ℕ => (l ++ [a])[c]?.map (less adds)) (part 1 h₁ f₁) f₂
        ((use2 (part 3 h₃ f₁) (ev_snd ha) ((less_made k).spec E β π adds a)).some) (by simp) fun z g => by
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
          · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)])
      fun _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ => ⟨adds, g₀.1.trans (by simp [code]), g₁, g₂, g₃, g₄⟩).le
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
      ((s.runs.find? fun b => b.party = j ∧ b.own.1 = no).elim 0 (·.own.2)) keep c (45 * 2 ^ 33 + 2 ^ 13 + π) :=
  ⟨_, fun E β π _ n s j no ws wn hs hn => by
    have f₁ : Ev E (tuple [ws, code j, wn]) s.runs (lates β) (.comp (placeCode 0) .fst) 3 := ⟨_, _, rfl, hs.2.1, le_rfl⟩
    have f₂ : Ev E (tuple [ws, code j, wn]) j (sized 257) (placeCode 1) 3 := ⟨_, _, run_place 1 _, ⟨rfl, seat_size j⟩, le_rfl⟩
    have f₃ : Ev E (tuple [ws, code j, wn]) no cnt (placeCode 2) 5 := ⟨_, _, run_place 2 _, hn, le_rfl⟩
    rw [find_first placeOf (j, no) _ fun y => by simp [placeOf]]
    have f₄ : Ev E _ (firstAt' placeOf s.runs (j, no)) (maybe cnt) _ _ :=
      table.get (f₁.place 2 fun _ ⟨_, u⟩ => u.2.2.1) (codePair (h := f₂) (h' := f₃))
    have f₅ := Ev.caseOption (fun o : Option ℕ => o.bind (s.runs[·]?)) f₄ evNone fun z =>
      use2 f₁.inRound (ev_snd z.ok) ((lateAt_proved k).spec E β π _ s.runs z.a)
    exact (Ev.caseOption (fun o : Option (OnlineRun G) => o.elim 0 (·.own.2)) f₅ ⟨_, _, rfl, keep_zero, le_rfl⟩ (c' := .num 0) fun z =>
      ((ev_snd z.ok).place 2 (r' := _root_.Cost.both cnt keep) fun _ u => u.2.2.2.1).comp (c' := .snd) fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩).le
      (by simp only [Nat.size_zero]; omega), Sized.out.trans (by decide +kernel)⟩
def shifted (s : State G) (no : ℕ) (g : ℕ → OutputShares) : State G :=
  { s with runs := s.runs.map fun b => if b.own.1 = no then { b with own := (no, b.own.2 + g (G.point b.party)) } else b }
theorem shift_proved (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] n (s : State G) (no : ℕ) g ws wn wg,
    state β n s ws → cnt no wn → lower 129 keep g wg →
    Ev E (tuple [ws, wn, wg]) (shifted s no g) (fun s' w => state β n s' w ∧ Kin s s') c (23 * 2 ^ 41) :=
  ⟨_, fun E β π _ n s no g ws wn wg hs hn hg => by
    obtain ⟨adds, h₀, h₁, h₂, h₃, h₄⟩ := hs.2.1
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
    have e₁ (b : OnlineRun G) : less (update adds no row) (u b) = less adds b := by
      have := point_le b.party
      by_cases e : b.own.1 = no
      · simp only [u, if_pos e, less, update_self, row, if_pos (Nat.lt_succ_of_le this), e, add_sub_add_right_eq_sub]
      · simp only [u, if_neg e, less, update_of_ne e]
    have e₂ (b : OnlineRun G) : placeOf (u b) = placeOf b ∧ lastStep (u b) = lastStep b ∧ ((u b).party, (u b).transcript, (u b).wait, (u b).result) = (b.party, b.transcript, b.wait, b.result) := by
      by_cases e : b.own.1 = no <;> simp [u, e, placeOf, lastStep]
    have f₅ : Ev E (tuple [ws, wn, wg]) (s.runs.map u) (lates β) _ _ :=
      ev_five (part (r := fun _ u => u = num s.runs.length) (x := ()) 0 h₀ f₁) (part 1 h₁ f₁) (part 2 h₂ f₁)
        (table.put (f' := update adds no row) (part 3 h₃ f₁) f₂ f₄ (update_self ..) fun _ e => update_of_ne e ..) (part 4 h₄ f₁)
        fun _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ => ⟨update adds no row, g₀.trans (by simp), by
          simp only [List.getElem?_map, Option.map_map, comp_def, e₁]; exact g₁,
          firstAt_map placeOf (l := s.runs.map u) (l' := s.runs) (by simp [e₂]) ▸ g₂, g₃, fun c => by
            have e : (s.runs.map u)[c]?.elim .other lastStep = s.runs[c]?.elim .other lastStep := by
              rw [List.getElem?_map]; cases s.runs[c]? <;> simp [e₂]
            exact (congrArg (step · _) e).mpr (g₄ c)⟩
    refine ((ev_state (s := shifted s no g) (by simpa [shifted] using hs.1.1) hs.1.2 f₅ (ev s.tags) (ev s.stored) (ev s.reports)
      (ev s.sessions) (ev s.attemptsSpent)).as fun _ p => ⟨p, ?_⟩).le (by simp only [show Nat.size 129 = 8 from rfl]; omega)
    change (s.runs.map u).map _ = _
    simp [e₂], Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Programs
