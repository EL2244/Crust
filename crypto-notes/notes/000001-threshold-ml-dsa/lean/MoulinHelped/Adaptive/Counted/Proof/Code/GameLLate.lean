-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.GameLLate`.
import MoulinHelped.Adaptive.Counted.Proof.Code.AlgKeep
import MoulinHelped.Adaptive.Counted.Proof.Code.GameHeld
open Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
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
      fun z => (ev_snd z.ok).place 4 fun _ ⟨_, _, _, _, e, g⟩ => e ▸ g.2.2.2.1).le (by decide), Sized.out.trans (by decide +kernel)⟩

theorem part {α : Type} {x : α} {r : _root_.Cost.Rep α} {u : Val} (i : ℕ) (h : r x (place i u)) (e : Ev E v () (same u) c m) :
    Ev E v x r (.comp (placeCode i) c) (m + (2 * i + 1) + 1) := e.place i fun _ g => (show _ = u from g) ▸ h
theorem ev_seven {α α₀ α₁ α₂ α₃ α₄ α₅ α₆ : Type} {x : α} {x₀ : α₀} {x₁ : α₁} {x₂ : α₂} {x₃ : α₃} {x₄ : α₄} {x₅ : α₅} {x₆ : α₆} {r₀ r₁ r₂ r₃ r₄ r₅ r₆}
    {s : _root_.Cost.Rep α} {c₀ c₁ c₂ c₃ c₄ c₅ c₆ m₀ m₁ m₂ m₃ m₄ m₅ m₆} (h₀ : Ev E v x₀ r₀ c₀ m₀) (h₁ : Ev E v x₁ r₁ c₁ m₁) (h₂ : Ev E v x₂ r₂ c₂ m₂)
    (h₃ : Ev E v x₃ r₃ c₃ m₃) (h₄ : Ev E v x₄ r₄ c₄ m₄) (h₅ : Ev E v x₅ r₅ c₅ m₅) (h₆ : Ev E v x₆ r₆ c₆ m₆)
    (h : ∀ u a b c d e f, r₀ x₀ u → r₁ x₁ a → r₂ x₂ b → r₃ x₃ c → r₄ x₄ d → r₅ x₅ e → r₆ x₆ f → s x (tuple [u, a, b, c, d, e, f])) :
    Ev E v x s (.pair c₀ (six c₁ c₂ c₃ c₄ c₅ c₆)) (m₀ + m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + 8) :=
  ((h₀.two (ev_six (x := ()) (s := fun _ t => ∀ u, r₀ x₀ u → s x (pair u t)) h₁ h₂ h₃ h₄ h₅ h₆
    fun _ _ _ _ _ _ g₁ g₂ g₃ g₄ g₅ g₆ _ g₀ => h _ _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅ g₆)).as fun _ ⟨u, _, e, p, p'⟩ => e ▸ p' u p).le (by omega)
theorem lateAt_made (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] b (l : List (OnlineRun G)) (i : ℕ) wl wi,
    lates β l wl → sized b i wi → Ev E (pair wl wi) l[i]? (maybe (lateRun β)) c (45 * 2 ^ 33 + 2 ^ 12 + π + 2 * b) :=
  ⟨_, fun E β π _ b l i wl wi ⟨adds, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ hi => by
    have f₁ : ∀ u, Ev E (pair wl u) () (same wl) .fst 1 := fun _ => ⟨_, _, rfl, rfl, le_rfl⟩
    have e : l[i]? = (l[i]?.map (less adds)).map (more adds) := by cases l[i]? <;> simp [more_less]
    rw [e]
    exact (Ev.caseOption (Option.map (more adds)) (table.get (part 1 h₁ (f₁ wi)) (ev_snd hi)) evNone fun z =>
      (use2 (part 3 h₃ (f₁ wi)).inRound (ev_snd z.ok) ((more_made k).spec E β π adds z.a)).some).le
      (by omega), Sized.out.trans (by decide +kernel)⟩
section
variable {α γ κ : Type} {l : List α} {p : α → Prop}
theorem mem_numbers {i : ℕ} : i ∈ numbers p l ↔ ∃ a ∈ l[i]?, p a := by
  simp only [numbers, List.mem_reverse, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun ⟨_, e, _⟩ => (List.getElem?_eq_some_iff.1 e).1
theorem numbers_push (a : α) : numbers p (l ++ [a]) = if p a then l.length :: numbers p l else numbers p l := by
  have : (List.range l.length).filter (fun c => ∃ x ∈ (l ++ [a])[c]?, p x) = (List.range l.length).filter fun c => ∃ x ∈ l[c]?, p x :=
    List.filter_congr fun c e => by rw [List.getElem?_append_left (List.mem_range.1 e)]
  split_ifs with e <;> simp only [numbers, List.length_append, List.length_singleton, List.range_succ, List.filter_append, this] <;> simp [e]
theorem numbers_map (f : α → γ) {l' : List α} (e : l'.map f = l.map f) (q : γ → Prop) : numbers (fun a => q (f a)) l' = numbers (fun a => q (f a)) l := by
  have g (l : List α) : numbers (fun a => q (f a)) l = numbers q (l.map f) := by
    simp only [numbers, List.length_map, List.getElem?_map]; congr 2; funext c; cases l[c]? <;> simp
  rw [g, g, e]
/-- The numbers name the members that meet p, the last first. -/
theorem numbers_read (p : α → Prop) {i : DecidablePred p} (l : List α) : (numbers p l).filterMap (l[·]?) = (l.filter p).reverse := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have : (numbers p l).filterMap ((l ++ [a])[·]?) = (numbers p l).filterMap (l[·]?) := List.filterMap_congr fun c e => by
      obtain ⟨_, e, _⟩ := mem_numbers.1 e; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]
    rw [numbers_push]; split_ifs with e <;> simp [this, ih, e]
theorem numbers_length (p : α → Prop) {i : DecidablePred p} (l : List α) : (numbers p l).length = l.countP p := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => rw [numbers_push]; split_ifs with e <;> simp [ih, e]
theorem numbers_nodup : (numbers p l).Nodup := List.nodup_reverse.2 (List.nodup_range.filter _)
theorem map_set_same (f : α → γ) {i : ℕ} {a a₀ : α} (e : l[i]? = some a₀) (e' : f a = f a₀) : (l.set i a).map f = l.map f := by
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 e; rw [List.map_set, e', ← List.map_set, List.set_getElem_self]
theorem push_else {a : α} {i : ℕ} (g : i ≠ l.length) : (l ++ [a])[i]? = l[i]? := by
  rcases lt_or_gt_of_ne g with g | g
  · rw [List.getElem?_append_left g]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
variable [Data κ]
/-- One more member at the head of the list at x. -/
theorem table.push [Inj κ] {r : _root_.Cost.Rep α} {f f' : κ → List α} {x : κ} {y : α} (h : Ev E v f (table (many r n)) c m)
    (h' : Ev E v x (sized b) c' m') (h'' : Ev E v y r c'' m'') (e : f' x = y :: f x) (e' : ∀ z, z ≠ x → f' z = f z) :
    Ev E v f' (table (many r (n + 1))) (ap .put c (.pair c' (.pair c'' (ap .get c c')))) (2 * m + 2 * m' + m'' + 4 * b + 6) :=
  (table.put (f := f) (y := y :: f x) (h.as fun _ p z => (p z).le ((p z).1.trans (Nat.le_succ _))) h'
    ((h''.two (table.get h h')).as fun _ ⟨_, _, e, p, q⟩ => e ▸ many.cons p q) e e').le (by omega)
/-- The table of the numbers of the members of l, by their value under f. -/
abbrev indexed (f : α → κ) : _root_.Cost.Rep (List α) := fun l => table (many cnt l.length) fun x => numbers (f · = x) l
theorem indexed.congr (f : α → κ) {l' : List α} (e : l'.map f = l.map f) (h : indexed f l w) : indexed f l' w := fun x => by
  have := h x; dsimp only at this; rwa [← numbers_map f e (· = x), ← show l'.length = l.length by simpa using congrArg List.length e] at this
theorem indexed.push [Inj κ] (f : α → κ) {a : α} (h : Ev E v l (indexed f) c m) (h' : Ev E v (f a) (sized b) c' m') (h'' : Ev E v l.length cnt c'' m'') :
    Ev E v (l ++ [a]) (indexed f) (ap .put c (.pair c' (.pair c'' (ap .get c c')))) (2 * m + 2 * m' + m'' + 4 * b + 6) :=
  (table.push (f' := fun x => numbers (f · = x) (l ++ [a])) (h.as fun _ => id) h' h'' (by rw [numbers_push, if_pos rfl])
    fun z g => by rw [numbers_push, if_neg g.symm]).as fun _ p => by simpa only [indexed, List.length_append, List.length_singleton] using p
end
theorem firstAt_map {α γ : Type} (f : α → γ) {l l' : List α} (e : l.map f = l'.map f) : firstAt' f l = firstAt' f l' := by
  have g : ∀ (l : List α) x, firstAt' f l x = (l.map f).findIdx? fun y => y = x := fun l x => by
    rw [firstAt', List.findIdx?_map]; rfl
  funext x; rw [g, g, e]
/-- The number of the session of a run and the committee of its party. -/
abbrev homeOf (a : OnlineRun G) : ℕ × ℕ := (a.own.1, G.committee a.party)
theorem home_map {l l' : List (OnlineRun G)} (e : l'.map placeOf = l.map placeOf) : l'.map homeOf = l.map homeOf := by
  simpa [comp_def, placeOf] using congrArg (List.map fun y => (y.2, G.committee y.1)) e
theorem lateSet_made (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (l : List (OnlineRun G)) (i : ℕ) a wl wi wa,
    lates β l wl → cnt i wi → lateRun β a wa → (∃ a₀ ∈ l[i]?, placeOf a = placeOf a₀) →
    Ev E (tuple [wl, wi, wa]) (l.set i a) (lates β) c (46 * 2 ^ 33 + 2 ^ 13 + π) :=
  ⟨_, fun E β π _ l i a wl wi wa ⟨adds, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ hi ha ⟨a₀, e₀, e₁⟩ => by
    have f₁ : Ev E (tuple [wl, wi, wa]) () (same wl) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have f₂ : Ev E (tuple [wl, wi, wa]) i cnt (placeCode 1) 3 := ⟨_, _, run_place 1 _, hi, le_rfl⟩
    have f₃ : Ev E (tuple [wl, wi, wa]) a (lateRun β) (placeCode 2) 5 := ⟨_, _, run_place 2 _, ha, le_rfl⟩
    have lt : i < l.length := (List.getElem?_eq_some_iff.1 e₀).1
    refine (ev_seven (part (r := fun _ u => u = num l.length) (x := ()) 0 h₀ f₁)
      (table.put (f' := fun c : ℕ => (l.set i a)[c]?.map (less adds)) (part 1 h₁ f₁) f₂
        ((use2 (part 3 h₃ f₁) f₃ ((less_made k).spec E β π adds a)).some) (by simp [lt]) fun z g => by
          rw [List.getElem?_set_ne g.symm])
      (part 2 h₂ f₁) (part 3 h₃ f₁)
      (table.put (f' := fun c : ℕ => (l.set i a)[c]?.elim .other lastStep) (part 4 h₄ f₁) f₂ (f₃.comp ((lastStep_made G).spec E β a))
        (by simp [lt]) fun z g => by rw [List.getElem?_set_ne g.symm]) (part 5 h₅ f₁) (part 6 h₆ f₁)
      fun _ _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅ g₆ => ⟨adds, g₀.trans (by simp), g₁, indexed.congr homeOf (home_map (map_set_same _ e₀ e₁)) g₂, g₃, g₄,
        indexed.congr (·.party) (map_set_same _ e₀ (congrArg Prod.fst e₁)) g₅, firstAt_map placeOf (map_set_same _ e₀ e₁) ▸ g₆⟩).le
      (by omega), Sized.out.trans (by decide +kernel)⟩
theorem latePush_made (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] (l : List (OnlineRun G)) a wl wa,
    lates β l wl → lateRun β a wa → l.length < 2 ^ 300 → Ev E (pair wl wa) (l ++ [a]) (lates β) c (46 * 2 ^ 33 + 2 ^ 14 + 3 * π) :=
  ⟨_, fun E β π _ l a wl wa ⟨adds, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ ha lt => by
    have f₁ : Ev E (pair wl wa) () (same wl) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have f₂ : Ev E (pair wl wa) l.length cnt _ _ := part 0 (h₀ ▸ cnt_of lt) f₁
    have : Has (lateRun β) a wa := ⟨ha⟩
    have e : Ev E (pair wl wa) a.own (_root_.Cost.both cnt keep) _ _ := inferInstance
    have f₃ : Ev E (pair wl wa) (placeOf a) (sized (301 + 301 + 1)) _ _ := codePair (h := ev a.party) (h' := ev a.own.1)
    have f₄ : Ev E (pair wl wa) (homeOf a) (sized (301 + 257 + 1)) _ _ := codePair (h := ev a.own.1) (h' := ev (G.committee a.party))
    have g := @ledger_append' _ _ placeOf l a
    refine (ev_seven (x₀ := l.length + 1) (inferInstance : Ev E _ _ (sized _) _ _)
      (table.put (f' := fun c : ℕ => (l ++ [a])[c]?.map (less adds)) (part 1 h₁ f₁) f₂
        ((use2 (part 3 h₃ f₁) (ev_snd ha) ((less_made k).spec E β π adds a)).some) (by simp) fun z g => by rw [push_else g])
      (indexed.push homeOf (part 2 h₂ f₁) f₄ f₂) (part 3 h₃ f₁)
      (table.put (f' := fun c : ℕ => (l ++ [a])[c]?.elim .other lastStep) (part 4 h₄ f₁) f₂ ((ev_snd ha).comp ((lastStep_made G).spec E β a))
        (by simp) fun z g => by rw [push_else g])
      (indexed.push (·.party) (part 5 h₅ f₁) (ev a.party) f₂)
      (table.put (f' := firstAt' placeOf (l ++ [a])) (y := some ((firstAt' placeOf l (placeOf a)).getD l.length)) (part 6 h₆ f₁) f₃
        ((Ev.caseOption (·.getD l.length) (table.get (part 6 h₆ f₁) f₃) f₂ fun z => ev_snd z.ok).some)
        ((congrFun (congrArg (·.2.2) g) _).trans (by dsimp only; rw [@update_self _ _ (_)]; rfl))
        fun z e => (congrFun (congrArg (·.2.2) g) _).trans (by dsimp only; rw [@update_of_ne _ _ (_) _ _ e]; rfl))
      fun _ _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅ g₆ => ⟨adds, g₀.1.trans (by simp [code]), g₁, g₂, g₃, g₄, g₅, g₆⟩).le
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
theorem ownAt_made (k : Kit G) : Made (2 ^ 17) fun c => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) (j : Party G) (no : ℕ) ws wn,
    state β n s ws → cnt no wn → Ev E (tuple [ws, code j, wn]) (s.sharesOf no j) keep c (45 * 2 ^ 33 + 2 ^ 13 + π) :=
  ⟨_, fun E β π _ _ n s j no ws wn hs hn => by
    have f₁ : Ev E (tuple [ws, code j, wn]) s.runs (lates β) (.comp (placeCode 0) .fst) 3 := ⟨_, _, rfl, hs.2.1, le_rfl⟩
    have f₂ : Ev E (tuple [ws, code j, wn]) j (sized 257) (placeCode 1) 3 := ⟨_, _, run_place 1 _, ⟨rfl, seat_size j⟩, le_rfl⟩
    have f₃ : Ev E (tuple [ws, code j, wn]) no cnt (placeCode 2) 5 := ⟨_, _, run_place 2 _, hn, le_rfl⟩
    rw [State.sharesOf, find_first placeOf (j, no) _ fun y => by simp [placeOf]]
    have f₄ : Ev E _ (firstAt' placeOf s.runs (j, no)) (maybe cnt) _ _ :=
      table.get (f₁.place 6 fun _ ⟨_, u⟩ => u.2.2.2.2.2.2) (codePair (h := f₂) (h' := f₃))
    have f₅ := Ev.caseOption (fun o : Option ℕ => o.bind (s.runs[·]?)) f₄ evNone fun z =>
      use2 f₁.inRound (ev_snd z.ok) ((lateAt_made k).spec E β π _ s.runs z.a)
    exact (Ev.caseOption (fun o : Option (OnlineRun G) => o.elim 0 (·.own.2)) f₅ ⟨_, _, rfl, keep_zero, le_rfl⟩ (c' := .num 0) fun z =>
      ((ev_snd z.ok).place 2 (r' := _root_.Cost.both cnt keep) fun _ u => u.2.2.2.1).comp (c' := .snd) fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩).le
      (by simp only [Nat.size_zero]; omega), Sized.out.trans (by decide +kernel)⟩
def shifted (s : State G) (no : ℕ) (g : ℕ → OutputShares) : State G :=
  { s with runs := s.runs.map fun b => if b.own.1 = no then { b with own := (no, b.own.2 + g (G.point b.party)) } else b }
theorem shift_made (k : Kit G) : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) (no : ℕ) g ws wn wg,
    state β n s ws → cnt no wn → lower 129 keep g wg →
    Ev E (tuple [ws, wn, wg]) (shifted s no g) (fun s' w => state β n s' w ∧ Kin s s') c (23 * 2 ^ 41) :=
  ⟨_, fun E β π _ _ n s no g ws wn wg hs hn hg => by
    obtain ⟨adds, h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hs.2.1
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
    have e₂ (b : OnlineRun G) : placeOf (u b) = placeOf b ∧ lastStep (u b) = lastStep b ∧
        ((u b).party, (u b).transcript, (u b).wait, (u b).result, (u b).log) = (b.party, b.transcript, b.wait, b.result, b.log) := by
      by_cases e : b.own.1 = no <;> simp [u, e, placeOf, lastStep]
    have f₅ : Ev E (tuple [ws, wn, wg]) (s.runs.map u) (lates β) _ _ :=
      ev_seven (part (r := fun _ u => u = num s.runs.length) (x := ()) 0 h₀ f₁) (part 1 h₁ f₁) (part 2 h₂ f₁)
        (table.put (f' := update adds no row) (part 3 h₃ f₁) f₂ f₄ (update_self ..) fun _ e => update_of_ne e ..) (part 4 h₄ f₁) (part 5 h₅ f₁)
        (part 6 h₆ f₁) fun _ _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅ g₆ => ⟨update adds no row, g₀.trans (by simp), by
          simp only [List.getElem?_map, Option.map_map, comp_def, e₁]; exact g₁,
          indexed.congr homeOf (home_map (by simp [e₂])) g₂, g₃, fun c => by
            have e : (s.runs.map u)[c]?.elim .other lastStep = s.runs[c]?.elim .other lastStep := by
              rw [List.getElem?_map]; cases s.runs[c]? <;> simp [e₂]
            exact (congrArg (step · _) e).mpr (g₄ c), indexed.congr Run.party (by simp [fun b => show (u b).party = b.party from congrArg Prod.fst (e₂ b).2.2]) g₅,
          firstAt_map placeOf (l := s.runs.map u) (l' := s.runs) (by simp [e₂]) ▸ g₆⟩
    have kin : Kin s (shifted s no g) := ⟨by change (s.runs.map u).map _ = _; simp [e₂], rfl⟩
    exact ((ev_state (s := shifted s no g) (by simpa [shifted] using hs.1.1) hs.1.2 f₅ (ev s.tags) (ev s.stored) (ev s.reports)
      (ev s.sessions) (state_flags f₀) ((ev s.fast).as fun _ p => p.kin kin)).as fun _ p => ⟨p, kin⟩).le
      (by simp only [show Nat.size 129 = 8 from rfl]; omega), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
