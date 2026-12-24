import MoulinHelped.Counted.Proof.Programs.GameBill
import MoulinHelped.Counted.Proof.Programs.GameRel
import MoulinHelped.Counted.Proof.Programs.PlayMore
open Cost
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
variable {G : Setup} {α γ ι κ H O Q A : Type} {R : Q → Type} {β : ℕ} {E : Library} {v w : Val} {δ : ℝ≥0∞} {J : Port Q R}
  {c c' c'' g c₀ c₁ c₂ c₃ c₄ c₅ : Code} {a b m m' m'' n m₀ m₁ m₂ m₃ m₄ m₅ : ℕ}

section
variable {x : α} {y : γ} {z : ι} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep γ} {r'' : _root_.Cost.Rep ι}
theorem use2 {e : κ} {s : _root_.Cost.Rep κ} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') (H : ∀ u w, r x u → r' y w → Ev E (pair u w) e s g n) :
    Ev E v e s (.comp g (.pair c c')) (m + m' + n + 2) :=
  ((h.two h').comp fun _ ⟨u, w, e, p, p'⟩ => e ▸ H u w p p').le (by omega)
abbrev three (c c' c'' : Code) : Code := .pair c (.pair c' (.pair c'' (.num 0)))
theorem ev_three (h : Ev E v x r c m) (h' : Ev E v y r' c' m') (h'' : Ev E v z r'' c'' m'') : Ev E v ()
    (fun _ t => ∃ u u' u'', t = tuple [u, u', u''] ∧ r x u ∧ r' y u' ∧ r'' z u'') (three c c' c'') (m + m' + m'' + 4) :=
  ((h.two (h'.two (h''.two evEnd))).as (by
    rintro _ ⟨_, _, rfl, p, _, _, rfl, p', _, _, rfl, p'', rfl⟩; exact ⟨_, _, _, rfl, p, p', p''⟩)).le (by omega)
theorem use3 {e : κ} {s : _root_.Cost.Rep κ} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') (h'' : Ev E v z r'' c'' m'')
    (H : ∀ u u' u'', r x u → r' y u' → r'' z u'' → Ev E (tuple [u, u', u'']) e s g n) :
    Ev E v e s (.comp g (three c c' c'')) (m + m' + m'' + n + 5) :=
  ((ev_three h h' h'').comp fun _ ⟨u, u', u'', e, p, p', p''⟩ => e ▸ H u u' u'' p p' p'').le (by omega)
theorem exUse2 {p : Prog Q R κ} {s : _root_.Cost.Rep κ} (h : Ev E v x r c m) (h' : Ev E v y r' c' m')
    (H : ∀ u w, r x u → r' y w → _root_.Cost.Ex E δ J (pair u w) p s g n) : _root_.Cost.Ex E δ J v p s (.comp g (.pair c c')) (m + m' + n + 2) :=
  (Ex.from (h.two h') fun _ ⟨u, w, e, p, p'⟩ => e ▸ H u w p p').mono (fun _ _ => id) (by omega)
theorem exUse3 {p : Prog Q R κ} {s : _root_.Cost.Rep κ} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') (h'' : Ev E v z r'' c'' m'')
    (H : ∀ u u' u'', r x u → r' y u' → r'' z u'' → _root_.Cost.Ex E δ J (tuple [u, u', u'']) p s g n) :
    _root_.Cost.Ex E δ J v p s (.comp g (three c c' c'')) (m + m' + m'' + n + 5) :=
  (Ex.from (ev_three h h' h'') fun _ ⟨u, u', u'', e, p, p', p''⟩ => e ▸ H u u' u'' p p' p'').mono (fun _ _ => id) (by omega)
def same (u : Val) : _root_.Cost.Rep Unit := fun _ w => w = u
theorem tuple3 (a b c : Val) : tuple [a, b, c] = pair a (pair b (pair c (num 0))) := rfl
instance (priority := 940) {x : α} {r} [h : Var w x r c n] : Var (pair v w) x r (.comp c .snd) (n + 2) :=
  ⟨fun E => (Ev.comp (e := ()) (r := fun _ u => u = w) ⟨w, 1, rfl, rfl, le_rfl⟩ fun _ e => e ▸ h.out E).le (by omega)⟩
instance {x : α} {r} [h : Has r x v] : Var (pair v w) x r .fst 1 := ⟨fun _ => ⟨v, 1, rfl, h.out, le_rfl⟩⟩
abbrev six (c₀ c₁ c₂ c₃ c₄ c₅ : Code) : Code := .pair c₀ (five c₁ c₂ c₃ c₄ c₅)
theorem ev_six {α₀ α₁ α₂ α₃ α₄ α₅ : Type} {x₀ : α₀} {x₁ : α₁} {x₂ : α₂} {x₃ : α₃} {x₄ : α₄} {x₅ : α₅} {r₀ r₁ r₂ r₃ r₄ r₅} {s : _root_.Cost.Rep α}
    (h₀ : Ev E v x₀ r₀ c₀ m₀) (h₁ : Ev E v x₁ r₁ c₁ m₁) (h₂ : Ev E v x₂ r₂ c₂ m₂) (h₃ : Ev E v x₃ r₃ c₃ m₃) (h₄ : Ev E v x₄ r₄ c₄ m₄)
    (h₅ : Ev E v x₅ r₅ c₅ m₅) (h : ∀ u a b c d e, r₀ x₀ u → r₁ x₁ a → r₂ x₂ b → r₃ x₃ c → r₄ x₄ d → r₅ x₅ e → s x (tuple [u, a, b, c, d, e])) :
    Ev E v x s (six c₀ c₁ c₂ c₃ c₄ c₅) (m₀ + m₁ + m₂ + m₃ + m₄ + m₅ + 7) :=
  ((h₀.two (ev_five (x := ()) (s := fun _ t => ∀ u, r₀ x₀ u → s x (pair u t)) h₁ h₂ h₃ h₄ h₅
    fun _ _ _ _ _ g₁ g₂ g₃ g₄ g₅ _ g₀ => h _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅)).as fun _ ⟨u, _, e, p, p'⟩ => e ▸ p' u p).le (by omega)
end

section
variable {P : α → Prop} {key : α → Val} {r : α → _root_.Cost.Rep γ} {f f' : α → γ} {x : α} {y : γ}
theorem keyedBy.get (h : Ev E v f (keyedBy P key r) c m) (h' : Ev E v x (asKey key b) c' m') (e : P x) :
    Ev E v (f x) (r x) (ap .get c c') (m + m' + 2 * b + 2) :=
  (h.op .get h' fun _ _ p p' => ⟨p'.1 ▸ p x e, Nat.mul_le_mul_left 2 p'.2⟩).le (by omega)
theorem keyedBy.put (h : Ev E v f (keyedBy P key r) c m) (h' : Ev E v x (asKey key b) c' m') (h'' : Ev E v y (r x) c'' m'')
    (inj : ∀ z, P z → key z = key x → z = x) (e : f' x = y) (e' : ∀ z, P z → z ≠ x → f' z = f z) :
    Ev E v f' (keyedBy P key r) (ap .put c (.pair c' c'')) (m + m' + m'' + 2 * b + 3) :=
  (h.op .put (h'.two h'') fun t _ p ⟨u, u', e₀, q, q'⟩ => by
    subst e₀; refine ⟨fun z hz => ?_, Nat.mul_le_mul_left 2 q.2⟩
    show r z _ ((t.put u.path u').get _)
    rw [q.1, get_put]
    by_cases g : z = x
    · subst g; rw [if_pos rfl, e]; exact q'
    · rw [if_neg fun g' => g (inj z hz g'), e' z hz g]; exact p z hz).le (by omega)
theorem keyedBy.zero (h : ∀ x, P x → r x (f x) (num 0)) : keyedBy P key r f (num 0) := fun x e => (get_zero _).symm ▸ h x e
theorem table.put [Data α] [i : Inj α] {s : _root_.Cost.Rep γ} (h : Ev E v f (table s) c m) (h' : Ev E v x (sized b) c' m') (h'' : Ev E v y s c'' m'')
    (e : f' x = y) (e' : ∀ z, z ≠ x → f' z = f z) : Ev E v f' (table s) (ap .put c (.pair c' c'')) (m + m' + m'' + 2 * b + 3) :=
  (keyedBy.put (P := fun _ => True) (key := code) (r := fun _ => s) (h.as fun _ p z _ => p z) h' h'' (fun _ _ g => i.out g) e
    fun z _ => e' z).as fun _ p z => p z trivial
theorem table.get [Data α] {s : _root_.Cost.Rep γ} (h : Ev E v f (table s) c m) (h' : Ev E v x (sized b) c' m') :
    Ev E v (f x) s (ap .get c c') (m + m' + 2 * b + 2) :=
  keyedBy.get (P := fun _ => True) (key := code) (r := fun _ => s) (h.as fun _ p z _ => p z) h' trivial
theorem atSeats.get {t : Task G} {f : Party G → γ} {j : Party G} {s : _root_.Cost.Rep γ} (h : Ev E v f (atSeats t s) c m) (h' : Ev E v j (sized b) c' m')
    (e : j ∈ seats t) : Ev E v (f j) s (ap .get c c') (m + m' + 2 * b + 2) :=
  keyedBy.get (P := (· ∈ seats t)) (key := code) (r := fun _ => s) h h' e
theorem _root_.Cost.Ev.fact {s : _root_.Cost.Rep α} {P : Prop} (h : Ev E v x s c m) (e : ∀ w, s x w → P) : P := let ⟨w, _, _, u, _⟩ := h.out; e w u
theorem cnt_of {n : ℕ} (e : n < 2 ^ 300) : cnt n (num n) := ⟨rfl, size_le_of_lt e⟩
theorem cnt_lt {n : ℕ} (h : cnt n w) : n < 2 ^ 300 := lt_of_size (h.1 ▸ h.2)
end

section
variable {K : Kind G O Q R γ A} {rH : Task G → _root_.Cost.Rep H} {rK : Transcript G → _root_.Cost.Rep (Option γ)} {x : Run G H O Q R γ}
section
variable [h : Ev E v x (running β K rH rK) c m]
instance : Ev E v x.party cnt (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.2.1
instance : Ev E v x.transcript (digest β) (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.2.2.1
instance : Ev E v x.own (rH x.transcript.task) (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.2.2.2.1
instance : Ev E v x.log.head? (maybe (flown x.transcript.task)) (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ u => u.2.2.2.2.1
instance : Ev E v (waiting x) (maybe (going β K x.transcript x.party 3)) (.comp (placeCode 4) c) (m + 10) := h.place 4 fun _ u => u.2.2.2.2.2.1
instance : Ev E v x.result (rK x.transcript) (.comp (placeCode 5) c) (m + 12) := h.place 5 fun _ u => u.2.2.2.2.2.2
end
theorem ev_running (e : x.party ∈ seats x.transcript.task) (e' : x.wait.isSome → x.log ≠ [] ∧ K.idle x.result) (h₀ : Ev E v x.party cnt c₀ m₀)
    (h₁ : Ev E v x.transcript (digest β) c₁ m₁) (h₂ : Ev E v x.own (rH x.transcript.task) c₂ m₂) (h₃ : Ev E v x.log.head? (maybe (flown x.transcript.task)) c₃ m₃)
    (h₄ : Ev E v (waiting x) (maybe (going β K x.transcript x.party 3)) c₄ m₄) (h₅ : Ev E v x.result (rK x.transcript) c₅ m₅) :
    Ev E v x (running β K rH rK) (six c₀ c₁ c₂ c₃ c₄ c₅) (m₀ + m₁ + m₂ + m₃ + m₄ + m₅ + 7) :=
  ev_six h₀ h₁ h₂ h₃ h₄ h₅ fun _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅ => ⟨⟨e, e'⟩, g₀, g₁, g₂, g₃, g₄, g₅⟩
end
section
variable {d : Transcript G} [h : Ev E v d (digest β) c m]
instance : Ev E v d.task task (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.1
instance : Ev E v d.past (many (common β) 128) (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.2.1.le (u.2.1.1.trans (by decide))
end
section
variable {s : State G} {n : ℕ}
section
variable [h : Ev E v s (state β n) c m]
instance : Ev E v s.runs (lates β) (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.2.1
instance : Ev E v s.tags tagged (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.2.2.1
instance : Ev E v s.stored recorded (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.2.2.2.1
instance : Ev E v s.reports (many reported n) (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ u => u.2.2.2.2.1
instance : Ev E v s.sessions (many (spent β) n) (.comp (placeCode 4) c) (m + 10) := h.place 4 fun _ u => u.2.2.2.2.2.1
instance : Ev E v s.attemptsSpent (upto (2 ^ 256)) (.comp (placeCode 5) c) (m + 12) := h.place 5 fun _ u => u.2.2.2.2.2.2.1
instance : Ev E v s.fast (sideHeld β s.runs) (.comp (placeCode 6) c) (m + 14) := h.place 6 fun _ u => u.2.2.2.2.2.2.2
end
theorem ev_state (e : s.runs.length ≤ n) (e' : s.stored.length ≤ n) (h₀ : Ev E v s.runs (lates β) c₀ m₀) (h₁ : Ev E v s.tags tagged c₁ m₁)
    (h₂ : Ev E v s.stored recorded c₂ m₂) (h₃ : Ev E v s.reports (many reported a) c₃ m₃) (h₄ : Ev E v s.sessions (many (spent β) b) c₄ m₄)
    (h₅ : Ev E v s.attemptsSpent (upto (2 ^ 256)) c₅ m₅) {c₆ m₆} (h₆ : Ev E v s.fast (sideHeld β s.runs) c₆ m₆) (ea : a ≤ n := by omega) (eb : b ≤ n := by omega) :
    Ev E v s (state β n) (.pair c₀ (six c₁ c₂ c₃ c₄ c₅ c₆)) (m₀ + m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + 8) :=
  ((h₀.two (ev_six (x := ()) (s := fun _ t => ∀ u, lates β s.runs u → state β n s (pair u t)) h₁ h₂ h₃ h₄ h₅ h₆
    fun _ _ _ _ _ _ g₁ g₂ g₃ g₄ g₅ g₆ _ g₀ => ⟨⟨e, e'⟩, g₀, g₁, g₂, g₃.le (g₃.1.trans ea), g₄.le (g₄.1.trans eb), g₅, g₆⟩)).as
    fun _ ⟨u, _, e, p, p'⟩ => e ▸ p' u p).le (by omega)
theorem state.mono {n' : ℕ} (h : state β n s w) (e : n ≤ n') : state β n' s w :=
  ⟨⟨h.1.1.trans e, h.1.2.trans e⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.le (h.2.2.2.2.1.1.trans e),
    h.2.2.2.2.2.1.le (h.2.2.2.2.2.1.1.trans e), h.2.2.2.2.2.2⟩
end
section
variable {l l' : List (OnlineRun G)} {x : FastState G} {y : ShortWaits G}
section
variable [h : Ev E v x (sideHeld β l) c m]
instance : Ev E v x.waits (pauses β l) (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.1
instance : Ev E v (sideAt x) (keyedBy Fine dkey sideCell) (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.2.1
include h in
theorem ev_sideDrawn : Ev E v (fun y : ℕ × ℕ => x.drawn.lookup y) (table (maybe vals)) (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.2.2.1
instance : Ev E v x.extra (table keep) (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ u => u.2.2.2
end
theorem ev_sideHeld (h₀ : Ev E v x.waits (pauses β l) c₀ m₀) (h₁ : Ev E v (sideAt x) (keyedBy Fine dkey sideCell) c₁ m₁)
    (h₂ : Ev E v (fun y : ℕ × ℕ => x.drawn.lookup y) (table (maybe vals)) c₂ m₂) (h₃ : Ev E v x.extra (table keep) c₃ m₃) :
    Ev E v x (sideHeld β l) (five c₀ c₁ c₂ c₃ (.num 0)) (m₀ + m₁ + m₂ + m₃ + 7) :=
  (ev_five h₀ h₁ h₂ h₃ evEnd fun _ _ _ _ _ g₀ g₁ g₂ g₃ _ => ⟨g₀, g₁, g₂, g₃⟩).le (by omega)
def waitView (a : OnlineRun G) := (a.transcript, a.party, a.wait, a.result)
theorem pauses.of (h : pauses β l y w) (e : ∀ c, (y.lookup c).isSome → l'[c]?.map waitView = l[c]?.map waitView) : pauses β l' y w := by
  refine ⟨fun c g => ?_, ?_⟩
  · obtain ⟨a, e₀, e₁⟩ := h.1 c g
    have := e c g
    rw [show l[c]? = some a from e₀, Option.map_some, Option.map_eq_some_iff] at this
    obtain ⟨a', p, q⟩ := this
    exact ⟨a', p, (congrArg (·.2.2.1) q).trans e₁.1, (congrArg (·.2.2.2.join) q).trans e₁.2⟩
  · have : paused l' y = paused l y := funext fun c => by
      unfold paused
      cases g : y.lookup c with
      | none => rfl
      | some k => simpa [waitView, comp_def] using congrArg (Option.map fun z => (z.1, z.2.1, k)) (e c (by simp [g]))
    exact this ▸ h.2
theorem sideHeld.of (h : sideHeld β l x w) (e : ∀ c, (x.waits.lookup c).isSome → l'[c]?.map waitView = l[c]?.map waitView) : sideHeld β l' x w :=
  ⟨h.1.of e, h.2⟩
theorem sideHeld.set {c a} (h : sideHeld β l x w) (e : x.waits.lookup c = none) : sideHeld β (l.set c a) x w :=
  h.of fun i g => by rw [List.getElem?_set_ne]; rintro rfl; rw [e] at g; cases g
theorem sideHeld.push {a} (h : sideHeld β l x w) : sideHeld β (l ++ [a]) x w :=
  h.of fun i g => let ⟨_, e, _⟩ := h.1.1 i g; by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]
theorem sideHeld.free (h : sideHeld β l x w) : x.waits.lookup l.length = none :=
  Option.not_isSome_iff_eq_none.1 fun g => let ⟨_, e, _⟩ := h.1.1 _ g; by simp at e
theorem sideHeld.busy {c a} (h : sideHeld β l x w) (e : l[c]? = some a) (g : a.wait.isSome ∨ a.result.join.isSome) : x.waits.lookup c = none :=
  Option.not_isSome_iff_eq_none.1 fun u => let ⟨_, p, q⟩ := h.1.1 _ u; by
    obtain rfl := Option.some.inj (e.symm.trans p); simp [q] at g
theorem sideHeld.kin {s s' : State G} (h : sideHeld β s.runs x w) (e : Kin s s') : sideHeld β s'.runs x w :=
  h.of fun i _ => by
    have := congrArg (fun l => l[i]?.map fun z => (z.2.1, z.1, z.2.2)) e.1
    simp only [List.getElem?_map, Option.map_map] at this; exact this
end
section
variable {z : World G} {n : ℕ} {i : Bool}
section
variable [h : Ev E v z (world β i n) c m]
instance : Ev E v z.runs (earlies β) (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => u.2.1
instance : Ev E v z.tags tagged (.comp (placeCode 1) c) (m + 4) := h.place 1 fun _ u => u.2.2.1
instance : Ev E v z.tables drawnBy (.comp (placeCode 2) c) (m + 6) := h.place 2 fun _ u => u.2.2.2.1
instance : Ev E v z.committed passes (.comp (placeCode 3) c) (m + 8) := h.place 3 fun _ u => u.2.2.2.2
end
theorem ev_world (e : Numbered i z.runs) (e' : z.runs.length ≤ n) (e'' : z.committed.length ≤ n) (h₀ : Ev E v z.runs (earlies β) c₀ m₀)
    (h₁ : Ev E v z.tags tagged c₁ m₁) (h₂ : Ev E v z.tables drawnBy c₂ m₂) (h₃ : Ev E v z.committed passes c₃ m₃) :
    Ev E v z (world β i n) (five c₀ c₁ c₂ c₃ (.num 0)) (m₀ + m₁ + m₂ + m₃ + 7) :=
  (ev_five h₀ h₁ h₂ h₃ evEnd fun _ _ _ _ _ g₀ g₁ g₂ g₃ _ => ⟨⟨e, e', e''⟩, g₀, g₁, g₂, g₃⟩).le (by omega)
theorem world.mono {n' : ℕ} (h : world β i n z w) (e : n ≤ n') : world β i n' z w := ⟨⟨h.1.1, h.1.2.1.trans e, h.1.2.2.trans e⟩, h.2⟩
end

theorem ev_count {l : List α} {s : _root_.Cost.Rep (List α)} (h : Ev E v l s c m) (e : ∀ w, s l w → place 0 w = num l.length) (g : l.length ≤ n) :
    Ev E v l.length (upto n) (.comp (placeCode 0) c) (m + 2) := h.place 0 fun _ u => ⟨e _ u, g⟩
theorem ev_lates {l : List (OnlineRun G)} (h : Ev E v l (lates β) c m) (g : l.length ≤ n) :
    Ev E v l.length (upto n) (.comp (placeCode 0) c) (m + 2) := ev_count h (fun _ ⟨_, _, u⟩ => u.1) g
theorem ev_earlyAt {l : List (PrepRun G)} {i : ℕ} (h : Ev E v l (earlies β) c m) (h' : Ev E v i (sized b) c' m') :
    Ev E v l[i]? (maybe (earlyRun β)) (ap .get (.comp (placeCode 1) c) c') (m + m' + 2 * b + 6) :=
  (table.get (f := fun c : ℕ => l[c]?) (h.place 1 fun _ u => u.2.1) h').le (by omega)
theorem _root_.Cost.Ev.cnt {x : ℕ} (h : Ev E v x (upto n) c m) (e : n < 2 ^ 300) : Ev E v x cnt c m :=
  h.as fun _ u => u.1 ▸ cnt_of (u.2.trans_lt e)
end MoulinHelped.Counted.Programs
