import Rime.Counted.Proof.Lattice.Vals
import Rime.Counted.Proof.Library.Programs.BoxLeast
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Lattice
open Classical Finset Function Common Cost.Val
open Rime
open Rime.Core (Cover Write Kept Try Att State)
open Common (Bytes Mat Vec Fq Out Pair Prog P unif call sample each take w1Encode sampleInBall scale)
open Cost.Data (code)
open Rime.Counted.Library.Tables (Tab Since)
open Rime.Counted.Steering (len hashAt light len_sized)
variable {E : Library} {v : Val} {c c' : Code} {b m m' n i : ℕ} {l : List Att} {t : Att}

def attParts (t : Att) := (t.pick, t.coins, t.Z, t.seen)
abbrev att : _root_.Cost.Rep Att := via attParts (both (maybe (coded Fine)) (both (many (sized 2) 5) (both (maybe (pairs 40)) asSet)))
instance {ρ} [h : Ev E v t (via attParts ρ) c m] : Ev E v (attParts t) ρ c m := h.as fun _ => id
instance {ρ x₀ x₁ x₂ x₃ x₄} [h : Ev E v (x₁, x₂, x₃, x₄) ρ c m] : Ev E v (⟨x₀, x₁, x₂, x₃, x₄⟩ : Att) (via attParts ρ) c m := h.as fun _ => id
instance {r} [h : Ev E v (attParts t).1 r c m] : Ev E v t.pick r c m := h
instance {r} [h : Ev E v (attParts t).2.1 r c m] : Ev E v t.coins r c m := h
instance {r} [h : Ev E v (attParts t).2.2.1 r c m] : Ev E v t.Z r c m := h
instance {r} [h : Ev E v (attParts t).2.2.2 r c m] : Ev E v t.seen r c m := h
def Mus (l : List Att) (y : Bytes) : Prop := ∃ t ∈ l, y = t.mu.bytes
def Gives (t : Att) (y : Bytes) : Prop := t.shown ∧ ∃ p ∈ t.pick, p.point = y ∧ p.ctilde ≠ List.replicate 48 0
def Gave (l : List Att) (y : Bytes) : Prop := ∃ t ∈ l, Gives t y
def logParts (l : List Att) := (l.length, (fun n : ℕ => l[n]?), Mus l, Gave l)
abbrev logShape : _root_.Cost.Rep (ℕ × (ℕ → Option Att) × (Bytes → Prop) × (Bytes → Prop)) :=
  both (upto (2 ^ 270)) (both (table (maybe att)) (both (table (sized 2)) (table (sized 2))))
abbrev log : _root_.Cost.Rep (List Att) := via logParts logShape
theorem log_zero : log [] (num 0) := ⟨⟨rfl, Nat.zero_le _⟩, fun _ => get_zero _,
  fun _ => ⟨(get_zero _).trans (by simp [logParts, Mus, code]), by rw [show (num 0).snd.snd.fst = num 0 from rfl, get_zero]; decide⟩,
  fun _ => ⟨(get_zero _).trans (by simp [logParts, Gave, code]), by rw [show (num 0).snd.snd.snd = num 0 from rfl, get_zero]; decide⟩⟩
theorem shown_made : Made 200 fun c => ∀ E (t : Att) w, att t w → Ev E w t.shown (sized 2) c 1000 :=
  ⟨_, fun E t w h => by
    have : Has _ t w := ⟨h⟩
    exact Ev.le (by unfold Att.shown; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evShown [h : Ev E v t att c m] : Ev E v t.shown (sized 2) (.comp shown_made.code c) (m + 1000 + 1) := h.comp (shown_made.spec E t)
theorem opt_made : Made 30 fun c => ∀ E (α : Type) [Data α] (p : α → Prop) (o : Option α) w, maybe (coded p) o w →
    Ev E w o (coded fun o => ∀ y ∈ o, p y) c 20 :=
  ⟨_, fun E α _ p o w h => (Ev.caseOption id (ev_id h) (c' := .num 0) (m' := 1) ⟨_, _, rfl, ⟨rfl, nofun⟩, le_rfl⟩ fun z =>
    (ev_snd z.ok).tag 1 fun _ q => ⟨congrArg _ q.1, fun _ e => Option.some.inj e ▸ q.2⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

theorem log_append (h : ¬ t.shown) : logParts (l ++ [t]) =
    (l.length + 1, update (fun n : ℕ => l[n]?) l.length (some t), update (Mus l) t.mu.bytes True, Gave l) := by
  refine Prod.ext List.length_append (Prod.ext (funext fun n => ?_) (Prod.ext (funext fun y => propext ?_) (funext fun y => propext ?_)))
  · simp only [logParts, update_apply]
    split_ifs with e
    · simp [e]
    · rcases Nat.lt_or_gt_of_ne e with e | e
      · exact List.getElem?_append_left e
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none e.le]
  · simp only [logParts, Mus, update_apply, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
    split_ifs with e <;> simp [e]
  · simp [logParts, Gave, Gives, or_and_right, exists_or, h]
theorem append_made : Made 80 fun c => ∀ E (z : List Att × Dig × Att) w, z.1.length < 2 ^ 270 → ¬ z.2.2.shown → z.2.1 = z.2.2.mu →
    both log (both exact att) z w → Ev E w (z.1 ++ [z.2.2]) log c 2500 := by
  apply Exists.intro; refine ⟨fun E z w l h e p => ?_, ?_⟩
  · have : Has (both logShape (both exact att)) (logParts z.1, z.2) w := ⟨p⟩
    generalize e' : (logParts z.1, z.2) = y at this
    have h₁ : Ev E w (y.1.1 + 1) (sized _) _ _ := Ev.wantCode
    have h₂ : Ev E w (update y.1.2.1 y.1.1 (some y.2.2), update y.1.2.2.1 y.2.1.bytes True, y.1.2.2.2)
      (both (table (maybe att)) (both (table (sized 2)) (table (sized 2)))) _ _ := Ev.into inferInstance
    subst e'
    refine ((h₁.two h₂).as fun _ ⟨_, _, e'', q, q'⟩ => ?_).le (by decide +kernel)
    subst e''
    change logShape (logParts _) _
    rw [log_append h, ← e]; exact ⟨⟨q.1, l⟩, q'⟩
  · exact Sized.out.trans (by decide +kernel)

def seen (t : Att) (i : ℕ) : Att := { t with seen := insert i t.seen }
instance {r} [h : Ev E v (⟨t.mu, t.pick, t.coins, t.Z, insert i t.seen⟩ : Att) r c m] : Ev E v (seen t i) r c m := h
def gave (G : Bytes → Prop) (t : Att) : Bytes → Prop :=
  t.pick.elim G fun p => if t.shown ∧ ¬ p.ctilde = List.replicate 48 0 then update G p.point True else G
theorem gave_iff (G y) : gave G t y ↔ G y ∨ Gives t y := by
  unfold gave Gives
  cases t.pick with
  | none => simp
  | some p =>
    simp only [Option.elim, Option.mem_def, Option.some.injEq, exists_eq_left']
    split_ifs with h
    · rw [update_apply]; split_ifs with e
      · exact iff_of_true trivial (.inr ⟨h.1, e.symm, h.2⟩)
      · simp [Ne.symm e]
    · tauto
theorem log_set (h : l[n]? = some t) : logParts (l.set n (seen t i)) =
    (l.length, update (fun n : ℕ => l[n]?) n (some (seen t i)), Mus l, gave (Gave l) (seen t i)) := by
  obtain ⟨e, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have key (p : Att → Prop) (more : p l[n] → p (seen l[n] i)) : (∃ t ∈ l.set n (seen l[n] i), p t) ↔ (∃ t ∈ l, p t) ∨ p (seen l[n] i) := by
    refine ⟨fun ⟨t, q, q'⟩ => (List.mem_or_eq_of_mem_set q).imp (⟨t, ·, q'⟩) fun u => (by rwa [u] at q'), fun | .inr q => ⟨_, List.mem_set e _, q⟩ | .inl ⟨t, q, q'⟩ => ?_⟩
    obtain ⟨j, u, rfl⟩ := List.getElem_of_mem q
    by_cases z : n = j
    · subst z; exact ⟨_, List.mem_set e _, more q'⟩
    · exact ⟨_, List.mem_iff_getElem.2 ⟨j, by simpa using u, by rw [List.getElem_set_ne z]⟩, q'⟩
  refine Prod.ext List.length_set (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun y => propext ?_) (funext fun y => propext ?_)))
  · simp only [logParts, update_apply, List.getElem?_set, e, if_true, eq_comm (a := n)]
  · exact (key _ id).trans (or_iff_left_of_imp fun q => ⟨_, List.getElem_mem e, q⟩)
  · exact (key _ fun q => ⟨fun j u => ⟨mem_insert_of_mem (q.1 j u).1, (q.1 j u).2⟩, q.2⟩).trans (gave_iff (Gave l) y).symm
theorem gave_made : Made 700 fun c => ∀ E (z : (Bytes → Prop) × Att) w, both (table (sized 2)) att z w →
    Ev E w (gave z.1 z.2) (table (sized 2)) c 15600 :=
  ⟨_, fun E z w h => by
    have : Has _ z w := ⟨h⟩
    exact Ev.le (Ev.caseOption (r := coded Fine) (o := z.2.pick) (fun o : Option Pick => o.elim z.1 fun p => if z.2.shown ∧ ¬ p.ctilde = List.replicate 48 0 then update z.1 p.point True else z.1)
      Ev.want (ev_fst h.1) fun p => Ev.into inferInstance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evGave {G} [h : Ev E v (G, t) (both (table (sized 2)) att) c m] :
    Ev E v (gave G t) (table (sized 2)) (.comp gave_made.code c) (m + 15600 + 1) := h.comp (gave_made.spec E (G, t))
def peeked (t : Att) (i : ℕ) : Bool × Option Pair := (t.coins.getD i false, if t.shown then t.Z else none)
abbrev peekReply : _root_.Cost.Rep (Option (Bool × Option Pair)) := coded fun r => ∀ y ∈ r, ∀ Z ∈ y.2, Slim 40 Z
theorem peeked_made : Made 400 fun c => ∀ E (z : Att × ℕ) w, both att (upto 5) z w → Ev E w (some (peeked z.1 z.2)) peekReply c 1200 :=
  ⟨_, fun E z w h => by
    have : Has _ z w := ⟨h⟩
    have h₁ : Ev E w (z.1.coins.getD z.2 false) (sized _) _ _ := Ev.wantCode
    have h₂ := (Ev.into inferInstance : Ev E w (if z.1.shown then z.1.Z else none) (maybe (pairs 40)) _ _).comp (opt_made.spec E _ _ _)
    exact ((h₁.two h₂).tag 1 fun _ ⟨_, _, e, q, q'⟩ => ⟨by rw [e, q.1, q'.1]; rfl, fun _ u => Option.some.inj u ▸ q'.2⟩).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def peek (l : List Att) (n i : ℕ) : Option (Bool × Option Pair) × List Att := l[n]?.elim (none, l) fun t =>
  if t.pick.isSome ∧ i < t.coins.length then (some (peeked (seen t i) i), l.set n (seen t i)) else (none, l)
theorem mark_made : Made 1200 fun c => ∀ E (z : (List Att × ℕ × ℕ) × Att) (t : Att) w, z.1.1[z.1.2.1]? = some t → z.2 = seen t z.1.2.2 →
    both (both log (both cnt (upto 5))) att z w →
    Ev E w (some (peeked z.2 z.1.2.2), z.1.1.set z.1.2.1 z.2) (both peekReply log) c 17600 := by
  apply Exists.intro; refine ⟨fun E z t w e e' p => ?_, ?_⟩
  · have : Has (both (both logShape (both cnt (upto 5))) att) ((logParts z.1.1, z.1.2), z.2) w := ⟨p⟩
    generalize e₁ : ((logParts z.1.1, z.1.2), z.2) = y at this
    have h₁ := (Ev.want : Ev E w (y.2, y.1.2.2) _ _ _).comp (peeked_made.spec E _)
    have h₂ : Ev E w (y.1.1.1, update y.1.1.2.1 y.1.2.1 (some y.2), y.1.1.2.2.1, gave y.1.1.2.2.2 y.2) logShape _ _ := Ev.into inferInstance
    subst e₁
    refine ((h₁.two h₂).as fun _ ⟨_, _, e'', q, q'⟩ => ?_).le (by decide +kernel)
    subst e''
    refine ⟨q, ?_⟩
    change logShape (logParts _) _
    rw [e', log_set e, ← e']; exact q'
  · exact Sized.out.trans (by decide +kernel)
theorem caseIs {α β : Type} {o : Option α} {e : β} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} {c'' m''} (h : Ev E v o (maybe r) c m) (h' : o = none → Ev E v e r' c' m')
    (h'' : ∀ z : _root_.Cost.Held r, o = some z.a → Ev E (pair v z.w) e r' c'' m'') : Ev E v e r' (onSome c c' c'') (m + max m' m'' + 11) :=
  (h.keep fun u q => Ev.branch (p := o ≠ none) (m' := 5 + m'' + 1) (m'' := 1 + m' + 1) (ev_snd q)
    (fun _ g => by
      cases o
      · exact iff_of_true g fun e => e rfl
      · simpa using fun z => by have := g.1; rw [z] at this; cases this)
    (fun g => by obtain ⟨t, rfl⟩ := Option.ne_none_iff_exists'.1 g; exact (h'' ⟨t, _, q.2⟩ rfl).under)
    fun g => (h' (not_not.1 g)).inRound).le (by omega)
theorem peek_made : Made 1400 fun c => ∀ E (z : List Att × ℕ × ℕ) w, both log (both cnt (upto 5)) z w →
    Ev E w (peek z.1 z.2.1 z.2.2) (both peekReply log) c 18600 := by
  apply Exists.intro; refine ⟨fun E z w h => ?_, ?_⟩
  · have : Has _ z w := ⟨h⟩
    have no {u} : Ev E (pair w u) (none, z.1) (both peekReply log) (.pair (.num 0) (.comp .fst .fst)) 5 := ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, h.1⟩, le_rfl⟩
    have get : Ev E w z.1[z.2.1]? (maybe att) _ _ :=
      ev_get (f := fun n : ℕ => z.1[n]?) (c := .comp .fst (.comp .snd .fst)) (m := 5) ⟨_, _, rfl, h.1.2.1, le_rfl⟩ Ev.wantCode
    refine Ev.le (caseIs get (fun g => by rw [peek, g]; exact ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, h.1⟩, le_rfl⟩) (c' := .pair (.num 0) .fst) (m' := 3)
      fun t e => Ev.branch (p := t.a.pick.isSome ∧ z.2.2 < t.a.coins.length) Ev.wantCode (fun _ => test_zero)
        (fun g => ((Ev.want : Ev E _ (z, seen t.a z.2.2) (both (both log (both cnt (upto 5))) att) _ _).comp
          fun s => mark_made.spec E _ t.a s e rfl).as fun _ q => by rwa [peek, e, Option.elim, if_pos g])
        fun g => no.as fun _ q => by rwa [peek, e, Option.elim, if_neg g]) ?_
    decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Lattice
