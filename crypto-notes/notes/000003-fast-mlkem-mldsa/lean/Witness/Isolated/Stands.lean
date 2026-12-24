import Witness.Isolated.Keys
import Witness.Isolated.Fits
/-! # Prepared keys of one byte: calls of entry and exit code, values, alignment and the number `cpu` -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Stands
open NistP.Edge Controls Api Api.Claims Keys

c_program code "narrow:cpu narrow:calls" "stands.c"

def arch : Arch := x86 { text with funcs := code.funcs ++ text.funcs }

variable {A : Arch} {B : Below} {f : String} {args : List Val} {m m' : Mem} {v : Val} {l : List Event} {g : Sig} {μ : Meaning} {ins : List Bytes}

/-- The entry code takes no argument and the exit code two numbers. -/
def strict : Outside := fun g a m =>
  if g ∈ enters then (if a = [] then edged g a m else none)
  else if g ∈ leaves then (match a with | [.int _, .int _] => edged g a m | _ => none) else edged g a m

def ran (f : String) (args : List Val) (m : Mem) : Out := big arch.text strict Api.Claims.shown 60 (.call f args) #[] m

theorem ran_of (h : Runs arch below f args m v m' l) : ran f args m = .more ∨ ran f args m = .ends (.ok [v]) #[] m' l := by
  obtain ⟨X, Λ, a, h⟩ := h
  refine big_of (Api.Claims.Ev.more (fun g x n r k => ?_) h) 60
  have := a g x n r.1 r.2 k
  simp only [Answers, strict, edged, Api.Claims.shown] at this ⊢
  split at this
  · obtain ⟨e, a, b, c⟩ := this
    exact ⟨by rw [ite_eq_left ‹_›, ite_eq_left e, ite_eq_left ‹_›, ← a, ← b], by rw [ite_eq_left ‹_›, c]⟩
  · split at this
    · obtain ⟨⟨_, _, rfl, a⟩, b, c⟩ := this
      exact ⟨by
        rw [ite_eq_right ‹_›, ite_eq_left ‹_›]; dsimp only
        rw [ite_eq_right ‹_›, ite_eq_left ‹_›, ← b]; exact congrArg (fun v => some (v, r.2)) a.symm, by rw [ite_eq_right ‹_›, ite_eq_left ‹_›, c]⟩
    · simpa [*] using target this

/-- The exit code returns its second argument modulo `k`, whatever follows it. -/
def loose (B : Below) (k : Nat) : Outside := fun g a m =>
  if g ∈ leaves then some (match a with | _ :: .int r :: _ => .int (r % k) | _ => .unset, m) else edges B g a m

def outcomes (A : Arch) (B : Below) (f : String) (args : List Val) (m : Mem) : List (Outcome A B f args m) := by
  delta Outcome Api.Runs; exact endings [loose B (2 ^ 32), loose B (2 ^ 31)] (traces B) A.text f args m

instance {φ : Val → Mem → List Event → Prop} [∀ v m' l, Shown (φ v m' l)] : Shown (∃ v m' l, Runs A B f args m v m' l ∧ φ v m' l) :=
  (Shown.among (φ := fun o : Outcome A B f args m => φ o.1.1 o.1.2.1 o.1.2.2) (outcomes A B f args m)).of fun ⟨o, e⟩ => ⟨_, _, _, o.2, e⟩

/-- A copy of the key, with any status or without one. -/
abbrev giving (f : String) (status : Bool) : Use := ⟨f, { copying with sig := { copying.sig with status }, post := fun i o => o[0]! = i[0]! }, 1, 0⟩

/-- `StandsFor` on the call `toShow c`. -/
abbrev StandsAt (u : Use) (c : List Cell) (key : Bytes) : Prop :=
  StandsFor arch below c key u on [[(u.at [] 64).sig, (toShow c).mem, (toShow c).args, (toShow c).ins, whole 1 64]]

def fails (f : String) (c : List Cell) (key : Bytes) : Bool :=
  c.length = 64 && (toShow c).mem.read (whole 1 64) 64 = c && valid below.P ((showing f).at key 64).sig (toShow c) &&
    misses ((showing f).at key 64) (toShow c) (ran f (toShow c).args (toShow c).mem)

theorem not_at {c key} (h : fails f c key = true) : ¬StandsAt (showing f) c key := fun s => by
  simp only [fails, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨len, rd⟩, v⟩, h⟩ := h
  rw [StandsAt, len] at s
  obtain ⟨_, _, _, r, g⟩ := s (like_refl _) (valid_ok v rfl) rfl rd
  rcases ran_of r with r | r <;> simp [r, misses, done_of (μ := (showing f).at key 64) (c := toShow c) g] at h

theorem enters_with : ¬StandsAt (showing "fastpq_enters_with") (kept 7) [7] := not_at (by decide +kernel)
theorem leaves_with : ¬StandsAt (showing "fastpq_leaves_with") (kept 7) [7] := not_at (by decide +kernel)
theorem sets_sign : ¬StandsAt (showing "fastpq_sets_sign") (kept 7) [7] := not_at (by decide +kernel)
/-- The key is aligned to 64 bytes. -/
theorem aligned : ¬StandsAt (showing "fastpq_hides") (kept 7) [7] := not_at (by decide +kernel)

/-- The value is not 0 and does not have the form that the contract asks for. -/
theorem not_valued {status} (h : (valid below.P ((giving f status).at [7] 64).sig (toShow (kept 7)) &&
      match ran f (toShow (kept 7)).args (toShow (kept 7)).mem with
      | .ends e .. => e = .ok [if status then .unset else .int 1]
      | _ => false) = true) : ¬StandsAt (giving f status) (kept 7) [7] := fun s => by
  rw [Bool.and_eq_true] at h
  obtain ⟨v, _, _, r, g, -⟩ := s (like_refl _) (valid_ok (μ := (giving f status).at [7] 64) h.1 rfl) rfl (by decide +kernel)
  rcases ran_of r with r | r <;> rw [r] at h
  · cases h.2
  · cases (show v = if status then .unset else .int 1 by simpa using h.2)
    cases status <;> rcases g with ⟨_, -, -, g⟩ | ⟨g, -⟩ <;> first | (obtain ⟨_, -, g⟩ := g; cases g) | cases g

theorem returns_nothing : ¬StandsAt (giving "fastpq_returns_nothing" true) (kept 7) [7] := not_valued (by decide +kernel)
theorem returns_value : ¬StandsAt (giving "fastpq_show" false) (kept 7) [7] := not_valued (by decide +kernel)

abbrev PreparesAt (cpu : Nat) (f : String) : Prop :=
  Prepares arch below cpu f 64 1 (fun _ => True) [showing "fastpq_show"] on [[toKeep.mem, whole 0 64, whole 1 1, ([7] : Bytes), showing "fastpq_show",
    sized "fastpq_show", (toShow (m'.read (whole 0 64) 64)).mem, (toShow []).args, (toShow []).ins, whole 1 64]]

theorem keeps_once : ¬PreparesAt 1 "fastpq_keeps_once" := fun s => by
  have h : (match ran "fastpq_keeps_once" (.int 1 :: toKeep.args) toKeep.mem with
    | .ends _ _ m _ => fails "fastpq_show" (m.read (whole 0 64) 64) [7]
    | _ => false) = true := by decide +kernel
  obtain ⟨_, _, _, r, k⟩ := s (valid_ok (c := toKeep) (by decide +kernel) trivial)
  rcases ran_of r with r | r <;> simp only [toKeep] at h r <;> rw [r] at h
  · cases h
  · exact not_at h (k (.head _))

abbrev GeneratesAt (cpu : Nat) (f : String) : Prop :=
  Generates arch below cpu f 1 64 1 (fun _ => True) (fun _ => False) (fun ξ pk sk => pk = ξ ∧ sk = ξ) [showing "fastpq_show"] on
    [[toPair.mem, whole 0 1, whole 1 64, whole 2 1, ([7] : Bytes), showing "fastpq_show",
      sized "fastpq_show", (toShow (m'.read (whole 1 64) 64)).mem, (toShow []).args, (toShow []).ins, whole 1 64]]

theorem pairs_once : ¬GeneratesAt 1 "fastpq_pairs_once" := fun s => by
  have h : (match ran "fastpq_pairs_once" (.int 1 :: toPair.args) toPair.mem with
    | .ends _ _ m _ => fails "fastpq_show" (m.read (whole 1 64) 64) [7]
    | _ => false) = true := by decide +kernel
  obtain ⟨_, _, _, r, ⟨-, k⟩ | ⟨-, _, _, ⟨rfl, rfl⟩, -, k⟩⟩ := s (valid_ok (c := toPair) (by decide +kernel) trivial)
  · exact k
  rcases ran_of r with r | r <;> simp only [toPair] at h r <;> rw [r] at h
  · cases h
  · exact not_at h (k (.head _))

/-- The tests accept the right functions. -/
theorem twins : StandsAt (showing "fastpq_show") (kept 7) [7] ∧ StandsAt (giving "fastpq_show" true) (kept 7) [7] ∧
    StandsAt (giving "fastpq_returns_nothing" false) (kept 7) [7] ∧ PreparesAt 0 "fastpq_keeps_once" ∧ GeneratesAt 0 "fastpq_pairs_once" := by shown

/-- In `Gives`, the clause on the number of objects follows from the one on their form. -/
theorem size_of_form (h : ∀ b, form m' b = form m b) : m'.size = m.size := by
  have le {a b : Mem} (h : ∀ i, form a i = form b i) : a.size ≤ b.size := Nat.le_of_not_lt fun lt => by
    have := h b.size
    simp [form, Array.getElem?_eq_getElem lt] at this
  exact Nat.le_antisymm (le h) (le fun i => (h i).symm)

end PQ.Isolated.Stands
