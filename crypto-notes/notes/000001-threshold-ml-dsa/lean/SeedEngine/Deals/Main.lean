import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation

/-! # Deals: one string on a link under a name, and what a cleared deal has shown

A dealer of keys or of set-ups sends each link one string. Its machine may pair numbers with wrong links and may put the
string of another number on a link, and its fresh bytes may repeat, so that a new deal bears an old name. Links, digests
and signatures are ideal: a report of an honest machine fits only its own number, and one of the adversary fits only a
number whose string has shown. Writes are whole, and no backup is loaded. -/
namespace SeedEngine.Deals

variable {Line Name : Type} [DecidableEq Line] [DecidableEq Name]

/-- The dealer's record, and all strings that have left: name, link and number. -/
structure Record (Line Name : Type) where
  names : List Name
  live : Option Name
  marks : List Line
  sent : List (Name × Line × Line)

/-- The adversary picks the name of each draw, the link and number of each send, and when a deal ends. -/
inductive Act (Line Name : Type) where
  | start (n : Name)
  | send (link number : Line)
  | finish

/-- One act. With `tests` the dealer starts no deal under a name that its record holds. Marks go with their deal. -/
def step (tests : Bool) (r : Record Line Name) : Act Line Name → Record Line Name
  | .start n => if r.live = none ∧ (tests = true → n ∉ r.names) then { r with names := n :: r.names, live := some n, marks := [] } else r
  | .send i j =>
    match r.live with
    | some n => if i ∈ r.marks then r else { r with marks := i :: r.marks, sent := (n, i, j) :: r.sent }
    | none => r
  | .finish => { r with live := none, marks := [] }

/-- The record after a list of acts. -/
def run (tests : Bool) (acts : List (Act Line Name)) : Record Line Name := acts.foldl (step tests) ⟨[], none, [], []⟩

/-- The invariant of the record. -/
def Good (r : Record Line Name) : Prop :=
  (∀ n i j, (n, i, j) ∈ r.sent → n ∈ r.names) ∧ (∀ n, r.live = some n → n ∈ r.names ∧ ∀ i j, (n, i, j) ∈ r.sent → i ∈ r.marks) ∧
  ∀ n i j j', (n, i, j) ∈ r.sent → (n, i, j') ∈ r.sent → j = j'

theorem good_step (r : Record Line Name) (a : Act Line Name) (h : Good r) : Good (step true r a) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases a with
  | start n =>
    simp only [step]
    split
    · rename_i c
      refine ⟨fun m i j hm => List.mem_cons_of_mem _ (h1 m i j hm), fun m hm => ?_, h3⟩
      obtain rfl : n = m := by simpa using hm
      exact ⟨List.mem_cons_self, fun i j hs => absurd (h1 _ i j hs) (c.2 (by simp))⟩
    · exact ⟨h1, h2, h3⟩
  | send i j =>
    simp only [step]
    split
    · rename_i n hl
      split
      · exact ⟨h1, h2, h3⟩
      · rename_i hi
        obtain ⟨hn, hm⟩ := h2 n hl
        refine ⟨fun m a b hs => ?_, fun m hm' => ?_, fun m a b b' hs hs' => ?_⟩
        · rcases List.mem_cons.1 hs with e | e
          · cases e; exact hn
          · exact h1 m a b e
        · obtain rfl : n = m := by simpa [hl] using hm'
          refine ⟨hn, fun a b hs => ?_⟩
          rcases List.mem_cons.1 hs with e | e
          · cases e; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hm a b e)
        · rcases List.mem_cons.1 hs with e | e <;> rcases List.mem_cons.1 hs' with e' | e'
          · cases e; cases e'; rfl
          · cases e; exact absurd (hm _ _ e') hi
          · cases e'; exact absurd (hm _ _ e) hi
          · exact h3 m a b b' e e'
    · exact ⟨h1, h2, h3⟩
  | finish => exact ⟨h1, fun m hm => by simp [step] at hm, h3⟩

theorem good_run (acts : List (Act Line Name)) : Good (run true acts) := by
  have : ∀ r : Record Line Name, Good r → Good (acts.foldl (step true) r) := by
    induction acts with
    | nil => exact fun r h => h
    | cons a as ih => exact fun r h => ih _ (good_step r a h)
  exact this _ ⟨by simp, by simp, by simp⟩

/-- With the test on names, a link gets one number under a name, over all deals and whichever names repeat. -/
theorem oneString (acts : List (Act Line Name)) (n : Name) (i j j' : Line)
    (h : (n, i, j) ∈ (run true acts).sent) (h' : (n, i, j') ∈ (run true acts).sent) : j = j' :=
  (good_run acts).2.2 n i j j' h h'

/-- Without the test, a slip and a new deal under the old name put two numbers on one link. -/
theorem twoStrings : ∃ acts : List (Act (Fin 3) Unit),
    ((), 2, 0) ∈ (run false acts).sent ∧ ((), 2, 2) ∈ (run false acts).sent :=
  ⟨[.start (), .send 2 0, .finish, .start (), .send 2 2], by decide⟩

/-- The strings under one name. `own i` is the line whose machine drew the key of link `i`, if any, and `G` holds the corrupt lines. -/
structure View (Line : Type) where
  own : Line → Option Line
  carried : Line → Line → Prop
  G : Finset Line

namespace View
omit [DecidableEq Line]
variable (v : View Line)

/-- The adversary reads link `i` and speaks on it. -/
def Opened (i : Line) : Prop := ∀ j, v.own i = some j → j ∈ v.G
/-- The string of number `j` went on such a link. -/
def Shown (j : Line) : Prop := ∃ i, v.Opened i ∧ v.carried i j
/-- The machine of line `j` got a string with its own number on a key that it drew. -/
def Stored (j : Line) : Prop := ∃ i, v.own i = some j ∧ v.carried i j
/-- The report for number `i` came from the machine that holds the link, and its digest, which names this machine, fits. -/
def ByMachine (i : Line) : Prop := ∃ j, v.own i = some j ∧ v.Stored j ∧ j = i
/-- Each link carried one number at most. -/
def Once : Prop := ∀ i j j', v.carried i j → v.carried i j' → j = j'

/-- (a) Each line outside `G` holds its own link and got its own string there. -/
theorem own_link (reports : ∀ i, v.Opened i ∨ v.ByMachine i) (taken : ∀ j, j ∉ v.G → v.Stored j) (j : Line) (hj : j ∉ v.G) :
    v.own j = some j ∧ v.carried j j := by
  obtain ⟨i, hi, hc⟩ := taken j hj
  rcases reports i with h | ⟨k, hk, -, rfl⟩
  · exact absurd (h j hi) hj
  · obtain rfl : j = k := by simpa [hi] using hk
    exact ⟨hi, hc⟩

theorem opened_mem (reports : ∀ i, v.Opened i ∨ v.ByMachine i) (taken : ∀ j, j ∉ v.G → v.Stored j) {i : Line} (h : v.Opened i) :
    i ∈ v.G := by
  by_contra hi
  exact hi (h i (v.own_link reports taken i hi).1)

/-- (b) No more strings have shown than lines are corrupt, also if the adversary's reports fit by chance. -/
theorem few_shown (once : v.Once) (reports : ∀ i, v.Opened i ∨ v.ByMachine i) (taken : ∀ j, j ∉ v.G → v.Stored j)
    (T : Finset Line) (hT : ∀ j ∈ T, v.Shown j) : T.card ≤ v.G.card := by
  classical
  choose! f hf using hT
  refine Finset.card_le_card_of_injOn f (fun j hj => v.opened_mem reports taken (hf j hj).1) fun a ha b hb e => ?_
  exact once (f a) a b (hf a ha).2 (e ▸ (hf b hb).2)

/-- (c) If the adversary's reports fit only on strings that have shown, these are the strings of corrupt lines. -/
theorem shown_mem (once : v.Once) (reports : ∀ i, (v.Opened i ∧ v.Shown i) ∨ v.ByMachine i) (taken : ∀ j, j ∉ v.G → v.Stored j)
    (j : Line) (hj : v.Shown j) : j ∈ v.G := by
  classical
  have weak : ∀ i, v.Opened i ∨ v.ByMachine i := fun i => (reports i).imp_left And.left
  have src : ∀ g ∈ v.G, ∃ i ∈ v.G, v.carried i g := by
    intro g hg
    rcases reports g with ⟨-, i, ho, hc⟩ | ⟨k, -, ⟨i, hi, hc⟩, rfl⟩
    · exact ⟨i, v.opened_mem weak taken ho, hc⟩
    · refine ⟨i, ?_, hc⟩
      by_contra hi'
      have := (v.own_link weak taken i hi').1
      obtain rfl : k = i := by simpa [hi] using this
      exact hi' hg
  choose! t ht using src
  have inj : Set.InjOn t v.G := fun a ha b hb e => once (t a) a b (ht a ha).2 (e ▸ (ht b hb).2)
  have sur : Set.SurjOn t v.G v.G := Finset.surjOn_of_injOn_of_card_le t (fun g hg => (ht g hg).1) inj le_rfl
  obtain ⟨i, ho, hc⟩ := hj
  obtain ⟨g, hg, rfl⟩ := sur (v.opened_mem weak taken ho)
  exact once _ _ _ (ht g hg).2 hc ▸ hg

end View

/-- Both parts joined: for all acts of a dealer that tests names, all keys of links and each name, once all reports are
counted and each line outside `G` has stored its string, only strings of lines in `G` have shown under this name. -/
theorem cleared (acts : List (Act Line Name)) (n : Name) (own : Line → Option Line) (G : Finset Line) :
    let v : View Line := ⟨own, fun i j => (n, i, j) ∈ (run true acts).sent, G⟩
    (∀ i, (v.Opened i ∧ v.Shown i) ∨ v.ByMachine i) → (∀ j, j ∉ G → v.Stored j) → ∀ j, v.Shown j → j ∈ G :=
  fun reports taken j hj => View.shown_mem _ (fun i a b => oneString acts n i a b) reports taken j hj

/-- The premises of `cleared` are met with a string that shows: three lines, right links, line 2 corrupt. -/
theorem met : ∃ acts : List (Act (Fin 3) Unit),
    let v : View (Fin 3) := ⟨some, fun i j => ((), i, j) ∈ (run true acts).sent, {2}⟩
    (∀ i, (v.Opened i ∧ v.Shown i) ∨ v.ByMachine i) ∧ (∀ j, j ∉ v.G → v.Stored j) ∧ v.Shown 2 := by
  refine ⟨[.start (), .send 0 0, .send 1 1, .send 2 2], ?_⟩
  have : (run true [.start (), .send 0 0, .send 1 1, .send 2 2] : Record (Fin 3) Unit).sent = [((), 2, 2), ((), 1, 1), ((), 0, 0)] := by decide
  simp [View.Opened, View.Shown, View.ByMachine, View.Stored, this, Fin.forall_fin_succ]

/-- Without the test on names the same premises are met while the string of an honest line has shown. -/
theorem broken : ∃ acts : List (Act (Fin 3) Unit),
    let v : View (Fin 3) := ⟨some, fun i j => ((), i, j) ∈ (run false acts).sent, {2}⟩
    (∀ i, (v.Opened i ∧ v.Shown i) ∨ v.ByMachine i) ∧ (∀ j, j ∉ v.G → v.Stored j) ∧ v.Shown 0 := by
  refine ⟨[.start (), .send 2 0, .finish, .start (), .send 0 0, .send 1 1, .send 2 2], ?_⟩
  have : (run false [.start (), .send 2 0, .finish, .start (), .send 0 0, .send 1 1, .send 2 2] : Record (Fin 3) Unit).sent =
      [((), 2, 2), ((), 1, 1), ((), 0, 0), ((), 2, 0)] := by decide
  simp [View.Opened, View.Shown, View.ByMachine, View.Stored, this, Fin.forall_fin_succ]

end SeedEngine.Deals
