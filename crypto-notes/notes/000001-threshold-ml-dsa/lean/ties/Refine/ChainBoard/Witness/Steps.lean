import Refine.ChainBoard.Spec.Runs
import Refine.ChainBoard.Spec.Form

/-! # A run of four parties in the specification -/

noncomputable section
namespace Refine.ChainBoard.Witness.Steps
open Spec Finset Classical
open Consensus.Receipts (Stage)

def four {α : Type} (z a b c d : α) : ℕ → α
  | 1 => a | 2 => b | 3 => c | 4 => d | _ => z

theorem four_far {α : Type} (z a b c d : α) (j : ℕ) : four z a b c d (j + 5) = z := rfl

theorem eq_four {α : Type} {f g : ℕ → α} :
    f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 ∧ f 3 = g 3 ∧ f 4 = g 4 ∧ ∀ j, f (j + 5) = g (j + 5) := by
  refine ⟨fun h => by simp [h], fun ⟨a, b, c, d, e, h⟩ => funext fun j => ?_⟩
  rcases j with _ | _ | _ | _ | _ | j
  exacts [a, b, c, d, e, h j]

theorem those_four {s : Session} (h : s.rules.n = 4) (p : Place → Prop) :
    s.those p = ({1, 2, 3, 4} : Finset ℕ).filter fun j => ∃ a ∈ s.posts j, p a := by
  unfold Session.those
  rw [h, show Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]

def keysRoot : Dig := fun _ => 1

/-- What the run asks of the rules. -/
structure Small (R : Rules) (root : Dig) (cover proof : Bytes) : Prop where
  n : R.n = 4
  f : R.f = 1
  t : R.t = 3
  keys : R.keys = 1
  plain : R.maxPart 1 = 0 ∧ R.maxPart 17 = 0
  part : 5 ≤ R.maxPart 2
  head : ∀ step, 100 ≤ R.maxHead step
  signs : ∀ e : Entry, (∀ x ∈ e.place, 1 ≤ x.2.2 ∧ x.2.2 ≤ 4) → R.Authentic e
  size : (R.tableSize root cover).isSome
  signed : R.TableSigned root proof
  other : root ≠ keysRoot
  keyed : R.KeysSigned root keysRoot proof

def sig : Bytes := List.replicate 3309 0
def named (t j : ℕ) : Post := ⟨t, 100, fun _ => .ofNat 256 j⟩
def posted (r t j : ℕ) : Entry := .post r j (named t j) sig
def all : Parties := {1, 2, 3, 4}
def bundle : ℕ × Dig := (9, fun _ => 9)

/-- The entries of the sixteen blocks after the one that opens the session. -/
def entries (root : Dig) (cover proof : Bytes) : ℕ → List Entry
  | 1 => [posted 1 1 1, posted 1 1 2, posted 1 1 3, posted 1 1 4]
  | 2 => [.heads 1 2 all ∅ sig, .heads 1 3 all ∅ sig, .heads 1 4 all ∅ sig]
  | 3 => [posted 2 2 1, posted 2 2 2, posted 2 2 3, posted 2 2 4]
  | 4 => [.heads 2 2 all {2, 3, 4} sig, .heads 2 3 all all sig, .heads 2 4 all all sig]
  | 6 => [.shows 2 1 9 bundle.2 sig]
  | 7 => [.bundles 2 2 {1} sig, .bundles 2 3 {1} sig, .bundles 2 4 {1} sig]
  | 13 => [.root root cover proof]
  | 14 => [posted 4 17 1, posted 4 17 2, posted 4 17 3, posted 4 17 4]
  | 15 => [.heads 4 2 all ∅ sig, .heads 4 3 all ∅ sig, .heads 4 4 all ∅ sig]
  | 16 => [.root keysRoot [] proof]
  | _ => []

/-- The places of posts of step t with these readers of heads, where party 1 has the given debts, show and readers. -/
def places (t : ℕ) (heads owed : Parties) (shown : Option (ℕ × Dig)) (bundles : Parties) : ℕ → Option Place :=
  four none (some ⟨named t 1, heads, owed, shown, bundles⟩) (some ⟨named t 2, heads, ∅, none, ∅⟩)
    (some ⟨named t 3, heads, ∅, none, ∅⟩) (some ⟨named t 4, heads, ∅, none, ∅⟩)

variable (R : Rules)

/-- K holds the round that opened when the table was named, and the roots. -/
def state (K : ℕ × Roots) (r : ℕ) (g : Stage) (since step : ℕ) (posts : ℕ → Option Place) (readers : Parties)
    (closed : Option (ℕ → Option Place)) : Session :=
  ⟨R, r, g, since, all, four 0 step step step step, posts, readers, K.1, K.2, closed⟩

def blank : ℕ × Roots := (0, {})
def tabled (root : Dig) (cover : Bytes) : ℕ × Roots :=
  (4, { table := some root, size := (R.tableSize root cover).getD 0 % 2 ^ 32 })
def keyed (root : Dig) (cover : Bytes) : ℕ × Roots := (4, { (tabled R root cover).2 with keys := some keysRoot })

/-- The rounds with posts: the round, its step, the step before it and the roots. -/
def Phase (root : Dig) (cover : Bytes) (r t l : ℕ) (K : ℕ × Roots) : Prop :=
  (r = 1 ∧ t = 1 ∧ l = 0 ∧ K = blank) ∨ (r = 2 ∧ t = 2 ∧ l = 1 ∧ K = blank) ∨
    (r = 4 ∧ t = 17 ∧ l = 2 ∧ K = tabled R root cover)

/-- The first m posts of round r are in. -/
def posting (K : ℕ × Roots) (r t l since m : ℕ) : Session :=
  { state R K r .posts since 0 (fun j => if 1 ≤ j ∧ j ≤ m then some { post := named t j } else none) ∅ none with
    steps := fun j => if 1 ≤ j ∧ j ≤ m then t else if 1 ≤ j ∧ j ≤ 4 then l else 0 }

/-- The sessions after the heights 10 to 26, with windows of two heights. -/
def states (root : Dig) (cover : Bytes) : ℕ → Session
  | 0 => Session.start R 10
  | 1 => state R blank 1 .heads 11 1 (places 1 ∅ ∅ none ∅) ∅ none
  | 2 => state R blank 2 .posts 12 1 (fun _ => none) ∅ (some (places 1 {4, 3, 2} ∅ none ∅))
  | 3 => state R blank 2 .heads 13 2 (places 2 ∅ ∅ none ∅) ∅ none
  | 4 => state R blank 2 .heads 13 2 (places 2 {4, 3, 2} {2} none ∅) {4, 3, 2} none
  | 5 => state R blank 2 .shows 15 2 (places 2 {4, 3, 2} {2} none ∅) ∅ none
  | 6 => state R blank 2 .bundles 16 2 (places 2 {4, 3, 2} {2} (some bundle) ∅) ∅ none
  | 7 => state R blank 3 .posts 17 2 (fun _ => none) ∅ (some (places 2 {4, 3, 2} {2} (some bundle) {4, 3, 2}))
  | 13 => state R (tabled R root cover) 4 .posts 23 2 (fun _ => none) ∅ none
  | 14 => state R (tabled R root cover) 4 .heads 24 17 (places 17 ∅ ∅ none ∅) ∅ none
  | 15 => state R (tabled R root cover) 5 .posts 25 17 (fun _ => none) ∅ (some (places 17 {4, 3, 2} ∅ none ∅))
  | 16 => state R (keyed R root cover) 6 .posts 26 17 (fun _ => none) ∅ none
  | _ => state R blank 3 .posts 17 2 (fun _ => none) ∅ none

variable {R} {root : Dig} {cover proof : Bytes} {K : ℕ × Roots}

theorem takes {s s' : Session} {h : ℕ} {e : Entry} {l : List Entry} (hR : Small R root cover proof) (hs : s.rules = R)
    (ha : s.Admits e)
    (hp : s.put h e = some s') : (e :: l).foldlM (fun s e => Session.apply s h e) s =
      l.foldlM (fun s e => Session.apply s h e) s' := by
  have : s.rules.Authentic e := hs ▸ hR.signs e fun x hx => ⟨(ha.1 x hx).2.2.1, hR.n ▸ hs ▸ (ha.1 x hx).2.2.2.1⟩
  rw [List.foldlM_cons, Session.apply, if_pos ⟨ha, this⟩, hp]; rfl

theorem post_step (hR : Small R root cover proof) {r t p σ h m : ℕ} (hr : Phase R root cover r t p K) (hm : m < 4)
    {l : List Entry} : (posted r t (m + 1) :: l).foldlM (fun s e => Session.apply s h e) (posting R K r t p σ m) =
      l.foldlM (fun s e => Session.apply s h e) (posting R K r t p σ (m + 1)) := by
  have := hR.head t
  refine takes hR rfl ?_ ?_
  · have : m + 1 ∈ all := by unfold all; interval_cases m <;> simp
    rcases hr with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp_all [Session.Admits, posted, posting, state, Entry.place, Session.Listed, Session.Done, Session.Follows, named,
        hR.n, hR.keys, blank, tabled]
  · simp only [posted, Session.put, posting, state, Option.some.injEq, Session.mk.injEq, true_and, and_true]
    constructor <;> funext j <;> by_cases c : j = m + 1
    any_goals (subst c; simp [named])
    all_goals (rw [Function.update_of_ne c]; have : j ≤ m + 1 ↔ j ≤ m := by omega
               simp only [this])

theorem posts_block (hR : Small R root cover proof) {r t p σ h : ℕ} (hr : Phase R root cover r t p K) :
    ([posted r t 1, posted r t 2, posted r t 3, posted r t 4].foldlM (fun s e => Session.apply s h e)
      (posting R K r t p σ 0)).map (·.advance 2 h) = some (state R K r .heads h t (places t ∅ ∅ none ∅) ∅ none) := by
  rw [post_step hR hr (m := 0) (by omega), post_step hR hr (m := 1) (by omega), post_step hR hr (m := 2) (by omega),
    post_step hR hr (m := 3) (by omega)]
  have e : posting R K r t p σ 4 = state R K r .posts σ t (places t ∅ ∅ none ∅) ∅ none := by
    simp [posting, state, eq_four, places, four]
  have s : (state R K r .posts σ t (places t ∅ ∅ none ∅) ∅ none).senders = all := by
    rw [Session.senders, those_four hR.n]
    simp [state, places, four, filter_insert, filter_singleton, all]
  simp only [List.foldlM_nil, e, Option.pure_def, Option.map_some, Session.advance]
  rw [if_pos]
  · rfl
  · show Session.Held _ _ ∧ _
    rw [s]
    exact ⟨by show R.t ≤ _; rw [hR.t]; decide, .inr rfl⟩

theorem those_places (hR : Small R root cover proof) (r t g σ m H O x B ρ c) (p : Place → Prop) :
    (state R K r g σ m (places t H O x B) ρ c).those p = all.filter fun j =>
      p (if j = 1 then ⟨named t 1, H, O, x, B⟩ else ⟨named t j, H, ∅, none, ∅⟩) := by
  rw [those_four hR.n]
  refine filter_congr fun j hj => ?_
  simp only [mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl <;> simp [state, places, four]

theorem those_all (hR : Small R root cover proof) {r t g σ m H O x B ρ c} {p : Place → Prop}
    (h1 : p ⟨named t 1, H, O, x, B⟩) (h : ∀ j, p ⟨named t j, H, ∅, none, ∅⟩) :
    (state R K r g σ m (places t H O x B) ρ c).those p = all := by
  rw [those_places hR]
  ext j
  simp only [mem_filter, and_iff_left_iff_imp]
  intro _
  split
  exacts [h1, h j]

theorem those_none (hR : Small R root cover proof) {r t g σ m H O x B ρ c} {p : Place → Prop}
    (h1 : ¬ p ⟨named t 1, H, O, x, B⟩) (h : ∀ j, ¬ p ⟨named t j, H, ∅, none, ∅⟩) :
    (state R K r g σ m (places t H O x B) ρ c).those p = ∅ := by
  rw [those_places hR]
  ext j
  simp only [mem_filter, notMem_empty, iff_false, not_and]
  intro _
  split
  exacts [h1, h j]

theorem senders_places (hR : Small R root cover proof) (r t g σ m H O x B ρ c) :
    (state R K r g σ m (places t H O x B) ρ c).senders = all := by
  rw [Session.senders, those_places hR]; simp

theorem bound_places (hR : Small R root cover proof) {t} (ht : t = 1 ∨ t = 2 ∨ t = 17) (r g σ m H O x B ρ c) :
    (state R K r g σ m (places t H O x B) ρ c).bound = if t = 2 then all else ∅ := by
  have (j : ℕ) : (if j = 1 then (⟨named t 1, H, O, x, B⟩ : Place) else ⟨named t j, H, ∅, none, ∅⟩).post.step = t := by
    split <;> rfl
  rw [Session.bound, those_places hR]
  show (if R.f < _ then _ else _) = _
  rcases ht with rfl | rfl | rfl <;> simp [this, BoundStep, hR.f, all]

theorem shown_places (hR : Small R root cover proof) (r t g σ m H O x B ρ c) :
    (state R K r g σ m (places t H O x B) ρ c).shown = if x.isSome then {1} else ∅ := by
  rw [Session.shown, those_places hR]
  cases x <;> simp [all, filter_insert, filter_singleton]

theorem heads_step (hR : Small R root cover proof) {r t p σ h j : ℕ} (hr : Phase R root cover r t p K)
    {H O P ρ O' : Parties} (hj : j ∈ all) (hρ : j ∉ ρ) (hP : P ⊆ if t = 2 then all else ∅)
    (h234 : t = 2 → {2, 3, 4} ⊆ P) (hO : O' = if t = 2 ∧ 1 ∉ P then insert j O else O) {l : List Entry} :
    (Entry.heads r j all P sig :: l).foldlM (fun s e => Session.apply s h e)
        (state R K r .heads σ t (places t H O none ∅) ρ none) =
      l.foldlM (fun s e => Session.apply s h e)
        (state R K r .heads σ t (places t (insert j H) O' none ∅) (insert j ρ) none) := by
  have ht : t = 1 ∨ t = 2 ∨ t = 17 := by rcases hr with h | h | h <;> simp [h.2.1]
  refine takes hR rfl ⟨?_, ?_, hρ, ?_, ?_⟩ ?_
  · have : 1 ≤ j ∧ j ≤ 4 := by simp [all] at hj; omega
    simp [Entry.place, state, Session.Listed, hR.n, hj, this]
  · rcases hr with h | h | h <;> simp [Session.Done, state, h.2.2.2, blank, tabled, hR.keys]
  · rw [senders_places hR]
  · rw [bound_places hR ht]
    refine subset_inter (hP.trans ?_) hP
    split <;> simp
  · simp only [Session.put, bound_places hR ht]
    rcases ht with rfl | rfl | rfl
    · simp [state, eq_four, places, four, all, hO]
    · have := h234 rfl
      simp only [insert_subset_iff, singleton_subset_iff] at this
      simp [state, eq_four, places, four, all, hO, this]
    · simp [state, eq_four, places, four, all, hO]

theorem bundles_step (hR : Small R root cover proof) {σ h j : ℕ} {H O B ρ : Parties} (hj : j ∈ all) (hρ : j ∉ ρ)
    {l : List Entry} : (Entry.bundles 2 j {1} sig :: l).foldlM (fun s e => Session.apply s h e)
        (state R blank 2 .bundles σ 2 (places 2 H O (some bundle) B) ρ none) =
      l.foldlM (fun s e => Session.apply s h e)
        (state R blank 2 .bundles σ 2 (places 2 H O (some bundle) (insert j B)) (insert j ρ) none) := by
  refine takes hR rfl ⟨?_, by simp [Session.Done, state, blank], hρ, ?_⟩ ?_
  · have : 1 ≤ j ∧ j ≤ 4 := by simp [all] at hj; omega
    simp [Entry.place, state, Session.Listed, hR.n, hj, this]
  · rw [shown_places hR]; simp
  · simp [Session.put, state, eq_four, places, four]

theorem among_all (r H O x B) : among (places r H O x B) all = places r H O x B := by
  simp [eq_four, among, places, four, all]

theorem standing_places (hR : Small R root cover proof) (r t g σ m O x B ρ c) (hO : #O ≤ 1) :
    (state R K r g σ m (places t {4, 3, 2} O x B) ρ c).standing = state R K r g σ m (places t {4, 3, 2} O x B) ρ c := by
  have : ((state R K r g σ m (places t {4, 3, 2} O x B) ρ c).those fun a =>
      (state R K r g σ m (places t {4, 3, 2} O x B) ρ c).Held a.heads ∧ #a.owed ≤ R.f) = all := by
    refine those_all hR ?_ fun j => ?_ <;> simp [Session.Held, state, hR.t, hR.f, hO]
  unfold Session.standing
  rw [show (state R K r g σ m (places t {4, 3, 2} O x B) ρ c).rules.f = R.f from rfl, this]
  simp [state, among_all]

theorem close_places (hR : Small R root cover proof) {r} (hr : r < 9) (t g σ m H O x B ρ c h)
    (hO : O = ∅ ∨ 3 ≤ #B) : (state R K r g σ m (places t H O x B) ρ c).close h =
      state R K (r + 1) .posts h m (fun _ => none) ∅ (some (places t H O x B)) := by
  have : ((state R K r g σ m (places t H O x B) ρ c).those fun a =>
      a.owed = ∅ ∨ (state R K r g σ m (places t H O x B) ρ c).Held a.bundles) = all := by
    refine those_all hR ?_ fun j => ?_ <;> simp [Session.Held, state, hR.t, hO]
  unfold Session.close
  rw [this]
  have e : succ r = r + 1 := by unfold succ; omega
  simp only [state, among_all, Session.next, e, Session.mk.injEq, true_and, and_true]
  exact ite_self _

/-- Three receipts close a round with no parts. -/
theorem plain_block (hR : Small R root cover proof) {r t p σ h : ℕ} (hr : Phase R root cover r t p K) (ht : t ≠ 2) :
    ([Entry.heads r 2 all ∅ sig, .heads r 3 all ∅ sig, .heads r 4 all ∅ sig].foldlM (fun s e => Session.apply s h e)
      (state R K r .heads σ t (places t ∅ ∅ none ∅) ∅ none)).map (·.advance 2 h) =
      some (state R K (r + 1) .posts h t (fun _ => none) ∅ (some (places t {4, 3, 2} ∅ none ∅))) := by
  have z : R.maxPart t = 0 := by rcases hr with h | h | h <;> simp_all [hR.plain]
  have l : r < 9 := by rcases hr with h | h | h <;> omega
  rw [heads_step hR hr (O' := ∅), heads_step hR hr (O' := ∅), heads_step hR hr (O' := ∅)]
  any_goals simp [all, ht]
  unfold Session.advance
  rw [if_pos]
  · show (if _ then _ else _) = _
    rw [standing_places hR _ _ _ _ _ _ _ _ _ _ (by simp), if_pos, close_places hR l _ _ _ _ _ _ _ _ _ _ _ (.inl rfl)]
    rw [Session.owing, those_places hR]
    simp [all]
  · refine .inr (.inr ⟨?_, ?_⟩)
    · rw [Session.parted, those_none hR] <;> simp [state, named, z]
    · rw [those_places hR]
      simp [all, Session.Held, state, hR.t]

/-- With no post, the stage of posts goes on. -/
theorem waits (hR : Small R root cover proof) (r σ m c h) :
    (state R K r .posts σ m (fun _ => none) ∅ c).advance 2 h = state R K r .posts σ m (fun _ => none) ∅ c := by
  unfold Session.advance
  rw [if_neg]
  rintro ⟨h, -⟩
  rw [Session.senders, those_four hR.n] at h
  simp [Session.Held, state, hR.t] at h

theorem first : Phase R root cover 1 1 0 blank := .inl ⟨rfl, rfl, rfl, rfl⟩
theorem second : Phase R root cover 2 2 1 blank := .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
theorem fourth : Phase R root cover 4 17 2 (tabled R root cover) := .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)

theorem start_posting (hR : Small R root cover proof) :
    { Session.start R 10 with closed := none } = posting R blank 1 1 0 10 0 := by
  simp [Session.start, posting, state, hR.n, eq_four, all, blank]
  decide

/-- Each of the sixteen blocks passes, and gives the next of the listed sessions. -/
theorem passes (hR : Small R root cover proof) : ∀ k < 16,
    (states R root cover k).block 2 (10 + k + 1) (entries root cover proof (k + 1)) = some (states R root cover (k + 1)) := by
  intro k hk
  unfold Session.block
  have idle : ∀ h, Option.map (·.advance 2 h) (some (state R blank 3 .posts 17 2 (fun _ => none) ∅ none)) =
      some (state R blank 3 .posts 17 2 (fun _ => none) ∅ none) := fun h => congrArg some (waits hR ..)
  interval_cases k <;> simp only [states, entries, Nat.reduceAdd, zero_add]
  · rw [start_posting hR, posts_block hR first]
  · exact plain_block hR first (by omega)
  · rw [← posts_block hR (σ := 12) second]
    congr 2
    simp [posting, state, eq_four, four]
  · change Option.map _ (List.foldlM _ (state R blank 2 .heads 13 2 (places 2 ∅ ∅ none ∅) ∅ none) _) = _
    rw [heads_step hR second (O' := {2}), heads_step hR second (O' := {2}), heads_step hR second (O' := {2})]
    any_goals simp [all]
    unfold Session.advance
    rw [if_neg]
    have := hR.part
    rintro (h | h | ⟨h, -⟩)
    · simp [state] at h
    · rw [senders_places hR] at h
      simp [all, state, insert_subset_iff] at h
    · rw [Session.parted, those_all hR (by show 0 < R.maxPart 2; omega) fun j => by show 0 < R.maxPart 2; omega] at h
      simp [all, state, hR.f] at h
  · change Option.map _ (List.foldlM _ (state R blank 2 .heads 13 2 (places 2 {4, 3, 2} {2} none ∅) {4, 3, 2} none) _) = _
    simp only [List.foldlM_nil, Option.pure_def, Option.map_some, Option.some.injEq]
    unfold Session.advance
    rw [if_pos (.inl (by simp [state]))]
    show (if _ then _ else _) = _
    rw [standing_places hR _ _ _ _ _ _ _ _ _ _ (by simp), if_neg]
    · rfl
    · rw [Session.owing, those_places hR]
      simp [all]
  · change Option.map _ (List.foldlM _ (state R blank 2 .shows 15 2 (places 2 {4, 3, 2} {2} none ∅) ∅ none) _) = _
    have := hR.part
    rw [takes (s' := state R blank 2 .shows 15 2 (places 2 {4, 3, 2} {2} (some bundle) ∅) ∅ none) hR rfl]
    · simp only [List.foldlM_nil, Option.pure_def, Option.map_some, Option.some.injEq]
      unfold Session.advance
      rw [if_pos]
      · show (if _ then _ else _) = _
        rw [shown_places hR, if_neg (by simp)]
        rfl
      · refine .inr ?_
        rw [those_places hR]
        simp [all]
    · simp [Session.Admits, Entry.place, state, Session.Listed, Session.Done, hR.n, all, places, four, named, blank]
      omega
    · simp [Session.put, state, eq_four, places, four, bundle]
  · change Option.map _ (List.foldlM _ (state R blank 2 .bundles 16 2 (places 2 {4, 3, 2} {2} (some bundle) ∅) ∅ none) _) = _
    rw [bundles_step hR, bundles_step hR, bundles_step hR]
    any_goals simp [all]
    unfold Session.advance
    rw [if_pos]
    · exact close_places hR (by omega) _ _ _ _ _ _ _ _ _ _ _ (.inr (by simp))
    · refine .inr (.inr ?_)
      rw [those_places hR]
      simp [all, Session.Held, state, hR.t]
  any_goals exact idle _
  · change Option.map _ (List.foldlM _ (state R blank 3 .posts 17 2 (fun _ => none) ∅ none) _) = _
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hR.size
    rw [takes (s' := states R root cover 13) hR rfl]
    · exact congrArg some (waits hR ..)
    · simp [Session.Admits, Entry.place, state, Session.Done, blank]
    · simp [Session.put, Session.name, state, states, hz, hR.signed, Session.next, succ, blank, tabled]
  · rw [← posts_block hR (σ := 23) fourth]
    congr 2
    simp [posting, state, eq_four, four]
  · exact plain_block hR fourth (by omega)
  · change Option.map _ (List.foldlM _ (state R (tabled R root cover) 5 .posts 25 17 (fun _ => none) ∅ none) _) = _
    rw [takes (s' := states R root cover 16) hR rfl]
    · exact congrArg some (waits hR ..)
    · simp [Session.Admits, Entry.place, state, Session.Done, tabled, hR.keys, hR.other]
    · simp [Session.put, Session.name, state, states, hR.keyed, Session.next, succ, tabled, keyed]

theorem refuses {s : Session} {w h : ℕ} {e : Entry} {l : List Entry}
    (ha : ¬ (Session.Admits { s with closed := none } e ∧ s.rules.Authentic e)) : s.block w h (e :: l) = none := by
  unfold Session.block
  rw [List.foldlM_cons, Session.apply, if_neg ha]; rfl

theorem twice (hR : Small R root cover proof) :
    (states R root cover 0).block 2 11 [posted 1 1 1, posted 1 1 1] = none := by
  unfold Session.block
  rw [states, start_posting hR, post_step hR first (m := 0) (by omega), List.foldlM_cons, Session.apply, if_neg]
  · rfl
  · simp [Session.Admits, posted, posting, state]

theorem unposted (hR : Small R root cover proof) :
    (states R root cover 1).block 2 12 [.heads 1 2 {1, 2, 3, 4, 5} ∅ sig] = none := by
  refine refuses fun h => ?_
  have := h.1.2.2.2.1
  change _ ⊆ (state R blank 1 .heads 11 1 (places 1 ∅ ∅ none ∅) ∅ none).senders at this
  rw [senders_places hR] at this
  exact absurd this (by decide)

theorem unshown (hR : Small R root cover proof) : (states R root cover 6).block 2 17 [.bundles 2 2 {2} sig] = none := by
  refine refuses fun h => ?_
  have := h.1.2.2.2
  change _ ⊆ (state R blank 2 .bundles 16 2 (places 2 {4, 3, 2} {2} (some bundle) ∅) ∅ none).shown at this
  rw [shown_places hR] at this
  simp at this

theorem done : (states R root cover 16).Done := .inl rfl

theorem late : (states R root cover 16).block 2 27 [posted 6 17 1] = none := refuses fun h => h.1.2.1 (.inl rfl)

theorem truthful : Truthful 16 (entries root cover proof) (states R root cover) {2, 3, 4}
    ⟨fun j _ => j ≠ 1, fun j _ _ => j ≠ 1⟩ := by
  intro k hk e he
  interval_cases k <;> simp only [entries, Nat.reduceAdd, zero_add, List.mem_cons, List.not_mem_nil, or_false] at he
  all_goals (rcases he with rfl | rfl | rfl | rfl) <;> simp [posted]

theorem timely (hR : Small R root cover proof) :
    Timely 2 10 16 (entries root cover proof) (states R root cover) {2, 3, 4} (· ∈ [1, 2, 4]) := by
  intro k hk h0 hl
  refine ⟨fun e he => ?_, fun hs j hj _ => ?_⟩
  · interval_cases k <;> simp only [entries, Nat.reduceAdd, zero_add, List.mem_cons, List.not_mem_nil, or_false] at he
    all_goals (rcases he with rfl | rfl | rfl | rfl) <;>
      simp [posted, states, senders_places hR, bound_places hR, shown_places hR, all]
  · interval_cases k <;> simp [states, state, Session.start] at hs hl
    refine ⟨4, by simp, ?_⟩
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [entries, Entry.place, states, state]

theorem roots_late : ∀ k < 16, (∃ e ∈ entries root cover proof (k + 1), e.place = none) →
    12 ≤ k ∧ 3 ≤ (states R root cover k).round := by
  intro k hk h
  interval_cases k <;> simp [entries, posted, Entry.place, states, state] at h ⊢

theorem first_unbound (hR : Small R root cover proof) : ∀ k ≤ 16, (states R root cover k).round = 1 →
    (states R root cover k).bound = ∅ := by
  intro k hk h
  interval_cases k <;> simp [states, state, Session.start] at h
  · simp [states, Session.bound, Session.those, Session.start]
  · simp [states, bound_places hR]

theorem capped (hc : cover.length ≤ 593) (hp : proof.length ≤ 285317) (k : ℕ) :
    (entries root cover proof k).length ≤ 4 ∧ ∀ e ∈ entries root cover proof k, e.Capped := by
  have : sig.length = 3309 := List.length_replicate
  unfold entries
  split <;> simp [posted, Entry.Capped, Entry.sig, this, hc, hp]

end Refine.ChainBoard.Witness.Steps
