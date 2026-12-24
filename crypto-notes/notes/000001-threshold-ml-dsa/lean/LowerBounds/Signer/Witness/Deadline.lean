import LowerBounds.Signer.Proof.Deadline
/-! # Witnesses for the bound on deadlines

A toy signer has one committee for each epoch of `L` heights, whose members vote at each tick. Each member passes its
share of the key to its successor, and signs once it holds a share and has read a part from another member, sent by
message or as a record. The toy meets the premises. Under the attack the key reaches every committee and nobody signs.
The controls escape by epochs that outlast a bound on delays, leavers who stay until they hold the signature, committees
that nobody leaves, parts that leaders carry in their proposals, a link that parts share with votes, or votes that wait
for the signer. A last toy sends its parts to later members, which the wide form of the attack alone blocks. -/
noncomputable section
namespace LowerBounds.Signer.Deadline.Witness
open Classical Function Proof

variable {M : Type}

/-- A vote, a share of the key for a successor, or a part of the signature of an epoch. -/
inductive Item where
  | vote
  | share
  | part (e : ℕ)

/-- Whether parts go to the chain, whether they ride in proposals, and who may send its part at each tick. -/
structure Mode (M : Type) where
  (onChain carried : Bool)
  may : ℕ → M → Prop

/-- Each member sends its part at each tick, apart from proposals. -/
def apart (onChain : Bool) : Mode M := ⟨onChain, false, fun _ _ => True⟩

/-- Party `(e, i)` holds place `i` in epoch `e`. A state says whether the party holds a share and whether it holds the
signature. The height counts the ticks with a vote. -/
abbrev toy (M : Type) (L : ℕ) (c : Mode M) (runs : ℕ × M → Prop × Prop → ℕ → Prop) : Design (ℕ × M) where
  State := Prop × Prop
  Item := Item
  height chain := {s | ∃ p, .vote ∈ chain s p}.ncard
  runs := runs
  step p st t mail chain :=
    let share := st.1 ∨ ∃ s o, .share ∈ mail s o
    ((share, st.2 ∨ share ∧ ∃ s o, o ≠ p ∧ o.1 = p.1 ∧ .part p.1 ∈ (if c.onChain then chain else mail) s o), fun d =>
      (if d = none ∧ L * p.1 ≤ t then [.vote] else []) ++
        (if share ∧ d = some (p.1 + 1, p.2) ∧ L * (p.1 + 1) ≤ t then [.share] else []) ++
        if share ∧ L * p.1 ≤ t ∧ c.may t p.2 ∧ (if c.onChain then d = none else ∃ i, d = some (p.1, i)) then [.part p.1]
        else [])
  prompt
    | .part _ => c.carried
    | _ => true
  signed st := st.2

/-- The first committee holds the key. -/
def start (p : ℕ × M) : Prop × Prop := (p.1 = 0, False)

/-- One block at each tick, and a term that ends one height after the next committee is named. -/
def terms [Fintype M] (L : ℕ) (hL : 0 < L) (committee : ℕ → Finset ℕ) : Terms (ℕ × M) where
  height := id
  rises := monotone_id
  passes h := ⟨h, le_rfl⟩
  committee e := committee e ×ˢ Finset.univ
  named e := L * e
  inTurn _ _ h := Nat.mul_lt_mul_of_pos_left h hL
  stop e := L * (e + 1) + 1

variable (S : Schedule (ℕ × M)) (L : ℕ) (c : Mode M) (r : ℕ × M → Prop × Prop → ℕ → Prop)

/-- `p` holds a share before tick `t`. -/
def Has (t : ℕ) (p : ℕ × M) : Prop := ((run (toy M L c r) S start t).state p).1
/-- `p` holds the signature of its epoch before tick `t`. -/
def Done (t : ℕ) (p : ℕ × M) : Prop := ((run (toy M L c r) S start t).state p).2

variable {S L c r} {s t : ℕ} {p : ℕ × M} {d : Option (ℕ × M)}

theorem has_succ : Has S L c r (t + 1) p ↔ Has S L c r t p ∨ Runs (toy M L c r) S start p t ∧
    ∃ s o, Arrived (toy M L c r) S start t s o (some p) .share := by
  by_cases h : Runs (toy M L c r) S start p t <;> simp only [Runs, heightAt] at h <;> 
    simp only [Has, Runs, heightAt, Arrived, run, act, h] <;> simp

theorem done_succ : Done S L c r (t + 1) p ↔ Done S L c r t p ∨ Runs (toy M L c r) S start p t ∧
    Has S L c r (t + 1) p ∧ ∃ s o, o ≠ p ∧ o.1 = p.1 ∧
      Arrived (toy M L c r) S start t s o (if c.onChain then none else some p) (.part p.1) := by
  by_cases h : Runs (toy M L c r) S start p t <;> simp only [Runs, heightAt] at h <;> cases hc : c.onChain <;>
    simp only [Done, Has, Runs, heightAt, Arrived, run, act, h, hc] <;> simp

theorem sends_key : Sends (toy M L c r) S start s p d .share ↔ Runs (toy M L c r) S start p s ∧
    Has S L c r (s + 1) p ∧ d = some (p.1 + 1, p.2) ∧ L * (p.1 + 1) ≤ s := by
  by_cases h : Runs (toy M L c r) S start p s <;> simp only [Runs, heightAt] at h <;>
    simp only [Sends, Has, Runs, heightAt, run, act, h] <;> simp

theorem sends_part {e : ℕ} : Sends (toy M L c r) S start s p d (.part e) ↔ Runs (toy M L c r) S start p s ∧
    Has S L c r (s + 1) p ∧ L * p.1 ≤ s ∧ c.may s p.2 ∧
      (if c.onChain then d = none else ∃ i, d = some (p.1, i)) ∧ e = p.1 := by
  by_cases h : Runs (toy M L c r) S start p s <;> simp only [Runs, heightAt] at h <;>
    simp only [Sends, Has, Runs, heightAt, run, act, h] <;>
    simp [and_assoc]

theorem sends_vote : Sends (toy M L c r) S start s p d .vote ↔ Runs (toy M L c r) S start p s ∧ d = none ∧ L * p.1 ≤ s := by
  by_cases h : Runs (toy M L c r) S start p s <;> simp only [Runs, heightAt] at h <;>
    simp only [Sends, Runs, heightAt, act, h] <;> simp

theorem ncard_lt {A : Set ℕ} {t : ℕ} (h : ∀ s, s ∈ A ↔ s < t) : A.ncard = t := by
  rw [show A = ↑(Finset.range t) from Set.ext fun s => by simp [h], Set.ncard_coe_finset, Finset.card_range]

/-- One block at each tick, under every schedule. -/
theorem height_eq [Nonempty M] (hL : 0 < L) (hr : ∀ p st t, t < L * (p.1 + 1) + 1 → r p st t) (t : ℕ) :
    heightAt (toy M L c r) S start t = t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    refine ncard_lt fun s => ⟨fun ⟨p, hp⟩ => (arrived_iff.1 hp).2.1, fun hs => ⟨(s / L, Classical.arbitrary M),
      arrived_iff.2 ⟨sends_vote.2 ⟨?_, rfl, Nat.mul_div_le s L⟩, hs, .inl rfl⟩⟩⟩
    rw [Runs, ih s hs]
    exact hr _ _ _ (Nat.lt_succ_of_lt (Nat.lt_mul_div_succ s hL))

theorem runs_of [Nonempty M] (hL : 0 < L) (hr : ∀ p st t, t < L * (p.1 + 1) + 1 → r p st t)
    (h : t < L * (p.1 + 1) + 1) : Runs (toy M L c r) S start p t := by
  rw [Runs, height_eq hL hr]; exact hr _ _ _ h

theorem has_mono (h : Has S L c r s p) (hs : s ≤ t) : Has S L c r t p := by
  induction hs with
  | refl => exact h
  | step _ ih => exact has_succ.2 (.inl ih)

/-- A signature of the toy needs a part from another member. -/
theorem needs {T : Terms (ℕ × M)} (hc : c.carried = false) (hT : ∀ q s, L * q.1 ≤ s → T.Named q s) (wide : Bool) (f : ℕ) :
    Needs T (toy M L c r) start wide f := by
  rintro S - t ⟨p, hp⟩
  change Done S L c r t p at hp
  induction t with
  | zero => exact hp.elim
  | succ t ih =>
    rcases done_succ.1 hp with h | ⟨hr, -, s, o, ho, he, ha⟩
    · obtain ⟨q, u, hu, h⟩ := ih h
      exact ⟨q, u, by omega, h⟩
    · exact ⟨p, t, by omega, hr, s, o, _, _, ha, by cases c.onChain <;> simp, ho, hc,
        .inl (hT p s (he ▸ (sends_part.1 (arrived_iff.1 ha).1).2.2.1))⟩

/-- The key moves on time under every schedule. -/
theorem key_moves (hL : 0 < L) (hr : ∀ p st t, t < L * (p.1 + 1) + 1 → r p st t) (e : ℕ) (i : M) :
    Has S L c r (L * e + 2) (e, i) := by
  have : Nonempty M := ⟨i⟩
  induction e with
  | zero => exact has_mono (s := 0) rfl (by omega)
  | succ e ih =>
    refine has_succ.2 (.inr ⟨runs_of hL hr (by simp only [Nat.mul_succ]; omega), L * (e + 1), (e, i),
      arrived_iff.2 ⟨sends_key.2 ⟨runs_of hL hr (by simp), has_mono ih (by simp only [Nat.mul_succ]; omega), rfl, le_rfl⟩,
        by omega, .inl rfl⟩⟩)

theorem sends (hL : 0 < L) (hr : ∀ p st t, t < L * (p.1 + 1) + 1 → r p st t) {e : ℕ} {i : M} (j : M)
    (hs : L * e + 1 ≤ s) (h : Runs (toy M L c r) S start (e, i) s) (hm : c.may s i) :
    Sends (toy M L c r) S start s (e, i) (if c.onChain then none else some (e, j)) (.part e) :=
  sends_part.2 ⟨h, has_mono (key_moves hL hr e i) (by omega), by simp only; omega, hm, by cases c.onChain <;> simp, rfl⟩

variable {b : Bool}

/-- A committee that keeps running signs in every fair run. -/
theorem signs_of_running [Fintype M] [Nontrivial M] (hL : 0 < L) (hr : ∀ p st t, t < L * (p.1 + 1) + 1 → r p st t)
    {f e : ℕ} (hf : f < Fintype.card M) (hS : Fair (toy M L (apart b) r) S start f)
    (h : ∀ i t, Runs (toy M L (apart b) r) S start (e, i) t) : ∃ t i, Done S L (apart b) r t (e, i) := by
  have : ∃ t s i j, i ≠ j ∧
      Arrived (toy M L (apart b) r) S start t s (e, i) (if b then none else some (e, j)) (.part e) := by
    cases b
    · obtain ⟨i, j, hij⟩ := exists_pair_ne M
      obtain ⟨t, ht⟩ := hS.1 _ _ _ _ (sends hL hr j le_rfl (h i _) trivial) fun t _ => ⟨h i t, h j t⟩
      exact ⟨t, _, i, j, hij, ht⟩
    · obtain ⟨t, s, ⟨e', i⟩, ht⟩ := hS.2 (.part e) ({e} ×ˢ Finset.univ) (by simpa using hf)
        fun ⟨e', i⟩ hp t => by
          obtain rfl : e = e' := by simpa [eq_comm] using hp
          exact ⟨max t (L * e + 1), le_max_left _ _, sends hL hr i (le_max_right _ _) (h i _) trivial⟩
      obtain rfl : e = e' := (sends_part.1 (arrived_iff.1 ht).1).2.2.2.2.2
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨t, s, i, j, hj.symm, ht⟩
  obtain ⟨t, s, i, j, hij, ht⟩ := this
  have h1 : L * e ≤ s := (sends_part.1 (arrived_iff.1 ht).1).2.2.1
  have h2 := (arrived_iff.1 ht).2.1
  exact ⟨t + 1, j, done_succ.2 (.inr ⟨h j t, has_mono (key_moves hL hr e j) (by omega), s, (e, i),
    fun e => hij (Prod.ext_iff.1 e).2, rfl, ht⟩)⟩

/-- A party stops when the term of its epoch ends. -/
def byHeight (L : ℕ) (p : ℕ × M) (_ : Prop × Prop) (h : ℕ) : Prop := h < L * (p.1 + 1) + 1

variable [Fintype M]

theorem by_height [Nonempty M] (hL : 0 < L) :
    Pairwise (Disjoint on (terms (M := M) L hL fun e => {e}).committee) ∧
    (toy M L c (byHeight L)).StopsByHeight (terms L hL fun e => {e}) ∧
    Unhindered (terms L hL fun e => {e}) (toy M L c (byHeight L)) start := by
  refine ⟨fun e e' h => Finset.disjoint_left.2 fun p hp hp' => h ?_, fun p st t h => not_lt.2 (h.2 p.1 (by simp [terms])),
    fun S t => height_eq hL (fun _ _ _ h => h) t⟩
  simp only [terms, Finset.mem_product, Finset.mem_singleton] at hp hp'
  exact hp.1.symm.trans hp'.1

/-- The toy meets the premises: committees share no party, leavers stop by height, votes wait for nothing, and a signature
needs a part. -/
theorem toy_premises [Nonempty M] (hL : 0 < L) (wide : Bool) (f : ℕ) :
    Pairwise (Disjoint on (terms (M := M) L hL fun e => {e}).committee) ∧
    (toy M L (apart b) (byHeight L)).StopsByHeight (terms L hL fun e => {e}) ∧
    Unhindered (terms L hL fun e => {e}) (toy M L (apart b) (byHeight L)) start ∧
    Needs (terms L hL fun e => {e}) (toy M L (apart b) (byHeight L)) start wide f :=
  ⟨(by_height (c := apart b) hL).1, (by_height hL).2.1, (by_height hL).2.2,
    needs rfl (fun q s h => ⟨q.1, by simp [terms], h⟩) wide f⟩

/-- Under the attack the run is fair, the key reaches every committee, and nobody signs. -/
theorem toy_blocked [Nonempty M] (hL : 0 < L) (wide : Bool) (f : ℕ) :
    let S := hold (terms (M := M) L hL fun e => {e}) wide
    Fair (toy M L (apart b) (byHeight L)) S start f ∧ (∀ e i, Has S L (apart b) (byHeight L) (L * e + 2) (e, i)) ∧
      ∀ t p, ¬ Done S L (apart b) (byHeight L) t p := by
  obtain ⟨h1, h2, h3, h4⟩ := toy_premises (M := M) (b := b) hL wide f
  have h := deadline _ (terms (M := M) L hL fun e => {e})
  obtain ⟨g1, -, -, g2, -⟩ := h.2 _ start f wide (h.1 h1) h2 h3
  exact ⟨g1, key_moves hL fun _ _ _ h => h, fun t p hp => g2 h4 t ⟨p, hp⟩⟩

omit [Fintype M] in
theorem done_of_part {e : ℕ} {i j : M} (hL : 0 < L) (hi : i ≠ j) (h1 : L * e + 1 ≤ s) (h2 : s < L * (e + 1))
    (hm : c.may s i) (ha : c.carried ∨ S s (e, i) (if c.onChain then none else some (e, j)) ≤ (L * (e + 1) : ℕ)) :
    Done S L c (byHeight L) (L * (e + 1) + 1) (e, j) := by
  have : Nonempty M := ⟨i⟩
  have hr : ∀ (p : ℕ × M) st t, t < L * (p.1 + 1) + 1 → byHeight L p st t := fun _ _ _ h => h
  exact done_succ.2 (.inr ⟨runs_of hL hr (Nat.lt_succ_self _), has_mono (key_moves hL hr e j) (by omega), s, (e, i),
    fun e => hi (Prod.ext_iff.1 e).2, rfl,
    arrived_iff.2 ⟨sends hL hr j h1 (runs_of hL hr (by simp only; omega)) hm, h2, ha⟩⟩)

omit [Fintype M] in
/-- Control: if delays are at most `Δ` ticks and an epoch is longer, each party of the same toy signs before it stops. -/
theorem control_long_epochs [Nontrivial M] {Δ : ℕ} (hS : ∀ s p d, S s p d ≤ (s + Δ : ℕ)) (h1 : 1 < L) (hΔ : Δ < L)
    (e : ℕ) (j : M) : Done S L (apart b) (byHeight L) (L * (e + 1) + 1) (e, j) := by
  obtain ⟨i, hi⟩ := exists_ne j
  refine done_of_part (by omega) hi le_rfl (by simp only [Nat.mul_succ]; omega) trivial (.inr ((hS _ _ _).trans ?_))
  exact_mod_cast (by simp only [Nat.mul_succ]; omega : L * e + 1 + Δ ≤ L * (e + 1))

/-- Links keep order: a prompt item does not pass what its author sent earlier to the same addressee. -/
def KeepsOrder {P : Type} (D : Design P) (S : Schedule P) (init : P → D.State) : Prop :=
  ∀ s s' p d m, s < s' → Sends D S init s' p d m → D.prompt m → S s p d ≤ (s' + 1 : ℕ)

/-- The network cannot part a prompt item from what its author sends to the same addressee in the same tick. -/
def OnePacket {P : Type} (D : Design P) (S : Schedule P) (init : P → D.State) : Prop :=
  ∀ s p d m, Sends D S init s p d m → D.prompt m → S s p d ≤ (s + 1 : ℕ)

/-- In the toy with records, a member sends its votes and its part on one link. The attack lets the votes of ticks 0 and
1 arrive and never the part of tick 0, so it parts the items of one tick and breaks the order of the link. -/
theorem hold_splits [Nonempty M] (hL : 0 < L) (wide : Bool) (i : M) :
    let D := toy M L (apart true) (byHeight L)
    let S := hold (terms (M := M) L hL fun e => {e}) wide
    Sends D S start 0 (0, i) none (.part 0) ∧ Arrived D S start 1 0 (0, i) none .vote ∧
      Arrived D S start 2 1 (0, i) none .vote ∧ (∀ t, ¬ Arrived D S start t 0 (0, i) none (.part 0)) ∧
      ¬ KeepsOrder D S start ∧ ¬ OnePacket D S start := by
  intro D S
  have hr : ∀ t ≤ 1, Runs D S start (0, i) t := fun t ht => runs_of hL (fun _ _ _ h => h) (by omega)
  have hv : ∀ t ≤ 1, Sends D S start t (0, i) none .vote := fun t ht => sends_vote.2 ⟨hr t ht, rfl, by simp⟩
  have hn : (terms (M := M) L hL fun e => {e}).Named (0, i) 0 := ⟨0, by simp [terms], by simp [terms]⟩
  have top : S 0 (0, i) none = ⊤ := by simp [S, hold, hn]
  refine ⟨sends_part.2 ⟨hr 0 (by omega), has_succ.2 (.inl rfl), by simp, trivial, by simp [apart], rfl⟩,
    arrived_iff.2 ⟨hv 0 (by omega), by omega, .inl rfl⟩, arrived_iff.2 ⟨hv 1 le_rfl, by omega, .inl rfl⟩,
    fun t h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases (arrived_iff.1 h).2.2 with h | h
    · simp [D, apart] at h
    · simp [top] at h
  · simpa [top] using h 0 1 _ _ _ Nat.one_pos (hv 1 le_rfl) rfl
  · simpa [top] using h 0 _ _ _ (hv 0 (by omega)) rfl

omit [Fintype M] in
/-- Control: if parts share a link with votes, and the link keeps order or hides the kind of an item, each party of the
same toy signs before it stops, in epochs of three heights or more. The timely schedule is of both kinds. -/
theorem control_shared_link [Nontrivial M] (h2 : 2 < L) :
    let D := toy M L (apart true) (byHeight L)
    (KeepsOrder D (fun s _ _ => (s + 1 : ℕ)) start ∧ OnePacket D (fun s _ _ => (s + 1 : ℕ)) start) ∧
      ∀ S, KeepsOrder D S start ∨ OnePacket D S start →
        ∀ e j, Done S L (apart true) (byHeight L) (L * (e + 1) + 1) (e, j) := by
  intro D
  refine ⟨⟨fun s s' _ _ _ h _ _ => Nat.cast_le.2 (by omega : s + 1 ≤ s' + 1), fun _ _ _ _ _ _ => le_rfl⟩,
    fun S hS e j => ?_⟩
  obtain ⟨i, hi⟩ := exists_ne j
  have hv : ∀ t, L * e ≤ t → t < L * (e + 1) → Sends D S start t (e, i) none .vote := fun t h1 h3 =>
    sends_vote.2 ⟨runs_of (by omega) (fun _ _ _ h => h) (by simp only; omega), rfl, h1⟩
  have h : S (L * e + 1) (e, i) none ≤ (L * e + 2 + 1 : ℕ) := by
    rcases hS with hS | hS
    · exact hS _ _ _ _ _ (by omega) (hv (L * e + 2) (by omega) (by simp only [Nat.mul_succ]; omega)) rfl
    · refine (hS _ _ _ _ (hv (L * e + 1) (by omega) (by simp only [Nat.mul_succ]; omega)) rfl).trans ?_
      exact_mod_cast (by omega : L * e + 1 + 1 ≤ L * e + 2 + 1)
  refine done_of_part (by omega) hi le_rfl (by simp only [Nat.mul_succ]; omega) trivial (.inr (h.trans ?_))
  exact_mod_cast (by simp only [Nat.mul_succ]; omega : L * e + 2 + 1 ≤ L * (e + 1))

/-- The leader of each tick carries its own part in its proposal. -/
def carried (lead : ℕ → M) : Mode M := ⟨true, true, fun t i => lead t = i⟩

/-- Control: if leaders carry their parts in their proposals, the other premises hold, and under every schedule a party
signs before it stops once another member has led in its epoch. -/
theorem control_carried [Nonempty M] (hL : 0 < L) (lead : ℕ → M) :
    (toy M L (carried lead) (byHeight L)).StopsByHeight (terms L hL fun e => {e}) ∧
    Unhindered (terms L hL fun e => {e}) (toy M L (carried lead) (byHeight L)) start ∧
    ∀ S e j s, L * e + 1 ≤ s → s < L * (e + 1) → lead s ≠ j →
      Done S L (carried lead) (byHeight L) (L * (e + 1) + 1) (e, j) :=
  ⟨(by_height hL).2.1, (by_height hL).2.2, fun _ _ _ _ h1 h2 h3 => done_of_part hL h3 h1 h2 rfl (.inl rfl)⟩

/-- A party stays beyond its term until it holds the signature. -/
def untilSigned (L : ℕ) (p : ℕ × M) (st : Prop × Prop) (h : ℕ) : Prop := h < L * (p.1 + 1) + 1 ∨ ¬ st.2

/-- Control: if leavers stay until they hold the signature, the other premises hold, and each committee signs in every
fair run. -/
theorem control_stay [Nontrivial M] (hL : 0 < L) (wide : Bool) {f : ℕ} (hf : f < Fintype.card M) :
    Unhindered (terms L hL fun e => {e}) (toy M L (apart b) (untilSigned L)) start ∧
    Needs (terms L hL fun e => {e}) (toy M L (apart b) (untilSigned L)) start wide f ∧
      ∀ S, Fair (toy M L (apart b) (untilSigned L)) S start f →
        ∀ e, ∃ t i, Done S L (apart b) (untilSigned L) t (e, i) := by
  refine ⟨fun S t => height_eq hL (fun _ _ _ h => .inl h) t, needs rfl (fun q s h => ⟨q.1, by simp [terms], h⟩) wide f,
    fun S hS e => by_contra fun hn => hn ?_⟩
  exact signs_of_running hL (fun _ _ _ h => .inl h) hf hS fun i t => .inr fun h => hn ⟨t, i, h⟩

/-- Control: if each party stays in all later committees, the other premises hold, and each epoch is signed in every fair
run. -/
theorem control_lasting [Nontrivial M] (hL : 0 < L) (wide : Bool) {f : ℕ} (hf : f < Fintype.card M) :
    (toy M L (apart b) fun _ _ _ => True).StopsByHeight (terms L hL fun e => Finset.range (e + 1)) ∧
    Unhindered (terms L hL fun e => Finset.range (e + 1)) (toy M L (apart b) fun _ _ _ => True) start ∧
    Needs (terms L hL fun e => Finset.range (e + 1)) (toy M L (apart b) fun _ _ _ => True) start wide f ∧
      ∀ S, Fair (toy M L (apart b) fun _ _ _ => True) S start f →
        ∀ e, ∃ t i, Done S L (apart b) (fun _ _ _ => True) t (e, i) := by
  refine ⟨fun p st t h _ => ?_, fun S t => height_eq hL (fun _ _ _ _ => trivial) t,
    needs rfl (fun q s h => ⟨q.1, by simp [terms], h⟩) wide f,
    fun S hS e => signs_of_running hL (fun _ _ _ _ => trivial) hf hS fun _ _ => trivial⟩
  have : L * (p.1 + t + 1) + 1 ≤ t := h.2 (p.1 + t) (by simp [terms])
  have := Nat.le_mul_of_pos_left (p.1 + t + 1) hL
  omega

/-- With committees of 25 and `f = 8`, epochs of 100 heights give no signature under the attack, while leavers who stay
sign in every fair run. -/
theorem at_25 (b wide : Bool) :
    (∀ t p, ¬ Done (hold (terms (M := Fin 25) 100 (by decide) fun e => {e}) wide) 100 (apart b) (byHeight 100) t p) ∧
      ∀ S, Fair (toy (Fin 25) 100 (apart b) (untilSigned 100)) S start 8 →
        ∀ e, ∃ t i, Done S 100 (apart b) (untilSigned 100) t (e, i) :=
  ⟨(toy_blocked (by decide) wide 8).2.2, (control_stay (by decide) wide (by simp)).2.2⟩

/-! ## Votes that wait -/

/-- One committee of two parties, whose term ends at height 1. -/
def pair : Terms Bool where
  height := id
  rises := monotone_id
  passes h := ⟨h, le_rfl⟩
  committee e := if e = 0 then Finset.univ else ∅
  named := id
  inTurn := strictMono_id
  stop _ := 1

/-- Each party sends its part (`false`) to the other, signs on the other's part, and votes (`true`) only then. -/
abbrev waiting : Design Bool where
  State := Prop
  Item := Bool
  height chain := if ∃ s p, true ∈ chain s p then 1 else 0
  runs _ _ h := h < 1
  step p st _ mail _ := (st ∨ ∃ s, false ∈ mail s (!p), fun d =>
    (if d = none ∧ st then [true] else []) ++ if d = some (!p) then [false] else [])
  prompt := id
  signed st := st

theorem waiting_succ {S : Schedule Bool} {t : ℕ} {p : Bool} : (run waiting S (fun _ => False) (t + 1)).state p ↔
    (run waiting S (fun _ => False) t).state p ∨ Runs waiting S (fun _ => False) p t ∧
      ∃ s, Arrived waiting S (fun _ => False) t s (!p) (some p) false := by
  by_cases h : Runs waiting S (fun _ => False) p t <;> simp only [Runs, heightAt] at h <;>
    simp only [Runs, heightAt, Arrived, run, act, h] <;> simp

/-- Control: if votes wait for the signer, the other premises hold, and a signature appears in every fair run. -/
theorem control_votes_wait (wide : Bool) (f : ℕ) : pair.AllLeave ∧ waiting.StopsByHeight pair ∧
    Needs pair waiting (fun _ => False) wide f ∧
    ∀ S, Fair waiting S (fun _ => False) f → ∃ t, Signed waiting S (fun _ => False) t := by
  refine ⟨fun e p hp => ⟨1, ⟨e, hp⟩, fun _ _ => le_rfl⟩, fun p st h hp => not_lt.2 (hp.2 0 (by simp [pair])), ?_,
    fun S hS => by_contra fun hn => ?_⟩
  · rintro S - t ⟨p, hp⟩
    induction t with
    | zero => exact hp.elim
    | succ t ih =>
      rcases waiting_succ.1 hp with h | ⟨hr, s, ha⟩
      · obtain ⟨q, u, hu, h⟩ := ih h
        exact ⟨q, u, by omega, h⟩
      · exact ⟨p, t, by omega, hr, s, _, _, _, ha, .inl rfl, by simp, rfl, .inl ⟨0, by simp [pair], Nat.zero_le _⟩⟩
  · have no : ∀ t p, ¬ (run waiting S (fun _ => False) t).state p := fun t p h => hn ⟨t, p, h⟩
    have runs : ∀ p t, Runs waiting S (fun _ => False) p t := fun p t => by
      have : ¬ ∃ s p, true ∈ arrived waiting S (run waiting S (fun _ => False) t) none t s p := fun ⟨s, q, h⟩ => by
        have h := (arrived_iff.1 h).1
        simp only [Sends, act] at h
        by_cases hr : waiting.runs q ((run waiting S (fun _ => False) s).state q)
          (waiting.height (arrived waiting S (run waiting S (fun _ => False) s) none s))
        · rw [if_pos hr] at h; dsimp only at h; rw [if_neg fun h' => no s q (And.right h')] at h; simp at h
        · rw [if_neg hr] at h; simp at h
      simp only [Runs, heightAt, if_neg this, Nat.one_pos]
    have hs : Sends waiting S (fun _ => False) 0 false (some true) false := by
      have := runs false 0
      simp only [Runs, heightAt] at this
      simp only [Sends, act, this]; simp
    obtain ⟨t, ht⟩ := hS.1 _ _ _ _ hs fun t _ => ⟨runs _ t, runs _ t⟩
    exact no (t + 1) true (waiting_succ.2 (.inr ⟨runs _ t, 0, ht⟩))

/-! ## Parts for later members -/

/-- Committee `e` is the party `e` alone, with a term from height `e` to height `e + 1`. -/
def singles : Terms ℕ where
  height := id
  rises := monotone_id
  passes h := ⟨h, le_rfl⟩
  committee e := {e}
  named := id
  inTurn := strictMono_id
  stop e := e + 1

/-- In its term a party votes (`true`) and sends its part (`false`) to all. Whoever reads another's part signs. -/
abbrev onward : Design ℕ where
  State := Prop
  Item := Bool
  height chain := {s | ∃ p, true ∈ chain s p}.ncard
  runs p _ h := h < p + 1
  step p st t mail _ := (st ∨ ∃ s o, o ≠ p ∧ false ∈ mail s o, fun d => if p ≤ t then [decide (d = none)] else [])
  prompt := id
  signed st := st

theorem onward_sends {S : Schedule ℕ} {s p : ℕ} {d : Option ℕ} {m : Bool} : Sends onward S (fun _ => False) s p d m ↔
    Runs onward S (fun _ => False) p s ∧ p ≤ s ∧ m = decide (d = none) := by
  by_cases h : Runs onward S (fun _ => False) p s <;> simp only [Runs, heightAt] at h <;>
    simp only [Sends, Runs, heightAt, act, h] <;> simp

theorem onward_succ {S : Schedule ℕ} {t p : ℕ} : (run onward S (fun _ => False) (t + 1)).state p ↔
    (run onward S (fun _ => False) t).state p ∨ Runs onward S (fun _ => False) p t ∧
      ∃ s o, o ≠ p ∧ Arrived onward S (fun _ => False) t s o (some p) false := by
  by_cases h : Runs onward S (fun _ => False) p t <;> simp only [Runs, heightAt] at h <;>
    simp only [Runs, heightAt, Arrived, run, act, h] <;> simp

theorem onward_height (S : Schedule ℕ) (t : ℕ) : heightAt onward S (fun _ => False) t = t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    refine ncard_lt fun s => ⟨fun ⟨p, hp⟩ => (arrived_iff.1 hp).2.1, fun hs => ⟨s,
      arrived_iff.2 ⟨onward_sends.2 ⟨?_, le_rfl, by simp⟩, hs, .inl rfl⟩⟩⟩
    rw [Runs, ih s hs]
    exact Nat.lt_succ_self s

/-- Parts that go to later members arrive in time under the narrow form of the attack, and the wide form blocks them. -/
theorem onward_forms : Signed onward (hold singles false) (fun _ => False) 2 ∧
    ∀ t, ¬ Signed onward (hold singles true) (fun _ => False) t := by
  constructor
  · refine ⟨5, onward_succ.2 (.inr ⟨by rw [Runs, onward_height]; norm_num, 0, 0, by norm_num, arrived_iff.2
      ⟨onward_sends.2 ⟨by rw [Runs, onward_height]; norm_num, le_rfl, by simp⟩, Nat.one_pos, .inr ?_⟩⟩)⟩
    rw [hold, if_neg (by simp)]
    have : sInf {t | ∀ q, singles.Named q 0 → singles.Left q (singles.height t)} ≤ 1 :=
      Nat.sInf_le fun q ⟨e, he, hn⟩ => ⟨⟨e, he⟩, fun e' he' => by
        simp only [singles, Finset.mem_singleton, id] at he he' hn ⊢; omega⟩
    exact_mod_cast this
  · have h := deadline ℕ singles
    refine (h.2 onward (fun _ => False) 0 true (h.1 fun e e' h => by simpa [singles, onFun] using h)
      (fun p st t h => not_lt.2 (h.2 p (by simp [singles]))) onward_height).2.2.2.1 ?_
    rintro S - t ⟨p, hp⟩
    induction t with
    | zero => exact hp.elim
    | succ t ih =>
      rcases onward_succ.1 hp with h | ⟨hr, s, o, ho, ha⟩
      · obtain ⟨q, u, hu, h⟩ := ih h
        exact ⟨q, u, by omega, h⟩
      · exact ⟨p, t, by omega, hr, s, o, _, _, ha, .inl rfl, ho, rfl,
          .inr ⟨.inl rfl, o, by simp [singles], (onward_sends.1 (arrived_iff.1 ha).1).2.1⟩⟩

end LowerBounds.Signer.Deadline.Witness
