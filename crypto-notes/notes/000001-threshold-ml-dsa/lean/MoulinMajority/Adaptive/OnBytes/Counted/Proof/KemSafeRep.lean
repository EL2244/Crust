import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemPlan
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayHead
import MoulinMajority.Adaptive.Counted.Proof.PatchFalls
import MoulinMajority.Counted.Proof.Programs.SafeHeads
import MoulinMajority.Counted.Proof.Programs.SafeParts
/-! # How the solver holds the safe -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell)
open MoulinMajority.Counted.Programs.Safe MoulinMajority.Adaptive.OnBytes.Code.Safe
open Relay (listOf block)
open scoped ENNReal
variable {G : Setup} {α γ : Type} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' : Code} {a b i j m m' m'' p π : ℕ} (β : ℕ)

/-- The safe, with the hosts that have fallen. -/
abbrev St (G : Setup) := Safe G × List (Party G)
abbrev item : Rep (ℕ ⊕ Bytes) := either cnt (sized 520)
def width : ℕ ⊕ Bytes → ℕ := Sum.elim (fun _ => 32) List.length
def span (x : Source G) : ℕ := (x.items.map width).sum
abbrev hedged : Rep (Bytes × ℕ) := Cost.both (sized β) (sized (β + 1))
abbrev sourceParts : Rep (Option Bytes × (Bytes × ℕ) × List (ℕ ⊕ Bytes)) := Cost.both (maybe block) (Cost.both (hedged β) (listOf item))
def source : Rep (Source G) := fun x => sourceParts β (x.coin, x.hedge, x.items.reverse)
/-- The numbers of the calls of the source by h. -/
def callsOf (l : List (Source G)) (h : Party G) : List ℕ := (List.range l.length).filter fun n => ∃ x ∈ l[n]?, x.owner = some h
def load (P : Option (Party G) → Prop) (x : Source G) : ℕ := if P x.owner then 1 + x.items.length else 0
/-- The weight of the entries whose owner meets P. -/
def part (P : Option (Party G) → Prop) (s : Safe G) : ℕ := (s.sources.map (load P)).sum + s.pairsOf.countP (P ·) + s.namesOf.countP (P ·)
/-- The entries that falls to come walk. -/
def weight (s : St G) : ℕ := part (fun o => ∀ h ∈ o, h ∉ s.2) s.1
def slot (j : ℕ) : ℕ → Rep (St G)
  | 0 => fun s => upto j s.1.kems.length | 1 => fun s => table (maybe item) fun n : ℕ => s.1.kems[n]?
  | 2 => fun s => shelf s.1.pairs | 3 => fun s => table (maybe seat) fun n => s.1.pairsOf.getD n none | 4 => fun s => shelf s.1.names
  | 5 => fun s => hedged β s.1.hedge | 6 => fun s => maybe seat s.1.owner | 7 => fun s => upto (2 ^ 25) s.1.pos
  | 8 => fun s => upto j s.1.sources.length | 9 => fun s => table (maybe (source β)) fun n : ℕ => s.1.sources[n]?
  | 10 => fun s => asSet s.2 | 11 => fun s => table (listOf cnt) fun h => (callsOf s.1.sources h).reverse
  | 12 => fun s => table (listOf (sized 520)) fun h => (ownedBy s.1.pairs s.1.pairsOf h).reverse
  | 13 => fun s => table (listOf (sized 520)) fun h => (ownedBy s.1.names s.1.namesOf h).reverse
  | _ => any
structure Good (j : ℕ) (s : Safe G) : Prop where
  cap : j ≤ 2 ^ 290
  lens : s.pairsOf.length = s.pairs.length ∧ s.namesOf.length = s.names.length ∧ s.pairs.length ≤ j ∧ s.names.length ≤ j
  hedge : s.hedge.2 < 2 ^ (β - 1) + s.sources.length
  items : ∀ x ∈ s.sources, span x ≤ 2 ^ 25 ∧ ∀ y ∈ x.items, 32 ≤ width y
  last : ∀ x ∈ s.sources.getLast?, span x ≤ s.pos
  opened : ∀ x ∈ s.opened, ∃ y ∈ s.sources[x.2.1]?, y.coin ≠ none
abbrev key (i : ℕ) : Val := pair (num 0) (num i)
/-- The lists have at most j entries, and the falls to come walk at most p entries. -/
def held (j p : ℕ) : Rep (St G) := fun s w => Seen s.1 w.fst ∧ Good β j s.1 ∧ weight s ≤ p ∧ ∀ i, slot β j i s (w.get (key i).path)
/-- Each list has room for one more entry. -/
def Room (j : ℕ) (s : Safe G) : Prop := s.kems.length < j ∧ s.pairs.length < j ∧ s.names.length < j ∧ s.sources.length < j

variable {β} {s s' : St G}
theorem slot_mono {j' u} (h : slot β j i s u) (e : j ≤ j') : slot β j' i s u := by
  unfold slot at *; split at h <;> first | exact ⟨h.1, h.2.trans e⟩ | exact h
theorem held.mono {j' p'} (h : held β j p s w) (e : j ≤ j') (e' : p ≤ p') (l : j' ≤ 2 ^ 290) : held β j' p' s w :=
  ⟨h.1, { h.2.1 with cap := l, lens := ⟨h.2.1.lens.1, h.2.1.lens.2.1, h.2.1.lens.2.2.1.trans e, h.2.1.lens.2.2.2.trans e⟩ }, h.2.2.1.trans e',
    fun i => slot_mono (h.2.2.2 i) e⟩
theorem held.room (h : held β j p s w) : Room (j + 1) s.1 :=
  ⟨Nat.lt_succ_of_le (h.2.2.2 0).2, Nat.lt_succ_of_le h.2.1.lens.2.2.1, Nat.lt_succ_of_le h.2.1.lens.2.2.2, Nat.lt_succ_of_le (h.2.2.2 8).2⟩
theorem good (h : Ev E v s (held β j p) c m) : Good β j s.1 ∧ weight s ≤ p := h.fact fun _ g => ⟨g.2.1, g.2.2.1⟩

/-! ## Reads and writes of fields -/
abbrev keyCode (i : ℕ) : Code := .pair (.num 0) (.num i)
theorem ev_key' (i : ℕ) (l : i < 2 ^ 4) : Ev E v () (fun _ u => u = key i ∧ 2 * u.size ≤ 14) (keyCode i) 7 :=
  have := Nat.size_le.2 l
  ⟨_, _, rfl, ⟨rfl, by simp only [Val.size, Nat.size_zero]; omega⟩, by simp only [Nat.size_zero]; omega⟩
abbrev getCode (i : ℕ) (c : Code) : Code := ap .get c (keyCode i)
theorem ev_slot (i : ℕ) (h : Ev E v s (held β j p) c m) (l : i < 2 ^ 4 := by decide) : Ev E v s (slot β j i) (getCode i c) (m + 23) :=
  h.op (k := 14) .get (ev_key' i l) fun _ _ g g' => ⟨g'.1 ▸ g.2.2.2 i, g'.2⟩
section
variable (h : Ev E v s (held β j p) c m)
include h
theorem get0 : Ev E v s.1.kems.length (upto j) (getCode 0 c) (m + 23) := (ev_slot 0 h).as fun _ => id
theorem get1 : Ev E v (fun n : ℕ => s.1.kems[n]?) (table (maybe item)) (getCode 1 c) (m + 23) := (ev_slot 1 h).as fun _ => id
theorem get2 : Ev E v s.1.pairs shelf (getCode 2 c) (m + 23) := (ev_slot 2 h).as fun _ => id
theorem get3 : Ev E v (fun n => s.1.pairsOf.getD n none) (table (maybe seat)) (getCode 3 c) (m + 23) := (ev_slot 3 h).as fun _ => id
theorem get4 : Ev E v s.1.names shelf (getCode 4 c) (m + 23) := (ev_slot 4 h).as fun _ => id
theorem get5 : Ev E v s.1.hedge (hedged β) (getCode 5 c) (m + 23) := (ev_slot 5 h).as fun _ => id
theorem get6 : Ev E v s.1.owner (maybe seat) (getCode 6 c) (m + 23) := (ev_slot 6 h).as fun _ => id
theorem get7 : Ev E v s.1.pos (sized 27) (getCode 7 c) (m + 23) := (ev_slot 7 h).as fun _ q => sized_le (by decide +kernel) (upto_sized q)
theorem get8 : Ev E v s.1.sources.length (upto j) (getCode 8 c) (m + 23) := (ev_slot 8 h).as fun _ => id
theorem get9 : Ev E v (fun n : ℕ => s.1.sources[n]?) (table (maybe (source β))) (getCode 9 c) (m + 23) := (ev_slot 9 h).as fun _ => id
theorem get10 : Ev E v s.2 asSet (getCode 10 c) (m + 23) := (ev_slot 10 h).as fun _ => id
theorem get11 : Ev E v (fun g => (callsOf s.1.sources g).reverse) (table (listOf cnt)) (getCode 11 c) (m + 23) := (ev_slot 11 h).as fun _ => id
theorem get12 : Ev E v (fun g => (ownedBy s.1.pairs s.1.pairsOf g).reverse) (table (listOf (sized 520))) (getCode 12 c) (m + 23) :=
  (ev_slot 12 h).as fun _ => id
theorem get13 : Ev E v (fun g => (ownedBy s.1.names s.1.namesOf g).reverse) (table (listOf (sized 520))) (getCode 13 c) (m + 23) :=
  (ev_slot 13 h).as fun _ => id
end
/-- The fields in I hold s', and the others hold s. -/
def partly (β j : ℕ) (s s' : St G) : Rep (List ℕ) := fun I w => Seen s.1 w.fst ∧ ∀ i, slot β j i (if i ∈ I then s' else s) (w.get (key i).path)
theorem ev_begin (s' : St G) (h : Ev E v s (held β j p) c m) : Ev E v [] (partly β j s s') c m := h.as fun _ g => ⟨g.1, by simpa using g.2.2.2⟩
abbrev putCode (i : ℕ) (c c' : Code) : Code := ap .put c (.pair (keyCode i) c')
theorem ev_put (i : ℕ) {I : List ℕ} {x : α} {r : Rep α} (h : Ev E v I (partly β j s s') c m) (h' : Ev E v x r c' m')
    (e' : ∀ u, r x u → slot β j i s' u := by exact fun _ q => q) (l : i < 2 ^ 4 := by decide) :
    Ev E v (i :: I) (partly β j s s') (putCode i c c') (m + m' + 24) :=
  (h.op (k := 14) .put ((ev_key' i l).two h') fun u _ g ⟨_, y, e, g₁, g₂⟩ => by
    subst e; obtain ⟨rfl, g₁⟩ := g₁
    refine ⟨⟨g.1, fun i' => ?_⟩, g₁⟩
    change slot β j i' _ ((u.put (key i).path y).get _)
    rw [get_put]
    by_cases q : i' = i
    · subst q; simpa using e' _ g₂
    · simpa [q] using g.2 i').le (by omega)
theorem ev_view {I : List ℕ} (h : Ev E v I (partly β j s s') c m) (h' : Ev E v s'.1 Seen c' m') (g : Good β j s'.1) (l : weight s' ≤ p)
    (e : ∀ i ∉ I, ∀ u, slot β j i s u → slot β j i s' u := by
      intro _ n _; unfold slot; split <;> first | exact id | exact absurd (by decide) n) :
    Ev E v s' (held β j p) (.pair c' (.comp .snd c)) (m + m' + 3) :=
  ((h'.two (h.comp (r' := fun _ t => ∀ i, slot β j i s' ((pair (num 0) t).get (key i).path)) (e' := ()) (c' := .snd) (m' := 1) fun u q =>
    ⟨_, _, rfl, fun i => by have := q.2 i; split_ifs at this with o; exacts [this, e i o _ this], le_rfl⟩)).as
    fun _ ⟨_, _, e, q, q'⟩ => e ▸ ⟨q, g, l, q'⟩).le (by omega)
theorem ev_done {I : List ℕ} (h : Ev E v I (partly β j s s') c m) (g : Good β j s'.1) (l : weight s' ≤ p) (o : s'.1.opened = s.1.opened := by rfl)
    (e : ∀ i ∉ I, ∀ u, slot β j i s u → slot β j i s' u := by
      intro _ n _; unfold slot; split <;> first | exact id | exact absurd (by decide) n) : Ev E v s' (held β j p) c m :=
  h.as fun _ u => ⟨by have := u.1; simp only [Seen, asStore, o] at *; exact this, g, l,
    fun i => by have := u.2 i; split_ifs at this with q; exacts [this, e i q _ this]⟩
theorem ev_some {x : α} {r : Rep α} (h : Ev E v x r c m) : Ev E v (some x) (maybe r) (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => ⟨rfl, u⟩).le (by simp only [Nat.size_one]; omega)
theorem tput {ι : Type} [Data ι] [Inj ι] {r : Rep γ} {f f' : ι → γ} {x : ι} {y : γ} (h : Ev E v f (table r) c m) (h' : Ev E v x (sized b) c' m')
    (h'' : Ev E v y r c'' m'') (e : f' x = y) (e' : ∀ z, z ≠ x → f' z = f z) : Ev E v f' (table r) (ap .put c (.pair c' c'')) (m + m' + m'' + 2 * b + 3) :=
  MoulinMajority.Adaptive.Code.table.put h h' h'' e e'
theorem tget {ι : Type} [Data ι] {r : Rep γ} {f : ι → γ} {x : ι} (h : Ev E v f (table r) c m) (h' : Ev E v x (sized b) c' m') :
    Ev E v (f x) r (ap .get c c') (m + m' + 2 * b + 2) := MoulinMajority.Adaptive.Code.table.get h h'
/-- The entry x joins the list of its owner. -/
theorem ev_push [Fair G] {r : Rep α} {f f' : Party G → List α} {o : Option (Party G)} {x : α} (h : Ev E v f (table (listOf r)) c m)
    (h' : Ev E v o (maybe seat) c' m') (h'' : Ev E v x r c'' m'') (e : ∀ g, f' g = if o = some g then x :: f g else f g) :
    Ev E v f' (table (listOf r)) (onSome c' c (ap .put (.comp c .fst) (.pair .snd (.pair (.comp c'' .fst) (ap .get (.comp c .fst) .snd)))))
      (2 * m + m' + m'' + 1100) := by
  obtain rfl : f' = fun g => if o = some g then x :: f g else f g := funext e
  refine (Ev.caseOption (fun o g => if o = some g then x :: f g else f g) h' (h.as fun _ q => by simpa using q) fun z =>
    tput h.inRound (ev_snd z.ok) (y := x :: f z.a) ((h''.inRound.two (tget h.inRound (ev_snd z.ok))).as
      fun _ ⟨_, _, e, q, q'⟩ => e ▸ many.cons q q') (if_pos rfl) fun g n => if_neg fun e => n (Option.some.inj e).symm).le (by omega)

/-! ## The port below the safe -/
variable (β) in
def low (G : Setup) (φ : Fees) (b : Bool) : Port (RingCall G ⊕ Fun ⊕ ℕ × Bytes) (Two RingCall.Reply (Two Fun.Ans fun _ => Stream)) :=
  let J := asking (ringPort (G := G) β φ) (cellPort β φ.sec φ.ora)
  ⟨fun | .inl y => J.call (.inl (b, y)) | .inr (.inl f) => J.call (.inr (b, .pub f)) | .inr (.inr x) => J.call (.inr (b, .own (3, x.1, label "source", x.2))),
    fun | .inl y => J.reply (.inl (b, y)) | .inr (.inl f) => J.reply (.inr (b, .pub f)) | .inr (.inr x) => J.reply (.inr (b, .own (3, x.1, label "source", x.2))),
    fun | .inl _ => if b then φ.sec else φ.move | .inr _ => if b then φ.sec else φ.ora⟩
theorem ex_out {φ : Fees} {b : Bool} {q : Sf G α} {r : Rep α} (h : Cost.Ex E δ (low β G φ b) v q r c m) :
    Cost.Ex E δ (asking (ringPort β φ) (cellPort β φ.sec φ.ora)) v (q.via (safeOut b)) r c m := by
  have key {γ : Type} {P : α → γ → ℕ → Prop} {q : Sf G α} {y} (h : Sim δ (low β G φ b) P q y) :
      Sim δ (asking (ringPort β φ) (cellPort β φ.sec φ.ora)) P (q.via (safeOut b)) y := by
    induction h with
    | ret h => exact .ret h
    | @ask _ x _ _ _ hc _ ih => rcases x with _ | _ | _ <;> exact .ask hc ih
    | draw C b hC _ ih => exact .draw C b hC ih
    | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
  exact ⟨key h.out⟩
abbrev beside (β j p : ℕ) (D : List (Party G)) : Rep (Safe G) := fun y => held β j p (y, D)
/-- The code g plays the calls f a, at n steps, and a light call adds at most three entries. -/
def Does (k : Kit G) {A : Type} (f : A → SecretCall G) (z : Bool) (n : ℕ → Fees → ℕ) (g : Code) : Prop :=
  ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ φ b j p a v (s : St G) t, secCall β (f a) v → held β j p s t → Room j s.1 →
    Cost.Ex E δ (low β G φ z) (pair v t) (s.1.answer k false (f a)) (Cost.both (secReply b (f a)) (beside β j (p + cond z 0 3) s.2)) g (n π φ)
end MoulinMajority.Adaptive.OnBytes.Code.Solver.Safes
