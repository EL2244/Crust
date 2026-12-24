import Resets.Proof.Settled
/-! # The invariant of one honest machine

It ties a machine of the guarded form to the machine of the plain protocol and to the reduction's books. The function
`μ` gives the memory after each transcript, and `top` the rounds that the plain machine has run in each session. -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O σ : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ}

/-- The longest transcript that a process has echoed. -/
def Sessions.View.full (v : P.View U) : List P.Round := v.pending.elim v.past (· :: v.past)
/-- The steps of one machine in a log. -/
abbrev Steps (τ : Types) (In Out : Type) := ℕ → Command τ ⊕ In → Out → List (Note τ) → Prop
def Steps.add {In Out : Type} (L : Steps τ In Out) (r : ℕ) (x : Command τ ⊕ In) (o : Out) (n : List (Note τ)) :
    Steps τ In Out := fun r' x' o' n' => (r' = r ∧ x' = x ∧ o' = o ∧ n' = n) ∨ L r' x' o' n'
theorem Sessions.Takes.mono {i : τ.Id} {a a' : List (ℕ × Command τ)} {H : U.Head} {past x} (e : ∀ y ∈ a, y ∈ a')
    (t : P.Takes H i a past x) : P.Takes H i a' past x := by
  rcases x with ⟨k, t' | m⟩
  exacts [⟨e _ t.1, t.2⟩, t]

theorem upd_some {α β : Type} [DecidableEq α] {f : α → Option β} {a : α} {v v' : β}
    (x : update f a (some v) a = some v') : v = v' := by rw [update_self] at x; exact Option.some.inj x

variable (h : (x : O) → σ → PMF (RO x × σ))
structure Loc (i : τ.Id) (begun : ℕ → Prop) (s : P.Machine U) (sb : P.Store × (ℕ → P.Mem))
    (sent : P.Node U → Option (P.Out × List (Note τ))) (L : Steps τ (P.Order U) (P.Said U)) (Lb : Steps τ P.In P.Out)
    (z : Set (τ.Id × P.Node U)) (e : σ) (μ : P.Node U → P.Mem) (top : U.Head → List P.Round) : Prop where
  store : sb.1 = s.store
  begun : ∀ k, begun k ↔ ∃ t o n, L k (.inl t) o n
  armed : ∀ k t, (k, t) ∈ s.desk.armed ↔ ∃ o n, L k (.inl t) o n
  once : ∀ k t t', (k, t) ∈ s.desk.armed → (k, t') ∈ s.desk.armed → t = t'
  zero : ∀ H, μ (H, []) = P.fresh
  proc : ∀ p v, s.desk.procs p = some v → s.mem p = μ (v.head, v.past) ∧ (v.past = [] ∨ sent (v.head, v.past) ≠ none) ∧
    (∀ X, v.pending = some X → P.Takes v.head i s.desk.armed v.past (X i)) ∧ ∃ r x n, L r x (.holds p (U.string v.head i)) n
  own : ∀ H l, (i, H, l) ∈ z → ∃ p v, s.desk.procs p = some v ∧ v.head = H ∧ l <:+ v.full
  cache : ∀ H l y, sent (H, l) = some y → ∃ X past c, l = X :: past ∧ s.table (H, l) = some c ∧
    Settled h e (P.next i s.store (μ (H, past)) (U.number H) (X i) c) (y, μ (H, l)) ∧ P.Takes H i s.desk.armed past (X i) ∧
    U.quorum H ≤ #{j ∈ U.signers H | (j, H, l) ∈ z} ∧ Lb (Nat.pair (U.number H) (X i).1) (X i).2 y.1 y.2 ∧
    ∃ x, L (X i).1 x (.ran H y.1) y.2
  empty : ∀ n, sent n = none → s.table n = none
  tip : ∀ H, sb.2 (U.number H) = μ (H, top H)
  line : ∀ H l, sent (H, l) ≠ none ↔ l ≠ [] ∧ l <:+ top H
  logb : ∀ r x o n, Lb r x o n → ∃ H X past, sent (H, X :: past) = some (o, n) ∧ r = Nat.pair (U.number H) (X i).1 ∧ x = (X i).2
  log : ∀ r x o n, L r x o n → n = [] ∨ ∃ H X past y, sent (H, X :: past) = some (y, n) ∧ r = (X i).1

namespace Loc
variable {h} {i : τ.Id} {begun : ℕ → Prop} {s : P.Machine U} {sb : P.Store × (ℕ → P.Mem)}
  {sent : P.Node U → Option (P.Out × List (Note τ))} {L : Steps τ (P.Order U) (P.Said U)} {Lb : Steps τ P.In P.Out}
  {z : Set (τ.Id × P.Node U)} {e : σ} {μ : P.Node U → P.Mem} {top : U.Head → List P.Round}
  (I : Loc h i begun s sb sent L Lb z e μ top)
include I

/-- Echoes of other parties, and calls of the oracles. -/
theorem around {z' e'} (hz : z ⊆ z') (hi : ∀ n, (i, n) ∈ z' → (i, n) ∈ z) (k : Keeps h e e') :
    Loc h i begun s sb sent L Lb z' e' μ top :=
  { I with
    own := fun H l x => I.own H l (hi _ x)
    cache := fun H l y x => by
      obtain ⟨X, past, c, a1, a2, a3, a4, a5, a6⟩ := I.cache H l y x
      exact ⟨X, past, c, a1, a2, a3.mono k, a4, a5.trans (card_le_card fun j hj => by
        rw [mem_filter] at hj ⊢; exact ⟨hj.1, hz hj.2⟩), a6⟩ }

/-- An order that changes processes and echoes and reads no new coins. -/
theorem order {run o a ns d m z'} (ha : d.armed = s.desk.armed) (hz : z ⊆ z')
    (hp : ∀ p v, d.procs p = some v → (s.desk.procs p = some v ∧ m p = s.mem p) ∨ m p = μ (v.head, v.past) ∧
      (v.past = [] ∨ sent (v.head, v.past) ≠ none) ∧ (∀ X, v.pending = some X → P.Takes v.head i s.desk.armed v.past (X i)) ∧
      (a = .holds p (U.string v.head i) ∨ ∃ r x n, L r x (.holds p (U.string v.head i)) n))
    (hk : ∀ p v, s.desk.procs p = some v → ∃ v', d.procs p = some v' ∧ v'.head = v.head ∧ v.full <:+ v'.full)
    (ho : ∀ H l, (i, H, l) ∈ z' → (i, H, l) ∈ z ∨ ∃ p v, d.procs p = some v ∧ v.head = H ∧ l <:+ v.full)
    (hn : ns = [] ∨ ∃ H X past y, sent (H, X :: past) = some (y, ns) ∧ run = (X i).1) :
    Loc h i begun ⟨s.store, d, m, s.table⟩ sb sent (L.add run (.inr o) a ns) Lb z' e μ top where
  store := I.store
  begun k := (I.begun k).trans (by simp [Steps.add])
  armed k t := by rw [ha]; exact (I.armed k t).trans (by simp [Steps.add])
  once := by rw [ha]; exact I.once
  zero := I.zero
  proc p v hv := by
    rw [ha]
    rcases hp p v hv with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · obtain ⟨a1, a2, a3, r, x, n, a4⟩ := I.proc p v h1
      exact ⟨h2.trans a1, a2, a3, r, x, n, .inr a4⟩
    · refine ⟨h1, h2, h3, ?_⟩
      rcases h4 with h4 | ⟨r, x, n, h4⟩
      exacts [⟨run, _, ns, .inl ⟨rfl, rfl, h4.symm, rfl⟩⟩, ⟨r, x, n, .inr h4⟩]
  own H l x := by
    rcases ho H l x with x | x
    · obtain ⟨p, v, a1, a2, a3⟩ := I.own H l x
      obtain ⟨v', b1, b2, b3⟩ := hk p v a1
      exact ⟨p, v', b1, b2.trans a2, a3.trans b3⟩
    · exact x
  cache H l y x := by
    obtain ⟨X, past, c, a1, a2, a3, a4, a5, a6, x', a7⟩ := I.cache H l y x
    exact ⟨X, past, c, a1, a2, a3, ha ▸ a4, a5.trans (card_le_card fun j hj => by
        rw [mem_filter] at hj ⊢; exact ⟨hj.1, hz hj.2⟩), a6, x', .inr a7⟩
  empty := I.empty
  tip := I.tip
  line := I.line
  logb := I.logb
  log r x o n y := by
    rcases y with ⟨rfl, -, -, rfl⟩ | y
    exacts [hn, I.log r x o n y]

theorem refused (run o) : Loc h i begun s sb sent (L.add run (.inr o) .refused []) Lb z e μ top :=
  I.order (d := s.desk) (m := s.mem) rfl subset_rfl (fun _ _ x => .inl ⟨x, rfl⟩)
    (fun _ v x => ⟨v, x, rfl, List.suffix_rfl⟩) (fun _ _ x => .inl x) (.inl rfl)

/-- A command of the operator. -/
theorem arm {run} (t) (hb : ¬ begun run) : Loc h i (fun k => k = run ∨ begun k)
    { s with desk := { s.desk with armed := (run, t) :: s.desk.armed } } sb sent (L.add run (.inl t) .done []) Lb z e μ top :=
  have new : ∀ t', (run, t') ∉ s.desk.armed := fun t' x => hb ((I.begun run).2 ⟨t', (I.armed run t').1 x⟩)
  { I with
    begun := fun k => by
      rw [I.begun k]
      exact ⟨fun x => x.elim (fun e => ⟨t, _, _, .inl ⟨e, rfl, rfl, rfl⟩⟩) fun ⟨t', o, n, y⟩ => ⟨t', o, n, .inr y⟩,
        fun ⟨t', o, n, y⟩ => y.elim (fun y => .inl y.1) fun y => .inr ⟨t', o, n, y⟩⟩
    armed := fun k t' => by
      rw [List.mem_cons, I.armed k t']
      exact ⟨fun x => x.elim (fun e => by cases e; exact ⟨_, _, .inl ⟨rfl, rfl, rfl, rfl⟩⟩) fun ⟨o, n, y⟩ => ⟨o, n, .inr y⟩,
        fun ⟨o, n, y⟩ => y.elim (fun ⟨y1, y2, _⟩ => .inl (by cases y1; cases y2; rfl)) fun y => .inr ⟨o, n, y⟩⟩
    once := fun k t₁ t₂ h1 h2 => by
      rcases List.mem_cons.1 h1 with h1 | h1 <;> rcases List.mem_cons.1 h2 with h2 | h2
      · cases h1; cases h2; rfl
      · cases h1; exact (new _ h2).elim
      · cases h2; exact (new _ h1).elim
      · exact I.once k t₁ t₂ h1 h2
    proc := fun p v hv => by
      obtain ⟨a1, a2, a3, r, x, n, a4⟩ := I.proc p v hv
      exact ⟨a1, a2, fun X e => (a3 X e).mono fun _ => List.mem_cons_of_mem _, r, x, n, .inr a4⟩
    cache := fun H l y x => by
      obtain ⟨X, past, c, a1, a2, a3, a4, a5, a6, x', a7⟩ := I.cache H l y x
      exact ⟨X, past, c, a1, a2, a3, a4.mono fun _ => List.mem_cons_of_mem _, a5, a6, x', .inr a7⟩
    log := fun r x o n y => y.elim (fun y => .inl y.2.2.2) (I.log r x o n) }

/-- One process is put in place `p`, which was free or held an earlier view of it. -/
theorem put {run o a ns p v m z'} (hz : z ⊆ z')
    (hk : ∀ v₀, s.desk.procs p = some v₀ → v.head = v₀.head ∧ v₀.full <:+ v.full)
    (h1 : m = μ (v.head, v.past)) (h2 : v.past = [] ∨ sent (v.head, v.past) ≠ none)
    (h3 : ∀ X, v.pending = some X → P.Takes v.head i s.desk.armed v.past (X i))
    (h4 : a = .holds p (U.string v.head i) ∨ ∃ r x n, L r x (.holds p (U.string v.head i)) n)
    (ho : ∀ H l, (i, H, l) ∈ z' → (i, H, l) ∈ z ∨ v.head = H ∧ l <:+ v.full)
    (hn : ns = [] ∨ ∃ H X past y, sent (H, X :: past) = some (y, ns) ∧ run = (X i).1) :
    Loc h i begun ⟨s.store, { s.desk with procs := update s.desk.procs p (some v) }, update s.mem p m, s.table⟩
      sb sent (L.add run (.inr o) a ns) Lb z' e μ top := by
  refine I.order rfl hz (fun p' v' x => ?_) (fun p' v' x => ?_)
    (fun H l x => (ho H l x).imp_right fun y => ⟨p, v, update_self .., y⟩) hn
  · by_cases c : p' = p
    · subst c
      obtain rfl : v = v' := upd_some x
      exact .inr ⟨(update_self ..).trans h1, h2, h3, h4⟩
    · exact .inl ⟨(update_of_ne c ..).symm.trans x, update_of_ne c ..⟩
  · by_cases c : p' = p
    · subst c; exact ⟨v, update_self .., hk v' x⟩
    · exact ⟨v', (update_of_ne c ..).trans x, rfl, List.suffix_rfl⟩

/-- The plain machine has not begun the run of a command that the process takes at the tip. -/
theorem unbegun {H k t} {X : P.Round} (ht : P.Takes H i s.desk.armed (top H) (X i)) (hx : X i = (k, .inl t)) {t' o n} :
    ¬ Lb (Nat.pair (U.number H) k) (.inl t') o n := fun x => by
  obtain ⟨H', Y, past, a1, a2, a3⟩ := I.logb _ _ _ _ x
  obtain ⟨b1, b2⟩ := Nat.pair_eq_pair.1 a2
  obtain rfl := U.number.injective b1
  rw [hx] at ht
  exact ht.2.2 Y (((I.line _ _).1 (by rw [a1]; simp)).2.subset List.mem_cons_self) t' (Prod.ext b2.symm a3.symm)

/-- The first run of a round, at the tip of the session. -/
theorem first {p H c e' y m} {X : P.Round} (hv : s.desk.procs p = some ⟨H, top H, some X⟩) (hs : sent (H, X :: top H) = none)
    (hq : U.quorum H ≤ #{j ∈ U.signers H | (j, H, X :: top H) ∈ z}) (k : Keeps h e e')
    (hy : Settled h e' (P.next i s.store (μ (H, top H)) (U.number H) (X i) c) (y, m)) :
    Loc h i begun ⟨s.store, { s.desk with procs := update s.desk.procs p (some ⟨H, X :: top H, none⟩) },
        update s.mem p m, update s.table (H, X :: top H) (some c)⟩ (sb.1, update sb.2 (U.number H) m)
      (update sent (H, X :: top H) (some y)) (L.add (X i).1 (.inr (.go p)) (.ran H y.1) y.2)
      (Lb.add (Nat.pair (U.number H) (X i).1) (X i).2 y.1 y.2) z e' (update μ (H, X :: top H) m)
      (update top H (X :: top H)) := by
  have old : ∀ {n'}, sent n' ≠ none → n' ≠ (H, X :: top H) := fun x c => x (c ▸ hs)
  have nil : ∀ H', ((H', []) : P.Node U) ≠ (H, X :: top H) := fun H' c => by cases c
  have oldμ : ∀ {H' l}, l = [] ∨ sent (H', l) ≠ none → update μ (H, X :: top H) m (H', l) = μ (H', l) := fun x =>
    update_of_ne (x.elim (fun c => c ▸ nil _) old) ..
  have keep : ∀ {n' y'}, sent n' = some y' → update sent (H, X :: top H) (some y) n' = some y' := fun x =>
    (update_of_ne (old (by rw [x]; simp)) ..).trans x
  have keep' : ∀ {H' l}, l = [] ∨ sent (H', l) ≠ none → l = [] ∨ update sent (H, X :: top H) (some y) (H', l) ≠ none := fun x =>
    x.imp_right fun x => by rw [update_of_ne (old x)]; exact x
  have tipOld : ∀ H', top H' = [] ∨ sent (H', top H') ≠ none := fun H' =>
    (Classical.em _).imp_right fun c => (I.line _ _).2 ⟨c, List.suffix_rfl⟩
  obtain ⟨-, -, b3, b4⟩ := I.proc p _ hv
  refine ⟨I.store, fun k => (I.begun k).trans (by simp [Steps.add]), fun k t => (I.armed k t).trans (by simp [Steps.add]),
    I.once, fun H' => (update_of_ne (nil H') ..).trans (I.zero H'), fun p' v x => ?_, fun H' l x => ?_,
    fun H' l y' x => ?_, fun n' x => ?_, fun H' => ?_, fun H' l => ?_, fun r x o ns a => ?_, fun r x o ns a => ?_⟩
  · by_cases c : p' = p
    · subst c
      obtain rfl := upd_some x
      obtain ⟨r, x, ns, b4⟩ := b4
      exact ⟨(update_self ..).trans (update_self (H, X :: top H) m μ).symm, .inr (by rw [update_self]; simp), fun _ e => (by cases e),
        r, x, ns, .inr b4⟩
    · obtain ⟨a1, a2, a3, r, x, ns, a4⟩ := I.proc p' v ((update_of_ne c ..).symm.trans x)
      exact ⟨(update_of_ne c ..).trans (a1.trans (oldμ a2).symm), keep' a2, a3, r, x, ns, .inr a4⟩
  · obtain ⟨p', v, a1, a2, a3⟩ := I.own H' l x
    by_cases c : p' = p
    · subst c
      obtain rfl := Option.some.inj (hv.symm.trans a1)
      exact ⟨p', _, update_self .., a2, a3⟩
    · exact ⟨p', v, (update_of_ne c ..).trans a1, a2, a3⟩
  · by_cases c : (H', l) = (H, X :: top H)
    · cases c
      obtain rfl : y = y' := upd_some x
      exact ⟨X, top H, c, rfl, update_self .., by rw [oldμ (tipOld H), update_self]; exact hy, b3 X rfl, hq,
        .inl ⟨rfl, rfl, rfl, rfl⟩, _, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · rw [update_of_ne c] at x
      obtain ⟨Y, past, c', a1, a2, a3, a4, a5, a6, x', a7⟩ := I.cache H' l y' x
      have below : past = [] ∨ sent (H', past) ≠ none := (Classical.em _).imp_right fun d => (I.line _ _).2
        ⟨d, (List.suffix_cons Y past).trans (a1 ▸ ((I.line _ _).1 (by rw [x]; simp)).2)⟩
      exact ⟨Y, past, c', a1, (update_of_ne c ..).trans a2, by rw [oldμ below, update_of_ne c]; exact a3.mono k, a4, a5,
        .inr a6, x', .inr a7⟩
  · by_cases c : n' = (H, X :: top H)
    · rw [c, update_self] at x; cases x
    · rw [update_of_ne c] at x; exact (update_of_ne c ..).trans (I.empty n' x)
  · by_cases c : H' = H
    · subst c; rw [update_self (f := top), update_self (f := μ)]; exact update_self ..
    · rw [update_of_ne c, oldμ (tipOld H')]
      exact (update_of_ne (fun d => c (U.number.injective d)) ..).trans (I.tip H')
  · by_cases c : H' = H
    · subst c
      rw [update_self, List.suffix_cons_iff]
      by_cases d : l = X :: top H'
      · subst d; rw [update_self]; simp
      · rw [update_of_ne fun x => d (Prod.mk.inj x).2, I.line]; simp [d]
    · rw [update_of_ne c, update_of_ne fun x => c (Prod.mk.inj x).1]; exact I.line H' l
  · rcases a with ⟨rfl, rfl, rfl, rfl⟩ | a
    · exact ⟨H, X, top H, update_self .., rfl, rfl⟩
    · obtain ⟨H', Y, past, a1, a2⟩ := I.logb r x o ns a
      exact ⟨H', Y, past, keep a1, a2⟩
  · rcases a with ⟨rfl, -, -, rfl⟩ | a
    · exact .inr ⟨H, X, top H, y.1, update_self .., rfl⟩
    · exact (I.log r x o ns a).imp_right fun ⟨H', Y, past, y', a1, a2⟩ => ⟨H', Y, past, y', keep a1, a2⟩

/-! ## The two logs of the machine agree -/
theorem started {r t o n} (x : Lb r (.inl t) o n) : ∃ H k, r = Nat.pair (U.number H) k ∧ (k, t) ∈ s.desk.armed := by
  obtain ⟨H, X, past, a1, a2, a3⟩ := I.logb _ _ _ _ x
  obtain ⟨Y, past', c, b1, -, -, b4, -⟩ := I.cache _ _ _ a1
  cases b1
  have : X i = ((X i).1, .inl t) := Prod.ext rfl a3.symm
  rw [this] at b4
  exact ⟨H, _, a2, b4.1⟩
theorem noted {r x o n} (a : Lb r x o n) : ∃ H k x' o', r = Nat.pair (U.number H) k ∧ L k x' o' n := by
  obtain ⟨H, X, past, a1, a2, -⟩ := I.logb _ _ _ _ a
  obtain ⟨Y, past', c, b1, -, -, -, -, -, x', b7⟩ := I.cache _ _ _ a1
  cases b1
  exact ⟨H, _, x', _, a2, b7⟩
theorem noted' {k x o n y} (a : L k x o n) (hy : y ∈ n) : ∃ r x' o', Lb r x' o' n ∧
    ∀ t, (k, t) ∈ s.desk.armed → ∃ o'' n'', Lb r (.inl t) o'' n'' := by
  obtain ⟨H, X, past, y', a1, rfl⟩ := (I.log _ _ _ _ a).resolve_left fun c => by rw [c] at hy; cases hy
  obtain ⟨Y, past', c, b1, -, -, b4, -, b6, -⟩ := I.cache _ _ _ a1
  cases b1
  refine ⟨_, _, _, b6, fun t ht => ?_⟩
  rcases hX : X i with ⟨k, t' | m⟩ <;> rw [hX] at b4 b6 ht
  · obtain rfl := I.once _ _ _ ht b4.1
    exact ⟨_, _, b6⟩
  · obtain ⟨Y, hY, t', e⟩ := b4
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hY
    have s1 : Y :: l₂ <:+ top H := ((List.suffix_append _ _).trans (List.suffix_cons X _)).trans
      ((I.line _ _).1 (by rw [a1]; simp)).2
    obtain ⟨y'', c1⟩ := Option.ne_none_iff_exists'.1 ((I.line H _).2 ⟨by simp, s1⟩)
    obtain ⟨Y', past', c, d1, -, -, d4, -, d6, -⟩ := I.cache _ _ _ c1
    cases d1
    rw [e] at d4 d6
    obtain rfl := I.once _ _ _ ht d4.1
    exact ⟨_, _, d6⟩
end Loc
end Resets
