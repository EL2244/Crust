import Resets.Proof.Late
/-! # The invariant of one machine in the game that computes late -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ}

theorem Ready.more {lead : U.Head → Option P.Round} {H X past k k'} {B : Prop} (r : Ready P U lead H X past k B) (h : k ≤ k') :
    Ready P U lead H X past k' B := r.imp_right fun r => ⟨r.1.trans h, r.2⟩

structure Slow (lead : U.Head → Option P.Round) (i : τ.Id) (begun : ℕ → Prop) (d : P.Desk U) (done : P.Node U → Prop)
    (sent : P.Node U → Option (P.Out × List (Note τ))) (L : Steps τ (P.Order U) (P.Said U)) (Lb : Steps τ P.In P.Out)
    (z : Set (τ.Id × P.Node U)) (m : P.Node U → P.Mem) (mb : ℕ → P.Mem) (c : P.Node U → Option P.Coins)
    (top : U.Head → List P.Round) : Prop where
  begun : ∀ k, begun k ↔ ∃ t o n, L k (.inl t) o n
  armed : ∀ k t, (k, t) ∈ d.armed ↔ ∃ o n, L k (.inl t) o n
  once : ∀ k t t', (k, t) ∈ d.armed → (k, t') ∈ d.armed → t = t'
  proc : ∀ p v, d.procs p = some v → (∀ X, v.pending = some X → P.Takes v.head i d.armed v.past (X i)) ∧
    ∃ r x n, L r x (.holds p (U.string v.head i)) n
  own : ∀ H l, (i, H, l) ∈ z → ∃ p v, d.procs p = some v ∧ v.head = H ∧ l <:+ v.full
  did : ∀ H X past, done (H, X :: past) → P.Takes H i d.armed past (X i)
  cache : ∀ H l y, sent (H, l) = some y → ∃ X past, l = X :: past ∧ P.Takes H i d.armed past (X i) ∧
    Ready P U lead H X past #{j ∈ U.signers H | (j, H, l) ∈ z} (past ≠ []) ∧ Lb (Nat.pair (U.number H) (X i).1) (X i).2 y.1 y.2 ∧
    ∃ x, L (X i).1 x (.ran H y.1) y.2
  empty : ∀ n, sent n = none → c n = none
  tip : ∀ H, mb (U.number H) = m (H, top H)
  line : ∀ H l, sent (H, l) ≠ none ↔ l ≠ [] ∧ l <:+ top H
  logb : ∀ r x o n, Lb r x o n → ∃ H X past, sent (H, X :: past) = some (o, n) ∧
    r = Nat.pair (U.number H) (X i).1 ∧ x = (X i).2
  log : ∀ r x o n, L r x o n → n = [] ∨ ∃ H X past y, sent (H, X :: past) = some (y, n) ∧ r = (X i).1

namespace Slow
variable {lead : U.Head → Option P.Round} {i : τ.Id} {begun : ℕ → Prop} {d : P.Desk U} {done : P.Node U → Prop}
  {sent : P.Node U → Option (P.Out × List (Note τ))} {L : Steps τ (P.Order U) (P.Said U)} {Lb : Steps τ P.In P.Out}
  {z : Set (τ.Id × P.Node U)} {m : P.Node U → P.Mem} {mb : ℕ → P.Mem} {c : P.Node U → Option P.Coins}
  {top : U.Head → List P.Round} (I : Slow lead i begun d done sent L Lb z m mb c top)
include I
theorem around {z'} (hz : z ⊆ z') (hi : ∀ n, (i, n) ∈ z' → (i, n) ∈ z) : Slow lead i begun d done sent L Lb z' m mb c top :=
  { I with
    own := fun H l x => I.own H l (hi _ x)
    cache := fun H l y x => by
      obtain ⟨X, past, a1, a4, a5, a6⟩ := I.cache H l y x
      exact ⟨X, past, a1, a4, a5.more (card_le_card fun j hj => by
        rw [mem_filter] at hj ⊢; exact ⟨hj.1, hz hj.2⟩), a6⟩ }
/-- A step that leaves the desk alone. -/
theorem still {run o a ns} (hn : ns = [] ∨ ∃ H X past y, sent (H, X :: past) = some (y, ns) ∧ run = (X i).1) :
    Slow lead i begun d done sent (L.add run (.inr o) a ns) Lb z m mb c top :=
  { I with
    begun := fun k => (I.begun k).trans (by simp [Steps.add])
    armed := fun k t => (I.armed k t).trans (by simp [Steps.add])
    proc := fun p v x => let ⟨a1, r, y, n, a2⟩ := I.proc p v x; ⟨a1, r, y, n, .inr a2⟩
    cache := fun H l y x => let ⟨X, past, a1, a2, a3, a4, x', a5⟩ := I.cache H l y x; ⟨X, past, a1, a2, a3, a4, x', .inr a5⟩
    log := fun r x o n y => by
      rcases y with ⟨rfl, -, -, rfl⟩ | y
      exacts [hn, I.log r x o n y] }
theorem put {p v z' done'} (hz : z ⊆ z') (hk : ∀ v₀, d.procs p = some v₀ → v.head = v₀.head ∧ v₀.full <:+ v.full)
    (h3 : ∀ X, v.pending = some X → P.Takes v.head i d.armed v.past (X i))
    (h4 : ∃ r x n, L r x (.holds p (U.string v.head i)) n)
    (ho : ∀ H l, (i, H, l) ∈ z' → (i, H, l) ∈ z ∨ v.head = H ∧ l <:+ v.full)
    (hd : ∀ H X past, done' (H, X :: past) → P.Takes H i d.armed past (X i)) :
    Slow lead i begun { d with procs := update d.procs p (some v) } done' sent L Lb z' m mb c top :=
  { I with
    did := hd
    proc := fun p' v' x => by
      by_cases e : p' = p
      · subst e; obtain rfl : v = v' := upd_some x; exact ⟨h3, h4⟩
      · exact I.proc p' v' ((update_of_ne e ..).symm.trans x)
    own := fun H l x => by
      rcases ho H l x with x | x
      · obtain ⟨p', v', a1, a2, a3⟩ := I.own H l x
        by_cases e : p' = p
        · subst e; exact ⟨p', v, update_self .., (hk v' a1).1.trans a2, a3.trans (hk v' a1).2⟩
        · exact ⟨p', v', (update_of_ne e ..).trans a1, a2, a3⟩
      · exact ⟨p, v, update_self .., x⟩
    cache := fun H l y x => by
      obtain ⟨X, past, a1, a4, a5, a6⟩ := I.cache H l y x
      exact ⟨X, past, a1, a4, a5.more (card_le_card fun j hj => by
        rw [mem_filter] at hj ⊢; exact ⟨hj.1, hz hj.2⟩), a6⟩ }
theorem arm {run} (t) (hb : ¬ begun run) : Slow lead i (fun k => k = run ∨ begun k) { d with armed := (run, t) :: d.armed } done
    sent (L.add run (.inl t) .done []) Lb z m mb c top :=
  have new : ∀ t', (run, t') ∉ d.armed := fun t' x => hb ((I.begun run).2 ⟨t', (I.armed run t').1 x⟩)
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
      obtain ⟨a3, r, x, n, a4⟩ := I.proc p v hv
      exact ⟨fun X e => (a3 X e).mono fun _ => List.mem_cons_of_mem _, r, x, n, .inr a4⟩
    did := fun H X past x => (I.did H X past x).mono fun _ => List.mem_cons_of_mem _
    cache := fun H l y x => by
      obtain ⟨X, past, a1, a4, a5, a6, x', a7⟩ := I.cache H l y x
      exact ⟨X, past, a1, a4.mono fun _ => List.mem_cons_of_mem _, a5, a6, x', .inr a7⟩
    log := fun r x o n y => y.elim (fun y => .inl y.2.2.2) (I.log r x o n) }
theorem unbegun {H k t} {X : P.Round} (ht : P.Takes H i d.armed (top H) (X i)) (hx : X i = (k, .inl t)) {t' o n} :
    ¬ Lb (Nat.pair (U.number H) k) (.inl t') o n := fun x => by
  obtain ⟨H', Y, past, a1, a2, a3⟩ := I.logb _ _ _ _ x
  obtain ⟨b1, b2⟩ := Nat.pair_eq_pair.1 a2
  obtain rfl := U.number.injective b1
  rw [hx] at ht
  exact ht.2.2 Y (((I.line _ _).1 (by rw [a1]; simp)).2.subset List.mem_cons_self) t' (Prod.ext b2.symm a3.symm)
theorem first {H y a o c'} {X : P.Round} (ht : P.Takes H i d.armed (top H) (X i)) (hs : sent (H, X :: top H) = none)
    (hq : Ready P U lead H X (top H) #{j ∈ U.signers H | (j, H, X :: top H) ∈ z} (top H ≠ []))
    (hc : ∀ n, n ≠ (H, X :: top H) → c' n = c n) :
    Slow lead i begun d done (update sent (H, X :: top H) (some y)) (L.add (X i).1 (.inr o) (.ran H y.1) y.2)
      (Lb.add (Nat.pair (U.number H) (X i).1) (X i).2 y.1 y.2) z (update m (H, X :: top H) a)
      (update mb (U.number H) a) c' (update top H (X :: top H)) := by
  have old : ∀ {n'}, sent n' ≠ none → n' ≠ (H, X :: top H) := fun x e => x (e ▸ hs)
  have keep : ∀ {n' y'}, sent n' = some y' → update sent (H, X :: top H) (some y) n' = some y' := fun x =>
    (update_of_ne (old (by rw [x]; simp)) ..).trans x
  refine ⟨fun k => (I.begun k).trans (by simp [Steps.add]), fun k t => (I.armed k t).trans (by simp [Steps.add]), I.once,
    fun p v x => let ⟨a1, r, y, n, a2⟩ := I.proc p v x; ⟨a1, r, y, n, .inr a2⟩, I.own, I.did, fun H' l y' x => ?_,
    fun n x => ?_, fun H' => ?_, fun H' l => ?_, fun r x o ns e => ?_, fun r x o ns e => ?_⟩
  · by_cases e : (H', l) = (H, X :: top H)
    · cases e; obtain rfl : y = y' := upd_some x
      exact ⟨X, top H, rfl, ht, hq, .inl ⟨rfl, rfl, rfl, rfl⟩, _, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · rw [update_of_ne e] at x
      obtain ⟨Y, past, a1, a4, a5, a6, x', a7⟩ := I.cache H' l y' x
      exact ⟨Y, past, a1, a4, a5, .inr a6, x', .inr a7⟩
  · by_cases e : n = (H, X :: top H)
    · rw [e, update_self] at x; cases x
    · rw [update_of_ne e] at x; exact (hc n e).trans (I.empty n x)
  · by_cases e : H' = H
    · subst e; rw [update_self (f := top), update_self (f := m)]; exact update_self ..
    · rw [update_of_ne e, update_of_ne fun x => e (Prod.mk.inj x).1]
      exact (update_of_ne (fun x => e (U.number.injective x)) ..).trans (I.tip H')
  · by_cases e : H' = H
    · subst e
      rw [update_self, List.suffix_cons_iff]
      by_cases e' : l = X :: top H'
      · subst e'; rw [update_self]; simp
      · rw [update_of_ne fun x => e' (Prod.mk.inj x).2, I.line]; simp [e']
    · rw [update_of_ne e, update_of_ne fun x => e (Prod.mk.inj x).1]; exact I.line H' l
  · rcases e with ⟨rfl, rfl, rfl, rfl⟩ | e
    · exact ⟨H, X, top H, update_self .., rfl, rfl⟩
    · obtain ⟨H', Y, past, a1, a2⟩ := I.logb r x o ns e
      exact ⟨H', Y, past, keep a1, a2⟩
  · rcases e with ⟨rfl, -, -, rfl⟩ | e
    · exact .inr ⟨H, X, top H, y.1, update_self .., rfl⟩
    · exact (I.log r x o ns e).imp_right fun ⟨H', Y, past, y', a1, a2⟩ => ⟨H', Y, past, y', keep a1, a2⟩
theorem started {r t o n} (x : Lb r (.inl t) o n) : ∃ H k, r = Nat.pair (U.number H) k ∧ (k, t) ∈ d.armed := by
  obtain ⟨H, X, past, a1, a2, a3⟩ := I.logb _ _ _ _ x
  obtain ⟨Y, past', b1, b4, -⟩ := I.cache _ _ _ a1
  cases b1
  have : X i = ((X i).1, .inl t) := Prod.ext rfl a3.symm
  rw [this] at b4
  exact ⟨H, _, a2, b4.1⟩
theorem noted {r x o n} (a : Lb r x o n) : ∃ H k x' o', r = Nat.pair (U.number H) k ∧ L k x' o' n := by
  obtain ⟨H, X, past, a1, a2, -⟩ := I.logb _ _ _ _ a
  obtain ⟨Y, past', b1, -, -, -, x', b7⟩ := I.cache _ _ _ a1
  cases b1
  exact ⟨H, _, x', _, a2, b7⟩
theorem noted' {k x o n y} (a : L k x o n) (hy : y ∈ n) : ∃ r x' o', Lb r x' o' n ∧
    ∀ t, (k, t) ∈ d.armed → ∃ o'' n'', Lb r (.inl t) o'' n'' := by
  obtain ⟨H, X, past, y', a1, rfl⟩ := (I.log _ _ _ _ a).resolve_left fun c => by rw [c] at hy; cases hy
  obtain ⟨Y, past', b1, b4, -, b6, -⟩ := I.cache _ _ _ a1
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
    obtain ⟨Y', past', d1, d4, -, d6, -⟩ := I.cache _ _ _ c1
    cases d1
    rw [e] at d4 d6
    obtain rfl := I.once _ _ _ ht d4.1
    exact ⟨_, _, d6⟩
end Slow
end Resets
