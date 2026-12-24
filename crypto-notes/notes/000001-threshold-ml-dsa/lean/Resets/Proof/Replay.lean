import Resets.Proof.Machine
import Resets.Proof.Transfer
import Common.Threshold.Proof.Simulate
/-! # The reduction plays the guarded game until the budget breaks -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O σ : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ}

def stepsOf {S : Scheme τ O RO} (w : Log S) (i : τ.Id) : Steps τ S.In S.Out := fun r x o n => .step i r x o n ∈ w.events
theorem stepsOf_self {S : Scheme τ O RO} (w : Log S) (i r x o n) :
    stepsOf (w.add (.step i r x o n)) i = (stepsOf w i).add r x o n := by
  funext r' x' o' n'; simp [stepsOf, Log.add, Steps.add]
theorem stepsOf_ne {S : Scheme τ O RO} (w : Log S) {i j} (c : j ≠ i) (r x o n) :
    stepsOf (w.add (.step i r x o n)) j = stepsOf w j := by
  funext r' x' o' n'; simp [stepsOf, Log.add, c]
theorem corrupt_add {S : Scheme τ O RO} (w : Log S) (i r x o n j) : (w.add (.step i r x o n)).Corrupt j ↔ w.Corrupt j := by
  simp [Log.Corrupt, Log.add]

theorem take_cases (i : τ.Id) (run : ℕ) (d : P.Desk U) (x : Command τ ⊕ P.Order U) :
    (∃ t, x = .inl t ∧ d.take i run x = ({ d with armed := (run, t) :: d.armed }, .done, .none)) ∨ ∃ o, x = .inr o ∧
    (d.take i run x = (d, .refused, .none) ∨
    (∃ p H, d.procs p = none ∧
      d.take i run x = ({ d with procs := update d.procs p (some ⟨H, [], none⟩) }, .holds p (U.string H i), .fresh p)) ∨
    (∃ p p' v, d.procs p = some v ∧ d.procs p' = none ∧
      d.take i run x = ({ d with procs := update d.procs p' (some v) }, .holds p' (U.string v.head i), .clone p p')) ∨
    (∃ p H past X, d.procs p = some ⟨H, past, none⟩ ∧ P.Takes H i d.armed past (X i) ∧
      d.take i run x = ({ d with procs := update d.procs p (some ⟨H, past, some X⟩) }, .done, .post (H, X :: past))) ∨
    ∃ p H past X, o = .go p ∧ d.procs p = some ⟨H, past, some X⟩ ∧ (X i).1 = run ∧
      d.take i run x = ({ d with procs := update d.procs p (some ⟨H, X :: past, none⟩) }, .done, .run p H past X)) := by
  rcases x with t | o
  · exact .inl ⟨t, rfl, rfl⟩
  refine .inr ⟨o, rfl, ?_⟩
  rcases o with ⟨p, H⟩ | ⟨p, p'⟩ | ⟨p, X⟩ | p <;> simp only [Sessions.Desk.take]
  · split_ifs with c
    exacts [.inr (.inl ⟨p, H, c.1, rfl⟩), .inl rfl]
  · split
    · exact .inr (.inr (.inl ⟨p, p', _, ‹_›, ‹_›, rfl⟩))
    · exact .inl rfl
  · split
    · split_ifs with c
      exacts [.inr (.inr (.inr (.inl ⟨p, _, _, X, ‹_›, c, rfl⟩))), .inl rfl]
    · exact .inl rfl
  · split
    · split_ifs with c
      exacts [.inr (.inr (.inr (.inr ⟨p, _, _, _, rfl, ‹_›, c, rfl⟩))), .inl rfl]
    · exact .inl rfl

variable (C : Finset τ.Id) (h : (x : O) → σ → PMF (RO x × σ))
structure Tied (u : Config (P.guarded U) × σ) (v : Books P U × Config P.plain × σ) : Prop where
  env : v.2.2 = u.2
  pub : v.2.1.log.pub = u.1.log.pub
  cor : ∀ i, u.1.log.Corrupt i ↔ i ∈ C
  cor' : ∀ i, v.2.1.log.Corrupt i ↔ i ∈ C
  echoed : v.1.echoed = u.1.shared
  still : ∀ i ∈ C, stepsOf u.1.log i = (fun _ _ _ _ => False) ∧ stepsOf v.2.1.log i = fun _ _ _ _ => False
  desk : ∀ i ∉ C, v.1.desk i = (u.1.state i).desk
  kept : ∀ i, (v.2.1.state i).1 = (u.1.state i).store
  loc : ∀ i ∉ C, ∃ μ top, Loc h i (fun k => (i, k) ∈ v.1.begun) (u.1.state i) (v.2.1.state i)
    (fun n => v.1.sent (i, n)) (stepsOf u.1.log i) (stepsOf v.2.1.log i) u.1.shared u.2 μ top

namespace Tied
variable {C h} {g : Config (P.guarded U)} {e e₀ : σ} {b : Books P U} {gb : Config P.plain}
  (T : Tied C h (g, e) (b, gb, e₀))
include T

theorem logs : Match g.log gb.log where
  card i := by rw [show gb.log.pub = g.log.pub from T.pub]
  given k x := by rw [show gb.log.pub = g.log.pub from T.pub]; exact x
  echo := rfl
  corrupt i := (T.cor' i).trans (T.cor i).symm
  started i r t := fun ⟨o, n, x⟩ => by
    by_cases c : i ∈ C
    · exact (congrFun (congrFun (congrFun (congrFun (T.still i c).2 r) _) o) n ▸ (show stepsOf gb.log i r _ o n from x)).elim
    obtain ⟨μ, top, I⟩ := T.loc i c
    obtain ⟨H, k, -, a⟩ := I.started x
    exact ⟨k, (I.armed k t).1 a⟩
  both i t y := by
    by_cases c : i ∈ C
    · exact ⟨fun ⟨r, ⟨o, n, x⟩, _⟩ => (congrFun (congrFun (congrFun (congrFun (T.still i c).2 r) _) o) n ▸
          (show stepsOf gb.log i r _ o n from x)).elim,
        fun ⟨r, ⟨o, n, x⟩, _⟩ => (congrFun (congrFun (congrFun (congrFun (T.still i c).1 r) _) o) n ▸
          (show stepsOf g.log i r _ o n from x)).elim⟩
    obtain ⟨μ, top, I⟩ := T.loc i c
    constructor
    · rintro ⟨r, ⟨o, n, x⟩, x', o', n', a, hy⟩
      obtain ⟨H, k, e1, a1⟩ := I.started x
      obtain ⟨H', k', x'', o'', e2, a2⟩ := I.noted a
      obtain rfl : k = k' := (Nat.pair_eq_pair.1 (e1.symm.trans e2)).2
      exact ⟨k, (I.armed k t).1 a1, x'', o'', n', a2, hy⟩
    · rintro ⟨k, a1, x, o, n, a2, hy⟩
      obtain ⟨r, x', o', a3, a4⟩ := I.noted' a2 hy
      exact ⟨r, a4 t ((I.armed k t).2 a1), x', o', n, a3, hy⟩
  noted i y := by
    by_cases c : i ∈ C
    · exact ⟨fun ⟨r, _, o, n, x, _⟩ => (congrFun (congrFun (congrFun (congrFun (T.still i c).2 r) _) o) n ▸
          (show stepsOf gb.log i r _ o n from x)).elim,
        fun ⟨r, _, o, n, x, _⟩ => (congrFun (congrFun (congrFun (congrFun (T.still i c).1 r) _) o) n ▸
          (show stepsOf g.log i r _ o n from x)).elim⟩
    obtain ⟨μ, top, I⟩ := T.loc i c
    constructor
    · rintro ⟨r, x', o', n', a, hy⟩
      obtain ⟨H', k', x'', o'', -, a2⟩ := I.noted a
      exact ⟨k', x'', o'', n', a2, hy⟩
    · rintro ⟨k, x, o, n, a2, hy⟩
      obtain ⟨r, x', o', a3, -⟩ := I.noted' a2 hy
      exact ⟨r, x', o', n, a3, hy⟩

/-- Two transcripts of a session that both have a quorum extend one another. -/
theorem chain {H : U.Head} {w : Log (P.guarded U)} (hw : ∀ x ∈ g.log.events, x ∈ w.events)
    (hb : #(U.signers H) + #{j ∈ U.signers H | ¬ Good w j (U.string H j)} < 2 * U.quorum H) {l l' : List P.Round}
    (h1 : U.quorum H ≤ #{j ∈ U.signers H | (j, H, l) ∈ g.shared}) (h2 : U.quorum H ≤ #{j ∈ U.signers H | (j, H, l') ∈ g.shared}) :
    l <:+ l' ∨ l' <:+ l := by
  set A := {j ∈ U.signers H | (j, H, l) ∈ g.shared}
  set B := {j ∈ U.signers H | (j, H, l') ∈ g.shared}
  have h3 : #(A ∪ B) ≤ #(U.signers H) := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h4 := card_union_add_card_inter A B
  obtain ⟨j, hj, hg⟩ := exists_mem_notMem_of_card_lt_card (s := {j ∈ U.signers H | ¬ Good w j (U.string H j)}) (t := A ∩ B) (by omega)
  rw [mem_inter, mem_filter, mem_filter] at hj
  have good : Good w j (U.string H j) := by_contra fun n => hg (mem_filter.2 ⟨hj.1.1, n⟩)
  obtain ⟨μ, top, I⟩ := T.loc j fun c => good.1 (hw _ ((T.cor j).2 c))
  obtain ⟨p, v, a1, rfl, a3⟩ := I.own _ _ hj.1.2
  obtain ⟨p', v', b1, b2, b3⟩ := I.own _ _ hj.2.2
  obtain ⟨r, x, n, a4⟩ := (I.proc p v a1).2.2.2
  obtain ⟨r', x', n', b4⟩ := (I.proc p' v' b1).2.2.2
  rw [b2] at b4
  obtain rfl := good.2 p p' r r' x x' n n' (hw _ a4) (hw _ b4)
  obtain rfl := Option.some.inj (a1.symm.trans b1)
  exact List.suffix_or_suffix_of_suffix a3 b3

/-- A step of one honest machine, which leaves the others alone. -/
theorem stepped {i run x a ns s z e'} {b' : Books P U} {gb' : Config P.plain} (hi : i ∉ C) (k : Keeps h e e')
    (pub : gb'.log.pub = gb.log.pub) (cor : ∀ j, gb'.log.Corrupt j ↔ gb.log.Corrupt j) (ech : b'.echoed = z)
    (hz : g.shared ⊆ z) (hz' : ∀ j ≠ i, ∀ n, (j, n) ∈ z → (j, n) ∈ g.shared) (hd : b'.desk = update b.desk i s.desk)
    (hb : ∀ j ≠ i, ∀ k, (j, k) ∈ b'.begun ↔ (j, k) ∈ b.begun) (hs : ∀ j ≠ i, gb'.state j = gb.state j)
    (hn : ∀ j ≠ i, ∀ n, b'.sent (j, n) = b.sent (j, n)) (hl : ∀ j ≠ i, stepsOf gb'.log j = stepsOf gb.log j)
    (I : ∃ μ top, Loc h i (fun k => (i, k) ∈ b'.begun) s (gb'.state i) (fun n => b'.sent (i, n))
      ((stepsOf g.log i).add run x a ns) (stepsOf gb'.log i) z e' μ top) :
    Tied C h (⟨g.log.add (.step i run x a ns), update g.state i s, z⟩, e') (b', gb', e') where
  env := rfl
  pub := pub.trans T.pub
  cor j := (corrupt_add ..).trans (T.cor j)
  cor' j := (cor j).trans (T.cor' j)
  echoed := ech
  still j c := have d : j ≠ i := fun d => hi (d ▸ c)
    ⟨(stepsOf_ne _ d ..).trans (T.still j c).1, (hl j d).trans (T.still j c).2⟩
  desk j c := by
    by_cases d : j = i
    · subst d; simp only [hd, update_self]
    · simp only [hd, update_of_ne d]; exact T.desk j c
  kept j := by
    by_cases d : j = i
    · subst d; obtain ⟨_, _, J⟩ := I; simp only [update_self]; exact J.store
    · simp only [update_of_ne d, hs j d]; exact T.kept j
  loc j c := by
    by_cases d : j = i
    · subst d; simp only [update_self, stepsOf_self]; exact I
    · obtain ⟨μ, top, J⟩ := T.loc j c
      simp only [update_of_ne d, stepsOf_ne _ d, hb j d, hs j d, hn j d, hl j d]
      exact ⟨μ, top, J.around hz (hz' j d) k⟩
/-- The same, when the plain game does not move. -/
theorem alone {i run x a ns s z beg} (hi : i ∉ C) (hz : g.shared ⊆ z) (hz' : ∀ j ≠ i, ∀ n, (j, n) ∈ z → (j, n) ∈ g.shared)
    (hb : ∀ j ≠ i, ∀ k, (j, k) ∈ beg ↔ (j, k) ∈ b.begun)
    (I : ∃ μ top, Loc h i (fun k => (i, k) ∈ beg) s (gb.state i) (fun n => b.sent (i, n))
      ((stepsOf g.log i).add run x a ns) (stepsOf gb.log i) z e μ top) :
    Tied C h (⟨g.log.add (.step i run x a ns), update g.state i s, z⟩, e)
      (⟨update b.desk i s.desk, beg, z, b.sent⟩, gb, e₀) := by
  obtain rfl : e₀ = e := T.env
  exact T.stepped hi (Keeps.refl _) rfl (fun _ => .rfl) rfl hz hz' rfl hb (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) I
/-- Calls of the oracles, and echoes of corrupt parties. -/
theorem outside {z e'} (k : Keeps h e e') (hz : g.shared ⊆ z) (hz' : ∀ j ∉ C, ∀ n, (j, n) ∈ z → (j, n) ∈ g.shared) :
    Tied C h ({ g with shared := z }, e') ({ b with echoed := z }, gb, e') :=
  ⟨rfl, T.pub, T.cor, T.cor', rfl, T.still, T.desk, T.kept, fun j c =>
    let ⟨μ, top, J⟩ := T.loc j c; ⟨μ, top, J.around hz (hz' j c) k⟩⟩
end Tied

theorem Budget.mono {w w' : Log (P.guarded U)} (hw : ∀ x ∈ w.events, x ∈ w'.events) (B : Budget w') : Budget w :=
  fun H i r x y n a => lt_of_le_of_lt (Nat.add_le_add_left (card_le_card fun j hj => by
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, fun g => hj.2 ⟨fun c => g.1 (hw _ c), fun p p' r r' x x' n n' a b =>
      g.2 p p' r r' x x' n n' (hw _ a) (hw _ b)⟩⟩) _) (B H i r x y n (hw _ a))
end Resets
