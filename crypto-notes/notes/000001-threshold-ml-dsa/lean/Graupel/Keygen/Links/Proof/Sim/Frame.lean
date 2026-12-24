import Graupel.Keygen.Links.Proof.Tie
import Graupel.Keygen.Whole.Proof.Orders
/-! # What a later state keeps, and the relation after a change at few places -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Whole
open Whole.Order (Takes Grows)
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {v : Early}

/-! ## Views -/
theorem Views.mono {o o' : Answers} (g : Grows o o') {l : List (Λ.Past ⊕ Part)} {ι w} (h : Views o l ι w) : Views o' l ι w := by
  induction h with
  | start past => exact .start past
  | next _ t ih => exact .next ih (t.mono g)
theorem takes_unique {o : Answers} {w w₁ w₂ : View} {ι x} (h : Takes o w ι x w₁) (h' : Takes o w ι x w₂) : w₁ = w₂ := by
  obtain ⟨p, e, r⟩ := h.reads; obtain ⟨p', e', r'⟩ := h'.reads
  obtain rfl := Option.some.inj (e.symm.trans e'); exact Order.reads_unique r r'
theorem Views.cons {o : Answers} {l : List (Λ.Past ⊕ Part)} {p ι w'} (h : Views o (.inr p :: l) ι w') :
    ∃ κ w, ι = κ + 1 ∧ Views o l κ w ∧ Takes o w κ (p.reply 0 0 0 0 0) w' := by
  generalize e : (Sum.inr p :: l : List (Λ.Past ⊕ Part)) = l' at h
  cases h with
  | start past => cases past <;> simp at e
  | next a b => cases e; exact ⟨_, _, rfl, a, b⟩
theorem Views.unique {o : Answers} {l : List (Λ.Past ⊕ Part)} {ι κ w w'} (h : Views o l ι w) (h' : Views o l κ w') : ι = κ ∧ w = w' := by
  induction h generalizing κ w' with
  | start past =>
    generalize e : (past.map .inl : List (Λ.Past ⊕ Part)) = l at h'
    cases h' with
    | start => exact ⟨rfl, rfl⟩
    | next => cases past <;> simp at e
  | next _ t ih =>
    obtain ⟨_, _, rfl, a, b⟩ := h'.cons
    obtain ⟨rfl, rfl⟩ := ih a
    exact ⟨rfl, takes_unique t b⟩
theorem Views.count {o : Answers} {l : List (Λ.Past ⊕ Part)} {ι w} (h : Views o l ι w) : l.countP (·.isRight) + 23 = ι := by
  induction h with
  | start past => simp [List.countP_map, comp_def]
  | next _ _ ih => rw [List.countP_cons_of_pos rfl, ← ih]
/-- The second table holds all entries of the first. -/
def Extends {X : Type} {V : X → Type} (t t' : (x : X) → Option (V x)) : Prop := ∀ x y, t x = some y → t' x = some y
theorem Extends.refl {X : Type} {V : X → Type} (t : (x : X) → Option (V x)) : Extends t t := fun _ _ => id
theorem Extends.trans {X : Type} {V : X → Type} {t t' t'' : (x : X) → Option (V x)} (h : Extends t t') (h' : Extends t' t'') : Extends t t'' :=
  fun x y e => h' x y (h x y e)
theorem mem_honest {j : Party} : j ∈ honest N C ↔ j.val < N ∧ j ∉ C := by simp [honest]
theorem known_congr {t t' : Tables Λ} {j : Party} (e : t'.keys j = t.keys j) : t'.known j = t.known j ∧ t'.side j = t.side j ∧
    t'.sides N C j = t.sides N C j := by
  have a : t'.known j = t.known j := by funext c x; rw [Tables.known, e]; rfl
  have b : t'.side j = t.side j := by funext ι h c; rw [Tables.side, a]; rfl
  exact ⟨a, b, by funext ι h; rw [Tables.sides, b]; rfl⟩

namespace World
variable {W W' : World Λ} {i j k : Party} {ι κ : ℕ} {h : Λ.Hist}
/-! ## Facts at one state -/
theorem Core.common (c : W.Core T N C v) (e : W.log j ι = some h) (e' : W.log k ι = some h) (l : 23 ≤ κ) (l' : κ ≤ ι) :
    ∃ g, W.log j κ = some g ∧ W.log k κ = some g := by
  induction l' using Nat.decreasingInduction with
  | self => exact ⟨h, e, e'⟩
  | of_succ n _ ih =>
    obtain ⟨g, a, b⟩ := ih (by omega)
    exact ⟨_, (c.sent _ _ _ a).back (by omega), (c.sent _ _ _ b).back (by omega)⟩
theorem Core.down (c : W.Core T N C v) (e : (W.log j ι).isSome) (l : 23 ≤ κ) (l' : κ ≤ ι) : (W.log j κ).isSome := by
  obtain ⟨h, e⟩ := Option.isSome_iff_exists.1 e
  obtain ⟨g, a, -⟩ := c.common e e l l'; simp [a]
theorem Core.begun (c : W.Core T N C v) (e : W.log j ι = some h) : (W.log j 23).isSome :=
  c.down (ι := ι) (by simp [e]) le_rfl (c.sent _ _ _ e).range.1
theorem Core.unlogged (c : W.Core T N C v) (h₀ : (W.a j).round ≠ 0) (l : (W.a j).round < ι) : W.log j ι = none := by
  rcases e : W.log j ι with _ | h
  · rfl
  · have := (c.sent _ _ _ e).round; omega
/-- A party that has not stopped has sent in all rounds up to its own. -/
theorem Core.logged (c : W.Core T N C v) (l : 23 ≤ ι) (l' : ι ≤ 31) (r : ι ≤ (W.a j).round) : (W.log j ι).isSome := by
  have := (c.now j).range
  by_cases e : (W.a j).round = 32
  · obtain ⟨_, -, -, a, -⟩ := (c.stored j e).openings
    exact c.down (ι := 31) (by simp [(a j ((c.now j).mem e)).1]) l l'
  · exact c.down (ι := (W.a j).round) (by simp [((c.now j).now (by omega) (by omega)).1]) l r
/-- After round 28 of one party, all honest parties have sent in round 28. -/
theorem Core.echoed (c : W.Core T N C v) (e : (W.log j 29).isSome) (hk : k ∈ honest N C) (l : 23 ≤ κ) (l' : κ ≤ 28) :
    (W.log k κ).isSome := by
  obtain ⟨h, e⟩ := Option.isSome_iff_exists.1 e
  exact c.down (ι := 28) (by simp [((c.sent _ _ _ e).weights rfl k hk).1]) l l'
theorem Core.weighed (c : W.Core T N C v) {s l w} (a : Views W.o l ι w) (e : W.log j ι = some (s, l)) (r : 28 ≤ ι) :
    ∃ g w', W.log j 28 = some g ∧ Views W.o g.2 28 w' ∧ w.weights = w'.weights := by
  induction a with
  | start => omega
  | @next _ n _ _ _ b t ih =>
    by_cases q : n = 27
    · subst q; exact ⟨_, _, e, .next b t, rfl⟩
    obtain ⟨g, w', x, y, z⟩ := ih ((c.sent _ _ _ e).back (by omega)) (by omega)
    refine ⟨g, w', x, y, Eq.trans ?_ z⟩
    generalize Part.reply .. = p at t
    cases t <;> first | omega | rfl
/-- A party that has taken six replies has sent in round 29. -/
theorem Core.lists (c : W.Core T N C v) (e : 6 ≤ (W.a j).hist.2.countP (·.isRight)) : W.Lists j := by
  have n := c.now j
  have := n.range
  by_cases r : (W.a j).round ≤ 22
  · exact n.listed r e
  by_cases r' : (W.a j).round = 32
  · obtain ⟨⟨_, -, -, a, -⟩, b, -⟩ := c.stored j r'
    obtain ⟨g, w, x⟩ := c.weighed b (a j (n.mem r')).1 (by omega)
    exact ⟨g, w, c.logged (by omega) (by omega) (by omega), x⟩
  · obtain ⟨a, b⟩ := n.now (by omega) (by omega)
    have := b.count
    obtain ⟨g, w, x⟩ := c.weighed b a (by omega)
    exact ⟨g, w, c.logged (by omega) (by omega) (by omega), x⟩

/-! ## Later states -/
variable (W W') in
/-- W' keeps what W has fixed. -/
structure Later : Prop where
  o : Grows W.o W'.o
  log : ∀ j ι h, W.log j ι = some h → W'.log j ι = some h
  round : ∀ j, (W'.a j).round = 0 ∨ (W.a j).round ≠ 0 ∧ (W.a j).round ≤ (W'.a j).round
  done : ∀ j, (W.a j).round = 32 → W'.a j = W.a j
  first : W'.s.draws = W.s.draws ∧ W'.s.streams = W.s.streams ∧ W'.s.keys = W.s.keys ∧ W'.m.t.sealed = W.m.t.sealed
  begun : ∀ j, (W.log j 23).isSome → W'.m.t.names j = W.m.t.names j ∧ W'.m.t.keys j = W.m.t.keys j ∧
    (W'.a j).hist.1 = (W.a j).hist.1 ∧ W'.s.held j = W.s.held j
  sent : ∀ j ι, (W.log j ι).isSome → W'.s.sent j ι = W.s.sent j ι ∧ W'.s.pads j ι = W.s.pads j ι ∧ W'.m.shown ι j = W.m.shown ι j
  fixed : ∀ j ι, (W.log j (slot ι)).isSome →
    W'.m.fixed ι j = W.m.fixed ι j ∧ W'.m.t.said ι j = W.m.t.said ι j ∧ W'.m.more ι j = W.m.more ι j
  dealt : ∀ j, (W.log j 24).isSome → W'.s.named j = W.s.named j ∧ (W'.a j).dealt = (W.a j).dealt
  extra : ∀ j, (W.log j 25).isSome → W'.s.extra j = W.s.extra j ∧ (W'.a j).sealed = (W.a j).sealed
  vow : ∀ j, (W.log j 30).isSome → (W'.a j).vow = (W.a j).vow
  opened : ∀ j, (W.log j 31).isSome → (W'.a j).vows = (W.a j).vows ∧ (W'.a j).opening = (W.a j).opening ∧
    ∀ x r y, W.m.t.com (x, j, r) = some y → W'.m.t.com (x, j, r) = some y
  read : Extends W.m.read W'.m.read
  pads : Extends W.m.t.pads W'.m.t.pads
  prints : Extends W.m.t.prints W'.m.t.prints
variable (W W' j) in
/-- The present state of j is as it was. -/
structure Still : Prop where
  a : W'.a j = W.a j
  log : W'.log j = W.log j
  run : W'.s.round j = W.s.round j ∧ W'.s.held j = W.s.held j ∧ W'.s.sent j = W.s.sent j
  store : ∀ ι, W'.m.shown ι j = W.m.shown ι j ∧ W'.m.fixed ι j = W.m.fixed ι j ∧ W'.m.t.said ι j = W.m.t.said ι j
  vowed : W'.m.vowed j = W.m.vowed j
theorem Later.logged (l : Later W W') (e : (W.log j ι).isSome) : (W'.log j ι).isSome := by
  obtain ⟨h, e⟩ := Option.isSome_iff_exists.1 e; simp [l.log _ _ _ e]
theorem Later.share (l : Later W W') (e : (W.log j 23).isSome) : W'.s.share T j = W.s.share T j := by
  funext w; rw [Run.share, l.first.1, (l.begun j e).2.2.2]; rfl
theorem Later.dealing (l : Later W W') (e : (W.log j 24).isSome) : W'.s.dealing T N C j = W.s.dealing T N C j := by
  funext x; rw [Run.dealing, l.first.1, l.first.2.1, (l.dealt j e).1]; rfl
theorem Later.points (c : W.Core T N C v) (l : Later W W') (e : (W.log j 29).isSome) : W'.s.points T N C j = W.s.points T N C j := by
  rw [Run.points, Run.points, (l.extra j (c.down e (by omega) (by omega))).1]
  exact congrArg (· + _) (sum_congr rfl fun k hk => by rw [l.dealing (c.echoed e (mem_filter.1 hk).1 (by omega) (by omega))])
theorem Later.at (l : Later W W') (e : (W.log j 23).isSome) : W'.m.t.at j = W.m.t.at j := by
  funext k x; rw [Tables.at, (l.begun j e).1]; rfl
theorem Later.commits (l : Later W W') (e : ∀ k ∈ honest N C, (W.log k 23).isSome) {L κ} (hc : W.m.t.Commits N C h L κ) :
    W'.m.t.Commits N C h L κ := fun c => by
  have := hc c
  split_ifs at this ⊢
  · obtain ⟨p, a, b⟩ := this
    refine ⟨p, l.pads _ _ a, b.trans (congrArg (_ + ·) (sum_congr rfl fun k hk => ?_))⟩
    rw [(known_congr (N := N) (C := C) (l.begun k (e k hk)).2.1).2.1]
  · exact this
theorem Later.sent' (c : W.Core T N C v) (l : Later W W') (e : W.log j ι = some h) : W'.Sent T N C v j ι h := by
  have s := c.sent j ι h e
  have b := c.begun e
  have e' : (W.log j ι).isSome := by simp [e]
  obtain ⟨n₁, n₂, n₃, -⟩ := l.begun j b
  obtain ⟨k₁, -, k₃⟩ := known_congr (N := N) (C := C) n₂
  obtain ⟨s₁, s₂, s₃⟩ := l.sent j ι e'
  refine ⟨s.mem, s.range, ?_, s.name.trans n₃.symm, fun r => l.log _ _ _ (s.back r), ?_, fun r => ?_, fun r => ?_, fun r => ?_,
    fun r k hk => ?_, fun r => ?_, fun r => ?_⟩
  · have := s.round; have := l.round j; omega
  · obtain ⟨w, a, p, q⟩ := s.view
    refine ⟨w, a.mono l.o, fun r => s₁.trans (p r), fun r => ?_⟩
    obtain ⟨κ, x, y⟩ := q r
    subst r
    exact ⟨κ, (l.opened j e').1 ▸ l.commits (fun k hk => c.begun ((s.opening rfl).2.1 k hk).1) x, s₁.trans y⟩
  · have : slot ι = ι := if_neg (by unfold PadRound at r; omega)
    obtain ⟨f₁, f₂, -⟩ := l.fixed j ι (this.symm ▸ e')
    obtain ⟨a, p, y, q, z⟩ := s.pad r
    rw [f₁, f₂, s₁, s₂, s₃, l.share b, n₁]
    exact ⟨a, p, y, q, z.imp id fun z k hk => l.logged (z k hk)⟩
  · subst r
    obtain ⟨a, p, q⟩ := s.deal rfl
    rw [(l.dealt j e').1, (l.dealt j e').2, k₁, l.at b, l.dealing e']
    refine ⟨a, p, fun u k hk => ?_⟩
    have := q u k hk
    split_ifs at this ⊢ <;> exact l.read _ _ this
  · subst r
    rw [(l.extra j e').1, (l.extra j e').2, (l.dealt j (c.down e' (by omega) (by omega))).2, s.extra rfl, Tables.added, Tables.added,
      k₁, l.first.2.2.2]
  · obtain ⟨a, p⟩ := s.weights r k hk
    exact ⟨l.log _ _ _ a, by rw [n₁, (l.begun k (c.begun a)).1]; exact p⟩
  · subst r
    obtain ⟨f₁, f₂, f₃⟩ := l.fixed j 31 e'
    obtain ⟨a, p, q⟩ := s.vow rfl
    rw [f₁, f₂, f₃, s₁, l.share b, n₁]
    exact ⟨a, p, q.imp id fun ⟨k, hk, g, x, y⟩ => ⟨k, hk, g, l.log _ _ _ x, y⟩⟩
  · subst r
    obtain ⟨a, p, q, z⟩ := s.opening rfl
    obtain ⟨o₁, o₂, o₃⟩ := l.opened j e'
    rw [o₁, o₂, s₂, s₃, k₃, l.vow j (c.down e' (by omega) (by omega))]
    exact ⟨a, fun k hk => ⟨l.log _ _ _ (p k hk).1, by rw [l.vow k (by simp [(p k hk).1])]; exact (p k hk).2⟩, q, o₃ _ _ _ z⟩
theorem Later.now (c : W.Core T N C v) (l : Later W W') (u : Still W W' j) : W'.Now T N C v j := by
  have n := c.now j
  refine ⟨u.a ▸ n.me, u.a ▸ n.range, ?_, u.a ▸ n.mem, ?_, u.a ▸ n.blank, fun p q => ?_, u.a ▸ n.draw, fun p q => ?_, fun p => ?_,
    fun ι e => ?_, fun ι e => ?_, fun p q => ?_⟩
  · rw [u.a, u.run.1]; exact n.round
  · rw [u.a, u.run.2.1]; exact n.held
  · rw [u.a] at p q ⊢; rw [u.log]; exact ⟨(n.now p q).1, (n.now p q).2.mono l.o⟩
  · rw [u.a] at p q ⊢; rw [n.points p q]
    split_ifs
    · rfl
    · rw [l.dealing (c.logged (by omega) (by omega) (by omega))]
    · rfl
    · rw [l.points c (c.logged (by omega) (by omega) (by omega))]
  · rw [u.a] at p ⊢; rw [u.vowed]
    refine ⟨(n.vowed p).1, fun q => ?_⟩
    rw [(known_congr (l.begun j (c.logged (by omega) (by omega) (by omega))).2.1).2.2]; exact (n.vowed p).2 q
  · rw [u.log] at e; rw [u.run.2.2, (u.store ι).1]; exact n.unsent ι e
  · rw [u.log] at e; rw [(u.store ι).2.1, (u.store ι).2.2]; exact n.unfixed ι e
  · rw [u.a] at p q
    obtain ⟨g, w, a, b, d, e⟩ := n.listed p q
    exact ⟨g, w, l.logged a, l.log _ _ _ b, d.mono l.o, u.a ▸ e⟩
theorem Later.stored (c : W.Core T N C v) (l : Later W W') (e : (W.a j).round = 32) : W'.Stored N C v j := by
  obtain ⟨⟨r, a, p, q, z⟩, w, y⟩ := c.stored j e
  refine ⟨⟨r, ?_, p, fun k hk => ?_, fun x hx u => ?_⟩, ?_, fun k hk => ?_⟩ <;> rw [l.done j e]
  · exact a
  · exact ⟨l.log _ _ _ (q k hk).1, by rw [(l.opened k (by simp [(q k hk).1])).2.1]; exact (q k hk).2⟩
  · exact l.prints _ _ (z x hx u)
  · exact w.mono l.o
  · rw [l.at (c.logged (by omega) (by omega) (by omega))]; exact l.read _ _ (y k hk)
theorem Later.tagged (c : W.Core T N C v) (l : Later W W') {x} (t : W.Tagged x) : W'.Tagged x := by
  obtain ⟨j, i, e, h, rfl, m⟩ := t
  refine ⟨j, i, e, h, ?_, ?_⟩
  · rw [l.at]; cases e
    exacts [c.begun m, c.begun m.1, c.begun m.1, m]
  · cases e
    · exact l.log _ _ _ m
    · exact ⟨l.log _ _ _ m.1, m.2.trans (l.vow j (by simp [m.1])).symm⟩
    · exact ⟨l.log _ _ _ m.1, m.2.trans (l.opened j (by simp [m.1])).2.1.symm⟩
    · exact l.logged m
theorem Later.ended (l : Later W W') (e : (W.a j).round = 32) : (W'.a j).round = 32 := by rw [l.done j e, e]
theorem Later.due (l : Later W W') {x} (d : W.Due x) : W'.Due x := by
  unfold Due at d ⊢
  split at d <;> first | exact l.logged d | exact l.ended d | exact d.imp l.ended l.ended | exact d.elim
theorem Later.spent (l : Later W W') {n} (d : W.Spent n) : W'.Spent n := by
  cases n <;> first | exact l.logged d | exact l.ended d | exact Or.imp l.ended l.ended d
theorem Later.named (c : W.Core T N C v) (l : Later W W') {y} (d : W.Named N C y) : W'.Named N C y := by
  obtain ⟨⟨i, e, g⟩, d⟩ := d
  refine ⟨⟨i, l.ended e, by rw [l.done i e]; exact g⟩, fun j hj x hx => ?_⟩
  obtain ⟨_, -, -, q, -⟩ := (c.stored i e).openings
  have b := l.begun j (c.begun (q j hj).1)
  rw [(known_congr (N := N) (C := C) b.2.1).1, b.2.2.1]; exact d j hj x hx
/-- The relation at a later state needs proofs for what is new alone. -/
theorem Core.step (c : W.Core T N C v) (l : Later W W') (now : ∀ j, Still W W' j ∨ W'.Now T N C v j)
    (sent : ∀ j ι h, W'.log j ι = some h → W.log j ι = some h ∨ W'.Sent T N C v j ι h)
    (stored : ∀ j, (W'.a j).round = 32 → (W.a j).round = 32 ∨ W'.Stored N C v j)
    (tags : ∀ x, W'.m.t.tags x ≠ none → W.m.t.tags x ≠ none ∨ W'.Tagged x)
    (prints : ∀ x c r r' f, W'.m.t.prints (x, c, r) = some f → W'.m.t.prints (x, c, r') = some f → r = r')
    (due : ∀ x, W'.m.read x ≠ none → W.m.read x ≠ none ∨ W'.Due x) (spent : ∀ n, W'.m.used n → W.m.used n ∨ W'.Spent n)
    (store : W'.s.stored = W.s.stored ∧ (∀ j, (W'.a j).round = 32 → (W.a j).round = 32) ∨ ∃ y, W'.s.stored = some y ∧ W'.Named N C y)
    (fine : ¬ W'.m.lost) : W'.Core T N C v where
  sent j ι h e := (sent j ι h e).elim (l.sent' c) id
  now j := (now j).elim (l.now c) id
  stored j e := (stored j e).elim (l.stored c) id
  first := by obtain ⟨a, b, d, e⟩ := l.first; rw [a, b, d, e]; exact c.first
  tags x e := (tags x e).elim (fun e => l.tagged c (c.tags x e)) id
  prints := prints
  due x e := (due x e).elim (fun e => l.due (c.due x e)) id
  spent n e := (spent n e).elim (fun e => l.spent (c.spent n e)) id
  empty e j := by
    rcases store with ⟨a, b⟩ | ⟨y, a, -⟩
    · exact fun r => c.empty (a ▸ e) j (b j r)
    · rw [a] at e; cases e
  full y e := by
    rcases store with ⟨a, -⟩ | ⟨y', a, b⟩
    · exact l.named c (c.full y (a ▸ e))
    · rw [a] at e; cases e; exact b
  fine := fine
end World
end Graupel.Keygen.Links
