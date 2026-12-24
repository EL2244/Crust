import Glaze.SetCounts.Statement.Rules
import Glaze.Counted.Proof.Ledger
/-! # The rules: one invariant over all steps -/
noncomputable section
namespace SetCounts.Rules
open Function Classical
open JointTest (Chal)
open Glaze.Game.Joined.Counted (formats Admissible power charge)
variable {P S : Type} {w : World P S} {σ σ' : State P S}

theorem put_apply {A X : Type} (f : P → A → X) (i a x j b) : put f i a x j b = if j = i ∧ b = a then x else f j b := by
  unfold put; by_cases e : j = i
  · subst e; by_cases e' : b = a <;> simp [e']
  · simp [e]
theorem charge_nonneg (hf : w.format ∈ formats) {c} (h : Admissible w.format.1 w.format.2.1 c) (z) : 0 ≤ charge c z := by
  have := ((Glaze.Game.Joined.Counted.charges _ hf c h).1 z).1
  have p := Glaze.Game.Joined.Counted.power_nonneg c (z.castLE (by norm_num))
  exact_mod_cast (show (0 : ℝ) ≤ charge c z by linarith)
/-- What a step keeps. -/
structure Grows (σ σ' : State P S) : Prop where
  content : ∀ i b y, σ.content i b = some y → σ'.content i b = some y
  answer : ∀ i b k, σ.answer i b = some k → σ'.answer i b = some k
  dropped : ∀ i b, σ.dropped i b → σ'.dropped i b
  late : ∀ i b, σ.dropped i b → σ'.answer i b = σ.answer i b
theorem Step.grows (h : Step w σ σ') : Grows σ σ' := by
  cases h with
  | bind i b y _ _ n => exact ⟨fun j x z e => by simp only [put_apply]; split_ifs with c <;> simp_all, fun _ _ _ => id, fun _ _ => .inl, fun _ _ _ => rfl⟩
  | answer i b y k p =>
    refine ⟨fun _ _ _ => id, fun j x z e => ?_, fun _ _ => id, fun j x d => ?_⟩ <;> simp only [put_apply] <;> split_ifs with c
    · obtain ⟨rfl, rfl⟩ := c; rw [p.2.1] at e; cases e
    · exact e
    · obtain ⟨rfl, rfl⟩ := c; exact absurd d p.2.2
    · rfl
  | refuse | drop => exact ⟨fun _ _ _ => id, fun _ _ _ => id, fun _ _ => .inl, fun _ _ _ => rfl⟩
  | mark | reveal | score => exact ⟨fun _ _ _ => id, fun _ _ _ => id, fun _ _ => id, fun _ _ _ => rfl⟩
theorem Later.grows (h : Later w σ σ') : Grows σ σ' := by
  induction h with
  | refl => exact ⟨fun _ _ _ => id, fun _ _ _ => id, fun _ _ => id, fun _ _ _ => rfl⟩
  | tail _ s ih => have g := s.grows; exact ⟨fun _ _ _ e => g.1 _ _ _ (ih.1 _ _ _ e), fun _ _ _ e => g.2 _ _ _ (ih.2 _ _ _ e), fun _ _ e => g.3 _ _ (ih.3 _ _ e),
      fun _ _ e => (g.4 _ _ (ih.3 _ _ e)).trans (ih.4 _ _ e)⟩

variable (w σ) in
structure Sound : Prop where
  count : ∀ i s, {n | w.set n = s ∧ σ.marked i n}.encard ≤ σ.marks i s ∧ σ.marks i s ≤ w.pools
  marked : ∀ i b, σ.content i b ≠ none → σ.marked i b.1
  opened : ∀ i n, σ.opened i n → (w.early → σ.marked i n) ∧ w.size n ≤ w.most
  sent : ∀ i b, σ.sent i b → σ.content i b ≠ none
  heard : ∀ i b, σ.answer i b ≠ none → σ.content i b ≠ none ∧ ¬ σ.dropped i b ∧ ∀ j ∈ w.members b, σ.sent j b
  member : ∀ i b, σ.content i b ≠ none → i ∈ w.members b
  one : ∀ i b b', w.Lane b b' → σ.Pending i b → σ.Pending i b' → b = b'
  cycle : ∀ x y b b', w.Lane b b' → σ.Pending x b → σ.answer x b' ≠ none → σ.Pending y b' → σ.answer y b ≠ none → False
  fit : ∀ i b y k, σ.content i b = some y → σ.answer i b = some k → Admissible w.format.1 w.format.2.1 (w.pick b y k)
  sums : ∀ i n z (L : List (ℕ × ℕ × ℕ)), (L.map (·.1)).Nodup → (∀ x ∈ L, σ.content i (n, x.1) = some x.2.1 ∧ σ.answer i (n, x.1) = some x.2.2) →
    let t := (L.map fun x => charge (w.pick (n, x.1) x.2.1 x.2.2) z).sum; t ≤ σ.ledger i n z ∧ t ≤ 2 ^ 16 * w.bound
theorem lane_symm {b b'} (h : w.Lane b b') : w.Lane b' b := ⟨h.1.symm, h.2.symm⟩
theorem lane_members {b b'} (h : w.Lane b b') : w.members b = w.members b' := by rw [World.members, h.1]; rfl
theorem sound_start : Sound w (start : State P S) := by
  refine ⟨fun _ _ => by simp [start], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ L _ h => ?_⟩ <;> try simp [start, State.Pending]
  cases L with
  | nil => simp [start]
  | cons x => simpa [start] using h x (.head _)
/-- A step that only drops, and may raise a ledger. -/
theorem Sound.dropping (h : Sound w σ) {i b} (p : σ.Pending i b) {l} (up : ∀ j n z, σ.ledger j n z ≤ l j n z) : Sound w { σ with ledger := l, dropped := plus σ.dropped i b } := by
  have back {j x} (q : State.Pending { σ with ledger := l, dropped := plus σ.dropped i b } j x) : σ.Pending j x := ⟨q.1, q.2.1, fun d => q.2.2 (.inl d)⟩
  refine ⟨h.count, h.marked, h.opened, h.sent, fun j x a => ⟨(h.heard j x a).1, ?_, (h.heard j x a).2.2⟩, h.member, fun j x x' e a c => h.one j x x' e (back a) (back c),
    fun x y c c' e a a' d d' => h.cycle x y c c' e (back a) a' (back d) d', h.fit, fun j n z L nd m => ⟨(h.sums j n z L nd m).1.trans (up ..), (h.sums j n z L nd m).2⟩⟩
  rintro (d | ⟨rfl, rfl⟩)
  exacts [(h.heard j x a).2.1 d, a p.2.1]
theorem charged_ge (hf : w.format ∈ formats) {c} (a : Admissible w.format.1 w.format.2.1 c) (i n j m z) : σ.ledger j m z ≤ σ.charged i n c j m z := by
  rw [State.charged, put_apply]; split_ifs with e
  · obtain ⟨rfl, rfl⟩ := e; simpa using charge_nonneg hf a z
  · rfl
theorem Sound.step (hf : w.format ∈ formats) (drops : w.drops) (hears : w.hears) (h : Sound w σ) (s : Step w σ σ') : Sound w σ' := by
  cases s with
  | mark i n _ new lt =>
    refine { h with count := fun j s => ?_, marked := fun j b c => .inl (h.marked j b c), opened := fun j m c => (h.opened j m c).imp_left fun a e => .inl (a e) }
    simp only [put_apply, plus]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      refine ⟨(Set.encard_le_encard (t := insert n {m | w.set m = w.set n ∧ σ.marked j m}) fun m q => q.2.elim (fun c => .inr ⟨q.1, c⟩) fun c => .inl c.2).trans
        ((Set.encard_insert_le ..).trans ?_), lt⟩
      push_cast; gcongr; exact (h.count ..).1
    · refine ⟨le_trans (Set.encard_le_encard (t := {n | w.set n = s ∧ σ.marked j n}) fun m q => ⟨q.1, q.2.resolve_right fun c => e ⟨c.1, by rw [← q.1, c.2]⟩⟩) (h.count j s).1, (h.count j s).2⟩
  | reveal i n _ mk fit => exact { h with opened := fun j m c => c.elim (h.opened j m) fun ⟨e, e'⟩ => by subst e e'; exact ⟨mk, fit⟩ }
  | bind i b y mem mk new =>
    have idle {j x} (a : σ.answer j x ≠ none) : ¬ (i ∈ w.members x ∧ x = b) := fun e => h.sent i x ((h.heard j x a).2.2 i e.1) (e.2 ▸ new)
    have old {j x} (c : σ.content j x ≠ none) : put σ.content i b (some y) j x = σ.content j x := by
      rw [put_apply, if_neg]; rintro ⟨rfl, rfl⟩; exact c new
    have back {j x} (q : State.Pending { σ with content := put σ.content i b (some y), dropped := fun j x => σ.dropped j x ∨ (w.drops ∧ j = i ∧ w.Lane b x ∧ σ.Pending i x) } j x) :
        (j = i ∧ x = b) ∨ σ.Pending j x ∧ ¬ (j = i ∧ w.Lane b x) := by
      refine or_iff_not_imp_left.2 fun e => ?_
      have p : σ.Pending j x := ⟨by simpa only [put_apply, if_neg e] using q.1, q.2.1, fun d => q.2.2 (.inl d)⟩
      exact ⟨p, fun c => q.2.2 (.inr ⟨drops, c.1, c.2, c.1 ▸ p⟩)⟩
    refine ⟨h.count, fun j x c => ?_, h.opened, fun j x c => by simpa only [old (h.sent j x c)] using h.sent j x c, fun j x a => ⟨by simpa only [old (h.heard j x a).1] using (h.heard j x a).1, ?_, (h.heard j x a).2.2⟩,
      fun j x c => ?_, fun j x x' e a c => ?_, fun x z c c' e a a' d d' => ?_, fun j x z k c a => h.fit j x z k ?_ a, fun j n z L nd m => h.sums j n z L nd fun x hx => ⟨?_, (m x hx).2⟩⟩
    · simp only [put_apply] at c; split_ifs at c with e
      exacts [by obtain ⟨rfl, rfl⟩ := e; exact mk, h.marked j x c]
    · rintro (d | ⟨-, rfl, -, d⟩)
      exacts [(h.heard j x a).2.1 d, a d.2.1]
    · simp only [put_apply] at c; split_ifs at c with e
      exacts [e.1 ▸ e.2 ▸ mem, h.member j x c]
    · rcases back a with ⟨rfl, rfl⟩ | a <;> rcases back c with ⟨c', rfl⟩ | c
      exacts [rfl, (c.2 ⟨rfl, e⟩).elim, (a.2 ⟨c', lane_symm e⟩).elim, h.one j x x' e a.1 c.1]
    · rcases back a with ⟨rfl, rfl⟩ | a
      · exact idle d' ⟨mem, rfl⟩
      · rcases back d with ⟨rfl, rfl⟩ | d
        exacts [idle a' ⟨mem, rfl⟩, h.cycle x z c c' e a.1 a' d.1 d']
    · rwa [← old (h.heard j x (by simp [show σ.answer j x = some k from a])).1]
    · rw [← old (h.heard j _ (by simp [show σ.answer j (n, x.1) = some x.2.2 from (m x hx).2])).1]; exact (m x hx).1
  | score i b p =>
    refine { h with sent := fun j x c => c.elim (h.sent j x) fun ⟨e, e'⟩ => by subst e e'; exact p.1, heard := fun j x a => ⟨(h.heard j x a).1, (h.heard j x a).2.1, fun l m => .inl ((h.heard j x a).2.2 l m)⟩ }
  | answer i b y k p c _ all adm room =>
    have back {j x} (q : State.Pending { σ with ledger := σ.charged i b.1 (w.pick b y k), answer := put σ.answer i b (some k) } j x) : σ.Pending j x ∧ ¬ (j = i ∧ x = b) := by
      have := q.2.1
      simp only [put_apply] at this; split_ifs at this with e
      exact ⟨⟨q.1, this, q.2.2⟩, e⟩
    have was {j x} (a : put σ.answer i b (some k) j x ≠ none) : (j = i ∧ x = b) ∨ σ.answer j x ≠ none := or_iff_not_imp_left.2 fun e => by simpa only [put_apply, if_neg e] using a
    refine ⟨h.count, h.marked, h.opened, h.sent, fun j x a => ?_, h.member, fun j x x' e a d => h.one j x x' e (back a).1 (back d).1, fun x z d d' e a a' f f' => ?_, fun j x z l d a => ?_, fun j n z L nd m => ?_⟩
    · rcases was a with ⟨rfl, rfl⟩ | a
      exacts [⟨p.1, p.2.2, all hears⟩, h.heard j x a]
    · rcases was a' with ⟨rfl, rfl⟩ | a'
      · exact (back a).2 ⟨rfl, h.one _ _ _ e (back a).1 p⟩
      · rcases was f' with ⟨rfl, rfl⟩ | f'
        exacts [(back f).2 ⟨rfl, (h.one _ _ _ e p (back f).1).symm⟩, h.cycle x z d d' e (back a).1 a' (back f).1 f']
    · simp only [put_apply] at a; split_ifs at a with e
      · obtain ⟨rfl, rfl⟩ := e; cases a; cases c.symm.trans d; exact adm
      · exact h.fit j x z l d a
    · by_cases e : j = i ∧ n = b.1 ∧ ∃ x ∈ L, x.1 = b.2
      · obtain ⟨rfl, rfl, x, hx, e⟩ := e
        have pm := List.perm_cons_erase hx
        have nd' := (pm.map (·.1)).nodup_iff.1 nd
        rw [List.map_cons, List.nodup_cons] at nd'
        have mx := m x hx
        simp only [e, put_apply, and_self, if_true, c, Option.some.injEq] at mx
        have := (h.sums j b.1 z (L.erase x) nd'.2 fun v hv => by
          have ne : ¬ (v.1 = b.2) := fun q => nd'.1 (List.mem_map.2 ⟨v, hv, q.trans e.symm⟩)
          simpa [put_apply, Prod.ext_iff, ne] using m v (List.mem_of_mem_erase hv)).1
        have r := room z
        simp only [(pm.map _).sum_eq, List.map_cons, List.sum_cons, State.charged, put_apply, and_self, if_true, Pi.add_apply, e, ← mx.1, ← mx.2]
        constructor <;> linarith
      · have := h.sums j n z L nd fun v hv => by
          have ne : ¬ (j = i ∧ (n, v.1) = b) := fun q => e ⟨q.1, congrArg (·.1) q.2, v, hv, congrArg (·.2) q.2⟩
          simpa only [put_apply, if_neg ne] using m v hv
        exact ⟨this.1.trans (charged_ge hf adm ..), this.2⟩
  | refuse i b c p adm => exact h.dropping p (charged_ge hf adm i b.1)
  | drop i b p => exact h.dropping p fun _ _ _ => le_rfl
theorem sound (hf : w.format ∈ formats) (drops : w.drops) (hears : w.hears) (h : Later w start σ) : Sound w σ := by
  induction h with
  | refl => exact sound_start
  | tail _ s ih => exact ih.step hf drops hears s

theorem marks : Marks := fun _ _ w σ hf ne d h r s => by
  have h := sound hf d h r
  have all (i) := (h.count i s).1.trans (Nat.cast_le.2 (h.count i s).2)
  obtain ⟨i, hi⟩ := ne s
  exact ⟨le_trans (Set.encard_le_encard (t := {n | w.set n = s ∧ σ.marked i n}) fun n q => have ⟨e, j, y, c⟩ := q; ⟨e, h.marked i (n, j) (by simp [c i (by rwa [World.members, e])])⟩) (all i),
    fun f => le_trans (Set.encard_le_encard (t := {n | w.set n = s ∧ σ.marked i n}) fun n q => ⟨q.1, (h.opened i n (q.2 i (q.1 ▸ hi))).1 f⟩) (all i),
    fun n l => have ⟨j, m⟩ := ne (w.set n); (h.opened j n (l j m)).2⟩
theorem ledgers : Ledgers := fun _ _ w σ hf ne d h r n L nd rel => by
  have h := sound hf d h r
  obtain ⟨i, hi⟩ := ne (w.set n)
  have := Glaze.Game.Joined.Counted.bounds _ hf w.bound (L.map fun x => w.pick (n, x.1) x.2.1 x.2.2)
    (fun c m => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m; exact h.fit i _ _ _ (rel x hx i hi).1 (rel x hx i hi).2)
    fun z => by simpa only [List.map_map, comp_def] using (h.sums i n z L nd fun x hx => rel x hx i hi).2
  simpa only [List.map_map, comp_def, List.length_map] using this
theorem Waits.pending (ne : ∀ s, (w.honest s).Nonempty) {b} (h : Waits w σ b) : ∃ x ∈ w.members b, σ.Pending x b := by
  obtain ⟨⟨y, c⟩, no, same, kept⟩ := h
  obtain ⟨i, hi⟩ := ne (w.set b.1)
  by_contra! all
  have some' (x) (m : x ∈ w.members b) : ∃ k, σ.answer x b = some k := Option.ne_none_iff_exists'.1 fun e => all x m ⟨by simp [c x m], e, kept x m⟩
  obtain ⟨k, hk⟩ := some' i hi
  exact no y k fun x m => ⟨c x m, by obtain ⟨k', e⟩ := some' x m; rw [e, same x m i hi k' e k hk]⟩
theorem lone : Reached fun w σ => ∀ b b', w.Lane b b' → Waits w σ b → Waits w σ b' → b = b' := fun _ _ w σ hf ne d h r b b' l a a' => by
  have h := sound hf d h r
  obtain ⟨x, mx, px⟩ := a.pending ne
  obtain ⟨y, my, py⟩ := a'.pending ne
  obtain ⟨⟨_, c⟩, -, -, k⟩ := a
  obtain ⟨⟨_, c'⟩, -, -, k'⟩ := a'
  by_contra n
  have mx' := lane_members l ▸ mx; have my' := lane_members l ▸ my
  exact h.cycle x y b b' l px (fun e => n (h.one x b b' l px ⟨by simp [c' x mx'], e, k' x mx'⟩)) py fun e => n (h.one y b b' l ⟨by simp [c y my'], e, k y my'⟩ py)
theorem lanes : Lanes := fun P S w σ hf ne d h r => ⟨lone P S w σ hf ne d h r, fun pos s => by
  have inj : Set.InjOn (fun b : Block => (b.1, b.2 % w.lanes)) {b : Block | w.set b.1 = s ∧ Waits w σ b} := fun b hb b' hb' e =>
    lone P S w σ hf ne d h r b b' ⟨congrArg (·.1) e, congrArg (·.2) e⟩ hb.2 hb'.2
  have a := (marks P S w σ hf ne d h r s).1
  rw [← inj.encard_image]
  refine (Set.encard_le_encard (t := {n | w.set n = s ∧ ∃ j, Complete w σ (n, j)} ×ˢ (Finset.range w.lanes : Set ℕ)) ?_).trans ?_
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨⟨hb.1, b.2, hb.2.1⟩, by simpa using Nat.mod_lt _ pos⟩
  · rw [Set.encard_prod, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]; gcongr⟩
theorem closes : Closes := fun _ _ w σ hf ne d h r σ' b y k l rel => by
  have h' := sound hf d h (r.trans l)
  have g := l.grows
  obtain ⟨i, hi⟩ := ne (w.set b.1)
  have same (y' k') (r' : Released w σ b y' k') : (y', k') = (y, k) := by
    cases (g.1 _ _ _ (r' i hi).1).symm.trans (rel i hi).1; cases (g.2 _ _ _ (r' i hi).2).symm.trans (rel i hi).2; rfl
  refine ⟨fun c n => by_contra fun no => n ⟨c, fun y' k' r' => no (by cases same y' k' r'; exact r'), fun x mx z mz a ha a' ha' => ?_, fun x mx dx => ?_⟩, same⟩
  · cases (g.2 _ _ _ ha).symm.trans (rel x mx).2; cases (g.2 _ _ _ ha').symm.trans (rel z mz).2; rfl
  · exact (h'.heard x b (by simp [(rel x mx).2])).2.1 (g.3 _ _ dx)
theorem next : Reached fun w σ => ∀ σ' b, Step w σ σ' → (∀ y k, Released w σ' b y k → ¬ Released w σ b y k → Waits w σ b ∧ Admissible w.format.1 w.format.2.1 (w.pick b y k)) ∧
    (Waits w σ' b → ¬ Waits w σ b → ¬ Complete w σ b) := fun _ _ w σ hf ne d hr r σ' b s => by
  have h := sound hf d hr r
  have h' := h.step hf d hr s
  have g := s.grows
  obtain ⟨i, hi⟩ := ne (w.set b.1)
  refine ⟨fun y k rel no => ⟨by_contra fun n => no ((closes _ _ w σ hf ne d hr r σ' b y k (.single s) rel).1 ⟨y, fun x mx => ?_⟩ n), h'.fit i b y k (rel i hi).1 (rel i hi).2⟩, fun a n c => n ⟨c, fun y k rel => ?_, ?_, ?_⟩⟩
  · have : σ.content x b ≠ none := by
      cases s with
      | bind j c z => exact h.sent x b ((h.heard i b (by simp [show σ.answer i b = some k from (rel i hi).2])).2.2 x mx)
      | _ => simp [show σ.content x b = some y from (rel x mx).1]
    obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 this
    rw [e, ← (rel x mx).1, g.1 _ _ _ e]
  · exact a.2.1 y k fun x mx => ⟨g.1 _ _ _ (rel x mx).1, g.2 _ _ _ (rel x mx).2⟩
  · exact fun x mx z mz k e k' e' => a.2.2.1 x mx z mz k (g.2 _ _ _ e) k' (g.2 _ _ _ e')
  · exact fun x mx dx => a.2.2.2 x mx (g.3 _ _ dx)
theorem order : Order := fun P S w σ hf ne d h r σ' b => ⟨next P S w σ hf ne d h r σ' b, fun l c => ⟨c.imp fun y e i m => l.grows.content i b y (e i m), fun n => by
  induction l with
  | refl => exact n
  | tail l s ih => exact fun a => have ⟨y, e⟩ := c; (next P S w _ hf ne d h (r.trans l) _ b s).2 a ih ⟨y, fun i m => (Later.grows l).content i b y (e i m)⟩⟩⟩
end SetCounts.Rules
