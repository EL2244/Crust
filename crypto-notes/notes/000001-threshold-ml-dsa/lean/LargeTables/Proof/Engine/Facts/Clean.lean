import LargeTables.Proof.Engine.Facts.Base

/-! Facts on states with no clash. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Peeks
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {s s' : Pub G} {τ τ' : Log G}

/-- No two calls have given one digest. -/
def Pub.Apart (z : Pub G) : Prop := ∀ y a y' a' g, z.tab y = some a → z.tab y' = some a' → gives y a = some g → gives y' a' = some g → y = y'
theorem apart_hashed {z a} (ha : s.Agrees z a) (h : s.Apart) (c : ¬ (s.hashed X z a).clash) : (s.hashed X z a).Apart := by
  have key {y b g} (e : s.tab y = some b) (u : gives y b = some g) (v : gives z a = some g) : y = z := by
    rcases w : s.tab z with _ | a'
    · exact absurd (.inr ⟨w, g, v, .inl ⟨y, b, e, u⟩⟩) c
    · exact h y b z a' g e w u (ha a' w ▸ v)
  intro y b y' b' g e e' u u'
  by_cases k : y = z <;> by_cases k' : y' = z
  · rw [k, k']
  · subst k; simp only [Pub.hashed, update_self, update_of_ne k'] at e e'; cases e; exact (key e' u' u).symm
  · subst k'; simp only [Pub.hashed, update_self, update_of_ne k] at e e'; cases e'; exact key e u u'
  · simp only [Pub.hashed, update_of_ne k, update_of_ne k'] at e e'; exact h y b y' b' g e e' u u'
theorem Took.apart {L e o} (k : Took X L s e o s') (h : s.Apart) (c : ¬ s'.clash) : s'.Apart := by
  rcases k.state with rfl | ⟨z, a, g, rfl⟩; exacts [h, apart_hashed g h c]
theorem Step.apart {c r} (k : Step C C' X s τ c r s' τ') (h : s.Apart) (w : ¬ s'.clash) : s'.Apart := by
  cases k with
  | hash z a g => exact apart_hashed g h w
  | start i x priv y rid m p s₁ _ _ _ a _ e => subst e; exact apart_hashed a h w
  | stopped i n e p b s₁ _ _ _ k => exact k.apart h w
  | sent i n e p b L s₁ m s₂ _ _ _ k _ e => subst e; exact k.apart h w
  | first i n e p b L s₁ s₂ m r _ _ _ k _ e f => subst e; exact k.apart h w
  | later i n e p b L s₁ s₂ r _ _ _ k _ e => subst e; exact k.apart h w
  | _ => exact h
theorem digest_zero (p : Past G) : p.digest 0 = p.L.rid := rfl
/-- The call that gives a digest of a run. -/
theorem RunBase.giver {j n p a i} (b : RunBase C X s j n p a) (hi : i + 1 ≤ p.trail.length) :
    ∃ e c, p.L.seen[i]? = some (e, c) ∧ s.tab (.chain i (p.digest i) e) = some (p.digest (i + 1), c) := by
  have : i < p.L.seen.length := by rw [← b.shaped.trail]; omega
  exact ⟨p.L.seen[i].1, p.L.seen[i].2, by simp, b.tabled.chain _ _ _ (by simp)⟩
theorem views (h : s.Apart) {j n p a l n' p' a'} (b : RunBase C X s j n p a) (b' : RunBase C X s l n' p' a') : ∀ i i', i ≤ p.trail.length → i' ≤ p'.trail.length →
    p.digest i = p'.digest i' → i = i' ∧ p.L.rid = p'.L.rid ∧ p.L.seen.take i = p'.L.seen.take i ∧ ∀ m ≤ i, p.digest m = p'.digest m
  | 0, 0, _, _, e => ⟨rfl, e, rfl, fun m hm => by rw [Nat.le_zero.1 hm]; exact e⟩
  | 0, i' + 1, _, hi, e => by
    obtain ⟨x, -, -, -, u, -⟩ := b.named; obtain ⟨e', c, -, v⟩ := b'.giver hi
    cases h _ _ _ _ _ u v rfl (congrArg some e.symm)
  | i + 1, 0, hi, _, e => by
    obtain ⟨x, -, -, -, u, -⟩ := b'.named; obtain ⟨e', c, -, v⟩ := b.giver hi
    cases h _ _ _ _ _ u v rfl (congrArg some e)
  | i + 1, i' + 1, hi, hi', e => by
    obtain ⟨e₁, c₁, u₁, v₁⟩ := b.giver hi; obtain ⟨e₂, c₂, u₂, v₂⟩ := b'.giver hi'
    have := h _ _ _ _ _ v₁ v₂ rfl (congrArg some e.symm)
    simp only [LargeTables.Setting.Hash.chain.injEq] at this
    obtain ⟨rfl, w, rfl⟩ := this
    obtain ⟨-, r, t, d⟩ := views h b b' i i (by omega) (by omega) w
    rw [w, v₂] at v₁
    simp only [Option.some.injEq, Prod.mk.injEq] at v₁
    refine ⟨rfl, r, by rw [List.take_add_one, List.take_add_one, t, u₁, u₂, v₁.2], fun m hm => ?_⟩
    rcases Nat.le_succ_iff.1 hm with c | rfl; exacts [d m c, e]
theorem same_name (h : s.Apart) {x x' rid} (u : s.tab (.name x) = some rid) (v : s.tab (.name x') = some rid) : x = x' := by
  cases h _ _ _ _ _ u v rfl rfl; rfl
theorem same_prog (h : s.Apart) {j n p a l n' p' a'} (b : RunBase C X s j n p a) (b' : RunBase C X s l n' p' a') (e : p.L.rid = p'.L.rid) :
    p.L.prog = p'.L.prog := by
  obtain ⟨x, y, a₁, a₂, a₃, -⟩ := b.named; obtain ⟨x', y', b₁, b₂, b₃, -⟩ := b'.named
  obtain rfl := same_name h a₃ (e ▸ b₃)
  cases a₁.symm.trans b₁; exact a₂.symm.trans b₂
theorem past_iff {rid j p} : s.past rid j = some p ↔ ∃ n a, s.run rid j = some n ∧ s.runs j n = some (p, a) := by
  simp only [Pub.past, Option.map_eq_some_iff, Option.bind_eq_some_iff]
  exact ⟨fun ⟨⟨_, a⟩, ⟨n, x, y⟩, z⟩ => ⟨n, a, x, z ▸ y⟩, fun ⟨n, a, x, y⟩ => ⟨(p, a), ⟨n, x, y⟩, rfl⟩⟩
theorem Base.past_rid (h : Base C X s) {rid j p} (e : s.past rid j = some p) : p.L.rid = rid := by
  obtain ⟨n, a, x, y⟩ := past_iff.1 e; obtain ⟨q, b, u, v⟩ := h.run _ _ _ x; cases y.symm.trans u; exact v

/-- A party runs a name once, and outputs come from the first pass on one name. -/
structure Clean (z : Pub G) : Prop where
  apart : z.Apart
  named : ∀ j n p a, z.runs j n = some (p, a) → z.run p.L.rid j = some n
  first : ∀ rid g, z.first rid = some g → ∃ j n p, z.runs j n = some (p, .passed) ∧ p.L.rid = rid ∧ p.L.now = g
  made : ∀ g m, z.made g = some m → ∃ rid, z.first rid = some g
theorem Clean.past (h : Clean s) {j n p a} (e : s.runs j n = some (p, a)) : s.past p.L.rid j = some p := past_iff.2 ⟨n, a, h.named j n p a e, e⟩
/-- At a start with no clash the party has no run on the name. -/
theorem fresh_name (h : Base C X s) {i x y rid} (hx : X x = some y) (hs : s.salts.newest i = some (y.salt i)) (ha : s.Agrees (.name x) rid)
    (ap : (s.hashed X (.name x) rid).Apart) (c : ¬ s.clash) {n p a} (e : s.runs i n = some (p, a)) : p.L.rid ≠ rid := by
  intro r
  obtain ⟨x', y', a₁, -, a₃, -, a₅⟩ := (h.runs _ _ _ _ e).named
  obtain rfl : x' = x := same_name ap (r ▸ (later_hashed ha).tab _ _ a₃) (by simp [Pub.hashed])
  cases hx.symm.trans a₁; exact a₅ c hs
/-- A step keeps run, first and made, or it is a start or a first pass. -/
theorem Step.clean {c r} (k : Step C C' X s τ c r s' τ') (b : Base C X s) (h : Clean s) (w : ¬ s'.clash) : Clean s' := by
  obtain ⟨b', go⟩ := k.base b
  have ap := k.apart h.apart w
  have fs (e : s'.first = s.first) : ∀ rid g, s'.first rid = some g → ∃ j n p, s'.runs j n = some (p, .passed) ∧ p.L.rid = rid ∧ p.L.now = g := fun rid g u => by
    obtain ⟨j, n, p, a₁, a₂⟩ := h.first rid g (e ▸ u)
    obtain ⟨p', a', v, -, t, -⟩ := go.runs _ _ _ _ a₁
    obtain ⟨rfl, rfl⟩ := t (by simp); exact ⟨j, n, _, v, a₂⟩
  have nm {i n p p' a} (hp : s.runs i n = some (p, .live)) (e₃ : s'.runs = put s.runs i n (some (p', a))) (e₄ : s'.run = s.run) (r : p'.L.rid = p.L.rid) :
      ∀ j n p a, s'.runs j n = some (p, a) → s'.run p.L.rid j = some n := fun j m q c e => by
    rw [e₃] at e; rw [e₄]
    rcases put_cases s.runs i n (some (p', a)) j m with ⟨rfl, rfl, v⟩ | ⟨-, v⟩
    · cases v.symm.trans e; rw [r]; exact h.named _ _ _ _ hp
    · exact h.named _ _ _ _ (v ▸ e)
  cases k with
  | start i x priv y rid m p s₁ hx hs _ ha hp e =>
    subst e
    refine ⟨ap, fun j n q a e => ?_, fs rfl, h.made⟩
    change update s.run p.L.rid (update (s.run p.L.rid) i (some (s.salts.count i))) q.L.rid j = _
    rcases put_cases s.runs i (s.salts.count i) (some (p, .live)) j n with ⟨rfl, rfl, v⟩ | ⟨-, v⟩
    · cases v.symm.trans e; simp
    · have e' : s.runs j n = some (q, a) := v ▸ e
      by_cases t : q.L.rid = p.L.rid
      · rw [t, update_self, update_of_ne, ← t, h.named _ _ _ _ e']
        rintro rfl; exact fresh_name b hx hs ha ap (fun u => w (.inl u)) e' (t.trans (by rw [hp]; rfl))
      · rw [update_of_ne t, h.named _ _ _ _ e']
  | undue i n e p hp | failed i n e p _ hp => exact ⟨ap, nm hp rfl rfl rfl, fs rfl, h.made⟩
  | stopped i n e p _ s₁ hp _ _ k => rw [k.frame] at *; exact ⟨ap, nm hp rfl rfl rfl, fs rfl, h.made⟩
  | sent i n e p _ L s₁ m s₂ hp d _ k _ e' => subst e'; have := k.next.2.1; rw [k.frame] at ap nm fs ⊢; exact ⟨ap, nm hp rfl rfl this, fs rfl, h.made⟩
  | later i n e p _ L s₁ s₂ r hp d _ k _ e' => subst e'; have := k.next.2.1; rw [k.frame] at ap nm fs ⊢; exact ⟨ap, nm hp rfl rfl this, fs rfl, h.made⟩
  | first i n e p _ L s₁ s₂ m r hp d _ k _ e' f =>
    subst e'; have := k.next.2.1; rw [k.frame] at ap nm go f ⊢
    refine ⟨ap, nm hp rfl rfl this, fun rid g u => ?_, fun g o u => ?_⟩
    · change update s.first L.rid (some L.now) rid = _ at u
      by_cases t : rid = L.rid
      · subst t; rw [update_self] at u; cases u; exact ⟨i, n, p.next L, put_self .., rfl, rfl⟩
      · rw [update_of_ne t] at u
        obtain ⟨j, n, p, a₁, a₂⟩ := h.first rid g u
        obtain ⟨p', a', v, -, t, -⟩ := go.runs _ _ _ _ a₁
        obtain ⟨rfl, rfl⟩ := t (by simp); exact ⟨j, n, _, v, a₂⟩
    · change update s.made L.now ((s.made L.now).or m) g = _ at u
      change ∃ rid, update s.first L.rid (some L.now) rid = _
      by_cases t : g = L.now
      · exact ⟨L.rid, by rw [update_self, t]⟩
      · rw [update_of_ne t] at u
        obtain ⟨rid, v⟩ := h.made g o u
        exact ⟨rid, by rw [update_of_ne, v]; rintro rfl; cases (show s.first L.rid = none from f).symm.trans v⟩
  | _ => exact ⟨ap, h.named, h.first, h.made⟩
theorem Reach.clean {z τ} (h : Reach C C' X z τ) : ¬ z.clash → Clean z :=
  h.steps (I := fun z _ => ¬ z.clash → Clean z) (fun _ => ⟨by simp [Pub.Apart], by simp, by simp, by simp⟩)
    fun _ _ _ _ _ _ r b k w => k.clean r.base (b fun u => w (k.grows.clash u)) w
/-- The runs on a name go on. -/
theorem Goes.past (go : Goes s s') (b : Base C X s) (h : Clean s') {rid j p} (e : s.past rid j = some p) : ∃ p', s'.past rid j = some p' ∧ p.Le p' := by
  have r := b.past_rid e
  obtain ⟨n, a, -, y⟩ := past_iff.1 e
  obtain ⟨p', a', v, le, -⟩ := go.runs _ _ _ _ y
  exact ⟨p', by rw [← r, le.rid]; exact h.past v, le⟩

end LargeTables.Engine
