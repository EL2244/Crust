import Glaze.Counted.Proof.Game
/-! # Lemmas B1 and B2 (a) of proofs/glaze-counted.md from the invariant -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {κ : Count} {g g' : Config (counted Γ κ)} {i : Party Γ.ρ} {id : Sid} {b : ℕ}

theorem always {P : ∀ {Γ : Setting} (κ : Count), Config (counted Γ κ) → Prop} (h : ∀ {Γ : Setting} (κ : Count) (g : Config (counted Γ κ)), Good g → P κ g) : Always P :=
  fun _ κ _ _ _ _ => leaves_iff.2 fun r u => h κ r.2 (play_good u).1
theorem mem_crew : i ∈ crew g id ↔ ∃ q, g.shared id = some q ∧ i ∈ q.set ∧ ¬ g.log.Corrupt i := by
  rw [crew]; cases g.shared id <;> simp
/-- The pool of an honest party is the pool of the check. -/
theorem Good.held (h : Good g) (hi : ¬ g.log.Corrupt i) {p q} (hp : (side g i).books id = some p) (hq : g.shared id = some q) : p.set = q.set ∧ p.order = q.order := by
  obtain ⟨q', e, s, o⟩ := h.tie i hi id p hp
  cases hq.symm.trans e; exact ⟨s.symm, o.symm⟩
theorem Good.flagged (h : Good g) (l : κ.limits) (hi : ¬ g.log.Corrupt i) (S) {X : Set Sid} (hX : ∀ id ∈ X, OfSet g id S ∧ id ∈ (side g i).tally.flags) : X.encard ≤ κ.pools := by
  have o := h.own i hi
  refine (Set.encard_le_encard (t := ↑{id ∈ (side g i).tally.flags | ∃ p, (side g i).books id = some p ∧ p.set = S}) fun id hid => ?_).trans ?_
  · obtain ⟨⟨q, a, s⟩, f⟩ := hX id hid
    obtain ⟨p, c⟩ := Option.ne_none_iff_exists'.1 (o.flagged id f)
    exact mem_coe.2 (mem_filter.2 ⟨f, p, c, (h.held hi c a).1.trans s⟩)
  · rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (o.count S).1.trans ((o.count S).2 l)
/-- If each pool of a family has a flag at one honest party, which depends on the set alone, a set has few of them. -/
theorem Good.few (h : Good g) (l : κ.limits) (S) {X : Set Sid} (hX : ∀ id ∈ X, OfSet g id S ∧ ∃ i : Party Γ.ρ, (crew g id).min = i ∧ id ∈ (side g i).tally.flags) : X.encard ≤ κ.pools := by
  obtain rfl | ⟨id₀, h₀⟩ := X.eq_empty_or_nonempty
  · simp
  obtain ⟨⟨q₀, a₀, s₀⟩, i, m₀, -⟩ := hX id₀ h₀
  obtain ⟨-, -, -, hi⟩ := mem_crew.1 (mem_of_min m₀)
  refine h.flagged l hi S fun id hid => ⟨(hX id hid).1, ?_⟩
  obtain ⟨⟨q, a, s⟩, j, m, f⟩ := hX id hid
  have : crew g id = crew g id₀ := by simp only [crew, Option.mem_def.1 a, Option.mem_def.1 a₀, Option.elim, s, s₀]
  rw [this, m₀] at m
  exact WithTop.coe_inj.1 m ▸ f
theorem Complete.led (c : Complete g id b) : Led g id b := have ⟨i, e⟩ := min_of_nonempty c.1; ⟨i, e, c.2 i (mem_of_min e)⟩
theorem Good.led (h : Good g) (c : Led g id b) : (∃ i : Party Γ.ρ, (crew g id).min = i ∧ id ∈ (side g i).tally.flags) ∧
    ∃ q, g.shared id = some q ∧ #q.set = Γ.ρ.T ∧ b < q.order.blocks ∧ q.order.size ≤ κ.most := by
  obtain ⟨i, m, c⟩ := c
  obtain ⟨q, a, -, hi⟩ := mem_crew.1 (mem_of_min m)
  obtain ⟨f, -, p, e, lt⟩ := (h.own i hi).bound id b c
  obtain ⟨-, n, s, -⟩ := (h.own i hi).pool id p e
  obtain ⟨u, v⟩ := h.held hi e a
  exact ⟨⟨i, m, f⟩, q, a, u ▸ n, v ▸ lt, v ▸ s⟩
theorem Good.shown (h : Good g) (e : κ.early) (c : TossShown g id) : (∃ i : Party Γ.ρ, (crew g id).min = i ∧ id ∈ (side g i).tally.flags) ∧
    ∃ q, g.shared id = some q ∧ #q.set = Γ.ρ.T ∧ q.order.size ≤ κ.most := by
  obtain ⟨ne, q, a, t⟩ := c
  obtain ⟨i, m⟩ := min_of_nonempty ne
  obtain ⟨q', a', mem, hi⟩ := mem_crew.1 (mem_of_min m)
  cases (Option.mem_def.1 a).symm.trans a'
  obtain ⟨p, c⟩ := Option.ne_none_iff_exists'.1 (h.entered i hi id q a (h.full id q a t i mem))
  obtain ⟨-, n, s, f, -⟩ := (h.own i hi).pool id p c
  obtain ⟨u, v⟩ := h.held hi c a
  exact ⟨⟨i, m, f e⟩, q, a, u ▸ n, v ▸ s⟩
theorem marks : Marks := always fun κ g h l => ⟨fun S => h.few l S fun _ ⟨a, _, c⟩ => ⟨a, (h.led c.led).1⟩, fun _ _ c => (h.led c.led).2,
  fun i S hi => h.flagged l hi S fun id ⟨a, b, c⟩ => ⟨a, ((h.own i hi).bound id b c).1⟩, fun e S => h.few l S fun _ ⟨a, c⟩ => ⟨a, (h.shown e c).1⟩⟩
theorem Good.ledger (h : Good g) (t : κ.tests) (hi : ¬ g.log.Corrupt i) (id) (F : Finset ℕ) (c : ℕ → Chal) (d : ∀ b ∈ F, ∃ y, answer g id b i = some (y, c b)) :
    (∀ b ∈ F, Fit (c b)) ∧ (∀ j, ∑ b ∈ F, power (c b) j ≤ κ.bound) ∧ #F ≤ κ.bound / 49 := by
  have fit (b) (hb : b ∈ F) : Fit (c b) := have ⟨_, e⟩ := d b hb; ((h.own i hi).answered id b _ e).2.1
  have := bounds (49, 4476, 556) (by simp [formats]) κ.bound (F.toList.map c) (fun x hx => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact fit b (mem_toList.1 hb)) fun z => by
    rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, coe_toList]; exact ((h.own i hi).sums id F c d z).2 t
  refine ⟨fit, fun j => ?_, by simpa using this.2⟩
  have a := this.1 j
  rwa [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, coe_toList] at a
theorem ledgers : Ledgers := always fun _ _ h t _ hi => h.ledger t hi
/-- At a block that waits, each honest member has it open or has answered it, and one has it open. -/
theorem Good.waits (h : Good g) (c : Waits g id b) : (∀ i ∈ crew g id, (side g i).Open id b ∨ answer g id b i ≠ none) ∧ ∃ i ∈ crew g id, (side g i).Open id b := by
  obtain ⟨⟨ne, all⟩, unreleased, ⟨y, one⟩, kept⟩ := c
  have each (i) (hi : i ∈ crew g id) : (side g i).Open id b ∨ answer g id b i ≠ none :=
    have ⟨_, _, _, hb⟩ := mem_crew.1 hi; ((h.own i hb).bound id b (all i hi)).2.1.imp_right fun s n => kept i hi ⟨n, s⟩
  refine ⟨each, by_contra fun n => unreleased y ⟨ne, fun i hi => ?_⟩⟩
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 ((each i hi).resolve_left fun o => n ⟨i, hi, o⟩)
  exact ⟨x.2, one i hi x e ▸ e⟩
theorem lanes : Lanes := always fun κ g h d id b b' c c' e => by_contra fun ne => by
  obtain ⟨all, x, hx, ox⟩ := h.waits c
  obtain ⟨all', y, hy, oy⟩ := h.waits c'
  obtain ⟨_, -, -, bx⟩ := mem_crew.1 hx
  obtain ⟨_, -, -, by'⟩ := mem_crew.1 hy
  exact h.cross d x y bx by' id b b' ne e ox ((all' x hx).resolve_left fun o => ne ((h.own x bx).lane d id b b' ox o e)) oy
    ((all y hy).resolve_left fun o => ne ((h.own y by').lane d id b b' o oy e))
theorem closes : Closes := fun Γ κ C α β A A' _ => leaves_iff.2 fun r u id b y c n rel => by
  obtain ⟨⟨a, g⟩, u₁, u⟩ := reach_bind.1 u
  obtain ⟨⟨_, g'⟩, u₂, u⟩ := reach_bind.1 u
  cases reach_pure.1 u
  have h := (play_good u₁).1
  obtain ⟨bad, keep, stays⟩ := (via_good h u₂).2
  have same : crew g' id = crew g id := by
    obtain ⟨i, hi⟩ := c.1
    obtain ⟨q, a, -⟩ := mem_crew.1 hi
    obtain ⟨q', a', s, -⟩ := keep id q a
    exact ext fun j => mem_crew.trans (Iff.trans ⟨fun ⟨_, e, m, c⟩ => by cases a'.symm.trans e; exact ⟨q, a, s ▸ m, bad ▸ c⟩, fun ⟨_, e, m, c⟩ => by cases a.symm.trans e; exact ⟨q', a', s ▸ m, bad ▸ c⟩⟩ mem_crew.symm)
  have kept (i) (hi : i ∈ crew g id) {x} (e : answer g id b i = some x) : answer g' id b i = some x :=
    have ⟨_, _, _, hb⟩ := mem_crew.1 hi; (stays i id b ((h.own i hb).answered id b x e).2.2).2.trans e
  have label (i) (hi : i ∈ crew g id) (x) (e : x ∈ answer g id b i) : x.1 = y := by
    obtain ⟨_, f⟩ := rel.2 i (same ▸ hi)
    cases (kept i hi e).symm.trans f; rfl
  by_contra unreleased
  refine n ⟨c, fun y' r => unreleased ?_, ⟨y, label⟩, fun i hi d => ?_⟩
  · obtain ⟨i, hi⟩ := r.1
    obtain ⟨_, e⟩ := r.2 i hi
    exact (label i hi _ e : y' = y) ▸ r
  · obtain ⟨_, f⟩ := rel.2 i (same ▸ hi)
    cases ((stays i id b d.2).2.trans d.1).symm.trans f
/-- A sum over pools, each of a set of `T` parties, with few pools for each set. -/
theorem sum_pools {I : Finset Sid} {W : Sid → ℕ} {M : ℕ} (hI : ∀ id ∈ I, (∃ q, g.shared id = some q ∧ #q.set = Γ.ρ.T) ∧ W id ≤ M) (few : ∀ S, {id | id ∈ I ∧ OfSet g id S}.encard ≤ κ.pools) :
    ∑ id ∈ I, W id ≤ M * κ.pools * Γ.ρ.N.choose Γ.ρ.T := by
  have : #I ≤ κ.pools * #(powersetCard Γ.ρ.T (univ : Finset (Party Γ.ρ))) := card_le_mul_card_image_of_maps_to (f := fun id => (g.shared id).elim ∅ (·.set))
    (fun id hid => by obtain ⟨⟨q, a, n⟩, -⟩ := hI id hid; simp [a, n]) _ fun S _ => by
      have := few S
      rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
      refine (Set.encard_le_encard fun id hid => ?_).trans this
      obtain ⟨a, e⟩ := mem_filter.1 (mem_coe.1 hid)
      obtain ⟨⟨q, c, -⟩, -⟩ := hI id a
      exact ⟨a, q, c, by simpa [c] using e⟩
  rw [card_powersetCard, card_univ, Fintype.card_fin] at this
  exact (sum_le_card_nsmul _ _ M fun id hid => (hI id hid).2).trans (by rw [smul_eq_mul, mul_comm, mul_assoc]; exact Nat.mul_le_mul_left _ this)
theorem sum_blocks (h : Good g) (l : κ.limits) {F : Finset (Sid × ℕ)} {w : Sid × ℕ → ℕ} {M : ℕ} (led : ∀ x ∈ F, Led g x.1 x.2) (one : ∀ x ∈ F, ∑ y ∈ F with y.1 = x.1, w y ≤ M) :
    ∑ x ∈ F, w x ≤ M * κ.pools * Γ.ρ.N.choose Γ.ρ.T := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := F.image Prod.fst) fun x hx => mem_image_of_mem _ hx]
  refine sum_pools (fun id hid => ?_) fun S => h.few l S fun id ⟨hid, a⟩ => ⟨a, ?_⟩ <;> obtain ⟨x, hx, rfl⟩ := mem_image.1 hid
  · obtain ⟨q, a, n, -⟩ := (h.led (led x hx)).2
    exact ⟨⟨q, a, n⟩, one x hx⟩
  · exact (h.led (led x hx)).1
theorem card_fiber (F : Finset (Sid × ℕ)) (id : Sid) : #{y ∈ F | y.1 = id} = #(({y ∈ F | y.1 = id} : Finset _).image Prod.snd) :=
  (card_image_of_injOn fun x hx y hy e => Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) e).symm
theorem counts : Counts := always fun {Γ} κ g h l => by
  refine ⟨fun t F rel => ?_, fun F c => ?_, fun e F c => ?_⟩
  · have led (x) (hx : x ∈ F) : Complete g x.1 x.2 := have ⟨_, r⟩ := rel x hx; ⟨r.1, fun i hi =>
      have ⟨_, e⟩ := r.2 i hi; have ⟨_, _, _, hb⟩ := mem_crew.1 hi; ((h.own i hb).answered _ _ _ e).1⟩
    rw [card_eq_sum_ones, Count.Qr, mul_comm, ← mul_assoc]
    refine sum_blocks h l (fun x hx => (led x hx).led) fun x hx => ?_
    obtain ⟨i, hi⟩ := (led x hx).1
    obtain ⟨_, -, -, hb⟩ := mem_crew.1 hi
    rw [← card_eq_sum_ones, card_fiber]
    refine (h.ledger t hb x.1 _ (fun b => (answer g x.1 b i).elim 0 (·.2)) fun b hb => ?_).2.2
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    obtain ⟨hy, e⟩ := mem_filter.1 hy
    obtain ⟨v, r⟩ := rel y hy
    obtain ⟨c, f⟩ := r.2 i (e ▸ hi)
    rw [e] at f
    exact ⟨v, by rw [f]; rfl⟩
  · have led (x) (hx : x ∈ F) : Led g x.1 x.2 := (c x hx).elim Complete.led id
    refine sum_blocks h l led fun x hx => ?_
    obtain ⟨q, a, -, -, s⟩ := (h.led (led x hx)).2
    rw [sum_congr rfl fun y hy => show length g y.1 = q.order.K by rw [(mem_filter.1 hy).2, length, a]; rfl, sum_const, card_fiber, smul_eq_mul]
    refine (Nat.mul_le_mul_right _ ((card_le_card fun b hb => ?_).trans (card_range q.order.blocks).le)).trans s
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
    obtain ⟨hy, e⟩ := mem_filter.1 hy
    obtain ⟨q', a', -, lt, -⟩ := (h.led (led y hy)).2
    rw [e, a] at a'; cases a'
    exact mem_range.2 lt
  · refine sum_pools (fun id hid => ?_) fun S => h.few l S fun id ⟨hid, a⟩ => ⟨a, (h.shown e (c id hid)).1⟩
    obtain ⟨q, a, n, s⟩ := (h.shown e (c id hid)).2
    exact ⟨⟨q, a, n⟩, by rw [a]; exact s⟩

end Glaze.Game.Joined.Counted
