import RimeCapped.Levers.Proof.Any.Front.Rel
/-! # Any T of N: records agree if no digests collide -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (Hidden)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {b : ℕ} {t : St G} {ω : Hidden G.ρ} {T T' : Table D} {g g' vw vw' x : Dig} {u v : Rec G}

/-! ## The table of the middle game lies in the other -/
theorem Base.open_of_some (h : Base a b t ω T T') {z : Spot G} {o : Val D z} (e : T' z = some o) : ¬ Covered t ω z := fun c => by
  rw [h.blank z c] at e; cases e
theorem Base.sub (h : Base a b t ω T T') : Grows T' T := fun z _ e => (h.same z (h.open_of_some e)).trans e
theorem Grows.size (h : Grows T' T) : Tab.size T' ≤ Tab.size T := Set.encard_le_encard fun z (c : T' z ≠ none) (e : T z = none) => by
  obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 c
  rw [h z o ho] at e; cases e
theorem Base.size' (h : Base a b t ω T T') : Tab.size T' ≤ b := h.sub.size.trans h.size
theorem Clean.of_grows (hc : Clean T) (h : Grows T' T) : Clean T' := fun z z' o o' m e e' => hc z z' o o' m (h _ _ e) (h _ _ e')
theorem Base.clean' (h : Base a b t ω T T') : Clean T' := h.clean.of_grows h.sub
theorem St.Shape.named (hs : t.Shape) (hu : u ∈ t.all) : ∃ g, t.gid = some g := Option.isSome_iff_exists.1 (hs.gid (Nat.zero_lt_of_lt (hs.lt u hu)))

/-! ## Equal values come from equal cells -/
namespace Clean
theorem low (hc : Clean T) {l l' y y' p p'} (e : T.low g l y = some (x, p)) (e' : T.low g' l' y' = some (x, p')) :
    g = g' ∧ l = l' ∧ y = y' ∧ p = p' := by
  cases hc _ _ _ _ _ e e' rfl rfl
  exact ⟨rfl, rfl, rfl, (Prod.mk.inj (Option.some.inj (e.symm.trans e'))).2⟩
theorem high (hc : Clean T) {l l' y y' p p'} (e : T.high g l y = some (x, p)) (e' : T.high g' l' y' = some (x, p')) :
    g = g' ∧ l = l' ∧ y = y' ∧ p = p' := by
  cases hc _ _ _ _ _ e e' rfl rfl
  exact ⟨rfl, rfl, rfl, (Prod.mk.inj (Option.some.inj (e.symm.trans e'))).2⟩
theorem view (hc : Clean T) {F F' S S' list list' sums sums'} (e : Viewed T g F S list sums x) (e' : Viewed T g' F' S' list' sums' x) :
    S = S' ∧ list = list' ∧ sums = sums' ∧ F = F' := by
  obtain ⟨fd, a, b⟩ := e; obtain ⟨fd', a', b'⟩ := e'
  cases hc _ _ _ _ _ b b' rfl rfl
  cases hc _ _ _ _ _ a a' rfl rfl; exact ⟨rfl, rfl, rfl, rfl⟩
theorem view2 (hc : Clean T) {sds sds' es es'} (e : T.view2 vw sds es = some x) (e' : T.view2 vw' sds' es' = some x) :
    vw = vw' ∧ sds = sds' ∧ es = es' := by
  cases hc _ _ _ _ _ e e' rfl rfl; exact ⟨rfl, rfl, rfl⟩
theorem view3 (hc : Clean T) {mu mu' live live'} (e : T.view3 vw mu live = some x) (e' : T.view3 vw' mu' live' = some x) :
    vw = vw' ∧ mu = mu' ∧ live = live' := by
  cases hc _ _ _ _ _ e e' rfl rfl; exact ⟨rfl, rfl, rfl⟩
end Clean

/-! ## Records with equal views -/
theorem view_inj (hc : Clean T) (hu : Shown a g T u) (hv : Shown a g T v) (h : 2 ≤ u.passed) (h' : 2 ≤ v.passed) (e : u.vw = v.vw) :
    u.S = v.S ∧ u.list = v.list ∧ u.sums = v.sums ∧ u.file = v.file := by
  obtain ⟨S, a1, a2, -⟩ := hu.opened h
  obtain ⟨S', b1, b2, -⟩ := hv.opened h'
  obtain ⟨rfl, c⟩ := hc.view a2 (e ▸ b2)
  exact ⟨a1.trans b1.symm, c⟩
theorem view2_inj (hc : Clean T) (hu : Shown a g T u) (hv : Shown a g T v) (h : 3 ≤ u.passed) (h' : 3 ≤ v.passed) (e : u.vw' = v.vw') :
    u.vw = v.vw ∧ u.sds = v.sds ∧ u.es = v.es ∧ u.lows = v.lows ∧
      (u.pk = v.pk → ∀ j, ∀ k ∈ u.kept j, ∀ k' ∈ v.kept j, (u.es j = v.es j ∧ k.o = k'.o) ∧ k.I = k'.I) := by
  obtain ⟨S, hS, -⟩ := hu.opened (by omega)
  obtain ⟨S', hS', -⟩ := hv.opened (by omega)
  obtain ⟨a1, a2, a3⟩ := hu.refined h S hS
  obtain ⟨b1, b2, b3⟩ := hv.refined h' S' hS'
  obtain ⟨c1, c2, c3⟩ := hc.view2 a1 (e ▸ b1)
  obtain ⟨d1, d2, d3, d4⟩ := view_inj hc hu hv (by omega) (by omega) c1
  cases hS.symm.trans (d1.trans hS')
  have lows : u.lows = v.lows := funext fun m => by
    have := (a2 m).symm.trans (c2 ▸ b2 m)
    exact Option.some.inj (Prod.mk.inj (Option.some.inj this)).2
  refine ⟨c1, c2, c3, lows, fun pk j k hk k' hk' => ?_⟩
  obtain ⟨x, p1, keys, p2, p3⟩ := a3 j k hk
  obtain ⟨x', q1, keys', q2, q3⟩ := b3 j k' hk'
  cases Option.some.inj (p1.symm.trans (c3 ▸ q1))
  rw [← c1, ← c2] at q2
  cases p2.symm.trans q2
  rw [← d3, ← lows, ← pk, ← d4] at q3
  have := Prod.mk.inj (Option.some.inj (p3.symm.trans q3))
  exact ⟨⟨congrFun c3 j, this.1⟩, this.2⟩
theorem view3_inj (hc : Clean T) (hu : Shown a g T u) (hv : Shown a g T v) (h : 4 ≤ u.passed) (h' : 4 ≤ v.passed) (e : u.last = v.last) :
    u.vw' = v.vw' ∧ u.mu = v.mu ∧ u.live = v.live := hc.view3 (hu.revealed h).1 (e ▸ (hv.revealed h').1)
theorem Base.sound (h : Base a b t ω T T') : t.Sound := by
  refine ⟨h.cm, fun u hu v hv h2 h2' e => ?_, fun u hu v hv h4 h4' e => ?_⟩
  all_goals obtain ⟨g, hg⟩ := h.shape.named (St.mem_all hu)
  · obtain ⟨c1, c2, c3, c4⟩ := view_inj h.clean' (h.shown g hg u hu) (h.shown g hg v hv) h2 h2' e
    exact ⟨c1, c2, c3, (h.keyed u hu h2).trans (h.keyed v hv h2').symm, c4⟩
  · obtain ⟨c1, c2, c3⟩ := view3_inj h.clean' (h.shown g hg u hu) (h.shown g hg v hv) h4 h4' e
    obtain ⟨d1, -, -, d2, d3⟩ := view2_inj h.clean' (h.shown g hg u hu) (h.shown g hg v hv) (by omega) (by omega) c1
    exact ⟨d1, d2, c2, c3, d3 ((h.keyed u hu (by omega)).trans (h.keyed v hv (by omega)).symm)⟩
end RimeCapped.Levers.Any.Middle
