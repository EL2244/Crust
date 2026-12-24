import Graupel.Flat.Proof.Order.Ties
/-! # Flat Graupel: the requests of End and of R1 to R3 are allowed -/
noncomputable section
namespace Graupel.Flat.Order
open Classical Finset Function Common Scene
open Graupel.Proof.Hops.Core (muOf)
variable {E : Evaluator} {V : Scene E} {s : Record E} {st : State E} {r n : ℕ} {p : Secrets}

theorem soft_shake (y : Bytes) : V.Soft (fun o _ => o = shakeAt V.g y) ((Acts.asked V.F V.C p n).shake y) := .oracle _
theorem soft_digest (pk : PK) (m : Bytes) :
    V.Soft (fun μ _ => μ = muOf (shakeAt V.g) pk m) (digest (Acts.asked V.F V.C p n).shake pk m) :=
  (soft_shake _).bind fun _ => (soft_shake _).bind fun _ => .pure fun _ u v => by rw [u, v, muOf]
theorem soft_pick (μ : Bytes) (w : Rounded) :
    V.Soft (fun o _ => o = pickAt V.g V.table μ w) (pick (Acts.asked V.F V.C p n).shake V.table.A μ w) := by
  refine (Soft.each fun _ => soft_shake _).bind fun o => (Soft.each
    (Q := fun j c _ => c = sampleInBall (shakeAt V.g (take 48 (o j)))) fun _ => (soft_shake _).map fun _ _ u => u ▸ rfl).bind
    fun c => .pure fun _ u v => ?_
  obtain rfl := funext v; obtain rfl := funext u; rfl

theorem step_sums {rid W} (h : Pre V s st r n (.sums W)) (e : st.run r = .bound rid) :
    V.Wp (Post V s st r n (.sums W)) (step (.asked V.F V.C st.secrets n) st r (.sums W)) s := by
  have b := h.batch rid
  simp only [step, e]
  split
  next t kept e' =>
    rw [e'] at b
    refine .ite (fun _ => (Soft.hash _ s).map fun view s' u => ?_) fun _ => h.drop
    exact h.store (m := none) (D := fun _ => False) u.1.shift nofun nofun nofun (fun _ => .inl rfl) False.elim (fun _ => id) trivial
      ⟨W, u.2 _ (.refl _), fun a x v => by
        obtain ⟨y, w, rfl⟩ := Option.map_eq_some_iff.1 v
        exact ⟨(b a y w).1, u.1.phase ▸ (b a y w).2, rfl⟩⟩
  next => exact h.same

theorem step_sign {S rid I msg} (h : Pre V s st r n (.sign S rid I msg)) (e : st.run r = .idle) :
    V.Wp (Post V s st r n (.sign S rid I msg)) (step (.asked V.F V.C st.secrets n) st r (.sign S rid I msg)) s := by
  have b := h.batch rid
  simp only [step, e]
  split
  next t view kept e' =>
    rw [e'] at b
    obtain ⟨W, hW, b⟩ := b
    refine .ite (fun _ => (soft_digest _ _).then fun μ s₁ u₁ hμ => (Soft.hash _).then fun view' s₂ u₂ hv => ?_) fun _ => h.same
    obtain rfl := hμ _ (.refl _)
    have u := u₁.trans u₂
    have taken {a x} (v : (if a ∈ I then kept a else none) = some x) : a ∈ I ∧ kept a = some x := by simpa using v
    refine (Wp.forEach (j := st.secrets.id) (n := none) (rid := rid) (fun _ => True)
      (fun a x _ y => y = .opened x.1.1 view' (muOf (shakeAt V.g) st.secrets.table.pk msg) x.2)
      (fun a x s₃ v u₃ _ w => ?_) trivial).bind fun y s₃ v => ?_
    · obtain ⟨name, fixed, sum⟩ := b a x (taken v).2
      refine Wp.map (Wp.op (P := fun _ s₄ => s₄ = s₃.put st.secrets.id (rid, a)
        (.opened x.1.1 view' (muOf (shakeAt V.g) st.secrets.table.pk msg) x.2)) ?_ fun _ _ => by
          simp only [Record.note, name, h.table]) fun _ _ e => e ▸ ⟨shift_put .., trivial, put_self ..⟩
      simp only [Record.Allows, name]
      exact ⟨w.trans (u.phase ▸ fixed), trivial, trivial, I, W, view, sum, ⟨t, (u.1.trans u₃.1).has hW⟩, h.table ▸ hv _ u₃.1⟩
    · have all := u.shift.trans v.1
      refine h.store all nofun nofun (fun τ w => ⟨w.1, .inr ?_⟩) (fun _ => .inr trivial) False.elim (fun _ => id)
        ⟨⟨view, hv _ v.1.1⟩, fun a x w => ⟨(b a x (taken w).2).1, ?_⟩⟩ ⟨W, all.1.has hW, fun a x w => ?_⟩
      · obtain ⟨_, a⟩ := τ; obtain ⟨rfl, w⟩ := w; obtain ⟨x, w⟩ := Option.isSome_iff_exists.1 w
        rw [(b a x (taken w).2).2.1]; trivial
      · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((v.2.1 a).trans (by simp [w]) : (y a).isSome = true)
        obtain ⟨x', w', d⟩ := v.2.2 a c hc
        obtain rfl := Option.some.inj (w.symm.trans w'); exact d
      · have left : a ∉ I ∧ kept a = some x := by simpa using w
        exact ⟨(b a x left.2).1, (all.phase _ _ (by simp [left.1])).trans (b a x left.2).2.1, (b a x left.2).2.2⟩
  next => exact h.same

theorem step_keys {rid I μ view kept k} (h : Pre V s st r n (.keys k)) (e : st.run r = .opened rid I μ view kept) :
    V.Wp (Post V s st r n (.keys k)) (step (.asked V.F V.C st.secrets n) st r (.keys k)) s := by
  have b := h.run
  rw [e] at b
  obtain ⟨⟨v₀, h₀⟩, b⟩ := b
  simp only [step, e]
  refine .ite (fun _ => h.same) fun _ => .ite (fun _ => h.drop) fun fits => (Soft.hash _).then fun view' s₁ u₁ hv => ?_
  rw [h.table]
  refine (Soft.forEach fun _ _ => soft_pick _ _).then fun c s₂ u₂ hc => ?_
  have u := u₁.trans u₂
  generalize hl : (fun a => (kept a).bind fun x => (k a).bind fun y => (c a).join.bind fun z => some (x.1, y, z)) = live
  have parts {a x} (v : live a = some x) : ∃ W, kept a = some (x.1, W) ∧ k a = some x.2.1 ∧
      pickAt V.g V.table μ (unmasked V.table.wMatrix W x.2.1.key) = some x.2.2 := by
    subst hl
    simp only [Option.bind_eq_some_iff, Option.join_eq_some_iff, Option.some.injEq] at v
    obtain ⟨y, h1, z, h2, o, h3, rfl⟩ := v
    obtain ⟨y', h4, h5⟩ := hc _ (.refl _) a _ h3
    simp only [h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h4
    subst h4
    exact ⟨y.2, h1, h2, h5.symm⟩
  have held {a x} (v : live a = some x) : Holds (st.run r) (rid, a) := by
    obtain ⟨W, w, -⟩ := parts v; rw [e]; exact ⟨rfl, by simp [w]⟩
  refine (Wp.forEach (L := live) (j := st.secrets.id) (n := none) (rid := rid) (fun _ => True)
    (fun a x _ y => y = .told x.1.1 view view' μ x.2.1 x.2.2) (fun a x s₃ v u₃ _ w => ?_) trivial).map fun y s₃ v => ?_
  · obtain ⟨W, h1, h2, h3⟩ := parts v
    obtain ⟨name, phase⟩ := b a _ h1
    refine (Soft.hash _).then fun d s₄ u₄ hd => ?_
    have now : s₄.phase st.secrets.id (rid, a) = .opened x.1.1 view μ W := u₄.phase ▸ w.trans (u.phase ▸ phase)
    dsimp only at name
    refine Wp.map (Wp.op (P := fun _ s₅ => s₅ = s₄.put st.secrets.id (rid, a) (.told x.1.1 view view' μ x.2.1 x.2.2)) ?_
      fun _ _ => by simp only [Record.note, name, now]) fun _ _ e => e ▸ ⟨u₄.shift.trans (shift_put ..), trivial, put_self ..⟩
    simp only [Record.Allows, Place.k, name]
    exact ⟨view, μ, W, k, now, h2, ((not_not.1 fits).2 a _ h2).1, hv _ (u₂.1.trans (u₃.1.trans u₄.1)), trivial,
      h.table ▸ hd _ (.refl _), h3⟩
  · have all := u.shift.trans v.1
    refine h.put (rid := rid) all (fun τ w => ⟨w.1, ?_⟩) (by simp [e]) id (fun _ => id) fun a x w => ?_
    · obtain ⟨_, a⟩ := τ; obtain ⟨rfl, w⟩ := w; obtain ⟨x, w⟩ := Option.isSome_iff_exists.1 w
      exact held w
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((v.2.1 a).trans (by simp [w]) : (y a).isSome = true)
      obtain ⟨x', w', d⟩ := v.2.2 a c hc
      obtain rfl := Option.some.inj (w.symm.trans w')
      obtain ⟨W, h1, -⟩ := parts w
      exact ⟨(b a _ h1).1, view, v₀, d, all.1.has h₀⟩

theorem step_values {rid I μ view live v'} (h : Pre V s st r n (.values v')) (e : st.run r = .told rid I μ view live) :
    V.Wp (Post V s st r n (.values v')) (step (.asked V.F V.C st.secrets n) st r (.values v')) s := by
  have b := h.run
  rw [e] at b
  simp only [step, e]
  refine .ite (fun _ => h.same) fun _ => .ite (fun _ => h.drop) fun _ => (Soft.hash _).then fun view' s₁ u hv => ?_
  have parts {a x} (v : (do pure (← live a, ← v' a)) = some x) : live a = some x.1 ∧ v' a = some x.2 := by
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at v
    obtain ⟨_, h1, _, h2, rfl⟩ := v
    exact ⟨h1, h2⟩
  refine (Wp.forEach (j := st.secrets.id) (n := none) (rid := rid) (fun _ => True) (fun _ _ _ _ => True)
    (fun a x s₃ v u₃ _ w => ?_) trivial).map fun y s₃ v => ?_
  · obtain ⟨h1, h2⟩ := parts v
    obtain ⟨⟨⟨y, z⟩, k, o⟩, value⟩ := x
    obtain ⟨name, first, v₀, phase, h₀⟩ := b a _ h1
    dsimp only at name phase h2
    refine (Soft.hash _).then fun d s₄ u₄ hd => (Soft.each fun _ => Soft.hash _).then fun halves s₅ u₅ hh =>
      (Soft.hash _).then fun d' s₆ u₆ hd' => (Soft.hash _).then fun d'' s₇ u₇ hd'' => ?_
    have u' := u₄.trans (u₅.trans (u₆.trans u₇))
    refine Wp.map (Wp.map (Wp.op (P := fun _ s₈ => s₈ = s₇.put st.secrets.id (rid, a) .over) ?_
      fun _ _ => by simp only [Record.note, name]) (P' := fun _ s₈ => s₈ = s₇.put st.secrets.id (rid, a) .over) fun _ _ e => e)
      fun _ _ e => e ▸ ⟨u'.shift.trans (shift_put ..), trivial, trivial⟩
    simp only [Record.Allows, Place.k, name]
    exact ⟨first, view, v₀, v', d, u'.phase ▸ w.trans (u.phase ▸ phase), trivial, trivial, (u.1.trans (u₃.1.trans u'.1)).has h₀, h2,
      hv _ (u₃.1.trans u'.1), trivial, trivial, trivial, h.table ▸ hd'' _ (.refl _),
      h.table ▸ hd _ (u₅.1.trans (u₆.1.trans u₇.1)), halves, hd' _ u₇.1, fun m => h.table ▸ hh _ (u₆.1.trans u₇.1) m⟩
  · refine h.put (rid := rid) (u.shift.trans v.1) (fun τ w => ⟨w.1, ?_⟩) (fun _ => rfl) id (fun _ => False.elim) trivial
    obtain ⟨x, w'⟩ := Option.isSome_iff_exists.1 w.2
    rw [e]; exact ⟨w.1, by simp [(parts w').1]⟩
end Graupel.Flat.Order
