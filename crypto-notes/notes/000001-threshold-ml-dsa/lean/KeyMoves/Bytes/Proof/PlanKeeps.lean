import KeyMoves.Bytes.Proof.Plan

/-! # What stays along the course of the table game -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
namespace Case
variable {X : Case F} {C : Picks (On T)} {k : ℕ → T.V} {s s' s₁ : State (On T)} {tr tr₁ : List (State (On T))} {σ : Term T} {u u' : Store F} {S : Term T → Prop}

theorem Sound.later (h : X.Sound s' tr σ) (t : Trace X.G.D C k (s₁ :: tr₁)) (sub : s' :: tr <:+ s₁ :: tr₁) : X.Sound s₁ tr₁ σ := by
  have m : s' ∈ s₁ :: tr₁ := sub.subset (by simp)
  have b := t.before m
  have bound {x} (e : x ∈ s'.bound.map (·.1)) : x ∈ s₁.bound.map (·.1) := List.map_subset _ b.bound.subset e
  have cap {x : KeyMoves.Key (On T)} (h : X.Sound s' tr (.cap x)) : X.Sound s₁ tr₁ (.cap x) := fun p K j n e => by
    obtain ⟨a, c, d, l⟩ := h p K j n e
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 d
    exact ⟨a.trans_le (b.count p), c, by simp [b.seat p y hy], l⟩
  cases σ
  case hash w => cases w <;> first | trivial | exact fun nc m => (h nc m).imp_right (·.trans_le (b.count _))
  case «seal» => exact bound h
  case cell =>
    refine h.imp bound fun h p rid K v e lt => (h p rid K v e lt).imp (fun ⟨q, n, r, o, w, a, c⟩ => ⟨q, n, r, o, w, a.mono sub.subset, c⟩) ?_
    rintro ⟨n, r, a, c, d, f, g⟩
    exact ⟨n, r, a.mono sub.subset, c, d, f, t.dropped m g ((t.suffix sub nofun).run_lt a)⟩
  case pad => exact h.imp_left b.knows
  case cover => exact h.imp fun w a => ⟨b.wraps a.1, a.2⟩
  case cap => exact cap h
  case sec => exact cap h
  all_goals trivial
theorem Open.later (h : X.Open s' σ) (b : Before s' s₁) : X.Open s₁ σ := by
  cases σ
  case key => exact b.knows h
  case nonce => exact h.trans_le (b.count _)
  case mac => exact h.imp b.knows (.imp_left (@b.tags _))
  all_goals trivial
theorem Pub.later {b e} (h : X.Pub b e s') (a : Before s' s₁) : X.Pub b e s₁ := { h with «open» := fun σ m => (h.open σ m).later a }
theorem Pub.down {b} {e e' : Desk F} (h : X.Pub b e' s') (le : e.book ≤ e'.book) : X.Pub b e s' :=
  ⟨fun σ r m => h.le σ r (le.1 σ r m), List.eq_nil_of_subset_nil (h.bare ▸ le.2), fun σ m => h.open σ (m.up le), fun k m => h.sec k (m.up le)⟩
theorem Linked.later (h : X.Linked s' u) (sound : ∀ σ, u.book.Has σ → X.Sound s' tr σ) (b : Before s' s₁) (g : X.Grows S u u') (n : ∀ k, ¬ S (.cap k)) :
    X.Linked s₁ u' where
  early x e := by
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 e
    exact (h.early x (by simp [(g.newLinks x a e).resolve_right fun c => n _ c.1])).trans_le (b.count _)
  slot p own j K l m x seat e has := by
    replace has := (g.new _ has).resolve_right (n _)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (sound _ has _ _ _ _ rfl).2.2.1
    cases (b.seat p y hy).symm.trans seat
    exact g.links _ _ (h.slot p own j K l m x hy e has)
/-- Calls that sign nothing, make no encapsulation and bind no cell keep the relation. -/
theorem Base.grow (h : X.Base C k u s s' tr) (g : X.Grows S u u') (w : X.Wf u') (f : X.Fine u'.book) (e : u'.signed = u.signed)
    (i : ∀ σ, S σ → X.Sound s' tr σ ∧ ∀ k, σ ≠ .cap k) (m : u.mode.sealing = false ∨ ∀ k, ¬ S (.seal k)) : X.Base C k u' s s' tr where
  wf := w
  good := f.toGood
  zero := h.zero
  rel := h.rel.up f g.le
  sealed y := ⟨fun a => (h.sealed y).1 ((g.sealed y a).resolve_right fun c => m.elim (by simp [c.1]) fun n => n _ c.2), fun a => g.le.2 ((h.sealed y).2 a)⟩
  sigs y a := (h.sigs y (e ▸ a)).imp fun _ c => ⟨c.1, c.2.up g.le⟩
  sound σ a := (g.new σ a).elim (h.sound σ) fun c => (i σ c).1
  linked := h.linked.later h.sound (.refl _) g fun k c => (i _ c).2 k rfl
  trace := h.trace
theorem Calm.fits (h : X.Calm s' tr σ) : X.Sound s' tr σ ∧ ∀ k, σ ≠ .cap k := ⟨h.1, by rintro k rfl; exact h.2.1 trivial⟩
theorem Base.next (h : X.Base C k u s s' tr) (n : X.Next (X.Calm s' tr) u u') : X.Base C k u' s s' tr :=
  h.grow n.toGrows n.wf n.fine n.signed (fun _ => Calm.fits) (.inr fun k c => c.2.2 k rfl)
theorem Base.fine (h : X.Base C k u s s' tr) : X.Fine u.book := ⟨h.good, h.wf.fit⟩
theorem Base.moded (h : X.Base C k u s s' tr) (m) : X.Base C k { u with mode := m } s s' tr :=
  { h with wf := { h.wf with }, linked := { h.linked with } }
theorem mem_signs {l signed y} (h : y ∈ (X.signs l signed).2) : y ∈ signed ∨ ∃ n, (y.1, n) ∈ l ∧ y.2 = X.dig n := by
  induction l generalizing signed with
  | nil => exact .inl h
  | cons z l ih =>
    rcases ih h with a | ⟨n, a, c⟩
    · exact (List.mem_cons.1 a).symm.imp_right fun e => ⟨z.2, by simp [e], by simp [e]⟩
    · exact .inr ⟨n, by simp [a], c⟩
end Case

end KeyMoves.Bytes
