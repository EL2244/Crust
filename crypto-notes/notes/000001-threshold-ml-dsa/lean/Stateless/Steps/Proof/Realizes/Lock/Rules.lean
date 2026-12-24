import Stateless.Steps.Proof.Realizes.Lock.State
import Stateless.Steps.Proof.Realizes.Grow
/-! # Two runs in step: rules for the judgements -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine.Tools (Extends extends_refl extends_trans)
open Stateless.Sessions (Book)

variable {P : Setup} {σ σ' σ'' : St P} {κ : Option Key} {N N' : Set (Mac P)}
theorem Keeps.rfl {K V : Type} {f : K → Option V} : Keeps f f := fun _ _ h => h
theorem Keeps.trans {K V : Type} {f g h : K → Option V} (a : Keeps f g) (b : Keeps g h) : Keeps f h := fun k v e => b k v (a k v e)
theorem Keeps.ne_none {K V : Type} {f g : K → Option V} (a : Keeps f g) {k : K} (e : f k ≠ none) : g k ≠ none := by
  obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 e
  simp [a k v e]
theorem Later.rfl : Later σ σ := ⟨extends_refl _, .rfl, extends_refl _, subset_rfl, .rfl, .rfl, .rfl, .rfl, .rfl⟩
theorem Later.trans (a : Later σ σ') (b : Later σ' σ'') : Later σ σ'' :=
  ⟨extends_trans a.T b.T, a.S.trans b.S, extends_trans a.C b.C, a.issued.trans b.issued, a.etas.trans b.etas, a.names.trans b.names,
    a.chan.trans b.chan, a.prov.trans b.prov, a.prf.trans b.prf⟩
theorem ViewOf.mono {T T' : Table P} (e : Extends T T') {y V VP} (h : ViewOf T y V VP) : ViewOf T' y V VP :=
  h.imp (fun ⟨a, k⟩ => ⟨a, e _ _ k⟩) (e _ _)
theorem Moves.rfl : Moves κ N σ σ :=
  ⟨.rfl, .rfl, Eq.refl _, Set.subset_union_left, fun _ => .inl (Eq.refl _), fun _ _ _ => .inl (Eq.refl _),
    fun _ _ => .inl ⟨Eq.refl _, Eq.refl _⟩, fun _ => .inl ⟨Eq.refl _, Eq.refl _⟩⟩
theorem Moves.trans (a : Moves κ N σ σ') (b : Moves κ N σ' σ'') : Moves κ N σ σ'' where
  later := a.later.trans b.later
  grow := a.grow.trans b.grow
  S := b.S.trans a.S
  issued := b.issued.trans (Set.union_subset a.issued Set.subset_union_right)
  etas V := (b.etas V).elim (fun e => e ▸ a.etas V) .inr
  chan i l V := (b.chan i l V).elim (fun e => e ▸ a.chan i l V) .inr
  prov y V := (b.prov y V).elim (fun e => (a.prov y V).imp_left fun k => ⟨e.1.trans k.1, e.2.trans k.2⟩) .inr
  prf VP := (b.prf VP).elim (fun e => (a.prf VP).imp (fun k => ⟨e.1.trans k.1, e.2.trans k.2⟩)
    fun ⟨i, y, V, k, v⟩ => ⟨i, y, V, k, v.mono b.later.T⟩) .inr
/-- A part with no record, or with those of `κ`, and fewer new MACs. -/
theorem Moves.mono {κ' : Option Key} (a : Moves κ' N σ σ') (hκ : κ' = none ∨ κ' = κ) (hN : N ⊆ N') : Moves κ N' σ σ' := by
  rcases hκ with rfl | rfl
  · exact ⟨a.later, a.grow, a.S, a.issued.trans (Set.union_subset_union_right _ hN), fun V => .inl (by simpa using a.etas V),
      fun i l V => .inl (by simpa using a.chan i l V), fun y V => .inl (by simpa using a.prov y V),
      fun VP => .inl (by simpa using a.prf VP)⟩
  · exact { a with issued := a.issued.trans (Set.union_subset_union_right _ hN) }
theorem Calm.moves (a : Calm σ σ') : Moves κ N σ σ' := a.mono (.inl (Eq.refl _)) (Set.empty_subset _)
theorem Calm.issued_eq (a : Calm σ σ') : σ'.log.issued = σ.log.issued :=
  subset_antisymm (by simpa using a.issued) a.later.issued
theorem Calm.etas_eq (a : Calm σ σ') : σ'.log.etas = σ.log.etas := funext fun V => by simpa using a.etas V
theorem Calm.chan_eq (a : Calm σ σ') : σ'.kept.chan = σ.kept.chan := funext fun ⟨i, l, V⟩ => by simpa using a.chan i l V
theorem Calm.prf_eq (a : Calm σ σ') : σ'.kept.prf = σ.kept.prf := funext fun VP => by have := a.prf VP; simp at this; exact this.1

namespace Fix
variable {X : Fix P} {α β γ δ : Type}
/-- A bad run stays bad. -/
theorem stays_bad {Memo τ : Type} (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)) (p : Code P Memo α) {u : St P × τ}
    (hb : u.1.2.bad) : ∀ r ∈ (lawWith (world X.answers e) p u).support, r.2.1.2.bad := by
  refine lawWith_inv (Inv := fun u : St P × τ => u.1.2.bad) (fun x u hu r hr => ?_) p hb
  rcases x with x | x <;> obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  · by_contra k; exact ((ideal_later hv).2 k).1 hu
  · exact hu

/-! ## Runs again -/
section Rep
variable {Memo τ : Type} {e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)}
theorem Rep.mono {p : Code P Memo α} {v : α} (h : X.Rep e σ p v) (l : Later σ σ') : X.Rep e σ' p v :=
  fun s k => h s (l.trans k)
theorem Rep.pure (v : α) : X.Rep e σ (Pure.pure v) v := fun _ _ _ _ => rfl
theorem Rep.bind {p : Code P Memo α} {f : α → Code P Memo β} {v : α} {w : β} (h : X.Rep e σ p v) (k : X.Rep e σ (f v) w) :
    X.Rep e σ (p >>= f) w := fun s l i t => by rw [lawWith_seq, h s l i t, PMF.pure_bind]; exact k s l i t
theorem Rep.map {p : Code P Memo α} {v : α} (h : X.Rep e σ p v) (f : α → β) : X.Rep e σ (f <$> p) (f v) := by
  rw [← bind_pure_comp]; exact h.bind (.pure _)
theorem Rep.unique [Nonempty τ] {p : Code P Memo α} {v w : α} (i : X.Live σ) (h : X.Rep e σ p v) (k : X.Rep e σ p w) : v = w := by
  have := (h σ .rfl i (Classical.arbitrary τ)).symm.trans (k σ .rfl i (Classical.arbitrary τ))
  have m : (v, (σ, Classical.arbitrary τ)) ∈ (PMF.pure (w, (σ, Classical.arbitrary τ))).support := by rw [← this]; simp
  simpa using m
end Rep

/-! ## Two programs -/
variable {a : St P} {b : St P × Book} {p : Code P Unit α} {p' : Code P Shown β}
theorem Both.mono {Q Q' : α → β → St P → St P × Book → Prop} (h : X.Both a b p p' Q) (i : ∀ v v' a' b', Q v v' a' b' → Q' v v' a' b') :
    X.Both a b p p' Q' := Coupled.mono h (fun _ _ r => r.imp_right (i _ _ _ _)) le_rfl le_rfl
theorem Both.pure {Q : α → β → St P → St P × Book → Prop} {v : α} {v' : β} (h : Q v v' a b) : X.Both a b (Pure.pure v) (Pure.pure v') Q :=
  Coupled.pure (.inr h)
theorem Both.bind {Q : α → β → St P → St P × Book → Prop} {R : γ → δ → St P → St P × Book → Prop} {f : α → Code P Unit γ}
    {f' : β → Code P Shown δ} (h : X.Both a b p p' Q) (k : ∀ v v' a' b', Q v v' a' b' → X.Both a' b' (f v) (f' v') R) :
    X.Both a b (p >>= f) (p' >>= f') R := by
  unfold Both
  rw [lawWith_seq, lawWith_seq]
  have := Coupled.bind (Rel₂ := fun (r : γ × St P × Unit) (r' : δ × St P × Book) => r'.2.1.2.bad ∨ R r.1 r'.1 r.2.1 r'.2)
    (f := fun r => lawWith (world X.answers X.realHost) (f r.1) r.2) (f' := fun r => lawWith (world X.answers X.simHost) (f' r.1) r.2)
    (k₂ := 1) (ε₂ := 0) h fun r r' hr => by
      rcases hr with hb | hq
      · exact Coupled.of_forall _ fun u hu _ => .inl (stays_bad _ _ hb u hu)
      · exact k _ _ _ _ hq
  simpa using this
theorem Both.map {Q : γ → δ → St P → St P × Book → Prop} {f : α → γ} {f' : β → δ}
    (h : X.Both a b p p' fun v v' => Q (f v) (f' v')) : X.Both a b (f <$> p) (f' <$> p') Q := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ _ _ _ k => .pure k
/-- Two programs that run again. -/
theorem Both.again {Q : α → β → St P → St P × Book → Prop} {v : α} {v' : β} (t : X.Twins a b.1) (h : X.Rep X.realHost a p v)
    (h' : X.Rep X.simHost b.1 p' v') (q : Q v v' a b) : X.Both a b p p' Q := by
  unfold Both
  rw [h a .rfl t.liveA, h' b.1 .rfl t.liveB b.2]
  exact Coupled.pure (.inr q)
/-- A bind of programs that may refuse. -/
theorem Both.obind {p : OptionT (Code P Unit) α} {p' : OptionT (Code P Shown) β} {Q : Option α → Option β → St P → St P × Book → Prop}
    {R : Option γ → Option δ → St P → St P × Book → Prop} {f : α → OptionT (Code P Unit) γ} {f' : β → OptionT (Code P Shown) δ}
    (h : X.Both a b p.run p'.run Q) (k : ∀ o o' a' b', Q o o' a' b' → (o = none ∧ o' = none ∧ R none none a' b') ∨
      ∃ v v', o = some v ∧ o' = some v' ∧ X.Both a' b' (f v).run (f' v').run R) : X.Both a b (p >>= f).run (p' >>= f').run R := by
  rw [OptionT.run_bind, OptionT.run_bind]
  refine h.bind fun o o' a' b' q => ?_
  rcases k o o' a' b' q with ⟨rfl, rfl, r⟩ | ⟨v, v', rfl, rfl, r⟩
  exacts [.pure r, r]

theorem Went.rfl (t : X.Twins a b.1) : X.Went (Moves κ N) a b a b := ⟨.rfl, .rfl, Eq.refl _, t⟩
theorem Went.trans {a' a'' : St P} {b' b'' : St P × Book} (h : X.Went (Moves κ N) a b a' b') (k : X.Went (Moves κ N) a' b' a'' b'') :
    X.Went (Moves κ N) a b a'' b'' := ⟨h.one.trans k.one, h.two.trans k.two, k.book.trans h.book, k.twins⟩
theorem Went.mono {M M' : St P → St P → Prop} {a' : St P} {b' : St P × Book} (h : X.Went M a b a' b') (i : ∀ s s', M s s' → M' s s') :
    X.Went M' a b a' b' := ⟨i _ _ h.one, i _ _ h.two, h.book, h.twins⟩
theorem Went.moves {a' : St P} {b' : St P × Book} (h : X.Went Calm a b a' b') : X.Went (Moves κ N) a b a' b' :=
  h.mono fun _ _ => Calm.moves

/-! ## In step -/
theorem Sync.mono {M M' : St P → St P → Prop} {Q Q' : α → β → St P → St P → Prop} (h : X.Sync M a b p p' Q)
    (hM : ∀ s s', M s s' → M' s s') (i : ∀ v v' a' b', X.Went M a b a' b' → Q v v' a' b'.1 → Q' v v' a' b'.1) : X.Sync M' a b p p' Q' :=
  Both.mono h fun _ _ _ _ k => ⟨k.1.mono hM, k.2.1, k.2.2.1, i _ _ _ _ k.1 k.2.2.2⟩
theorem Sync.imp {M : St P → St P → Prop} {Q Q' : α → β → St P → St P → Prop} (h : X.Sync M a b p p' Q)
    (i : ∀ v v' a' b', X.Went M a b a' b' → Q v v' a' b'.1 → Q' v v' a' b'.1) : X.Sync M a b p p' Q' := h.mono (fun _ _ k => k) i
theorem Sync.moves {Q : α → β → St P → St P → Prop} (h : X.Sync Calm a b p p' Q) : X.Sync (Moves κ N) a b p p' Q :=
  h.mono (fun _ _ => Calm.moves) fun _ _ _ _ _ q => q
theorem Sync.pure {Q : α → β → St P → St P → Prop} {v : α} {v' : β} (t : X.Twins a b.1) (q : Q v v' a b.1) :
    X.Sync (Moves κ N) a b (Pure.pure v) (Pure.pure v') Q := Both.pure ⟨.rfl t, .pure _, .pure _, q⟩
theorem Sync.bind {Q : α → β → St P → St P → Prop} {R : γ → δ → St P → St P → Prop} {f : α → Code P Unit γ} {f' : β → Code P Shown δ}
    (h : X.Sync (Moves κ N) a b p p' Q)
    (k : ∀ v v' a' b', X.Went (Moves κ N) a b a' b' → Q v v' a' b'.1 → X.Sync (Moves κ N) a' b' (f v) (f' v') R) :
    X.Sync (Moves κ N) a b (p >>= f) (p' >>= f') R :=
  Both.bind h fun v v' a' b' q => Both.mono (k v v' a' b' q.1 q.2.2.2) fun _ _ _ _ r =>
    ⟨q.1.trans r.1, (q.2.1.mono r.1.one.later).bind r.2.1, (q.2.2.1.mono r.1.two.later).bind r.2.2.1, r.2.2.2⟩
theorem Sync.map {Q : γ → δ → St P → St P → Prop} {f : α → γ} {f' : β → δ}
    (h : X.Sync (Moves κ N) a b p p' fun v v' => Q (f v) (f' v')) : X.Sync (Moves κ N) a b (f <$> p) (f' <$> p') Q := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ _ _ _ w q => .pure w.twins q

section Refuse
variable {M : St P → St P → Prop} {p : OptionT (Code P Unit) α} {p' : OptionT (Code P Shown) β} {Q Q' : α → β → St P → St P → Prop}
theorem SyncO.mono {M' : St P → St P → Prop} (h : X.SyncO M a b p p' Q) (hM : ∀ s s', M s s' → M' s s')
    (i : ∀ v v' a' b', X.Went M a b a' b' → Q v v' a' b'.1 → Q' v v' a' b'.1) : X.SyncO M' a b p p' Q' :=
  Both.mono h fun _ _ _ _ k => k.imp_right fun ⟨v, v', e, e', w, r, r', q⟩ => ⟨v, v', e, e', w.mono hM, r, r', i _ _ _ _ w q⟩
theorem SyncO.imp (h : X.SyncO M a b p p' Q) (i : ∀ v v' a' b', X.Went M a b a' b' → Q v v' a' b'.1 → Q' v v' a' b'.1) :
    X.SyncO M a b p p' Q' := h.mono (fun _ _ k => k) i
theorem SyncO.moves (h : X.SyncO Calm a b p p' Q) : X.SyncO (Moves κ N) a b p p' Q :=
  h.mono (fun _ _ => Calm.moves) fun _ _ _ _ _ q => q
theorem SyncO.fail (t : X.Twins a b.1) : X.SyncO M a b (failure : OptionT _ α) (failure : OptionT _ β) Q :=
  Both.pure (.inl ⟨Eq.refl _, Eq.refl _, .rfl t⟩)
theorem SyncO.lift {p : Code P Unit α} {p' : Code P Shown β} (h : X.Sync M a b p p' Q) :
    X.SyncO M a b (OptionT.lift p) (OptionT.lift p') Q := by
  show X.Both a b (p >>= fun v => Pure.pure (some v)) (p' >>= fun v => Pure.pure (some v)) _
  exact Both.bind h fun v v' _ _ k => .pure (.inr ⟨v, v', Eq.refl _, Eq.refl _, k.1, k.2.1.bind (.pure _), k.2.2.1.bind (.pure _), k.2.2.2⟩)
theorem SyncO.pure {v : α} {v' : β} (t : X.Twins a b.1) (q : Q v v' a b.1) :
    X.SyncO (Moves κ N) a b (Pure.pure v) (Pure.pure v') Q := Both.pure (.inr ⟨v, v', Eq.refl _, Eq.refl _, .rfl t, .pure _, .pure _, q⟩)
/-- Two tests with one outcome. -/
theorem SyncO.need {c c' : Prop} (t : X.Twins a b.1) (e : c ↔ c') :
    X.SyncO Calm a b (Steps.need c) (Steps.need c') fun _ _ a' b' => c ∧ c' ∧ a' = a ∧ b' = b.1 := by
  unfold Steps.need
  by_cases h : c
  · rw [if_pos h, if_pos (e.1 h)]; exact .pure t ⟨h, e.1 h, Eq.refl _, Eq.refl _⟩
  · rw [if_neg h, if_neg (mt e.2 h)]; exact .fail t
/-- A calm part, then any part. -/
theorem SyncO.bind {R : γ → δ → St P → St P → Prop} {f : α → OptionT (Code P Unit) γ} {f' : β → OptionT (Code P Shown) δ}
    (h : X.SyncO Calm a b p p' Q)
    (k : ∀ v v' a' b', X.Went Calm a b a' b' → Q v v' a' b'.1 → X.SyncO (Moves κ N) a' b' (f v) (f' v') R) :
    X.SyncO (Moves κ N) a b (p >>= f) (p' >>= f') R := by
  refine Both.obind h fun o o' a' b' q => q.imp (fun ⟨e, e', w⟩ => ⟨e, e', .inl ⟨Eq.refl _, Eq.refl _, w⟩⟩)
    fun ⟨v, v', e, e', w, r, r', q⟩ => ⟨v, v', e, e', Both.mono (k v v' a' b' w q) fun _ _ _ _ m => m.imp
      (fun ⟨e, e', w'⟩ => ⟨e, e', w.trans w'⟩) fun ⟨u, u', e, e', w', s, s', q'⟩ => ⟨u, u', e, e', w.moves.trans w', ?_, ?_, q'⟩⟩
  · rw [OptionT.run_bind]; exact (r.mono w'.one.later).bind s
  · rw [OptionT.run_bind]; exact (r'.mono w'.two.later).bind s'
theorem SyncO.map {R : γ → δ → St P → St P → Prop} {f : α → γ} {f' : β → δ}
    (h : X.SyncO M a b p p' fun v v' => R (f v) (f' v')) : X.SyncO M a b (f <$> p) (f' <$> p') R := by
  unfold SyncO
  rw [OptionT.run_map, OptionT.run_map]
  exact Both.map (Both.mono h fun _ _ _ _ k => k.imp (fun ⟨e, e', w⟩ => ⟨by simp [e], by simp [e'], w⟩)
    fun ⟨v, v', e, e', w, r, r', q⟩ => ⟨f v, f' v', by simp [e], by simp [e'], w, r.map _, r'.map _, q⟩)
end Refuse
end Fix
end Stateless.Steps.Ops
