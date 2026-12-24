import Stateless.Steps.Proof.Realizes.Lock.Mono
/-! # Two runs in step: how the invariant is kept -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Stateless.Sessions (Book)

variable {P : Setup} {X : Fix P} {D : Recs P} {z : Notes} {σ σ' a a' : St P} {b b' : St P × Book} {N : Set (Mac P)}
/-- A part with no record and no MAC on a ciphertext. -/
theorem Owned.moves (h : Owned D σ) (m : Moves none N σ σ') (hN : ∀ i l V c, Mac.link i l V (.sealed c) ∉ N) : Owned D σ' where
  chan i l V e := h.chan i l V (by rwa [← (m.chan i l V).resolve_right (by simp)])
  link i l V c e := h.link i l V c ((m.issued e).resolve_right (hN i l V c))
  prov y V e := h.prov y V (by have := (m.prov y V).resolve_right (by simp); rwa [← this.1, ← this.2])
  prf VP e := by
    have := (m.prf VP).resolve_right (by simp)
    obtain ⟨i, V, ρ, u, v⟩ := h.prf VP (by rwa [← this.1, ← this.2])
    exact ⟨i, V, ρ, u, v.mono m.later.T⟩
  etas V e := h.etas V (by rwa [← (m.etas V).resolve_right (by simp)])
/-- A part that draws streams. -/
theorem Owned.streamed (h : Owned D σ) (m : Streamed σ σ') : Owned D σ' := by
  obtain ⟨g, β⟩ := σ'
  obtain rfl : g = σ.1 := m.ghost
  exact ⟨h.chan, h.link, h.prov, fun VP e => m.T ▸ h.prf VP e, h.etas⟩
/-- A reply with a new record. -/
theorem Owned.add (h : Owned D σ) {ρ : Rec P} {V : B64} (e : D (ρ.s.party ρ.y, V) = none)
    (m : Moves (some (ρ.s.party ρ.y, ρ.y, V)) N σ σ')
    (k : ∀ x ∈ σ'.log.issued, x ∈ σ.log.issued ∨ ∃ x' c t, ρ.one.z.sent x' = some (.sealed c, t) ∧
      x = .link (ρ.s.party ρ.y) (ρ.s.party x') V (.sealed c)) : Owned (update D (ρ.s.party ρ.y, V) (some ρ)) σ' := by
  have up := Keeps.update e ρ
  refine ⟨fun i l W u => ?_, fun i l W c u => ?_, fun y W u => ?_, fun VP u => ?_, fun W u => ?_⟩
  · rcases m.chan i l W with v | ⟨y, v⟩
    · exact up.ne_none (h.chan i l W (v ▸ u))
    · cases v; simp
  · rcases k _ u with v | ⟨x, c', t, v, w⟩
    · obtain ⟨ρ', x, t, r, w⟩ := h.link i l W c v
      exact ⟨ρ', x, t, up _ _ r, w⟩
    · cases w; exact ⟨ρ, x, t, update_self .., rfl, v⟩
  · rcases m.prov y W with v | ⟨i, v⟩
    · obtain ⟨i, ρ', r, w⟩ := h.prov y W (by rwa [← v.1, ← v.2])
      exact ⟨i, ρ', up _ _ r, w⟩
    · cases v; exact ⟨_, ρ, update_self .., rfl⟩
  · rcases m.prf VP with v | ⟨i, y, W, v, w⟩
    · obtain ⟨i, W, ρ', r, w⟩ := h.prf VP (by rwa [← v.1, ← v.2])
      exact ⟨i, W, ρ', up _ _ r, w.mono m.later.T⟩
    · cases v; exact ⟨_, _, ρ, update_self .., w⟩
  · rcases m.etas W with v | ⟨i, v⟩
    · obtain ⟨i, ρ', r, w⟩ := h.etas W (v ▸ u)
      exact ⟨i, ρ', up _ _ r, w⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at v
      obtain ⟨-, v, rfl⟩ := v
      exact ⟨_, ρ, update_self .., v⟩
/-- With no record at a view of a history, nothing is kept for this reply. -/
theorem Owned.free (o : Owned D σ) (h : X.Inv D z a b) {s : Sess} {l views slots n y} (bl : s.blank = s)
    (H : Hist a.T s l views slots n) (e : D (s.party y, views n) = none) : Free σ (s.party y) y (views n) := by
  have no {i ρ} (r : D (i, views n) = some ρ) : ρ.y ≠ y := by
    rintro rfl
    have k := h.recs _ _ r
    obtain rfl := (k.at_hist h.inj bl H rfl).1
    rw [k.party, r] at e; cases e
  refine ⟨fun l => by_contra fun c => o.chan _ _ _ c e, ?_, fun VP c => ?_, fun hy => by_contra fun c => ?_⟩
  · by_contra c
    obtain ⟨i, ρ, r, k⟩ := o.prov _ _ (not_and_or.1 c)
    exact no r k
  · obtain ⟨i, V, ρ, r, k⟩ := o.prf VP c
    refine ⟨_, _, k, fun u => ?_⟩
    obtain ⟨u', rfl⟩ := Prod.mk.inj u
    exact no r u'
  · obtain ⟨i, ρ, r, k⟩ := o.etas _ c
    exact no r (k.trans hy.symm)
theorem Went.matched {κ} (hm : X.MatchGrows) (w : X.Went (Moves κ N) a b a' b') (h : X.Match a.T a.2.S b.1.2.S) :
    X.Match a'.T a'.2.S b'.1.2.S := by
  rw [w.one.S, w.two.S]; exact hm _ _ _ _ w.twins.liveA.inj w.one.grow h

/-- **The invariant is kept.** -/
theorem invSpec (hm : X.MatchGrows) : X.InvSpec where
  moves D z a b a' b' N h w hN := by
    have no i l V c (k : Mac.link i l V (.sealed c) ∈ N) : False := (hN _ k).1 c rfl
    refine ⟨w.twins, w.matched hm h.streams, fun κ ρ e => (h.recs κ ρ e).went w, h.ownA.moves w.one no, h.ownB.moves w.two no,
      fun i l V m e => ?_, fun i l f e => w.book ▸ ?_, w.book ▸ h.book⟩
    · rcases w.one.issued e with k | k
      · exact ⟨w.one.grow.names (h.clear _ _ _ _ k).1, fun u => ((h.clear _ _ _ _ k).2 u).grow w.one.grow (h.clear _ _ _ _ k).1⟩
      · exact (hN _ k).2
    · rcases e with e | ⟨j, e⟩ <;> rcases w.one.issued e with k | k
      exacts [h.facts _ _ _ (.inl k), hN _ k, h.facts _ _ _ (.inr ⟨j, k⟩), hN _ k]
  streamed D z a b a' b' h w m := by
    have e : a'.log = a.log := congrArg Prod.fst w.one.ghost
    exact ⟨w.twins, m, fun κ ρ e => (h.recs κ ρ e).mono .rfl subset_rfl w.one.later w.two.later (w.book ▸ .rfl),
      h.ownA.streamed w.one, h.ownB.streamed w.two, by rw [e, w.one.T]; exact h.clear, by rw [e, w.book]; exact h.facts,
      w.book ▸ h.book⟩
  book D z z' a b b' h f t e := ⟨h.twins, h.streams, fun κ ρ k => (h.recs κ ρ k).mono .rfl t .rfl .rfl f, h.ownA, h.ownB, h.clear,
    fun i l x k => (h.facts i l x k).mono f.2.2, e⟩
  free D z a b s l views slots n y h _ bl H e := ⟨h.ownA.free h bl H e, h.ownB.free h bl H e⟩
  add D z a b a' b' ρ V h e w k r := by
    have up := Keeps.update e ρ
    refine ⟨w.twins, w.matched hm h.streams, fun κ ρ' u => ?_, h.ownA.add e w.one k,
      h.ownB.add e w.two (by rw [← w.twins.log, ← h.twins.log]; exact k), fun i l W m u => ?_, fun i l f u => w.book ▸ ?_,
      w.book ▸ h.book⟩
    · by_cases c : κ = (ρ.s.party ρ.y, V)
      · subst c
        rw [update_self] at u; cases u
        exact r.mono up subset_rfl .rfl .rfl .rfl
      · rw [update_of_ne c] at u
        exact ((h.recs κ ρ' u).went w).mono up subset_rfl .rfl .rfl .rfl
    · rcases k _ u with v | ⟨x, c, t, -, v⟩
      · exact ⟨w.one.grow.names (h.clear _ _ _ _ v).1, fun u => ((h.clear _ _ _ _ v).2 u).grow w.one.grow (h.clear _ _ _ _ v).1⟩
      · cases v; exact ⟨r.named, fun _ _ _ _ _ _ _ => trivial⟩
    · rcases u with u | ⟨j, u⟩ <;> rcases k _ u with v | ⟨x, c, t, -, v⟩
      exacts [h.facts _ _ _ (.inl v), (nomatch v), h.facts _ _ _ (.inr ⟨j, v⟩), (nomatch v)]
end Stateless.Steps.Ops.Fix
