import Aggregate.Circuit.Proof.Fidelity.WalkFair
import Aggregate.Circuit.Proof.Fidelity.WalkMach

open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Walk

open Aggregate.Iop.Fidelity.Transcript

section Flat
variable {K Row S Y : Type} (e : Trees K Row) (c : List (List K × Y)) (last : List K) (s : S)

def Takes (q : FlatQ (List K) Y Row S) : Prop :=
  let tr := c.map fun a => ((fun _ => a.1 : ℕ → List K), a.2)
  (q.walk e.row tr).ends e.row (fun _ => last) = some s ∧
    ∀ a ∈ q.places e.row tr fun _ => last, e.seen a.1 a.2

variable {e c last s}

theorem Takes.send {M parse} {k : M → FlatQ (List K) Y Row S}
    (h : Takes e c last s (k (parse ((c.map Prod.fst ++ [last]).headD [])))) :
    Takes e c last s (.send M parse k) := by cases c <;> exact h

theorem Takes.commit {i parse} {k : Unit → FlatQ (List K) Y Row S} (h : Takes e c last s (k ())) :
    Takes e c last s (.commit i Unit parse k) := by cases c <;> exact h

theorem Takes.chal {C μ take} {k : C → FlatQ (List K) Y Row S} {a : List K × Y}
    (h : Takes e c last s (k (take a.2))) : Takes e (a :: c) last s (.chal C μ take k) :=
  ⟨h.1, fun x hx => h.2 x (hx.resolve_left id)⟩

theorem Takes.read {i t xs} {k : (Fin t → Row) → FlatQ (List K) Y Row S} (hs : ∀ h, e.seen i (xs h))
    (h : Takes e c last s (k fun h => e.row i (xs h))) : Takes e c last s (.read i t xs k) := by
  cases c with
  | nil =>
    refine ⟨h.1, fun x hx => ?_⟩
    rcases hx with ⟨j, rfl⟩ | hx
    exacts [hs j, h.2 x hx]
  | cons a c =>
    refine ⟨h.1, fun x hx => ?_⟩
    rcases hx with (⟨j, rfl⟩ | hx) | hx
    exacts [hs j, h.2 x (.inl hx), h.2 x (.inr hx)]

theorem sites_succ (ss : List (Step K)) (r off : ℕ) :
    sites (r + 1) off ss = (sites r off ss).map fun x => (x.1, x.2.1 + 1, x.2.2) := by
  induction ss generalizing r off with
  | nil => rfl
  | cons a ss ih => cases a <;> simp [sites, ih]

theorem cut_of_prefix {a ws l : List K} (h : a ++ ws <+: l) : (l.drop a.length).take ws.length = ws := by
  obtain ⟨t, rfl⟩ := h
  simp

end Flat

variable {K R Row S : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {salt : ℕ → K} {tag : K}

structure Walked (X : Model K R) (salt : ℕ → K) (tag : K) (e : Trees K Row) (p : Iop Row S)
    (ss : List (Step K)) (m : Mach K) (s : S) (m' : Mach K) (c : List (List K × (Fin 224 → K))) :
    Prop where
  reach : Reach X salt tag m'
  cells : cells X (ivFs X salt tag) m'.ended = cells X (ivFs X salt tag) m.ended ++ c
  count : c.length = rounds ss
  takes : Takes e c m'.since s (readQ p ss m.since.length)
  first : m.since <+: (c.map Prod.fst ++ [m'.since]).headD []
  caps : ∀ x ∈ sites 0 m.since.length ss,
    e.cap x.1 = (((c.map Prod.fst ++ [m'.since]).getD x.2.1 []).drop x.2.2.1).take x.2.2.2

theorem walked (hR : RoundStmt) {e : Trees K Row} {p : Iop Row S} {ss m s m'}
    (h : RunsQ X e p ss m s m') (r : Reach X salt tag m) (hc : m.since = [] → m.called = true)
    (hs : Sound m.since.length ss) : ∃ c, Walked X salt tag e p ss m s m' c := by
  have fed {m ws m₁} (f : Fed X salt tag m ws m₁) (r : Reach X salt tag m)
      (hc : m.since = [] → m.called = true) : Reach X salt tag m₁ ∧ m₁.ended = m.ended ∧
        m₁.since = m.since ++ ws ∧ (m₁.since = [] → m₁.called = true) :=
    let ⟨a, b, c, d⟩ := f r
    ⟨a, b, c, fun t => d (hc (List.append_eq_nil_iff.1 (c ▸ t)).1)⟩
  induction h with
  | ret s m => exact ⟨[], r, by simp, rfl, ⟨rfl, fun _ h => h.elim⟩, List.prefix_rfl, fun _ h => by cases h⟩
  | @skip p ops ss m s m' ws hl _ ih =>
    obtain ⟨r₁, e₁, s₁, c₁⟩ := fed (fed_absorbs hR ops m hl) r hc
    have len : (absorbs X ops m ws).since.length = m.since.length + lens ops := by simp [s₁, hl]
    obtain ⟨c, w⟩ := ih r₁ c₁ (by rw [len]; exact hs)
    exact ⟨c, w.reach, e₁ ▸ w.cells, w.count, by rw [readQ_skip, ← len]; exact w.takes,
      (List.prefix_append _ _).trans (s₁ ▸ w.first), by have := w.caps; rwa [len] at this⟩
  | @more p ss m n ws m₁ s m' h₁ _ ih =>
    have h0 : m.since = [] := List.length_eq_zero_iff.1 hs.1
    obtain ⟨r₁, c₁, s₁, e₁⟩ := squeezes_keep hR (l := [n]) (m' := m₁) (ws := ws) r (hc h0) h0
      (by simp [squeezes, h₁])
    obtain ⟨c, w⟩ := ih r₁ (fun _ => c₁) (by rw [s₁]; exact hs.2)
    have len : m₁.since = m.since := s₁.trans h0.symm
    exact ⟨c, w.reach, e₁ ▸ w.cells, w.count, by rw [readQ_more, ← len]; exact w.takes,
      len ▸ w.first, by have := w.caps; rwa [len] at this⟩
  | @msg M k ops dec ss m s m' ws hl _ ih =>
    obtain ⟨r₁, e₁, s₁, c₁⟩ := fed (fed_absorbs hR ops m hl) r hc
    have len : (absorbs X ops m ws).since.length = m.since.length + lens ops := by simp [s₁, hl]
    obtain ⟨c, w⟩ := ih r₁ c₁ (by rw [len]; exact hs)
    refine ⟨c, w.reach, e₁ ▸ w.cells, w.count, ?_,
      (List.prefix_append _ _).trans (s₁ ▸ w.first), by have := w.caps; rwa [len] at this⟩
    rw [readQ_msg]
    refine .send ?_
    rw [← len, ← hl, cut_of_prefix (s₁ ▸ w.first)]
    exact w.takes
  | @cap i k n ss m s m' hl _ ih =>
    obtain ⟨r₁, e₁, s₁, c₁⟩ := fed (fed_digests hR m hl) r hc
    have len : (m.digests X n (e.cap i)).since.length = m.since.length + 7 * n := by simp [s₁, hl]
    obtain ⟨c, w⟩ := ih r₁ c₁ (by rw [len]; exact hs)
    refine ⟨c, w.reach, e₁ ▸ w.cells, w.count, ?_,
      (List.prefix_append _ _).trans (s₁ ▸ w.first), fun x hx => ?_⟩
    · rw [readQ_cap]; exact .commit (len ▸ w.takes)
    · rcases List.mem_cons.1 hx with rfl | hx
      · have := cut_of_prefix (s₁ ▸ w.first)
        rw [hl, List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD] at this
        exact this.symm
      · exact w.caps x (len ▸ hx)
  | @draw C μ k now later dec ss m ws m₁ s m' h₁ _ ih =>
    obtain ⟨h0, hn, hl, hp, hs⟩ := hs
    obtain ⟨r₁, c₁, s₁, a, e₁, ha, hw⟩ := draw_round hR r (List.length_pos_iff.1 h0) hn hl hp h₁
    obtain ⟨c, w⟩ := ih r₁ (fun _ => c₁) (by rw [s₁]; exact hs)
    refine ⟨(m.since, fun p : Fin 224 => stream X (cv X (ivFs X salt tag) m.ended) a p) :: c,
      w.reach, ?_, congrArg (· + 1) w.count, ?_, List.prefix_rfl, fun x hx => ?_⟩
    · rw [w.cells, e₁, Walk.cells, ha]; simp
    · rw [readQ_draw]
      refine .chal ?_
      have t := w.takes
      rw [s₁, hw] at t
      convert t using 4
      · exact List.map_congr_left fun p h => dif_pos (hp p h)
    · have t := w.caps
      rw [s₁] at t
      rw [sites, sites_succ] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact t y hy
  | read hseen _ ih =>
    obtain ⟨c, w⟩ := ih r hc hs
    exact ⟨c, w.reach, w.cells, w.count, .read hseen w.takes, w.first, w.caps⟩

theorem walk_sound_of (hR : RoundStmt) : WalkStmt := by
  intro K R Row S _ _ _ X salt tag e p ss m m' s r h0 hm hs h
  obtain ⟨c, w⟩ := walked hR h r (fun t => absurd t hm) hs
  have hc : Walk.cells X (ivFs X salt tag) m'.ended = c := by rw [w.cells, h0]; rfl
  dsimp only
  rw [hc]
  exact ⟨w.reach, w.count, w.takes.1, w.takes.2, w.first, w.caps⟩

end Aggregate.Iop.Fidelity.Walk
