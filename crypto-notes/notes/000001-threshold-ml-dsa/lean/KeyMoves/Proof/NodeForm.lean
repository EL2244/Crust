import KeyMoves.Proof.SetupRuns

/-! # Where the keys of nodes come from -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st : State T} {tr : List (State T)} {p q n m j : ℕ} {su : T.Name}
  {x : Setup T} {K : Com T} {r r' : Run T} {kind : Kind} {L : Finset ℕ}

/-- A run under the name of a set-up is a run of this set-up. -/
theorem Trace.sets_of_rid (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (b : Was tr q m r') (h2 : 2 ≤ r.step) (h2' : 2 ≤ r'.step)
    (e : r'.rid = r.rid) (s : r.Sets D K kind L) : r'.Sets D K kind L := by
  obtain ⟨e1, -, e2, -⟩ := h.same_rid hH b a h2' h2 e
  obtain ⟨I, hI⟩ := s.invite
  have := (h.fine b).sets h2' (e1.trans hI)
  rwa [show r'.sets = (L, ∅) by rw [← s.sets]; simp only [Run.sets, e2]] at this
/-- The keys of nodes come from parts. A giver outside `C` has sent its part, and the keys from a giver in `C` are known. -/
theorem Trace.rooted (hH : Injective D.H) (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) (h4 : r.step = 4) (s : r.Sets D K kind L) :
    ∃ came, r.node = r.nk D (D.forest K kind L) came ∧ ∀ g ∈ L, ∀ W ∈ (D.forest K kind L).part L g r.me.index, (g ∈ K.bad D → st.Knows D (came W)) ∧
      (g ∉ K.bad D → ∃ q m r', Was (st :: tr) q m r' ∧ 2 ≤ r'.step ∧ r'.me = ⟨false, g⟩ ∧ r'.rid = r.rid ∧
        came W = r'.nk D (D.forest K kind L) (fun _ => .own 0) W) := by
  obtain ⟨s₀, x, s₁, pre, r₀, r₁, i, live, next, e₁, lo, hi⟩ := h.crossed a (i := 3) (by omega)
  have w₀ : Was (st :: tr) p n r₀ := ⟨s₀, i.old, live.run⟩
  have g₁ := h.grows ⟨s₁, i.new, e₁⟩ a
  obtain ⟨I, hI⟩ := s.invite
  have inv := (h.same_run a w₀).1.trans hI
  cases next <;> first | exact (Run.Rows.not_setup ‹_› inv).elim | (dsimp only at hi; omega) | skip
  rename_i K' kind' I' part y step inv' forest parts
  cases inv.symm.trans inv'
  have g₀ := h.grows w₀ a (by omega)
  have sets : r₀.sets = (L, ∅) := by rw [← g₀.sets (by omega), s.sets]
  have rid := (g₀.two (by omega)).2
  rw [sets] at forest; subst forest
  refine ⟨r₀.came _ part, ((g₁ (by simp [h4])).four le_rfl).1.trans
    (Run.nodeKey_congr g₀.me g₀.out (g₀.one (by omega)).2.1 rid (g₀.two (by omega)).1 _ _ _).symm, fun g hg W hW => ?_⟩
  rw [g₀.me] at hW
  have giver : g ∈ r₀.givers (D.forest K kind L) := List.mem_filter.2 ⟨by rw [sets]; exact mem_rising.2 hg, by rw [sets]; simpa using List.ne_nil_of_mem hW⟩
  obtain ⟨stream, len, wrapped, hears⟩ := parts g giver
  have came : r₀.came (D.forest K kind L) part W = ((((D.forest K kind L).part L g r₀.me.index).zip (part g).keys).lookup W).getD (.own 0) := by
    rw [Run.came, sets, came_at (part := fun g => (part g).keys) giver hW]
  have s₀' : r₀.Sets D K kind L := h.sets_of_rid hH a w₀ (by omega) (by omega) rid.symm s
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · rw [sets] at len
    obtain ⟨key, mem, e⟩ := lookup_zip_mem hW len
    rw [came, e]
    rcases wrapped with w | w
    · rcases h.wrap_origin ((h.before i.old).wraps w) with ⟨q, m, r', l, w', -, ⟨-, s3, _, _, _, -, -, e⟩ | ⟨_, _, -, e⟩⟩ | ⟨_, _, _, _, _, _, _, _, -, -, -, -, e⟩
      · have := (congrArg Wrap.stream (Entry.part.inj e)).symm.trans stream
        simp only [Run.stream, Key.prf.injEq, hH.eq_iff, Word.send.injEq] at this
        have good := (h.sets_of_rid hH w₀ w' (by omega) (by omega) this.2.1 s₀').good
        exact ((mem_sdiff.1 good).2 (this.2.2.1 ▸ hb)).elim
      · simp at e
      · simp [e, Run.stream, hH.eq_iff] at stream
    · exact (h.before i.old).knows (w key mem)
  · obtain ⟨q, m, r', w', me, rid', -, ⟨-, s3, K', kind', I', inv', -, e⟩ | ⟨_, _, -, e⟩, -⟩ :=
      i.trace.tail.hears hH live.run (by omega) (l := ⟨false, g⟩) (by unfold Run.Good; rw [inv]; exact hb) hears
    swap; · simp at e
    replace w' : Was (st :: tr) q m r' := w'.mono ((List.suffix_cons _ _).trans i.suffix).subset
    have s' := h.sets_of_rid hH w₀ w' (by omega) (by omega) rid' s₀'
    obtain ⟨I'', inv''⟩ := s'.invite
    cases inv'.symm.trans inv''
    refine ⟨q, m, r', w', by omega, me, rid'.trans rid.symm, ?_⟩
    rw [came, Entry.part.inj e, s'.sets, me, lookup_zip_map hW]; rfl
/-- The seed that a place holds is known, or it names its run and its node. -/
theorem Trace.node_form (hH : Injective D.H) (h : Trace D C k (st :: tr)) (a : st.Admits D p su x j) {U} (hU : U ∈ (D.forest x.K x.kind x.L).family) :
    st.Knows D (x.node U) ∨ ∃ s, x.node U = .prf s (D.H (.down x.rid U)) ∨ x.node U = .prf s (D.H (.top x.rid U)) := by
  obtain ⟨K, b⟩ := a.sits
  obtain ⟨q, n, r, list, t⟩ := h.took (h.setup_ok hH a.setup b.seat).2
  obtain ⟨I, hI⟩ := t.invite
  have s := (h.fine t.was).sets (by have := t.step; omega) hI
  obtain ⟨came, e, from_⟩ := h.rooted hH t.was t.step s
  have f := t.form
  simp only [Run.written, Setup.mk.injEq, true_and, and_true] at f s e from_
  rw [f.1] at hU; rw [f.2.2.2, f.2.1, e]
  have w := s.fits.wood s.lines
  have hU := s.fits.2.2.2.2.2.1 U hU
  by_cases hA : (D.forest x.K x.kind r.sets.1).Adds r.sets.1 r.me.index U
  · obtain ⟨g, hg⟩ := w.giver hU r.me.index
    obtain ⟨bad, good⟩ := from_ g (mem_sdiff.1 (w.maker hU (Layout.giver_maker hg))).1 U (Layout.mem_part.2 ⟨hU, hA, hg⟩)
    rw [Run.nk_added hA]
    by_cases hb : g ∈ x.K.bad D
    · exact .inl (bad hb)
    · obtain ⟨_, _, r', -, -, -, rid, eq⟩ := good hb
      rw [eq, ← rid]
      exact (Run.nk_form _ U).imp_left fun e => by rw [e]; rfl
  · rcases e : (D.forest x.K x.kind r.sets.1).parent U with _ | W'
    · exact .inr ⟨_, .inr (Run.nk_top hA e)⟩
    · exact .inr ⟨_, .inl (Run.nk_down w hU hA e)⟩

end KeyMoves
