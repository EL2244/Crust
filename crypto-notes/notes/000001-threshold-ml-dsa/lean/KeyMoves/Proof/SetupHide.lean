import KeyMoves.Proof.SetupCrew

/-! # Pair keys of good pairs and keys of nodes over `C ∩ L` stay hidden -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st : State T} {tr : List (State T)} {p q n m a b g g' : ℕ} {su rid : T.Name}
  {K : Com T} {r r' : Run T} {kind : Kind} {L W : Finset ℕ} {list : List ((ℕ × ℕ) × T.Name)} {who : ℕ → ℕ × ℕ × Run T}

theorem Trace.kappa_hidden (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hs : ¬ st.Knows D (r.key D ⟨false, a⟩)) :
    ¬ st.Knows D (r.kappa D a) ∧ ¬ st.Knows D (r.pairKey D a) ∧ ∀ g x, ¬ st.Knows D (r.stream D a g x) := by
  have one : ¬ st.Knows D (r.kappa D a) := fun e => by
    rcases h.known_form hH e with e | e | e | e | e | ⟨q, m, r', -, -, -, e⟩ | e <;> first | exact hs e | simp [Run.kappa, saltOf, hH.eq_iff] at e
  refine ⟨one, fun e => ?_, fun g x e => ?_⟩ <;> rcases h.known_form hH e with e | e | e | e | e | ⟨q, m, r', -, -, -, e⟩ | e <;>
    first | exact hs e | exact one e | simp [Run.pairKey, Run.stream, saltOf, hH.eq_iff] at e

namespace Accord
variable (hH : Injective D.H) (h : Trace D C k (st :: tr)) (c : Accord D st tr su K kind L rid list who)
include c
theorem wood : (D.forest K kind L).Wood L := c.fits.wood c.lines
theorem maker_good (hW : W ∈ (D.forest K kind L).nodes) (hC : K.bad D ∩ L ⊆ W) (hg : g ∈ (D.forest K kind L).makers L ((D.forest K kind L).top W)) :
    g ∈ L \ K.bad D := by
  obtain ⟨a, b⟩ := mem_sdiff.1 (c.wood.maker hW hg)
  exact mem_sdiff.2 ⟨a, fun e => b (c.wood.top_subset hW (hC (mem_inter.2 ⟨e, a⟩)))⟩
include hH
/-- Both makers of a top form the same keys below it. -/
theorem makers_agree {came came'} : ∀ W ∈ (D.forest K kind L).nodes, K.bad D ∩ L ⊆ W → ∀ g ∈ (D.forest K kind L).makers L ((D.forest K kind L).top W),
    ∀ g' ∈ (D.forest K kind L).makers L ((D.forest K kind L).top W),
    (who g).2.2.nk D (D.forest K kind L) came W = (who g').2.2.nk D (D.forest K kind L) came' W := by
  refine c.wood.down fun W hW ih hC g hg g' hg' => ?_
  have gg := c.maker_good hW hC hg; have gg' := c.maker_good hW hC hg'
  obtain ⟨-, -, s, m, r, -⟩ := c.run g gg
  obtain ⟨-, -, s', m', r', -⟩ := c.run g' gg'
  have na := c.wood.maker_not_added hW hg; have na' := c.wood.maker_not_added hW hg'
  rcases e : (D.forest K kind L).parent W with _ | W'
  · rw [Run.nk_top (by rwa [s.sets, m]) e, Run.nk_top (by rwa [s'.sets, m']) e, s.sets, s'.sets, m, m', r, r']
    rw [Layout.top_self e] at hg hg'
    obtain ⟨a, b, e', ne, -⟩ := c.wood.two W hW e
    simp only [e', List.mem_cons, List.not_mem_nil, or_false] at hg hg' ⊢
    rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl
    · rfl
    · simp [Run.kappa, ne, m, m', r, r', (c.ends hH gg gg' ne).1, min_comm, max_comm]
    · simp [Run.kappa, ne, m, m', r, r', (c.ends hH gg' gg ne).1, min_comm, max_comm]
    · rfl
  · have t := c.wood.top_up hW e
    rw [Run.nk_down c.wood hW (by rwa [s.sets, m]) e, Run.nk_down c.wood hW (by rwa [s'.sets, m']) e, r, r',
      ih W' e (hC.trans (c.wood.up W hW W' e).2.subset) g (t ▸ hg) g' (t ▸ hg')]
include h
/-- A run under the same name is a form of the run of a member outside `C`. -/
theorem same (ha : a ∈ L \ K.bad D) (w : Was (st :: tr) q m r') (h2 : 2 ≤ r'.step) (e : r'.rid = rid) : r'.Sets D K kind L ∧
    ∀ came W, r'.nk D (D.forest K kind L) came W = (who r'.me.index).2.2.nk D (D.forest K kind L) came W := by
  have sets {l} (hl : l ∈ L \ K.bad D) : r'.Sets D K kind L ∧ (r'.me = ⟨false, l⟩ → q = (who l).1 ∧ m = (who l).2.1) := by
    obtain ⟨w', s4, s, m', r, -⟩ := c.run l hl
    obtain ⟨e1, -, e2, e3⟩ := h.same_rid hH w w' h2 (by omega) (e.trans r.symm)
    obtain ⟨I, hI⟩ := s.invite
    have := (h.fine w).sets h2 (e1.trans hI)
    rw [show r'.sets = (L, ∅) by rw [← s.sets]; simp only [Run.sets, e2]] at this
    exact ⟨this, fun e => e3 (e.trans m'.symm)⟩
  have s := (sets ha).1
  obtain ⟨rfl, rfl⟩ := (sets s.good).2 (by rw [← s.old])
  obtain ⟨w', s4, -⟩ := c.run _ s.good
  obtain ⟨-, e1, e2, e3, e4, e5, -⟩ := h.alike w' w (by omega) h2
  exact ⟨s, fun came W => congrFun (Run.nodeKey_congr e1 e2 e3 e5 e4 _ _ _) W⟩
theorem key_hidden (ha : a ∈ L \ K.bad D) (w : Was (st :: tr) q m r') (h2 : 2 ≤ r'.step) (e : r'.rid = rid) (hb : b ∈ (L \ K.bad D).erase r'.me.index) :
    ¬ st.Knows D (r'.key D ⟨false, b⟩) := by
  have s := (c.same hH h ha w h2 e).1
  obtain ⟨ne, hb⟩ := mem_erase.1 hb
  obtain ⟨x, y⟩ := s.peers b (mem_erase.2 ⟨ne, (mem_sdiff.1 hb).1⟩)
  obtain ⟨I, hI⟩ := s.invite
  refine h.key_hidden hH w h2 (.inr (.inr (.inr (e ▸ c.shut)))) x y ?_
  unfold Run.Good; rw [hI]; exact (mem_sdiff.1 hb).2
/-- Each holder of a node over `C ∩ L` holds the key that the makers form. -/
theorem holder (ha : a ∈ L \ K.bad D) : ∀ W ∈ (D.forest K kind L).nodes, K.bad D ∩ L ⊆ W → a ∉ W →
    ∀ g ∈ (D.forest K kind L).makers L ((D.forest K kind L).top W), (who a).2.2.node W = (who g).2.2.nk D (D.forest K kind L) (fun _ => .own 0) W := by
  obtain ⟨w, s4, s, m, r, -⟩ := c.run a ha
  obtain ⟨came, e, from_⟩ := h.rooted hH w s4 s
  rw [m] at from_; rw [e]
  refine c.wood.down fun W hW ih hC na g hg => ?_
  by_cases hA : (D.forest K kind L).Adds L a W
  · obtain ⟨g', hg'⟩ := c.wood.giver hW a
    have mk := Layout.giver_maker hg'
    obtain ⟨gL, gb⟩ := mem_sdiff.1 (c.maker_good hW hC mk)
    obtain ⟨q, m', r', w', h2, me, e', eq⟩ := (from_ g' gL W (Layout.mem_part.2 ⟨hW, hA, hg'⟩)).2 gb
    rw [Run.nk_added (by rwa [s.sets, m]), eq, (c.same hH h ha w' h2 (e'.trans r)).2, me]
    exact c.makers_agree hH W hW hC g' mk g hg
  · rcases e : (D.forest K kind L).parent W with _ | W'
    · refine c.makers_agree hH W hW hC a ?_ g hg
      rw [Layout.top_self e]; by_contra n
      exact hA ⟨(mem_sdiff.1 ha).1, na, fun _ => n, by simp [e]⟩
    · have t := c.wood.top_up hW e
      obtain ⟨-, -, s', m', r', -⟩ := c.run g (c.maker_good hW hC hg)
      rw [Run.nk_down c.wood hW (by rwa [s.sets, m]) e, Run.nk_down c.wood hW (by rw [s'.sets, m']; exact c.wood.maker_not_added hW hg) e, r, r',
        ih W' e (hC.trans (c.wood.up W hW W' e).2.subset) (fun n => hA ⟨(mem_sdiff.1 ha).1, na, by simp [e], by simpa [e] using n⟩) g (t ▸ hg)]
/-- No part that holds such a node lies under a known stream. -/
theorem not_shown (ha : a ∈ L \ K.bad D) (hC : K.bad D ∩ L ⊆ W) {s key} (e : key = .prf s (D.H (.down rid W)) ∨ key = .prf s (D.H (.top rid W)))
    (above : ¬ st.Knows D s) : ¬ st.Knows D key := by
  intro hs
  rcases h.known_origin hH hs with e' | ⟨p, n, r, l, x, w, o, e'⟩ | ⟨p, n, r, w, h2, -, e'⟩ | ⟨w, hw, kn, e'⟩ | ⟨su', j, x, U, u, -, w, -, nC, e'⟩
  · rcases e with rfl | rfl <;> exact above e'
  · obtain ⟨-, -, -, -, ⟨c, hc⟩, hh⟩ := (h.fine w).out l x o
    have := congrArg Prod.snd hh
    rcases e with rfl | rfl <;> simp_all [halves, hH.eq_iff]
  · rcases e' with e' | ⟨-, K, u, e'⟩ | ⟨l, x, o, e'⟩
    · rcases e with rfl | rfl <;> cases e'
    · rcases e with rfl | rfl <;> simp [saltOf, hH.eq_iff] at e'
    · have := congrArg Prod.fst ((h.fine w).out l x o).2.2.2.2.2
      rcases e with rfl | rfl <;> simp_all [halves, hH.eq_iff]
  · rcases h.wrap_origin hw with ⟨p, n, r, l, w', -, ⟨-, s3, K', kind', I, hI, -, e''⟩ | ⟨old, new, -, e''⟩⟩ | ⟨p, K, j, y, name, c, rid, x, -, -, -, hl, rfl⟩
    · cases e''
      obtain ⟨W', hW', rfl⟩ := List.mem_map.1 e'
      obtain ⟨e1, rfl⟩ : r.rid = rid ∧ W' = W := by
        rcases Run.nk_form (D := D) (r := r) (D.forest K' kind' r.sets.1) W' with f | ⟨u, f | f⟩ <;> rw [Run.nk] at f <;> rw [f] at e <;>
          simp [hH.eq_iff] at e <;> exact e.2
      have s := (c.same hH h ha w' (by omega) e1).1
      obtain ⟨I', hI'⟩ := s.invite
      obtain ⟨rfl, rfl, -⟩ := Invite.setup.inj (hI.symm.trans hI')
      rw [s.sets] at hW'
      obtain ⟨hW, hA, hg⟩ := Layout.mem_part.1 hW'
      refine (h.kappa_hidden hH (c.key_hidden hH h ha w' (by omega) e1 (mem_erase.2 ⟨fun e => ?_, mem_sdiff.2 ⟨hA.1, fun hb => ?_⟩⟩))).2.2 _ _ kn
      · exact c.wood.maker_not_added hW (Layout.giver_maker hg) (e ▸ hA)
      · exact hA.2.1 (hC (mem_inter.2 ⟨hb, hA.1⟩))
    · simp at e''
    · rcases e with rfl | rfl <;> simp [saltOf, hH.eq_iff] at e'
  · obtain ⟨e1, rfl⟩ : rid = x.rid ∧ W = U := by
      rcases e with rfl | rfl <;> simp [hH.eq_iff] at e' <;> exact e'.2
    obtain ⟨p, n, r, _, t⟩ := h.took w
    have s := (c.same hH h ha t.was (by have := t.step; omega) (by rw [e1, t.form]; rfl)).1
    obtain ⟨I, hI⟩ := s.invite; obtain ⟨I', hI'⟩ := t.invite
    rw [t.form, ← (Invite.setup.inj (hI.symm.trans hI')).1, Run.written, s.sets] at nC
    exact nC hC
theorem node_hidden : ∀ W ∈ (D.forest K kind L).nodes, K.bad D ∩ L ⊆ W → ∀ g ∈ (D.forest K kind L).makers L ((D.forest K kind L).top W),
    ¬ st.Knows D ((who g).2.2.nk D (D.forest K kind L) (fun _ => .own 0) W) := by
  refine c.wood.down fun W hW ih hC g hg => ?_
  have gg := c.maker_good hW hC hg
  obtain ⟨w, s4, s, m, r, -⟩ := c.run g gg
  have na := c.wood.maker_not_added hW hg
  rcases e : (D.forest K kind L).parent W with _ | W'
  · rw [Run.nk_top (by rwa [s.sets, m]) e, r, s.sets, m]
    refine c.not_shown hH h gg hC (.inr rfl) (h.kappa_hidden hH (c.key_hidden hH h gg w (by omega) r ?_)).1
    have good {b} := c.maker_good (g := b) hW hC
    rw [Layout.top_self e] at hg good
    obtain ⟨a, b, e', ne, -⟩ := c.wood.two W hW e
    simp only [e', List.mem_cons, List.not_mem_nil, or_false] at hg good ⊢
    rcases hg with rfl | rfl
    · simpa [m, ne.symm] using good (.inr rfl)
    · simpa [m, ne] using good (.inl rfl)
  · rw [Run.nk_down c.wood hW (by rwa [s.sets, m]) e, r]
    exact c.not_shown hH h gg hC (.inl rfl) (ih W' e (hC.trans (c.wood.up W hW W' e).2.subset) g (c.wood.top_up hW e ▸ hg))
theorem seed_hidden (ha : a ∈ L \ K.bad D) (hW : W ∈ (D.forest K kind L).family) (hC : K.bad D ∩ L ⊆ W) (na : a ∉ W) : ¬ st.Knows D ((who a).2.2.node W) := by
  have hW := c.fits.2.2.2.2.2.1 W hW
  obtain ⟨g, hg⟩ := c.wood.giver hW 0
  rw [c.holder hH h ha W hW hC na g (Layout.giver_maker hg)]
  exact c.node_hidden hH h W hW hC g (Layout.giver_maker hg)
theorem pair_hidden (ha : a ∈ L \ K.bad D) (hb : b ∈ (L \ K.bad D).erase a) : ¬ st.Knows D ((who a).2.2.pairKey D b) := by
  obtain ⟨w, s4, -, m, r, -⟩ := c.run a ha
  exact (h.kappa_hidden hH (c.key_hidden hH h ha w (by omega) r (by rwa [m]))).2.1
end Accord

end KeyMoves
