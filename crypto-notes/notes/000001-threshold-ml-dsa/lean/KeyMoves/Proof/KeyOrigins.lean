import KeyMoves.Proof.Facts
import KeyMoves.Proof.StepsPlace

/-! # Where set-ups, claims and filed cells come from -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p j u : ℕ} {K : Com T}

theorem Trace.setup_seat (h : Trace D C k tr) (hs : s ∈ tr) {su} : ∀ {x}, (s.place p).setups su = some x → ∃ j, (s.place p).seat = some (x.K, j) := by
  refine h.all (P := fun s => ∀ {x}, (s.place p).setups su = some x → ∃ j, (s.place p).seat = some (x.K, j)) nofun ?_ hs
  intro s tr x s' _ h d ih y e
  rcases d.setups e with e | ⟨n, -, r, K, kind, I, -, live, -, invite, -, rfl, -⟩ | ⟨-, -, -, -, -, -, s₀, -, -, -, e', rfl, -⟩
  · exact (ih e).imp fun _ => d.before.seat _ _
  · exact ⟨_, d.before.seat _ _ (by rw [h.seat_of_run ⟨s, List.mem_cons_self, live.run⟩, invite]; rfl)⟩
  · exact (ih (x := s₀) e').imp fun _ => d.before.seat _ _
/-- A claim under a line outside `C` comes from a row that the place of this line has stored. -/
theorem Trace.claim_row (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {R g} (e : (K, j, R, g) ∈ (s.place p).claims) (hj : j ∉ K.bad D) :
    ∃ q, ∃ s' ∈ tr, ∃ G y, (s'.place q).seat = some (K, j) ∧ (s'.place q).gen = some G ∧ G.key = g ∧ (R, y) ∈ (s'.place q).rows := by
  obtain ⟨x, o, s₀, s₁, pre, post, split, -, h0, h1, c⟩ := h.began (P := fun s => (K, j, R, g) ∈ (s.place p).claims) nofun hs e
  have sub : s₀ :: pre <:+ tr := ⟨post ++ [s₁], by simp [split]⟩
  replace h := h.suffix sub (by simp)
  obtain ⟨n, y, a, K', u, G, -, asked, tagged, rfl : K = _, e⟩ := (c.did.claimsBy h1).resolve_left h0
  obtain ⟨-, -, -, ok, -, hl, -⟩ := h.asked_seat List.mem_cons_self asked
  obtain ⟨x, out, s₂, s₃, pre', post', split', -, h2, h3, v⟩ := h.began (P := fun s => (y.ct.secret, D.H (.answer y _ a)) ∈ s.logs.tags) nofun
    List.mem_cons_self (h.answer_logged hH asked hj tagged)
  have h₂ : s₂ ∈ s₀ :: pre := by simp [split']
  obtain ⟨q, G, rfl, -, member, claims, -⟩ := h.answer_step hH h₂ v.did ok hl h2 h3
  rw [claims] at e
  obtain ⟨z, hz, e⟩ := List.mem_map.1 e
  cases e
  exact ⟨q, s₂, sub.subset h₂, G, z.2, member.seat, member.gen, rfl, hz⟩
theorem Did.cellsBy {x} (d : Did D C k s x s') {name c} (e : (s'.place p).cells name j = some c) : (s.place p).cells name j = some c ∨
    ∃ n y K u G, s.Member D p K u G ∧ (s.place p).asked n = some (y, j) ∧ y.K = K ∧ ∀ salt ∈ c.2, ∃ w key ct, s.Wrapped D w ∧ salt ∈ w.keys ∧
      w.stream = .prf key (D.H (.saltPad y y.ct.target name ct)) := by
  cases d <;> first
    | exact .inl e
    | exact .inl (put_same (fun z => z.cells name) e rfl)
    | exact .inl (put_clear (fun z => z.cells name) e rfl)
    | skip
  case file _ n a K u G y j' cells member asked _ _ _ wrapped filed =>
    rcases put_cases (P := fun z => z.cells name j = some c) e with ⟨rfl, e⟩ | ⟨-, e⟩
    · rcases update_some e with ⟨rfl, e⟩ | ⟨-, e⟩
      · rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩
        · obtain ⟨own, ct, -, z, hz, -, rfl : name = _, e⟩ := filed _ (mem_of_lookup e)
          refine .inr ⟨n, y, K, u, G, member, asked, own, fun salt hs => ?_⟩
          rw [show c.2 = _ from e] at hs
          split_ifs at hs with st
          · exact ⟨_, _, ct, wrapped z hz, List.mem_of_mem_head? hs, st⟩
          · cases hs
        · exact .inl e
      · exact .inl e
    · exact .inl e
/-- A filed cell lies under a line of the own committee, and the adversary knows the salt that came from a line of `C`. -/
theorem Trace.cell_origin (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) {name c} (e : (s.place p).cells name j = some c)
    (hK : (s.place p).seat = some (K, u)) : j ∈ K.all ∧ (j ∈ K.bad D → ∀ salt ∈ c.2, st.Knows D salt) := by
  obtain ⟨x, o, s₀, s₁, pre, post, split, -, h0, h1, c'⟩ := h.began (P := fun s => (s.place p).cells name j = some c) nofun hs e
  have sub : s₀ :: pre <:+ st :: tr := ⟨post ++ [s₁], by simp [split]⟩
  have h₀ := h.suffix sub (by simp)
  have e₀ := h.earlier hH (sub.subset List.mem_cons_self)
  obtain ⟨n, y, K', u', G, member, asked, rfl, salts⟩ := (c'.did.cellsBy h1).resolve_left h0
  cases (e₀.seat _ _ member.seat).symm.trans ((h.earlier hH hs).seat _ _ hK)
  obtain ⟨ok, -, ⟨z, hz, tg⟩, -⟩ := h₀.asked_ok List.mem_cons_self asked member.seat
  refine ⟨Com.mem_all_of_line hz, fun b salt hs => ?_⟩
  obtain ⟨w, key, ct, wr | wr, m, st⟩ := salts salt hs
  · exfalso
    rcases h₀.wrap_origin wr with ⟨_, _, r, l, -, -, ⟨-, -, _, _, _, -, -, e⟩ | ⟨_, _, -, e⟩⟩ | ⟨q, K', j', y', _, _, _, _, se, rfl, -, -, rfl⟩
    · cases e; cases hH (Key.prf.inj st).2
    · simp at e
    · cases hH (Key.prf.inj st).2
      obtain ⟨na, li, -⟩ := h₀.seat_ok List.mem_cons_self se
      cases ok.line_inj hz li tg.symm
      simp [Com.bad, li, na] at b
  · exact e₀.knows (wr salt m)

end KeyMoves
