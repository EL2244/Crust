import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.EnterLoop
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.SumKo
-- A copy of `MoulinUnaided.Proof.EngineWitness.Enter`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset MoulinUnaided.Engine.Witness.Enter

theorem enters : Enters := by
  intro G F H U base coins takes ρ s t n g k a out hG ht hR hn hC hU hL hP D hk ha hout
  obtain ⟨h, hh⟩ : ∃ h, (t.old.sort (· ≤ ·)).head? = some h := by
    obtain ⟨j, hj⟩ : t.old.Nonempty := card_pos.1 (lt_of_lt_of_le two_pos (Sum.card_old (D := D) hG ht).1)
    exact Option.isSome_iff_exists.1 (List.isSome_head?.2 (List.ne_nil_of_mem ((mem_sort _).2 hj)))
  have ho : h ∈ t.old := (mem_sort _).1 (List.mem_of_mem_head? hh)
  have hs : ∀ j ∈ t.old ∪ t.new, (k j).isSome := fun j hj => by rw [ha j hj]; rfl
  obtain ⟨r, h1, h2⟩ := together_round (p := crew D) ⟨h, mem_union_left _ ho⟩ hk hs
  have h3 := fun j hj => (obeys_crew (D := D) hL hP hj).hops (h1 j hj)
  obtain ⟨y, w, p1, B⟩ := play_starts (H := H) (U := U) (base := base) (coins := coins) (ρ := ρ) (s := s) ht hC hh hR hn fun j hj =>
    ⟨h1 j hj, Ahead.ne h2 hs hj⟩
  obtain ⟨y', l', w', cs, past, r', p2, B', q⟩ := play_loop (s := s) (n := n) hU hC hh hs
    (List.range (n + 7)) [] (fun _ => []) r y _ w B h2 fun j hj => ⟨rfl, by rw [List.length_range]; exact h3 j hj⟩
  have run : ∀ j ∈ t.old ∪ t.new, ∀ p : Run G → Bool, (∀ b, p b → b.party = j) → (∀ b, b.party = j → b.dg = (t, cs) → p b) →
      ∃ b, w'.runs.find? p = some b ∧ b.kept = some (a j) ∧ b.given = (a j).given := by
    intro j hj p hp' hp
    obtain ⟨c, hc⟩ := place_of hj
    obtain ⟨⟨b, hb, e1, e2, -⟩, -⟩ := B'.seat c j hc
    rw [(q j hj).1] at hb
    obtain ⟨b', hb'⟩ : ∃ b', w'.runs.find? p = some b' := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨_, List.mem_of_getElem? hb, hp _ e1 e2⟩
    obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hb')
    have hl : c' < (seats t).length := B'.len ▸ (List.getElem?_eq_some_iff.1 hc').1
    obtain ⟨⟨b₂, hb₂, e3, -, -, e4⟩, -⟩ := B'.seat c' _ (List.getElem?_eq_getElem hl)
    have e5 : (seats t)[c'] = j := by
      have := List.find?_some hb'
      rw [Option.some.inj (hc'.symm.trans hb₂)] at this
      rw [← e3, ← hp' _ this]
      rcases r' (seats t)[c'] with _ | _ <;> rfl
    rw [e5, (q j hj).1, ha j hj] at hb₂
    obtain rfl := Option.some.inj (hc'.symm.trans hb₂)
    obtain ⟨r1, r2, rest, e6, e7⟩ := (q j hj).2 _ (ha j hj)
    exact ⟨_, hb', rfl, by simp [landed, e4, e5, e6, e7]⟩
  have kept (j) (hj : j ∈ t.old) : (w'.run (t, cs) j).bind (·.kept) = some (a j) := by
    obtain ⟨b, hb, e, -⟩ := run j (mem_union_left _ hj) (fun b => b.party = j ∧ b.dg = (t, cs))
      (fun _ h => (of_decide_eq_true h).1) fun b e e' => decide_eq_true ⟨e, e'⟩
    rw [World.run, hb, Option.bind_some, e]
  let kp (j : Party G) := (w'.run (t, cs) j).bind (·.kept)
  refine ⟨⟨t, out.told, fun j => out.held.map (D.share j ((kp j).elim 0 (·.σ))), w'.holds (t, cs),
    fun j => (kp j).elim 0 (·.lo.2.2)⟩, ⟨rfl, rfl, fun j hj => by simp only [kp, kept j hj]; exact ⟨rfl, rfl⟩, fun j hj => ?_⟩,
    fun v z y₂ z' h0 hz => ?_⟩
  · obtain ⟨b, hb, -, e⟩ := run j (mem_union_right _ hj) (fun b => b.party = j ∧ b.dg.rid.near = (Digest.rid (t, cs)).near)
      (fun _ h => (of_decide_eq_true h).1) fun b e e' => decide_eq_true ⟨e, by rw [e']⟩
    show w'.holds (t, cs) j = _
    rw [World.holds, if_pos (show j ∈ t.new from hj), hb, ← e]
    rfl
  have h0' : (seats t)[0]? = some h := by rw [← List.head?_eq_getElem?, seats, List.head?_append, hh]; rfl
  obtain ⟨⟨b, hb, e1, e2, -⟩, -⟩ := B'.seat 0 h h0'
  rw [(q h (mem_union_left _ ho)).1, ha h (mem_union_left _ ho)] at hb
  obtain ⟨w₂, p3⟩ := play_gate (H := H) (U := U) (ρ := ρ) (s := s) (v := v) (y := y₂) (z := coins z (l' ++ base z))
    (z' := coins z' (l' ++ base z)) hb
    (by simpa [Run.Leads, landed, e1, e2, honest, honest_old hC] using hh) rfl B'.passed (fun j hj => by
      have hj : j ∈ t.old ∪ t.new := by simpa [landed, e2, Echo.senders] using (mem_sdiff.1 hj).1
      obtain ⟨c, hc⟩ := place_of hj
      have := (B'.seat c j hc).2.2
      rw [(q j hj).1] at this
      simpa [landed, e2] using sealsAt_tag this)
    (by simp only [World.entry, landed, e2, Option.bind_eq_bind, Option.bind_some, hout h ho]; rfl)
    (by rw [hU.enter]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, hz, rfl⟩)
  refine ⟨w₂, l' ++ base z, ?_⟩
  have p1 := p1 z h0
  rw [List.nil_append, (hU.set z []).2.2.1] at p1
  have p2 := p2 z h0
  rw [List.nil_append, (hU.set z []).2.2.1] at p2
  rw [relays_eq, serve_bind]
  refine mid_bind p1 ?_
  rw [serve_bind]
  exact mid_bind p2 p3
end MoulinUnaided.Engine.Witness
