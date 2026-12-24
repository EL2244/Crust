import Moulin.Proof.Majority.Sure.LastList
import MoulinUnaided.Proof.Whole.Flat.TwoLine
import MoulinUnaided.Proof.Whole.Flat.UpBase
import MoulinUnaided.Whole.Parts.Caps
import MoulinUnaided.Whole.StrongWin
open MoulinUnaided.Whole.StrongWin.Flat
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Listed
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open Moulin.Engine (Task)
open MoulinUnaided.Whole.StrongWin (Complete marked)
open MoulinUnaided.Whole.StrongWin.Flat (Match Lists Grows rank_inj)
open Moulin.Proof.FirmUp (Book Entry taken)
open Moulin.Proof.Real.Firm (adds Sent)
variable {G : Setup} {x : Fin 128} {m m' : Marks G} {e e' : Entry} {l l' : Book} {z z' : State G} {t : Bool → State G} {c r r' : ℕ}
  {gs : Gates G}

theorem route_grows (k : Places) (idle : Party G × Moulin.Engine.Task (eng G)) (y : Ask G) (m : Marks G) : Leaves (fun r => Grows m r.2) (route k idle x y m) := by
  have same : Grows m m := ⟨List.prefix_rfl, List.prefix_rfl⟩
  rcases y with ((((⟨y, h⟩ | _ | _) | _) | ⟨j, u⟩ | _ | _ | ⟨c, _⟩ | _ | _) | _)
  case move.base.inl.up =>
    cases y
    case net r j y =>
      rw [route_net]
      split_ifs
      · exact same
      intro o v
      show Grows m (ite _ _ _)
      split_ifs
      · cases m.gs.tries r j y
        exacts [same, ⟨List.prefix_append .., List.prefix_rfl⟩]
      · exact same
    all_goals first | exact h.elim | exact fun _ => same | exact fun _ _ => same
  case move.start =>
    simp only [route]
    split_ifs
    · intro o
      show Leaves _ (ite _ _ _)
      split_ifs
      exacts [fun _ => same, same]
    · exact same
  case move.pass =>
    simp only [route]
    cases m.runs[c]? with
    | none => exact same
    | some y =>
      simp only [Option.elim]
      split_ifs
      · exact same
      intro o
      show Grows m (ite _ _ _)
      split_ifs
      exacts [⟨List.prefix_rfl, List.prefix_append ..⟩, same]
  all_goals first | exact fun _ => same | exact fun _ _ => same
theorem tagged_up {s} (H : Holding gs s z z') (p : gs.pick s r = some r') {P L} (h : z'.Tagged P r' L) : z.Tagged P r L := fun i hi => by
  have := h i hi
  rw [H.tags, List.mem_filterMap] at this
  obtain ⟨⟨b1, b2, b3⟩, mb, hb⟩ := this
  obtain ⟨r', p', hb⟩ := Option.map_eq_some_iff.1 hb
  simp only [Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl, rfl⟩ := hb
  exact Gates.pick_inj p' p ▸ mb
theorem wave_on (h : Seven m.gates x z t) (sees : m.Sees z) (hc : m.waves[c]? = some (true, r)) :
    ∃ a u g r', a.run = r ∧ m.gates[r]? = some g ∧ m.gs.pick true r = some r' ∧ u.of = g.key ∧ (m.gs.run r u).of = g.own ∧
      z.led c = (if lead u.parties = some a.party then some (u, a) else none) ∧
      (t true).led (rank (m.waves.map (·.1)) c) = if lead u.parties = some a.party then some (m.gs.run r u, { a with run := r' }) else none := by
  rw [sees.1, List.getElem?_map] at hc
  obtain ⟨a, ha, hc⟩ := Option.map_eq_some_iff.1 hc
  obtain ⟨sd, rfl⟩ := Prod.mk.inj hc
  obtain ⟨g, hg, nm⟩ := h.1.waves a (List.mem_of_getElem? ha)
  have lt := (List.getElem?_eq_some_iff.1 hg).1
  have hp : m.gs.pick true a.run = some (m.gs.rank a.run) := sd ▸ Gates.pick_side lt
  have len := h.1.runs.length_eq
  have hu := List.getElem?_eq_getElem (len ▸ lt : a.run < z.runs.length)
  have ran : Ran m.gates g z.runs[a.run] := by
    have := List.forall₂_iff_get.1 h.1.runs |>.2 a.run lt (len ▸ lt)
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hg
    exact this
  generalize z.runs[a.run] = u at hu ran
  have e : (t true).requests[rank (m.waves.map (·.1)) c]? = some { a with run := m.gs.rank a.run } := by
    rw [sees.1, List.map_map, (h.2 true).waves]
    exact (getElem?_rank (h.1.wave_side _) ha sd).trans (by rw [hp]; rfl)
  have e' : (t true).runs[m.gs.rank a.run]? = some (m.gs.run a.run u) := by
    rw [(h.2 true).runs, Gates.getElem?_pick len.symm (fun y => m.gs.run y.2 y.1) hp, hu]; rfl
  refine ⟨a, u, g, _, rfl, hg, hp, ran.1, ?_, by simp only [State.led, ha, hu, Option.bind_some],
    by simp only [State.led, e, e', Option.bind_some, Gates.run_seats]⟩
  cases u with
  | keygen => exact (nm ran.2.2).elim
  | batch P k | reshare P k =>
    obtain ⟨g', e, q⟩ := ran.2.2.2
    exact (Gates.record_of e q).trans ((h.1.keys g' (List.mem_of_getElem? e) _ (List.mem_of_getElem? hg)).1 (q.trans ran.1)).2
theorem lists_turn (L : StrongWin.Flat.Lists m l l') (h : Seven m.gates x z t) (sees : m.Sees z) (hc : m.waves[c]? = some (true, r)) (y : Item G) :
    StrongWin.Flat.Lists m (adds (.up ⟨.turn c y, trivial⟩) z l) (adds (.up ⟨.turn (rank (m.waves.map (·.1)) c) y, trivial⟩) (t true) l') := by
  obtain ⟨a, u, g, r', rfl, hg, hp, k1, k2, e1, e2⟩ := wave_on h sees hc
  have old := L.left (.up ⟨.turn c y, trivial⟩) z
  cases y
  case two y =>
    simp only [adds, e1, e2] at old ⊢
    split_ifs at old ⊢
    swap; · exact old
    dsimp only at old ⊢
    split
    swap; · simp only [*]
    intro e' he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨e, hm, k⟩ := L e' he
      exact ⟨e, List.mem_append_left _ hm, k⟩
    obtain ⟨i, hi, he⟩ := List.mem_filterMap.1 he
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 he
    exact ⟨⟨c, i, u.of, u.row, a.A, a.mu, a.m, wTilde u.row a.A w.rows.test.tie (y i), false⟩,
      List.mem_append_right _ (List.mem_filterMap.2 ⟨i, hi, by rw [hw]; rfl⟩), ⟨_, g, hc, hg, k1, k2⟩, rfl,
      ⟨rfl, Gates.run_row .., rfl, rfl, rfl, by simp only [Gates.run_row]⟩, id⟩
  case four y =>
    simp only [adds, e1, e2] at old ⊢
    split_ifs at old ⊢
    swap; · exact old
    dsimp only at old ⊢
    split
    swap; · simp only [*]
    rename_i ts ht
    simp only [ht] at old
    by_cases s' : Sent (t true) (m.gs.run a.run u) { a with run := r' }
    swap; · rw [if_neg s']; exact old
    have s : Sent z u a := by
      simp only [Sent, Gates.run_seats] at s'
      exact ⟨tagged_up (h.2 true) hp s'.1, tagged_up (h.2 true) hp s'.2.1, tagged_up (h.2 true) hp s'.2.2⟩
    rw [if_pos s', if_pos s]
    intro e' he
    obtain ⟨d', hd, rfl⟩ := List.mem_map.1 he
    obtain ⟨d, hm, k⟩ := L d' hd
    refine ⟨_, List.mem_map_of_mem hm, ?_⟩
    by_cases q : d'.c = rank (m.waves.map (·.1)) c ∧ (ts d'.i).isSome
    · obtain ⟨_, _, w, -⟩ := k.wave
      have : d.c = c := rank_inj (by rw [List.getElem?_map, w]; rfl) (by rw [List.getElem?_map, hc]; rfl) (k.place.symm.trans q.1)
      rw [if_pos q, if_pos ⟨this, k.same.1 ▸ q.2⟩]
      exact ⟨k.wave, k.place, k.same, id⟩
    · rw [if_neg q]
      split_ifs
      exacts [⟨k.wave, k.place, k.same, fun _ => rfl⟩, k]
  all_goals exact L
theorem match_complete (k : Match m e e') (h : Seven m.gates x z t) (sees : m.Sees z) (n : Complete (t true) e') : Complete z e := by
  obtain ⟨r, g, hc, -⟩ := k.wave
  obtain ⟨a, u, g, r', rfl, hg, hp, -, -, e1, e2⟩ := wave_on h sees hc
  obtain ⟨u', a', y, L, h1, h2, h3, t1, t2, t3, h4⟩ := n
  rw [k.place, e2] at h1
  split_ifs at h1 with ld
  cases h1
  simp only [Gates.run_seats] at t1 t2 t3 h4
  refine ⟨u, a, y, L, by rw [e1, if_pos ld], k.same.1 ▸ h2, h3, tagged_up (h.2 true) hp t1, tagged_up (h.2 true) hp t2,
    tagged_up (h.2 true) hp t3, fun j hj => ?_⟩
  obtain ⟨b', hb, q1, q2, q3⟩ := h4 j hj
  rw [(h.2 true).waves, List.mem_filterMap] at hb
  obtain ⟨b, mb, hb⟩ := hb
  obtain ⟨_, p, rfl⟩ := Option.map_eq_some_iff.1 hb
  exact ⟨b, mb, q1, Gates.pick_inj p (hp.trans (congrArg some q2.symm)), q3⟩
theorem lists_marked (L : StrongWin.Flat.Lists m l l') (h : Seven m.gates x z t) (sees : m.Sees z) : StrongWin.Flat.Lists m (marked z l) (marked (t true) l') :=
  fun _ he => by
  obtain ⟨d', hd, rfl⟩ := List.mem_map.1 he
  obtain ⟨d, hm, k⟩ := L d' hd
  exact ⟨_, List.mem_map_of_mem hm, k.wave, k.place, k.same, fun n => decide_eq_true (match_complete k h sees (of_decide_eq_true n))⟩
end MoulinUnaided.Whole.Marking.Spot.Listed
