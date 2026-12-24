import Moulin.Proof.Majority.Roster.FlatBookStart
import Moulin.Proof.Majority.Roster.FlatPadStep
import MoulinUnaided.Proof.Whole.Flat.KeyBookDraw
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Kinds
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (honest)
open Moulin.Engine (Task Act Move Digest Echo Common)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys Bits Pledge number opening piece)
open MoulinUnaided.Engine.Shared (noStr)
open MoulinUnaided.Whole.CrsLayer (Book Tell Telling pledges opens look)
open MoulinUnaided.Engine.Shared.Sides (heads act retask Wider Starts Replies Audits)
open Moulin.Engine.Maj.Sides (Aim Renames renum mid)
open MoulinUnaided.Whole.KeyStore (Source)
open MoulinUnaided.Whole.Parts (rules)
variable {G : Setup} {l : Places} {g : Table G} {nb : ℕ} {x : Lanes} {m : Marks G} {z : St G} {t : Bool → St G}
variable {j : Party G} {y : Moulin.Engine.Task (eng G)} {idle : Party G × Moulin.Engine.Task (eng G)}
theorem listed_renum (n o) : listed j (renum y n) o = listed j y o := by
  simp only [listed, LatticeCommit.own, renum_old, renum_new]
theorem idle_seat (h : Idle x idle) : idle.1 ∈ idle.2.old \ G.C ∧ (honest idle.2.old).head? ≠ some idle.1 := by
  obtain ⟨i, ⟨k⟩⟩ := idle
  obtain ⟨-, ρ, rfl, -, a, b⟩ := h
  exact ⟨a, b⟩
theorem idle_leads (h : Idle x idle) : ¬ isFirstHonest idle.1 idle.2 := fun e => (idle_seat h).2 e.1
theorem idle_origin (h : Idle x idle) (u : Notebook G) : origin l false u idle.2 = some (.fixed false) ∧ timed u.gates idle.2 = idle.2 := by
  obtain ⟨i, ⟨k⟩⟩ := idle
  obtain ⟨-, ρ, rfl, -⟩ := h
  exact ⟨(origin_make ρ).trans (if_pos nofun), rfl⟩
theorem Rel.count (h : Rel l x z (m, t)) :
    m.runs.countP (fun y => isFirstHonest y.2.1 y.2.2) = z.2.1.runs.countP fun a => a.Leads ∧ a.dg.1.to.isSome := by
  rw [show m.runs = _ from h.runs, heads, List.map_map, List.countP_map]
  exact List.countP_congr fun a _ => by simp only [Function.comp, decide_eq_true_eq, isFirstHonest, back_old, back_to]; rfl
theorem heads_old {w w' : Moulin.Engine.World (eng G)} (e : heads w' = heads w ++ [(j, y)]) {P : Moulin.Engine.Task (eng G) → Prop} {c : ℕ}
    (h : ∀ a ∈ w'.runs[c]?, P a.dg.1) : (∀ a ∈ w.runs[c]?, P a.dg.1) ∧ (c = w.runs.length → P y) := by
  have q (v : Party G × Moulin.Engine.Task (eng G)) (hv : (heads w ++ [(j, y)])[c]? = some v) : P v.2 := by
    rw [← e, heads, List.getElem?_map] at hv
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact h a ha
  refine ⟨fun a ha => q (a.party, a.dg.1) ?_, fun hc => q (j, y) (by simp [hc, heads])⟩
  rw [List.getElem?_append_left (by simpa [heads] using (List.getElem?_eq_some_iff.1 ha).1), heads, List.getElem?_map, Option.mem_def.1 ha]
  rfl
theorem kept_other {c c' : ℕ} (ne : c' ≠ c) (o : Fin 4 → Pledge) (u : List ((ℕ × Fin 4) × Moulin.Engine.Piece × Bits)) (e) :
    (List.ofFn (fun e => ((c, e), (o e).1, (o e).2.2)) ++ u).lookup (c', e) = u.lookup (c', e) := by
  have (i : Fin 4) : ((c', e) == (c, i)) = false := by simp [ne]
  simp [List.ofFn_succ, List.lookup_cons, this]
theorem Rel.start (h : Rel l x z (m, t)) (hi : Idle x idle) (hy : Admitted l x m y) {w₁ w₂ w₃ s₁ s₂ s₃ two four two' four' o o'} : let a := aim m x y
    Engine.Shared.Sides.Rel (aimsAt l x z (m, t)) w₁ (update (update (fun s => (t s).2.1) a.1 w₂) (!a.1) w₃) →
    heads w₁ = heads z.2.1 ++ [(j, timed z.1.gates y)] → let c := z.2.1.runs.length
    Rel l x (started j y z.1 c s₁ two four o, w₁, z.2.2) ({ m with runs := m.runs ++ [(a.1, j, y)] },
      update (update t a.1 (started j a.2 (t a.1).1 c s₂ two four o, w₂, (t a.1).2.2)) (!a.1)
        (started idle.1 idle.2 (t (!a.1)).1 c s₃ two' four' o', w₃, (t (!a.1)).2.2)) := by
  intro a hw hh c
  obtain ⟨n, hn⟩ : ∃ n, a.2 = renum y n := aim_renum y
  have h2 : aimsAt l x z (m, t) (timed z.1.gates y) = some (a.1, timed (t a.1).1.gates a.2) := aims_timed hy
  have ne : a.1 ≠ !a.1 := by cases a.1 <;> nofun
  have B : Booked m.gates ((aimsAt l x z (m, t)).on a.1) a.1 z (t a.1).1 := h.book _
  have B' : Booked m.gates ((aimsAt l x z (m, t)).on (!a.1)) (!a.1) z (t (!a.1)).1 := h.book _
  have L : z.1.leads = m.runs.countP fun y => isFirstHonest y.2.1 y.2.2 := h.leads
  have same : aimsAt l x (started j y z.1 c s₁ two four o, w₁, z.2.2) ({ m with runs := m.runs ++ [(a.1, j, y)] },
      update (update t a.1 (started j a.2 (t a.1).1 c s₂ two four o, w₂, (t a.1).2.2)) (!a.1)
        (started idle.1 idle.2 (t (!a.1)).1 c s₃ two' four' o', w₃, (t (!a.1)).2.2)) = aimsAt l x z (m, t) :=
    aimsAt_congr rfl rfl fun s => (gates_update (by rw [update_of_ne ne.symm]; rfl) s).trans (gates_update (by rfl) s)
  refine ⟨?_, ?_, ?_, ?_, by rw [same]; exact h.sent, h.gates, h.early, fun s => ?_⟩ <;> (try rw [same]) <;> dsimp only
  · rw [upd (fun y : St G => y.2.2), upd (fun y : St G => y.2.2)]
    simp only [update_eq_self]
    exact h.later
  · rw [upd (fun y : St G => y.2.1), upd (fun y : St G => y.2.1)]; exact hw
  · rw [hh, List.map_append, show m.runs = _ from h.runs, List.map_singleton, timed_back]; rfl
  · simp only [started, List.countP_append, List.countP_singleton, L, decide_eq_true_eq]
    split_ifs with k k' k'
    exacts [rfl, absurd k k', absurd k' k, rfl]
  by_cases q : s = a.1
  · subst q
    rw [update_of_ne ne, update_self]
    refine ⟨congrArg (· + 1) B.count, ?_, B.sent, B.gates, fun c' hc => ?_⟩
    · have := B.leads
      simp only [started, hn, renum_old, renum_to]
      split_ifs <;> omega
    · obtain ⟨r1, r2, r3, r4⟩ := B.runs c' (heads_old hh (P := fun y => ((aimsAt l x z (m, t)).on a.1 y).isSome) hc).1
      refine ⟨by simp only [started, hn, listed_renum, List.lookup_cons, r1], fun e => by simp only [started, List.lookup_append, r2], r3, ?_⟩
      simp only [started, List.lookup_cons]
      split
      exacts [rfl, r4]
  · obtain rfl : s = !a.1 := Bool.eq_not.2 q
    rw [update_self]
    refine ⟨congrArg (· + 1) B'.count, ?_, B'.sent, B'.gates, fun c' hc => ?_⟩
    · have := B'.leads
      simp only [started]
      refine (if_neg (idle_leads hi)).trans_le ?_
      split_ifs <;> omega
    · obtain ⟨k1, k2⟩ := heads_old hh (P := fun y => ((aimsAt l x z (m, t)).on (!a.1) y).isSome) hc
      obtain ⟨r1, r2, r3, r4⟩ := B'.runs c' k1
      have nc : c' ≠ c := fun e => by simpa [on_other h2] using k2 e
      have nb : (c' == c) = false := by simpa using nc
      exact ⟨by simp only [started, List.lookup_cons, nb, r1], fun e => by simp only [started, kept_other nc, r2], r3,
        by simp only [started, List.lookup_cons, nb, r4]⟩
theorem step_pure {strict q v} {z : St G} (e : lawWith (cell g nb) (lay l nb strict q z.1) z.2 = .pure ((v, z.1), z.2)) :
    step l g nb strict q z = .pure (v, z) := by rw [step_eq, e, PMF.pure_map]
theorem simStart (S : Starts) : SimStart := by
  rintro G l x g nb idle hi j y known z ⟨m, t⟩ h
  have L : z.1.leads = m.runs.countP fun y => isFirstHonest y.2.1 y.2.2 := h.leads
  rw [both_eq]
  simp only [route]
  split_ifs with k
  swap
  · have e : lawWith (cell g nb) (lay l nb true (.move (.start j y)) z.1) z.2 = .pure (((none, []), z.1), z.2) := by
      by_cases hy : Admits l m y
      · exact start_refused (.inr (.inr (by rw [L]; simpa [hy] using k)))
      · exact start_none (Option.eq_none_iff_forall_ne_some.2 fun s e => hy (origin_holds h e))
    rw [step_pure e, law_pure, PMF.pure_map]
    exact .pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨hy, cap⟩ := k
  have hy' : Admitted l x m y := ⟨hy.1, fun ρ e => ⟨hy.2 ρ e, known ρ e⟩⟩
  set a := aim m x y with ha
  obtain ⟨n, hn⟩ : ∃ n, a.2 = renum y n := aim_renum y
  have B : Booked m.gates ((aimsAt l x z (m, t)).on a.1) a.1 z (t a.1).1 := h.book _
  have B' : Booked m.gates ((aimsAt l x z (m, t)).on (!a.1)) (!a.1) z (t (!a.1)).1 := h.book _
  have stay (e₁ : lawWith (cell g nb) (lay l nb true (.move (.start j y)) z.1) z.2 = .pure (((none, []), z.1), z.2))
      (e₂ : lawWith (cell g nb) (lay l nb false (.move (.start j a.2)) (t a.1).1) (t a.1).2 = .pure (((none, []), (t a.1).1), (t a.1).2))
      (f : Reply (F := CrsLayer.upper (ProtocolLayer.face G)) (.move (.start j a.2)) → Both G _)
      (hf : f (none, []) = pure ((none, []), m)) : Couples (step l g nb true (.move (.start j y)) z)
        ((lawWith (sides l g nb) (send a.1 (.move (.start j a.2)) >>= f) t).map fun r => (r.1.1, r.1.2, r.2))
        fun o o' => o.1 = o'.1 ∧ (o.2 = z ∧ o'.2 = (m, t) ∨ Rel l x o.2 o'.2 ∧ o'.2.1.runs.map (·.2.2) = m.runs.map (·.2.2) ++ [y]) := by
    rw [law_bind, law_send, step_pure e₁, step_pure e₂, PMF.pure_map, PMF.pure_bind, hf, law_pure, PMF.pure_map, update_eq_self]
    exact .pure ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  have ref : Refused j a.2 nb (t a.1).1 ↔ Refused j y nb z.1 := by
    have := B.leads
    simp only [Refused, B.count, hn, leads_renum]
    refine or_congr_right (or_congr_right ⟨fun q => ⟨q.1, by omega⟩, fun q => ?_⟩)
    have := cap q.1
    omega
  by_cases hr : Refused j y nb z.1
  · exact stay (start_refused hr) (start_refused (ref.2 hr)) _ rfl
  have same := origin_side (g := g) h hy
  rcases e₁ : origin l true z.1 y with _ | s₁ <;> rcases e₂ : origin l false (t a.1).1 a.2 with _ | s₂ <;> rw [e₁, ← ha, e₂] at same <;>
    simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at same
  · exact stay (start_none e₁) (start_none e₂) _ rfl
  have C := S _ (Lower G) (rules G nb) _ _ _ (lay_renum nb) renames h.world _ (bare G) g.ora z.2.2 (t a.1).2.2 (t (!a.1)).2.2 (g.str s₁)
    (g.str (.fixed false)) j (timed z.1.gates y) a.1 (timed (t a.1).1.gates a.2) idle (aims_timed hy') hi.1 (idle_seat hi).1 (idle_seat hi).2
    (fun q => h.count ▸ cap (by rw [timed, at_old, at_to] at q; exact q))
  have ne : (!a.1) ≠ a.1 := by cases a.1 <;> nofun
  have free : ¬ Refused idle.1 idle.2 nb (t (!a.1)).1 := by
    rintro (q | q | q)
    exacts [(mem_sdiff.1 (idle_seat hi).1).2 q, hr (.inr (.inl (B'.count ▸ q))), idle_leads hi q.1]
  rw [law_bind, law_send, step_eq, step_eq, start_taken hr e₁, start_taken (mt ref.1 hr) e₂, cell_start, cell_start, same.2, h.length]
  simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
  refine Couples.of_eq ((PMF.map_bind ..).trans (PMF.bind_map ..)) ((PMF.bind_bind ..).trans (PMF.bind_map ..)) (C.bind ?_)
  rintro ⟨⟨o, w₁⟩, _⟩ ⟨⟨_, w₂⟩, _⟩ ⟨rfl, rfl, rfl, idleOff, idleOn⟩
  dsimp only [Function.comp]
  rcases o with _ | o
  · obtain ⟨rfl, rfl⟩ := idleOff rfl
    simp only [drawing, Option.elim, PMF.pure_map, PMF.pure_bind, Option.isSome_none, Bool.false_eq_true, if_false, law_pure]
    exact .pure ⟨rfl, .inl ⟨rfl, congrArg (Prod.mk m) (update_eq_self ..)⟩⟩
  have e₃ : hands a.2 = hands y := by rw [hn, hands_renum]
  have e₄ (p) : listed j a.2 p = listed j y p := by rw [hn, listed_renum]
  simp only [drawing, Option.elim, same.1, e₃, e₄, PMF.map_comp, PMF.bind_map, Function.comp_def, Option.isSome_some, if_true]
  refine (Couples.same _).bind ?_
  rintro p _ rfl
  refine Couples.right fun b hb => ?_
  rw [law_map, law_send, update_of_ne ne, step_eq, start_taken free (idle_origin hi _).1, (idle_origin (l := l) hi _).2, cell_start, h.length] at hb
  simp only [PMF.map_comp, PMF.mem_support_map_iff] at hb
  obtain ⟨_, hb, rfl⟩ := hb
  obtain ⟨_, m₃, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
  obtain ⟨⟨⟨o', w₃⟩, _⟩, m₄, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₃
  obtain ⟨n₃, rfl, hw, hh⟩ := idleOn nofun _ m₄
  rcases o' with _ | o'
  · exact absurd rfl n₃
  simp only [drawing, Option.elim, PMF.mem_support_map_iff] at hb
  obtain ⟨p', -, rfl⟩ := hb
  exact ⟨rfl, .inr ⟨h.start hi hy' hw hh, List.map_append⟩⟩
end MoulinUnaided.Whole.Marking.Spot.Kinds
