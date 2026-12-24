import Common.Hops.Proof.LawVia
import Moulin.Proof.Majority.Roster.FlatWorldSim
import Moulin.Proof.Majority.Roster.FlatWorldTask
import MoulinUnaided.Proof.Whole.Flat.BookAims
open Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Engine.Shared.Sides MoulinUnaided.Whole.CrsLayer.Any
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (honest)
open Moulin.Engine (Task Act Move Digest Echo Common)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys)
open MoulinUnaided.Engine.Shared (noStr)
open MoulinUnaided.Whole.CrsLayer (Book Tell)
open MoulinUnaided.Engine.Shared.Sides (heads act retask pass Wider Audits)
open Moulin.Engine.Maj.Sides (Aim Renames renum mid)
open MoulinUnaided.Whole.Parts (rules)
variable {G : Box.Setup} (l : Places) (g : Table G) (nb : ℕ) (strict : Bool)

theorem Rel.sided {l} {x : Fin 128} {m : Marks G} {z : St G} {t : Bool → St G} (h : Rel l x z (m, t)) {c : ℕ} {a} (e : z.2.1.runs[c]? = some a) :
    ∃ s y, aim m x a.dg.1.back = (s, y.back) ∧ Admits l m a.dg.1.back ∧ aimsAt l x z (m, t) a.dg.1 = some (s, y) ∧
      m.runs[c]? = some (s, a.party, a.dg.1.back) ∧ (t s).2.1.runs[c]? = some (retask a y) := by
  obtain ⟨s, y, h₂, h₃, h₄⟩ := h.run e
  obtain ⟨h₁, q⟩ := aims_iff.1 h₂
  refine ⟨s, y, ?_, h₁.1, h₂, h₃, h₄⟩
  obtain ⟨q₁, q₂⟩ := Prod.mk.inj q
  rw [q₂, timed_back, q₁]
theorem step_audit {c} {z : St G} {a} (e : act (F := Lower G) (rules G nb) noStr (.audit c) z.2.1 = pure a) :
    step l g nb strict (.move (.audit c)) z = .pure ((a.1, []), z.1, a.2, z.2.2) := by
  rw [step_eq, lay, CrsLayer.Any.layer, law_map]
  erw [law_call, cell_move g nb (y := .audit c) e, PMF.pure_map, PMF.pure_map]
theorem step_look (z : St G) : step l g nb strict (.move .look) z = .pure (((shown z.2.1).map fun y => (y.1, y.2.1.back, y.2.2), []), z) := by
  rw [step_eq, lay, CrsLayer.Any.layer, law_map]
  erw [law_look, PMF.pure_map, PMF.pure_map]
theorem act_audit {c} {w : World (eng G)} (e : w.runs[c]? = none) :
    act (F := Lower G) (rules G nb) noStr (.audit c) w = pure (none, w) := by
  show Moulin.Engine.answer (rules G nb) noStr (Engine.Shared.real (F := Lower G) (rules G nb)) (.audit c) w = _
  simp only [Moulin.Engine.answer, e]; rfl
theorem simAudit (aims : Aims) (A : Audits) : SimAudit := fun G l x g nb idle _ => by
  refine ⟨fun c z ⟨m, t⟩ h => ?_, fun z ⟨m, t⟩ h => ?_⟩
  · rw [both_send l g nb x idle (q := .move (.audit c)) (·, m) rfl]
    cases e : z.2.1.runs[c]? with
    | none =>
      have p := h.past e
      rw [step_audit l g nb true (act_audit nb e), step_audit l g nb false (act_audit nb (p.2 _)), PMF.pure_map]
      exact .pure ⟨rfl, by rwa [update_eq_self]⟩
    | some a =>
      obtain ⟨s, y, -, -, h₂, h₃, -⟩ := h.sided e
      have R := aims G l x m z.1.gates fun s => (t s).1.gates
      obtain ⟨o, w₁, w₂, e₁, e₂, r, hh⟩ := A _ (Lower G) (rules G nb) _ _ _ (R.2.2 nb) R.1 h.world c a _ _ e h₂
      rw [h₃, step_audit l g nb true e₁, Option.elim_some, step_audit l g nb false (z := t s) e₂, PMF.pure_map]
      exact .pure ⟨rfl, h.under s (w := (w₁, z.2.2)) (v := (w₂, (t s).2.2)) rfl rfl (still (P := Later x m z.2.2) h.later s) r hh⟩
  · rw [step_look, both_eq, route, law_bind, law_send, step_look, PMF.pure_map, PMF.pure_bind, law_bind, law_send, step_look,
      PMF.pure_map, PMF.pure_bind, law_pure, PMF.pure_map]
    simp only [update_eq_self]
    refine .pure ⟨Prod.ext ?_ rfl, h⟩
    have r : m.runs = _ := h.runs
    rw [r, heads, List.map_map, List.zipIdx_map, List.filterMap_map]
    rw [shown, List.map_map, ← List.zipIdx_map_fst 0 z.2.1.runs, List.map_map, ← List.filterMap_eq_map, List.zipIdx_map_fst]
    refine List.filterMap_congr fun ⟨a, c⟩ e => ?_
    obtain ⟨s, y, q₀, -, -, -, q⟩ := h.sided (List.mem_zipIdx_iff_getElem?.1 e)
    dsimp only [comp, Prod.map, id] at q q₀ ⊢
    simp only [q₀]
    cases s <;> simp [shown, q, retask, Digest.back]

def gated (u : Book (eng G) (ComKeys (eng G))) (c : ℕ) (y : Moulin.Engine.Task (eng G)) : Book (eng G) (ComKeys (eng G)) :=
  { u with gates := u.gates ++ [y.to.bind fun ρ => (u.totals.lookup c).map fun s => (ρ, s, u.moments.idxOf c)] }
theorem step_gate {c v} {z : St G} {a} (e : z.2.1.runs[c]? = some a) : step l g nb strict (.move (.pass c v)) z =
    (z.1.rings.lookup c).elim (.pure ((none, []), z)) fun k => (cell g nb (.move (.pass c (v, k.name))) z.2).map fun r =>
      ((r.1, []), if r.1.isSome then gated z.1 c a.dg.1 else z.1, r.2) := by
  rw [step_eq, lay, CrsLayer.Any.layer, law_bind]
  erw [law_look, PMF.pure_bind]
  simp only [shown, List.getElem?_map, e, Option.map_some]
  cases z.1.rings.lookup c with
  | none => exact PMF.pure_map ..
  | some k =>
    erw [law_bind, law_call, PMF.map_bind]
    exact congrArg _ (funext fun r => PMF.pure_map ..)
theorem cell_enter {c v} {w : Under G} {e} (h : act (F := Lower G) (rules G nb) noStr (.pass c v) w.1 =
      (fun r => (r, if r.isSome then Sides.pass w.1 c else w.1)) <$> Coin.call (Top.enter v e)) :
    cell g nb (.move (.pass c v)) w = (fixed g.ora ((post G).enter v { e with t := e.t.back } w.2)).map fun r =>
      (r.1, if r.1.isSome then Sides.pass w.1 c else w.1, r.2) := by
  rw [cell_mid, h]
  refine (congrArg _ (Hop.fixed_bind ..)).trans ?_
  rw [PMF.map_bind]
  exact congrArg _ (funext fun r => PMF.pure_map ..)
variable {l} {x : Fin 128} {m : Marks G} {z : St G} {t : Bool → St G}
theorem passes_gate (aims : Aims) (W : Wider) (h : Rel l x z (m, t)) {c a s y'} (e : z.2.1.runs[c]? = some a)
    (h₂ : aimsAt l x z (m, t) a.dg.1 = some (s, y'))
    {p p' : CheckKeys.Post G} (hp : Later x (m.pass s a.dg.1.back) p (update (fun s => (t s).2.2) s p'))
    (hw : Sides.Rel (aimsAt l x z (m, t)) (Sides.pass z.2.1 c) (update (fun s => (t s).2.1) s (Sides.pass (t s).2.1 c))) :
    Rel l x (gated z.1 c a.dg.1, Sides.pass z.2.1 c, p) (m.pass s a.dg.1.back, update t s (gated (t s).1 c y', Sides.pass (t s).2.1 c, p')) := by
  have R := aims G l x m z.1.gates fun s => (t s).1.gates
  obtain ⟨n, hn⟩ := R.1.1 _ _ h₂
  dsimp only at hn
  have len : z.1.gates.length = m.gates.length := h.gates
  have lens (s') : (t s').1.gates.length = m.gs.count s' := by
    have := congrArg List.length (h.book s').gates
    rwa [List.length_map, Gates.length_pick len] at this
  have more := R.2.1 len lens s a.dg.1.back
  set A := aimsAt l x z (m, t)
  set A' := aimsAt l x (gated z.1 c a.dg.1, Sides.pass z.2.1 c, p) (m.pass s a.dg.1.back, update t s (gated (t s).1 c y', Sides.pass (t s).2.1 c, p'))
    with hA
  have wide (y) (hy : (A y).isSome) : A' y = A y := by
    rw [hA, aimsAt, upd (fun y : St G => y.1.gates)]; exact (more _ _ y hy).1
  have hon (s' y) (hy : (A y).isSome) : A'.on s' y = A.on s' y := by
    unfold Maj.Sides.Aim.on
    rw [wide y hy]
  obtain ⟨k, hk, side, task⟩ : ∃ k : Passed G, (m.pass s a.dg.1.back).gates = m.gates ++ [k] ∧ k.side = s ∧ k.task = a.dg.1.back :=
    ⟨_, rfl, rfl, rfl⟩
  have old (s') : (z.1.gates.zipIdx.filterMap fun y => (Gates.pick (m.gates ++ [k]) s' y.2).map fun _ => y.1.map fun y => (y.1, y.2.1)) =
      (t s').1.gates.map (·.map fun y => (y.1, y.2.1)) :=
    (List.filterMap_congr fun y hy => by rw [Gates.pick_append (by simpa [len] using List.snd_lt_of_mem_zipIdx hy)]).trans (h.book s').gates.symm
  have book (s') {u'} (b : Booked m.gates (A.on s') s' z u') {o} (hl : o.map (·.map fun y => (y.1, y.2.1)) =
      (gated z.1 c a.dg.1).gates.zipIdx.filterMap fun y => (Gates.pick (m.gates ++ [k]) s' y.2).map fun _ => y.1.map fun y => (y.1, y.2.1)) :
      Booked (m.pass s a.dg.1.back).gates (A'.on s') s' (gated z.1 c a.dg.1, Sides.pass z.2.1 c, p) { u' with gates := o } :=
    ⟨b.count, b.leads, b.sent.trans (List.filterMap_congr fun y hy => by rw [hon s' _ (h.sent y hy)]), hk ▸ hl,
      fun i hi => b.runs i fun y hy => hon s' _ (h.world.runs y (List.mem_of_getElem? hy)) ▸ hi y hy⟩
  refine ⟨?_, ?_, ?_, h.leads, fun y hy => ?_, by simp [gated, hk, len], fun y hy => ?_, fun s' => ?_⟩
  · dsimp only; rw [upd (fun y : St G => y.2.2)]; exact hp
  · rw [← hA]; dsimp only; rw [upd (fun y : St G => y.2.1)]
    exact (W _ (Lower G) (rules G 0) _ _ _ (R.2.2 0) R.1 hw).1 _ wide
  · refine h.runs.trans (List.map_congr_left fun y hy => ?_)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    rw [(more none none _ (h.world.runs b hb)).2]
  · rw [← hA, wide _ (h.sent y hy)]; exact h.sent y hy
  · rw [show _ = _ from hk, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    exacts [h.early y hy, task ▸ (aims_iff.1 h₂).1.1.2]
  · rw [← hA]; dsimp only
    by_cases q : s' = s
    · subst q
      rw [update_self]
      refine book s' (h.book s') ?_
      have tot := ((h.book s').runs c fun y hy => by
        cases e.symm.trans hy; exact Option.isSome_iff_exists.2 ⟨_, on_iff.2 h₂⟩).2.2.1
      simp only [gated, List.zipIdx_append, List.filterMap_append, old, List.map_append, len, zero_add, List.zipIdx_singleton,
        List.filterMap_cons, Gates.pick_last, side, if_true, hn, Maj.Sides.renum_to, tot]
      cases a.dg.1.to <;> cases z.1.totals.lookup c <;> rfl
    · rw [update_of_ne q]
      refine book s' (h.book s') (o := (t s').1.gates) ?_
      simp only [gated, List.zipIdx_append, List.filterMap_append, old, len, zero_add, List.zipIdx_singleton,
        List.filterMap_cons, Gates.pick_last, side, if_neg (Ne.symm q)]
      simp
theorem simGate (enters : Enters) (aims : Aims) (wider : Wider) (gates : Sides.Gates) : SimGate :=
    fun G l x g nb idle _ c v z ⟨m, t⟩ h => by
  cases e : z.2.1.runs[c]? with
  | none =>
    rw [both_eq, route, (h.past e).1, step_eq, lay, CrsLayer.Any.layer, law_bind]
    erw [law_look, PMF.pure_bind]
    simp only [shown, List.getElem?_map, e, Option.map_none]
    exact (Couples.pure (r := fun o o' => o = ((_, _), _) ∧ o' = ((_, _), _)) ⟨rfl, rfl⟩).map fun _ _ ⟨a, b⟩ => a ▸ b ▸ ⟨rfl, h⟩
  | some a =>
    obtain ⟨s, y', h₀, h₁, h₂, h₃, h₄⟩ := h.sided e
    have R := aims G l x m z.1.gates fun s => (t s).1.gates
    have W (v) := gates _ (Lower G) (rules G nb) _ _ _ (R.2.2 nb) R.1 h.world c v a _ _ e h₂
    have E := enters G g.ora x m z.2.2 _ h.later
    rw [step_gate l g nb true e]
    by_cases full : m.Full a.dg.1.back
    · have : both l x g nb idle (.move (.pass c v)) (m, t) = .pure ((none, []), m, t) := by
        rw [both_eq, route, h₃, Option.elim_some, if_pos full]; exact PMF.pure_map ..
      rw [this]
      cases z.1.rings.lookup c with
      | none => exact .pure ⟨rfl, h⟩
      | some k =>
        rcases (W (v, k.name)).2 with ⟨a₁, -⟩ | ⟨y, hy, -, -, a₁, -⟩
        · rw [Option.elim_some, cell_move g nb (y := .pass c _) a₁, PMF.pure_map]; exact .pure ⟨rfl, h⟩
        · rw [Option.elim_some, cell_enter g nb a₁, (E _ { y with t := y.t.back }).1 (hy ▸ full)]
          erw [PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, h⟩
    rw [both_send l g nb x idle (s := s) (q := .move (.pass c v))
      (fun o => (o, if o.1.isSome then m.pass s a.dg.1.back else m)) (by rw [route, h₃, Option.elim_some, if_neg full]),
      step_gate l g nb false h₄]
    have ring := ((h.book s).runs c fun y hy => by
      cases e.symm.trans hy; exact Option.isSome_iff_exists.2 ⟨_, on_iff.2 h₂⟩).2.2.2
    have same : Rel l x z (m, update t s (t s)) := by rwa [update_eq_self]
    dsimp only at ring
    generalize z.1.rings.lookup c = o, (t s).1.rings.lookup c = o' at ring
    rcases o with _ | k <;> rcases o' with _ | k' <;> try cases ring
    · rw [Option.elim_none, Option.elim_none, PMF.pure_map]; exact .pure ⟨rfl, same⟩
    have name : k'.name = k.name := congrArg (·.2.1) (Option.some.inj ring)
    rw [Option.elim_some, Option.elim_some, name]
    rcases (W (v, k.name)).2 with ⟨a₁, a₂⟩ | ⟨y, hy, lead, -, a₁, a₂⟩
    · rw [cell_move g nb (y := .pass c _) a₁, cell_move g nb (y := .pass c _) (w := (t s).2) a₂, PMF.pure_map, PMF.pure_map, PMF.pure_map]
      exact .pure ⟨rfl, same⟩
    · rw [cell_enter g nb a₁, cell_enter g nb (w := (t s).2) a₂]
      erw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
      have C := (E (v, k.name) { y with t := y.t.back }).2 (hy ▸ h₁.1) (hy ▸ full)
        (by rw [back_old, hy]; exact ⟨a.party, (mem_sort _).1 (List.mem_of_mem_head? (Option.mem_def.2 lead))⟩)
      dsimp only at C
      rw [hy, h₀] at C
      rw [hy]
      refine C.map fun o o' ⟨q, r⟩ => ?_
      obtain ⟨_ | o, p⟩ := o <;> obtain ⟨_, p'⟩ := o' <;> cases q
      · exact ⟨rfl, h.under s (w := (z.2.1, p)) (v := ((t s).2.1, p')) rfl rfl r
          (still (P := Sides.Rel (aimsAt l x z (m, t)) z.2.1) h.world s) rfl⟩
      · exact ⟨rfl, passes_gate aims wider h e h₂ r (W (v, k.name)).1⟩
end MoulinUnaided.Whole.Marking.Spot
