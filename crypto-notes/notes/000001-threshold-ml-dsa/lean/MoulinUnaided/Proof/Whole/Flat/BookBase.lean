import Moulin.Proof.Majority.Roster.FlatBookBase
import MoulinUnaided.Proof.Whole.Flat.Plan
open Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Engine.Shared.Sides MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (honest)
open Moulin.Engine (Task Act Move Digest Echo Common)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys Bits Pledge number opening piece)
open MoulinUnaided.Engine.Shared (noStr)
open MoulinUnaided.Whole.CrsLayer (Book Tell Telling pledges opens look)
open MoulinUnaided.Engine.Shared.Sides (heads act retask Wider Starts Replies Audits)
open Moulin.Engine.Maj.Sides (Aim Renames renum mid)
open MoulinUnaided.Whole.KeyStore (Source)
open MoulinUnaided.Whole.Parts (rules)

variable {G : Box.Setup} (l : Places) (g : Table G) (nb : ℕ)
abbrev Lower (G : Box.Setup) := SeedLayer.lower (ProtocolLayer.face G) (ComKeys (eng G)) Unit
theorem cell_mid (y : Move (Lower G)) (w : Under G) : cell g nb (.move y) w =
    (mid (bare G) g.ora (act (rules G nb) noStr y w.1) w.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem cell_start (j y s) (w : Under G) : cell g nb (.start j y s) w =
    (mid (bare G) g.ora (act (F := Lower G) (rules G nb) (g.str s) (.start j y) w.1) w.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem cell_move {y : Move (Lower G)} {w : Under G} {a}
    (e : act (rules G nb) noStr y w.1 = pure a) : cell g nb (.move y) w = .pure (a.1, a.2, w.2) := by
  rw [cell_mid, e]; exact PMF.pure_map ..
def shown (w : World (eng G)) := w.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))
theorem cell_look (w : Under G) : cell g nb (.move .look) w = .pure (shown w.1, w) :=
  cell_move g nb (y := .look) (a := (shown w.1, w.1)) rfl
theorem law_look (w : Under G) : lawWith (cell g nb) look w = .pure (shown w.1, w) :=
  (law_call ..).trans (cell_look g nb w)
theorem cell_ask (p) (w : Under G) : cell g nb (.ask p) w = .pure (g (.inr (.inl p)), w) := rfl
theorem cell_fix (e d v) (w : Under G) : cell g nb (.fix e d v) w = .pure ((), w.1.fix e d v, w.2) := rfl
theorem cell_last (d o) (w : Under G) : cell g nb (.last d o) w = .pure ((), w) := rfl
theorem cell_lead (m) (w : Under G) : cell g nb (.lead m) w = .pure (m.y, w) := rfl
abbrev lay (strict : Bool) (y : Ask G) (u : Book (eng G) (ComKeys (eng G))) :=
  CrsLayer.Any.layer (F := ProtocolLayer.face G) (X := Unit) strict DigestLayer.sidOf (fun no => (recOf no).run) Whole (Early l G) nb
    pledges y u
theorem step_eq (strict : Bool) (y : Ask G) (z : St G) :
    step l g nb strict y z = (lawWith (cell g nb) (lay l nb strict y z.1) z.2).map fun r => (r.1.1, r.1.2, r.2) := rfl

variable (x : Fin 128) (idle : Box.Party G × Moulin.Engine.Task (eng G))
theorem law_send (s : Bool) (q : Ask G) (t : Bool → St G) :
    lawWith (sides l g nb) (send s q) t = (step l g nb false q (t s)).map fun r => (r.1, update t s r.2) := law_call _ _
theorem both_eq (y : Ask G) (w : Marks G × (Bool → St G)) :
    both l x g nb idle y w = (lawWith (sides l g nb) (route l idle x y w.1) w.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem both_send {y : Ask G} {m : Marks G} {s : Bool} {q : Ask G} (f : Reply q → Reply y × Marks G)
    (e : route l idle x y m = f <$> send s q) (t : Bool → St G) :
    both l x g nb idle y (m, t) = (step l g nb false q (t s)).map fun r => ((f r.1).1, (f r.1).2, update t s r.2) := by
  rw [both_eq, e, law_map, law_send, PMF.map_comp, PMF.map_comp]; rfl

variable {l x} {m m' : Marks G} {z z' : St G} {t t' : Bool → St G}
theorem aims_iff {u v y a} : aims l x m u v y = some a ↔ (Admits l m y.back ∧ y = timed u y.back) ∧
    a = ((aim m x y.back).1, timed (v (aim m x y.back).1) (aim m x y.back).2) := by
  unfold aims; split_ifs with h
  · exact ⟨fun e => ⟨h, (Option.some.inj e).symm⟩, fun e => congrArg some e.2.symm⟩
  · exact ⟨nofun, fun e => absurd e.1 h⟩
theorem aims_congr (e : m'.gates = m.gates) : aims l x m' = aims l x m ∧ aim m' x = aim m x ∧ Admits l m' = Admits l m := by
  cases m; cases m'; cases e; exact ⟨rfl, rfl, rfl⟩
theorem aimsAt_congr (e : m'.gates = m.gates) (e' : z'.1.gates = z.1.gates) (e'' : ∀ s, (t' s).1.gates = (t s).1.gates) :
    aimsAt l x z' (m', t') = aimsAt l x z (m, t) := by
  simp only [aimsAt, (aims_congr (l := l) (x := x) e).1, e', e'']
theorem gates_update {s : Bool} {v : St G} (e : v.1.gates = (t s).1.gates) (s') : (update t s v s').1.gates = (t s').1.gates := by
  by_cases q : s' = s
  · subst q; rwa [update_self]
  · rw [update_of_ne q]
theorem Rel.length (h : Rel l x z (m, t)) (s) : (t s).2.1.runs.length = z.2.1.runs.length := (h.world.part s).runs.length_eq.symm
theorem Rel.past (h : Rel l x z (m, t)) {c : ℕ} (e : z.2.1.runs[c]? = none) : m.runs[c]? = none ∧ ∀ s, (t s).2.1.runs[c]? = none := by
  have r : m.runs = _ := h.runs
  rw [List.getElem?_eq_none_iff] at e
  exact ⟨by simpa [r, heads] using e, fun s => List.getElem?_eq_none (by rw [h.length]; exact e)⟩
theorem part_run {E f} {w w' : World E} (h : Sides.Part f w w') {c : ℕ} {a y}
    (e : w.runs[c]? = some a) (hf : f a.dg.1 = some y) : w'.runs[c]? = some (retask a y) := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have hc' := h.runs.length_eq ▸ hc
  have := h.runs.get hc hc'
  simp only [List.get_eq_getElem, hf, Option.elim] at this
  rw [List.getElem?_eq_getElem hc', this]
theorem Rel.run (h : Rel l x z (m, t)) {c : ℕ} {a} (e : z.2.1.runs[c]? = some a) : ∃ s y', aimsAt l x z (m, t) a.dg.1 = some (s, y') ∧
    m.runs[c]? = some (s, a.party, a.dg.1.back) ∧ (t s).2.1.runs[c]? = some (retask a y') := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h.world.runs a (List.mem_of_getElem? e))
  have r : m.runs = _ := h.runs
  refine ⟨b.1, b.2, hb, ?_, part_run (h.world.part _) e (on_iff.2 hb)⟩
  have hb1 : b.1 = (aim m x a.dg.1.back).1 := by rw [(aims_iff.1 hb).2]
  rw [r, List.getElem?_map, heads, List.getElem?_map, e, hb1]; rfl
theorem Rel.side_run (h : Rel l x z (m, t)) {c : ℕ} {a s y'} (e : z.2.1.runs[c]? = some a) (ha : aimsAt l x z (m, t) a.dg.1 = some (s, y')) :
    (t s).2.1.runs[c]? = some (retask a y') := part_run (h.world.part _) e (on_iff.2 ha)
theorem heads_task {E} {w w' : World E} (e : heads w' = heads w) (c : ℕ) :
    w'.runs[c]?.map (fun a => (a.party, a.dg.1)) = w.runs[c]?.map fun a => (a.party, a.dg.1) := by
  simpa [heads] using congrArg (·[c]?) e
theorem Booked.heads {gs f s u'} (h : Booked gs f s z u') {w : Under G} (e : Sides.heads w.1 = Sides.heads z.2.1) : Booked gs f s (z.1, w) u' := by
  refine ⟨h.count, h.leads, h.sent, h.gates, fun c hc => h.runs c fun a ha => ?_⟩
  have := heads_task e c
  rw [Option.mem_def.1 ha] at this
  obtain ⟨b, hb, q⟩ := Option.map_eq_some_iff.1 this
  have q' : b.dg.1 = a.dg.1 := congrArg Prod.snd q
  exact q' ▸ hc b hb
theorem Rel.one (h : Rel l x z (m, t)) (s : Bool) {z' v : St G} (hg : m'.gates = m.gates) (hr : m'.runs = m.runs)
    (hp : Later x m' z'.2.2 (update (fun s => (t s).2.2) s v.2.2))
    (hw : Sides.Rel (aimsAt l x z (m, t)) z'.2.1 (update (fun s => (t s).2.1) s v.2.1))
    (hh : heads z'.2.1 = heads z.2.1) (hl : z'.1.leads = z.1.leads) (hs : ∀ y ∈ z'.1.notes.sent, (aimsAt l x z (m, t) y.1.2.2.1).isSome)
    (hc : z'.1.gates = z.1.gates) (hv : v.1.gates = (t s).1.gates) (hb : Booked m.gates ((aimsAt l x z (m, t)).on s) s z' v.1)
    (hb' : Booked m.gates ((aimsAt l x z (m, t)).on (!s)) (!s) z' (t (!s)).1) : Rel l x z' (m', update t s v) := by
  have e1 : aimsAt l x z' (m', update t s v) = aimsAt l x z (m, t) := aimsAt_congr hg hc (gates_update hv)
  have e2 := (aims_congr (l := l) (x := x) hg).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun s' => ?_⟩
  · dsimp only; rw [upd (fun y : St G => y.2.2)]; exact hp
  · rw [e1]; dsimp only; rw [upd (fun y : St G => y.2.1)]; exact hw
  · dsimp only; rw [hr, e2, hh]; exact h.runs
  · dsimp only; rw [hl, hr]; exact h.leads
  · rw [e1]; exact hs
  · dsimp only; rw [hc, hg]; exact h.gates
  · dsimp only; rw [hg]; exact h.early
  · rw [e1]; dsimp only; rw [hg]
    by_cases q : s' = s
    · subst q; rwa [update_self]
    · obtain rfl : s' = !s := Bool.eq_not.2 q
      rwa [update_of_ne q]
theorem Rel.under (h : Rel l x z (m, t)) (s : Bool) {w v : Under G} (hg : m'.gates = m.gates) (hr : m'.runs = m.runs)
    (hp : Later x m' w.2 (update (fun s => (t s).2.2) s v.2))
    (hw : Sides.Rel (aimsAt l x z (m, t)) w.1 (update (fun s => (t s).2.1) s v.1))
    (hh : heads w.1 = heads z.2.1) : Rel l x (z.1, w) (m', update t s ((t s).1, v)) :=
  h.one s hg hr hp hw hh rfl h.sent rfl rfl ((h.book s).heads hh) ((h.book (!s)).heads hh)
end MoulinUnaided.Whole.Marking.Spot
