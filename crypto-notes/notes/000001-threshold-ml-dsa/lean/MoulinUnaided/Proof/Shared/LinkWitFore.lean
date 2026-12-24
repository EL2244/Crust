import MoulinUnaided.Proof.Shared.LinkWitAt
import MoulinUnaided.Proof.Whole.Channels.ComCoinLaw
import MoulinUnaided.Whole.ProtocolView
open Moulin.Engine MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.ProtocolView
noncomputable section
namespace MoulinUnaided.Engine.Shared.Carry
open Classical Finset
variable {G : Setup}

def dig (d : Digest G) : Digest G := (d.1.at 0, d.2)
def run (a : Run G) : Run G := { a with dg := dig a.dg }
def tag (τ : Tag G) : Tag G := { τ with dg := dig τ.dg }
def world (w : World G) : World G := ⟨w.runs.map run, w.tags.map tag, w.fours.map (Prod.map dig id), w.passed⟩
def notes (u : Notes G) : Notes G := { u with sent := u.sent.map fun y => ((y.1.1, y.1.2.1, dig y.1.2.2), y.2) }
variable {d d' : Digest G} {w : World G} {e : Echo} {j : Party G} {a : Run G} {u : Notes G}
theorem dig_inj : dig d = dig d' ↔ d = d' := by
  obtain ⟨t, l⟩ := d; obtain ⟨t', l'⟩ := d'
  simp [dig, at_inj]
theorem dig_back : (dig d).back = d := by simp [dig, Digest.back, at_back]
theorem nearAll_at (t : Moulin.Engine.Task G) (l : List (Common G)) : nearAll (t.at 0) l = nearAll t l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [nearAll, nearAll, ih]
    congr 1
    unfold Common.near
    split <;> simp only [at_new]
theorem dig_near : (dig d).near = dig d.near := by
  obtain ⟨⟨_ | _ | _⟩, l⟩ := d
  exacts [rfl, rfl, Prod.ext rfl (nearAll_at ⟨.hand ..⟩ l)]
theorem dig_held : (dig d).held j = dig (d.held j) := by
  simp only [Digest.held, dig_near, show (dig d).1.old = d.1.old from at_old _]
  split <;> rfl
theorem dig_under : (dig d).under e = dig (d.under e) := by
  simp only [Digest.under, dig_near]
  split <;> rfl
theorem dig_rid : (dig d).rid = dig d.rid := rfl
theorem senders_at (t : Moulin.Engine.Task G) : e.senders (t.at 0) = e.senders t := by cases e <;> simp only [Echo.senders, at_old, at_new]
theorem pieces_at (t : Moulin.Engine.Task G) : e.pieces (t.at 0) = e.pieces t := by cases e <;> simp only [Echo.pieces, at_old, at_new]
theorem leads_run : (run a).Leads ↔ a.Leads := by simp only [Run.Leads, run, dig, at_old]
theorem tag_world : (world w).tag e (dig d) j = (w.tag e d j).map tag := by
  simp only [World.tag, world, List.find?_map]
  congr 2; funext τ
  simp only [Function.comp, tag, dig_held, dig_inj]
theorem nearTag_world : (world w).nearTag e (dig d) j = (w.nearTag e d j).map tag := by
  simp only [World.nearTag, world, List.find?_map]
  congr 2; funext τ
  simp only [Function.comp, tag, dig_near, dig_inj]
theorem tagged_world : (world w).Tagged e (dig d) ↔ w.Tagged e d := by
  simp only [World.Tagged, tag_world, Option.isSome_map, show e.senders (dig d).1 = _ from senders_at _]
theorem tests_world : (world w).Tests j e (dig d) ↔ w.Tests j e d := by
  simp only [World.Tests, World.NearTagged, tagged_world, nearTag_world, Option.isSome_map,
    show e.senders (dig d).1 = _ from senders_at _, show (dig d).1.old = _ from at_old _]
theorem coin_world : (world w).coin e (dig d) = w.coin e d := by
  simp only [World.coin, show (dig d).1.old = _ from at_old _]
  cases (honest d.1.old).head? with
  | none => rfl
  | some h => simp only [Option.bind_some, tag_world]; cases w.tag e d h <;> rfl
theorem seals_world (i) : ((world w).nearTag e (dig d) j).elim 0 (·.dealing i) = (w.nearTag e d j).elim 0 (·.dealing i) := by
  rw [nearTag_world]; cases w.nearTag e d j <;> rfl
theorem run_world : (world w).run (dig d) j = (w.run d j).map run := by
  simp only [World.run, world, List.find?_map]
  congr 2; funext τ
  simp only [Function.comp, run, dig_inj]
theorem holds_world : (world w).holds (dig d) = w.holds d := by
  funext j
  simp only [World.holds, dig_rid, seals_world, show (dig d).1.old = _ from at_old _, show (dig d).1.new = _ from at_new _]
  split
  · simp only [world, List.find?_map]
    rw [show (_ ∘ run : Run G → Bool) = fun a => decide (a.party = j ∧ a.dg.rid.near = d.rid.near) by
      funext τ; simp only [Function.comp, run, dig_rid, dig_near, dig_inj]]
    cases w.runs.find? _ <;> rfl
  · rfl
theorem entry_world (ρ ρ' : Rules G) (s s' : Crs G) :
    (world w).entry ρ' s' (run a) = (w.entry ρ s a).map fun e => { e with t := e.t.at 0 } := by
  have h (j) : ((world w).run (dig a.dg) j).bind (·.kept) = (w.run a.dg j).bind (·.kept) := by
    rw [run_world]; cases w.run a.dg j <;> rfl
  have k : (scene ρ' s' (a.dg.1.at 0)).share = (scene ρ s a.dg.1).share := by
    funext j σ f; simp only [Scene.share, scene, at_old]; congr
  simp only [World.entry, run, holds_world, h]
  rcases a.kept with _ | b
  · rfl
  · rcases hb : b.out with _ | o <;> simp [hb, dig, k]
theorem lookup_dig {β : Type} (l : List (Digest G × β)) : (l.map (Prod.map dig id)).lookup (dig d) = l.lookup d := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨x, b⟩ := x
    by_cases h : d = x
    · subst h; simp
    · simp only [List.map_cons, Prod.map, id, List.lookup_cons, beq_false_of_ne h, beq_false_of_ne (mt dig_inj.1 h), ih]
theorem lookup_key {β : Type} (l : List ((Party G × Echo × Digest G) × β)) :
    (l.map fun y => ((y.1.1, y.1.2.1, dig y.1.2.2), y.2)).lookup (j, e, dig d) = l.lookup (j, e, d) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨⟨i, n, x⟩, b⟩ := x
    by_cases h : (j, e, d) = (i, n, x)
    · cases h; simp
    · have h' : (j, e, dig d) ≠ (i, n, dig x) := fun c => h (by simpa [dig_inj] using c)
      simp only [List.map_cons, List.lookup_cons, beq_false_of_ne h, beq_false_of_ne h', ih]
theorem opened_notes : (notes u).opened.lookup (j, e, dig d) = u.opened.lookup (j, e, d) := by
  rw [← lookup_key u.opened, Notes.opened, Notes.opened, notes, List.map_map, List.map_map]; rfl
theorem passes_notes {K r} : (notes u).Passes K j e (dig d) r ↔ u.Passes K j e d r := by
  simp only [Notes.Passes, show e.pieces (dig d).1 = _ from pieces_at _, show (dig d).1.old = _ from at_old _]
  refine and_congr (forall₂_congr fun i _ => ⟨fun ⟨d', h1, h2⟩ => ?_, fun ⟨d', h1, h2⟩ =>
    ⟨dig d', by rw [dig_held, dig_held, h1], by rw [dig_under, notes, lookup_key, h2]⟩⟩) Iff.rfl
  have e1 : d'.1 = (dig d).1 := by
    have (x : Digest G) : (x.held j).1 = x.1 := by
      unfold Digest.held Digest.near; split; rfl; split <;> rfl
    rw [← this d', h1, this]
  obtain ⟨t, l⟩ := d'
  obtain rfl : t = d.1.at 0 := e1
  refine ⟨(d.1, l), dig_inj.1 (by rw [← dig_held, ← dig_held]; exact h1), ?_⟩
  rw [← lookup_key, ← dig_under]; exact h2
theorem fix_world (v) : (world w).fix e (dig d) v = world (w.fix e d v) := by
  simp only [World.fix, world, List.map_map, dig_near]
  congr 1
  · refine List.map_congr_left fun τ _ => ?_
    simp only [Function.comp, tag, dig_inj]
    split <;> rfl
  · split <;> rfl
theorem seen_world : seenOf (world w) = (seenOf w).map fun z => (z.1, dig z.2.1, z.2.2) := by
  simp only [seenOf, world, List.map_map]; rfl
theorem count_world : (world w).runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) = w.runs.countP fun a => a.Leads ∧ a.dg.1.to.isSome := by
  rw [world, List.countP_map]
  congr 1; funext a
  simp only [Function.comp, leads_run, show (run a).dg.1.to = _ from at_to _]
theorem backed_world : (backed (world w)).nearTag e d j = w.nearTag e d j := by
  simp only [backed, World.nearTag, world, List.map_map]
  rw [List.map_id'' fun τ => by simp only [Function.comp, tag, dig_back]]
theorem rid_dig : sidOf (dig d).near = sidOf d.near := by rw [dig_near]; rfl
end MoulinUnaided.Engine.Shared.Carry
