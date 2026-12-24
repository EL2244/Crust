import Refine.SeedEngineFirm.Proof.Builder.Final
import Refine.SeedEngineFirm.Proof.Builder.Ripe
/-! # Each plan of a run keeps all rules -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word word_val le_most need_refused)
open Full (Firm Rest Own From filed settle place mem_get spent gives)
variable {c d : Program} {n : ℕ} {P : Plan}

theorem under_all (P : Plan) : (List.range (tallies P).length).flatMap (under P) = allUnder P := by
  have e : (List.range (tallies P).length).map ((tallies P)[·]!) = tallies P := List.ext_getElem (by simp) fun i _ h => by simp [h]
  rw [allUnder, bareTallies, tallies_same, List.flatMap_map, ← e, List.flatMap_map, List.length_map, List.length_range]; rfl
theorem row_own (r : Rest d) {L : Line} (hL : L ∈ d.plan.lines.val) {w : ℕ} (hw : w ∈ rowWires L) : Own d w := by
  obtain ⟨x1, -, -, x4⟩ := r.lines L hL
  refine (List.mem_append.1 (mem_rowWires hw)).elim (x1 w · |>.1) fun y => ?_
  split at x4
  · exact (x4.1.2.2.1 w y).1
  · obtain ⟨-, -, -, -, -, _, -, -, e⟩ := x4
    simp [Full.stars_none e] at y
/-- The rules on values modulo 2^n, for a check ring of b bits. -/
def Widths (P : Plan) (b : ℕ) : Prop := b ≤ 22 ∧ (∀ x ∈ P.nodes.val, ∀ k, (x.ring = .Z k → k.val ≤ b) ∧ (x.ring = .L k → k.val = b)) ∧
  ∀ s ∈ P.steps.val, ∀ k, s.ring = .Z k → s.kind = .Open ∧ s.parts.val = [] ∧ (P.run → s.packed.isSome ∧ k.val = 17 ∧ b = 17)
theorem widened_ok (h : Firm c n) (ok : (widened c).refused = false) :
    (∀ x ∈ c.plan.nodes.val, ∀ k, x.ring ≠ .Z k ∧ x.ring ≠ .L k) ∨ Widths c.plan (firmBits (widened c).plan) := by
  obtain ⟨F, e⟩ := firm_some h
  unfold widened at *
  dsimp only at *
  split at ok <;> rename_i o
  · exact .inl o
  obtain ⟨-, a, b, y⟩ := (need_refused ..).1 ok
  rw [if_neg o, show firmBits _ = (c.wide.getD 0#usize).val by simp [firmBits, onFirm, e]]
  exact .inr ⟨a, fun x hx k => ⟨(b x hx k).1, fun z => congrArg _ ((b x hx k).2 z)⟩, y⟩
/-- What grow has tested of the program d that it gives. -/
structure Ready (d : Program) : Prop where
  run : d.plan.run = true ∧ d.refused = false ∧ d.plan.ties.val = [] ∧ d.plan.numbers.val = []
  admitted : ∀ p < d.plan.steps.val.length, Admitted d.plan p
  rounds : d.plan.rounds = filed d.plan (lastRound d.plan) ∧ lastRound d.plan < 256
  marks : d.growth.regions.val = d.plan.regions.val.length ∧ d.growth.nodes.val = d.plan.nodes.val.length ∧
    d.growth.covered.val.length = d.plan.lines.val.length
  bits : (∀ x ∈ d.plan.nodes.val, ∀ k, x.ring ≠ .Z k ∧ x.ring ≠ .L k) ∨ Widths d.plan (firmBits d.plan)
theorem ready_at {v a b e} (h1 : d.plan.run = true ∧ d.refused = false ∧ d.plan.ties.val = [] ∧ d.plan.numbers.val = [])
    (h2 : ∀ p < d.plan.steps.val.length, Admitted d.plan p) (h3 : v = filed d.plan (lastRound d.plan) ∧ lastRound d.plan < 256)
    (h4 : e.val = d.plan.regions.val.length ∧ b.val = d.plan.nodes.val.length ∧ d.growth.covered.val.length = d.plan.lines.val.length)
    (h5 : (∀ x ∈ d.plan.nodes.val, ∀ k, x.ring ≠ .Z k ∧ x.ring ≠ .L k) ∨ Widths d.plan (firmBits d.plan)) :
    Ready { d with plan.rounds := v, growth.steps := a, growth.nodes := b, growth.regions := e } := ⟨h1, h2, h3, h4, h5⟩
theorem ready_of (h : Firm c n) (hP : (grow c).1 = some P) :
    Ready (grow c).2 ∧ (grow c).2.plan = P ∧ P.steps = c.plan.steps ∧ P.terms = c.plan.terms := by
  have rm := (firm_widened (firm_place h.settle)).room
  have l : (place (settle c)).growth.covered.val.length = (place (settle c)).plan.lines.val.length ∧
    (place (settle c)).plan.steps = c.plan.steps ∧ (place (settle c)).plan.terms = c.plan.terms :=
    ⟨h.settle_lengths.2.trans h.settle_lengths.1.symm, rfl, rfl⟩
  have b := widened_ok (firm_place h.settle)
  obtain ⟨w1, -⟩ := widened_eq (place (settle c))
  rcases grow_cases c with ⟨-, e⟩ | ⟨o, e⟩ <;> rw [e] at hP ⊢
  · cases hP
  obtain rfl := Option.some.inj hP
  unfold ripe tested at *
  obtain ⟨o1, o2, o3, o4, -, o5, o6⟩ := (need_refused ..).1 o
  replace b := b o1
  generalize widened (place (settle c)) = w at *
  generalize place (settle c) = s at *
  replace l : w.growth.covered.val.length = w.plan.lines.val.length ∧ w.plan.steps = c.plan.steps ∧ w.plan.terms = c.plan.terms := by
    rw [w1]; exact l
  replace b : (∀ x ∈ w.plan.nodes.val, ∀ k, x.ring ≠ .Z k ∧ x.ring ≠ .L k) ∨ Widths w.plan (firmBits w.plan) := by
    generalize firmBits w.plan = k at *
    rw [w1]; exact b
  exact ⟨ready_at ⟨o2, o, o3, o4⟩ o5 ⟨rfl, o6⟩ ⟨word_val (n := w.plan.regions.val.length) (by omega),
    word_val (n := w.plan.nodes.val.length) (by omega), l.1⟩ b, rfl, l.2⟩
section
variable (x : Ready d) (S : Sound d n)
include x S
theorem Ready.shut {i : ℕ} (hi : i < d.plan.regions.val.length) : (region d.plan i).stream = .RunMask ∨ (region d.plan i).stream = .RunBlind := by
  have := (S.turning x.run.2.1).streams i hi
  rwa [if_pos (x.marks.1 ▸ hi)] at this
theorem Ready.widths : Widths d.plan (firmBits d.plan) := x.bits.elim (fun o => ⟨by rw [S.unwide o]; omega,
  fun y hy k => ⟨fun e => absurd e (o y hy k).1, fun e => absurd e (o y hy k).2⟩,
  fun _ hs k e => let ⟨y, a, b⟩ := step_node S.firm (S.ruled x.run.2.1).1 hs (.inl e); absurd (b.trans e) (o y a k).1⟩) id
omit S in
theorem Ready.place {s : Step} (hs : s ∈ d.plan.steps.val) :
    (s.kind = .Kept ∨ s.kind = .Open) ∧ s.also.val = [] ∧ ∀ f ∈ s.form, f.products.val = [] := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
  rw [Batch.Proof.step_eq hp]
  exact let y := x.admitted p hp; ⟨y.1, y.2.1, fun f hf => (y.2.2.1 f hf).1⟩
theorem Ready.ends : Ends d n d.plan (lastRound d.plan) := by
  obtain ⟨run, ok, t0, t1⟩ := x.run
  obtain ⟨g, r, u⟩ := S.ruled ok
  have z := S.rest ok
  have h := S.firm
  have w := x.widths S
  obtain ⟨F, eF⟩ := firm_some h
  refine ⟨⟨h, S.small⟩, ⟨g, r, S.even, z.kind, S.modes.1⟩, ⟨.refl _, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, u.none.1⟩,
    ⟨x.rounds.1, x.rounds.2, fun s hs => le_max_of_le_left (le_most (List.mem_append_left _ (List.mem_map_of_mem hs)))⟩, ⟨w.1, w.2.1⟩,
    fun s hs => ⟨?_, ?_, fun k e => ⟨(w.2.2 s hs k e).1, (w.2.2 s hs k e).2.1⟩⟩, fun i hi => ⟨?_, by rw [if_pos run]; exact x.shut S hi,
      fun y j hj => (congrArg Region.start ((g.regions.wide i hi y).2 j hj).2.2.2 :)⟩, ?_, List.pairwise_map.1 z.tallies.far, fun k hk =>
    ⟨(z.tallies.pre t0 t1 _ (List.mem_map_of_mem hk)).mark k.rule, lt_max_of_lt_right (le_most (List.mem_map_of_mem (f := (·.commit.val + 1)) hk)),
      ((List.nodup_flatMap.1 z.tallies.once).1 _ (List.mem_map_of_mem hk) :)⟩⟩
  iterate 2 rcases (x.place hs).1 with e | e <;> simp [e]
  · have a := ((S.turning ok).near.2 i hi).2.1
    rw [Full.topRange_far] at a
    have b := ((List.take_sublist (i + 1) d.plan.regions.val).map fun G => G.len.val + 1).sum_le_sum (by simp)
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, Batch.Proof.region_eq hi] at b
    have := h.sums.2.1
    have := S.small
    have := Full.blocksOf_le (h.regions i hi).1 (region d.plan i).len.val
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at b
    omega
  · have := (h.extra F eF).lengths.1
    have := S.small
    simp only [tallies, eF, Option.elim_some]; omega
theorem Ready.online (hc : (d.plan.steps.val.map fun s => wordCount (deg d.plan) s.ring s.count.val + 8).sum < 2 ^ 31) : OnlineOk d.plan := by
  obtain ⟨run, ok, t0, t1⟩ := x.run
  obtain ⟨g, r, u⟩ := S.ruled ok
  have z := S.rest ok
  have h := S.firm
  have sm := S.small
  obtain ⟨F, eF⟩ := firm_some h
  have y := h.extra F eF
  have stays {w} (o : Own d w) := Full.stays_of h g u (fun _ => x.shut S) (fun s hs => ⟨(x.place hs).1, (x.place hs).2.1⟩) o
  have st {w v} (hw : w < d.plan.nodes.val.length) (o : From d.plan w v) (hv : v ≠ .Blind) : v = .Mask ∧ IsMask d.plan w := by
    obtain ⟨G, i, o1, o2⟩ := o
    rcases x.shut S (Full.drawn_lt (g.nodes w hw) o1).1 with e | e <;> rw [e] at o2
    exacts [⟨o2.symm, hw, G, i, o1, e⟩, absurd o2.symm hv]
  refine ⟨⟨u.none.2, t0, t1, List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_, by simpa [run] using z.kind.locks, (u.panel run).2.2⟩,
    fun v hv => ⟨by have := (h.nodes v hv).2.2.1; unfold cap; omega, ?_⟩,
    fun p hp => ⟨x.admitted p hp, fun k e => ((x.widths S).2.2 _ (mem_get hp) k e).2.2 run⟩, fun p hp => (z.bare p hp).2, fun G hG => ?_,
    g.regions.filled, fun w hw e => ?_, fun p hp a ha => ?_, fun s hs f hf w hw => stays (r.named s hs f hf w hw),
    fun L hL => ?_, ⟨hc, fun k => ?_⟩, fun a => by simpa [bareTallies, tallies_same] using z.tallies.audit a, fun s hs => ?_, fun s hs => ?_⟩
  · simpa [t0] using (z.summed a ha).1
  · obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem hv
    exact Batch.Proof.node_eq hw ▸ z.taken w (x.marks.2.1 ▸ hw)
  · obtain ⟨a, b⟩ := z.settled G (by rwa [x.marks.1, List.take_length])
    obtain ⟨i, hi, rfl⟩ := Full.Closed.region_mem hG
    refine ⟨a, (x.shut S hi).symm.imp id fun e => ⟨e, Option.not_isSome_iff_eq_none.1 fun o => ?_⟩⟩
    simpa [b, e, Full.plainUse] using g.regions.lone i hi o
  · obtain ⟨s, hs, o, -⟩ := g.shown w hw e
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 o
    exact ⟨s, hs, congrArg (Option.map _) (by simpa [gives, (x.place hs).2.1] using hb : s.out = some b)⟩
  · have sp {q} (e : (step d.plan q).mask = some a) : a ∈ spent d.plan.steps.val[q]! := List.mem_append_left _ (Option.mem_toList.2 e)
    obtain ⟨m1, m⟩ := g.masks.2 _ (mem_get hp) a (sp ha)
    exact ⟨m.elim (fun o => (st m1 o nofun).2) fun ⟨b, _, _, o1, o2⟩ => (nomatch (st (o1.trans m1) o2 nofun).1),
      fun q hq e => Full.nodup_flat g.masks.1 hq hp (sp e) (sp ha)⟩
  · have p : L.wire.isSome ∨ L.public.isSome := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
      exact Batch.Proof.line_eq hi ▸ (S.turning ok).placed i (x.marks.2.2 ▸ hi)
    refine ⟨p, by_contra fun e => ?_, fun w hw => stays (row_own r hL hw)⟩
    have o := (r.lines L hL).2.2.2
    split at o
    · rcases o.1.2.2.2 run e with ⟨s, hs, o⟩ | o
      exacts [e ((x.place hs).2.2 _ o), by simp [o] at p]
    · exact e o.2.2.1
  · have := y.modes.2.2.2
    simp only [appended, eF, Option.elim_some, cap]
    split <;> omega
  · obtain ⟨p, -, rfl, t⟩ := trim_of g hs
    exact fun e he => (t.2.2.1.1 e he).1
  · have k := (x.place hs).1
    obtain ⟨p, -, rfl, t⟩ := trim_of g hs
    exact ⟨fun e => t.2.2.1.2 e k, fun e => let ⟨v, hv⟩ := Option.isSome_iff_exists.1 e; (t.2.2.1.1 v hv).2⟩
end
theorem grown_ok (S : Sound c n) (S' : Sound (grow c).2 n) (hc : n + (Call.old .grow).cost c < 2 ^ 31) (hP : (grow c).1 = some P) :
    FirmOk P ∧ P.run = true ∧ Binds P ∧
      ∀ i < P.lines.val.length, ((grow c).2.growth.covered.val[i]! = true ↔ ∃ k < (tallies P).length, i ∈ under P k) := by
  obtain ⟨x, rfl, e1, e2⟩ := ready_of S.firm hP
  generalize (grow c).2 = d at *
  have F := (x.ends S').shared.whole (by
    rw [if_pos x.run.1]
    exact x.online S' (by rw [deg, e1, e2]; exact lt_of_le_of_lt (le_add_left (Nat.le_add_right _ 4)) hc))
  have r := (S'.ruled x.run.2.1).2.1
  have t := (S'.rest x.run.2.1).tallies
  refine ⟨F, x.run.1, ⟨under_all _ ▸ t.once, r.forms, fun k hk y hy a ha L hL o => ?_⟩, fun i _ => ?_⟩
  · have := ((F.tallies.2 k hk).tests y hy).inside a.mask
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, List.mem_cons_self⟩)))
    have := (row_own r hL o).2 k hk
    omega
  · rw [t.covered, ← under_all]; simp

end Refine.SeedEngineFirm.Builder
