import Refine.FrazilRobust.Proof.Safe.Party.Sheets.Defs
import Refine.SeedEngineFirm.Proof.Sheet
/-! # The rows of a check on a run for u have room -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Sheets
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.account.record (Record Sent)
open seed_engine.firm.mirror (Mirror)
open frazil_robust.batch (Layout Opening)
open Refine.SeedEngineFirm.Plans (packedOn withLanes fullest bundleOn_eq packed_once singles_le loads_eq sum_filterMap sum_one lanesAt_le laneRings)
open Refine.SeedEngineFirm.Proof.Sheet.Run (Online)
variable {B : Plan} {r : ℕ}

/-- What a vector and a place add at most. -/
def cost (B : Plan) (l : Load) : ℕ := 1 + l.count + ((l.places B).map fun a => placeRoom B (step B a.1)).sum
def price (B : Plan) (p : ℕ) : ℕ := 1 + 256 * (step B p).count.val + placeRoom B (step B p)
theorem words_le {m : ℕ} (h : 0 < m) (ring : Batch.Ring) (c : ℕ) : wordCount m ring c ≤ 256 * c := by
  have a : Check.upto c m ≤ c := Plans.upto_le h
  have b : c * 256 / m ≤ c * 256 := Nat.div_le_self ..
  unfold wordCount; split <;> omega
theorem bundle_cost (h : 0 < deg B) (ring a b) : (bundleOn B r ring a b).elim 0 (cost B) ≤ ((packedOn B ring a b (places B r)).map (price B ·.1)).sum := by
  rw [bundleOn_eq]
  generalize packedOn B ring a b (places B r) = A
  dsimp only
  split
  · simp
  rename_i z
  have top : fullest B A (a + b) ≤ _ := Finset.sup_le fun s _ => lanesAt_le A s
  have := words_le h ring (fullest B A (a + b))
  have ne : 0 < A.length := List.length_pos_of_ne_nil fun c => z (by simpa [c] using top)
  have e : (withLanes B A).map (fun a => placeRoom B (step B a.1)) = A.map fun a => placeRoom B (step B a.1) :=
    List.ext_getElem (by simp [withLanes]) fun i _ _ => by simp [withLanes]
  simp only [Option.elim_some, cost, Plans.bundleOf, Load.places, e, price, List.sum_map_add, List.map_map, Function.comp_def, List.map_const',
    List.sum_replicate, smul_eq_mul, List.sum_map_mul_left] at this top ⊢
  omega
theorem round_cost (h : 0 < deg B) (run : B.run = true) : ((loads B r).map (cost B)).sum ≤ ((places B r).map (price B)).sum := by
  have a := singles_le (P := B) (g := cost B) (f := price B) ((places B r).filter fun p => (step B p).packed = none) (fun p _ w => by
    have := words_le h (step B p).ring (step B p).count.val
    unfold SeedEngineFirm.single cost price; dsimp only; split_ifs <;> simp [Load.places] <;> omega) (SeedEngineFirm.bundles B r)
  have b : ((SeedEngineFirm.bundles B r).map (cost B)).sum ≤ (((places B r).filter fun p => ¬ (step B p).packed = none).map (price B)).sum := by
    refine le_trans ?_ (packed_once (price B) (Check.upto B.terms.slots.val (span B)) (fun k => min (span B) (B.terms.slots.val - span B * k))
      (fun _ => min_le_left ..) _)
    rw [SeedEngineFirm.bundles, show ∀ (L : List Load) (w : ℕ → Option ℕ), (L.mapIdx fun i l => { l with word := w i }).map (cost B) = L.map (cost B)
      from fun L w => List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_map, List.getElem_mapIdx]; rfl,
      List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine List.sum_le_sum fun k _ => ?_
    rw [Function.comp, sum_filterMap]
    exact List.sum_le_sum fun ring _ => bundle_cost h ..
  have c := List.sum_map_filter_add_sum_map_filter_not (fun p => (step B p).packed = none) (price B) (places B r)
  rw [← loads_eq] at a
  omega
theorem fibers (f g : ℕ → ℕ) {R : List ℕ} (h : R.Nodup) (l : List ℕ) : (R.map fun r => ((l.filter (g · = r)).map f).sum).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e (r) : (((a :: l).filter (g · = r)).map f).sum = (if g a = r then f a else 0) + ((l.filter (g · = r)).map f).sum := by
      by_cases c : g a = r <;> simp [c]
    have := sum_one h (g a = ·) (f a) fun x y p q => p.symm.trans q
    simp only [e, List.sum_map_add, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le_of_eq_of_le (congrArg List.sum (List.map_congr_left fun _ _ => by congr)) this) ih
theorem bang_mem {α : Type} {_ : Inhabited α} {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h
theorem map_bang {α β : Type} {_ : Inhabited α} (l : List α) (f : α → β) : (List.range l.length).map (fun i => f l[i]!) = l.map f :=
  List.ext_getElem (by simp) fun i a b => by simp at a; simp [a]
theorem count_le {n : ℕ} (h : ∀ x ∈ B.nodes.val, x.count.val ≤ n) (w : ℕ) : (node B w).count.val ≤ n := by
  by_cases c : w < B.nodes.val.length
  · exact h _ (bang_mem c)
  · simp only [node, List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt c)]; exact Nat.zero_le _
/-- The lines of a test exist, once each. -/
theorem order_le {P : Plan} (F : FirmOk P) {c t} (hc : c ∈ SeedEngineFirm.tallies P) (ht : t ∈ c.tests.val) :
    (∀ i ∈ Slots.order t, i < P.lines.val.length) ∧ (Slots.order t).length ≤ P.lines.val.length := by
  have T := (F.tallies.2 c hc).tests t ht
  have lt : ∀ i ∈ Slots.order t, i < P.lines.val.length := fun i hi => by
    rcases T.rules with k | k | k | ⟨-, k⟩ <;> exact (List.mem_append.1 hi).elim (fun a => (k.small i a).1) fun a => (k.whole i a).1
  exact ⟨lt, by simpa using (List.subperm_of_subset T.order.1 fun i hi => List.mem_range.2 (lt i hi)).length_le⟩
theorem room_le {t s O} {c : Scene} {P b} (R : RunPlan t s O P) (e : c.P = bent P b) (hc : c.check = some 0) (lines) {last} (hl : last ≤ Batch.rounds P) :
    c.room lines last < 2 ^ 29 := by
  obtain ⟨F, run, -, -, rowed, -⟩ := R.ok
  obtain ⟨s1, s2, s3, -, s4, s5⟩ := R.sizes
  have on : Online c.P := ⟨P, b, F, rowed, run, e⟩
  have pos : 0 < deg c.P := (SeedEngine.Proof.degree_of on.laid.terms).1.bounds.1.trans_lt' (by norm_num)
  have cnt (w) : (node c.P w).count.val ≤ 2 ^ 19 := by rw [e, Proof.Mirror.bent_count]; exact count_le s5 w
  have st : c.P.steps = P.steps := by rw [e]; exact Proof.Mirror.bent_steps
  have a : ((List.range' 1 last).map fun r => ((c.taken lines r).map fun i => cost c.P (loads c.P r)[i]!).sum).sum ≤
      ((List.range c.P.steps.val.length).map (price c.P)).sum := by
    refine le_trans (List.sum_le_sum fun r hr => ?_) (fibers (price c.P) (fun p => (step c.P p).round.val) (List.nodup_range' (s := 1) (n := last)) _)
    rw [List.mem_range'_1] at hr
    rw [← on.laid.rounds r hr.1 (by have : Batch.rounds c.P = Batch.rounds P := by rw [e]; cases b <;> rfl
                                    omega)]
    refine le_trans ?_ (round_cost pos on.facts.1)
    rw [← map_bang (loads c.P r) (cost c.P)]
    exact (List.Sublist.map (fun i => cost c.P (loads c.P r)[i]!) List.filter_sublist).sum_le_sum fun _ _ => Nat.zero_le _
  have a' : ((List.range c.P.steps.val.length).map (price c.P)).sum ≤ 128 + 256 * 2 ^ 16 + 128 * 2 ^ 20 := by
    rw [show (List.range c.P.steps.val.length).map (price c.P) = c.P.steps.val.map fun x => 1 + 256 * x.count.val + placeRoom c.P x from
      map_bang c.P.steps.val fun x => 1 + 256 * x.count.val + placeRoom c.P x, st]
    have : (P.steps.val.map (placeRoom c.P)).sum ≤ P.steps.val.length * 2 ^ 20 := by
      rw [← List.length_map (placeRoom c.P)]
      exact List.sum_le_card_nsmul (P.steps.val.map (placeRoom c.P)) (2 ^ 20) fun y m => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
        unfold placeRoom
        rw [s4 x hx]
        cases x.form.bind (·.star) with
        | none => simp
        | some a => have := cnt a.1.val; have := cnt a.2.val; simp; omega
    simp only [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, List.sum_map_mul_left]
    omega
  have d : (c.tests.map (testRoom c.P)).sum ≤ 4 * (5 * (16 * 2 ^ 19) + 2 ^ 15) := by
    obtain ⟨-, k, ek, -⟩ := R.check
    have et : c.tests = k.tests.val := by
      rw [Scene.tests, hc, e, show SeedEngineFirm.tallies (bent P b) = SeedEngineFirm.tallies P by cases b <;> rfl, ek]; rfl
    have mk : k ∈ SeedEngineFirm.tallies P := by simp [ek]
    have four := (F.laid.tallies.2 k mk).1
    rw [et]
    refine (List.sum_le_card_nsmul _ (5 * (16 * 2 ^ 19) + 2 ^ 15) fun y m => ?_).trans (by simp only [List.length_map, smul_eq_mul]; omega)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    obtain ⟨o1, o2⟩ := order_le F mk hx
    have := List.sum_le_card_nsmul ((Slots.order x).map fun i => Check.starLanes c.P i + Check.joined c.P i) (2 ^ 19) fun y m => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
      have z : (line c.P i).dot = none := by
        rw [e, show line (bent P b) i = line P i by cases b <;> rfl]; exact (R.stars _ (bang_mem (o1 i hi))).1
      rw [Check.starLanes, Check.joined, z]
      cases (line c.P i).form.star with
      | none => simp
      | some a => exact cnt _
    simp only [List.length_map, smul_eq_mul] at this
    unfold testRoom; omega
  unfold Scene.room
  unfold cost at a
  dsimp only
  omega

end Refine.FrazilRobust.Proof.Sheets
