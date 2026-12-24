import Refine.SeedEngineFirm.Proof.Builder.Closes.Batch
/-! # The plan that finish gives keeps the rules of firm plans -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Closing
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word vec snoc most need head told bare opening afterOf word_val vec_val snoc_val need_refused le_most most_le)
open Full (Firm Core Rest Even Own Wider fixedOf mem_get mem_vec of_snoc everyLine filed plainUse spent lineWires)
open Full.Closed (Good NoBlind Tied)
variable {c d e x : Program} {n m : ℕ}

theorem closes (sound : ∀ c n, Built c n → Sound c n) : Closes := fun c n h hn P e => by
  have S := sound c n h
  unfold finish at e
  split at e
  swap
  · cases e
  rename_i a
  obtain ⟨ok0, hr, t0, t1, -, ok⟩ := a
  obtain rfl := Option.some.inj e
  have tn := ties_numbers S.firm t0 t1
  obtain ⟨d, x, G, b, k, m, s, cl⟩ := staged S hn ok0 hr ok
  have t : tallies (onFirm (fun F => { F with tallies := snoc F.tallies k }) { x with slot := d.slot }).plan = [k] := by
    simpa [tallies, onFirm, s.firm.2.2.2, final] using s.tallied
  have rv : lastReveal (onFirm (fun F => { F with tallies := snoc F.tallies k }) { x with slot := d.slot }).plan = k.commit.val + 1 := by
    simp [lastReveal, t, most]
  rw [cl, ending, rv] at ok ⊢
  have eP : ({ (onFirm (fun F => { F with tallies := snoc F.tallies k }) { x with slot := d.slot }).plan with
      regions := vec (Build.placed x.plan.regions.val), rounds := filed x.plan (k.commit.val + 1) } : Plan) = final d x G b k := by
    simp only [onFirm, s.firm.2.2.2, Option.map_some]; rfl
  obtain ⟨-, y1, y2, y3, y4, y5⟩ := (need_refused ..).1 ok
  change FirmOk _ ∧ _ ∧ Binds _ ∧ Build.Keeps c _ ∧ _
  erw [eP] at y1 y5 ⊢
  have sh := (s.ends S ok0 y2).shared
  obtain ⟨⟨hx, g⟩, -, okx, ev⟩ := s.good
  obtain ⟨g, r, run, -⟩ := g okx
  have A := s.first.2.2.2.2.trans s.grown
  have W := s.before.trans s.wider
  have un : under (final d x G b k) 0 = k.tests.val.flatMap Slots.order := by rw [under, s.tallied]; rfl
  refine ⟨sh.whole (by
      rw [if_neg (by rw [show (final d x G b k).run = false from run]; simp)]
      exact s.batchOk S ok0 hr tn sh ⟨y1 k (by simp [s.tallied]), y2⟩ ⟨y3, y4⟩ y5), run,
    ⟨by simpa [s.tallied, un] using s.tally.2.1.nodup_iff.2 List.nodup_range, r.forms, fun j hj u hu a ha L hL y => ?_⟩,
    ⟨⟨W.terms, W.parties, (congrArg (·.val) s.still.2.1).trans s.link.1⟩, ⟨A.nodes, W.steps, W.publics, A.lines, A.same⟩,
      ⟨W.regions, fun j hj => ⟨(s.stream (hj.trans_le A.wider.regions)).trans (A.streams j hj), (W.parts hj).2.1⟩⟩, fun t ht => ?_,
      s.still.2.2.2.1 ▸ s.link.2.2.1, ev.kind.trans S.even.kind.symm⟩,
    fun i hi => un ▸ s.tally.2.1.symm.subset (List.mem_range.2 (s.still.1 ▸ hi)), (fixed_parts W.firm).2.2, s.sums.1⟩
  · obtain rfl := List.mem_singleton.1 (s.tallied ▸ hj)
    obtain ⟨_, -, -, o⟩ := (s.tally.1.tests u hu).2.1.lasts a ha
    have lo := o.2.2.2.1.2.2.1
    have hL : L ∈ d.plan.lines.val := s.still.1 ▸ hL
    rw [rowWires, Build.reads_none (s.first.2.2.2.1.2.2.2.1 L hL)] at y
    have := (s.first.1.1.lines L hL).2.2.2.1 a.mask.val (by simpa [lineWires, nats, List.map_flatMap, or_assoc] using y)
    have := s.tally.2.2.2
    omega
  · obtain ⟨a, b⟩ := A.later t ht
    exact ⟨fun w hw => a w ((List.mem_append.1 hw).elim (fun y => List.mem_append_left _ (List.mem_append_left _ y))
      fun y => List.mem_append_right _ (List.mem_append_left _ y)), b⟩

end Refine.SeedEngineFirm.Builder.Closing
