import Refine.SeedEngineFirm.Proof.Builder.Closes.Stages
import Refine.SeedEngineFirm.Proof.Builder.Final
/-! # The plan of a firm batch -/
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

open Full (Settles)
variable {G : firm.Firm} {b : Usize} {k : Tallied}

/-- The plan that finish gives. -/
def final (d x : Program) (G : firm.Firm) (b : Usize) (k : Tallied) : Plan := { x.plan with
  regions := vec (Build.placed x.plan.regions.val), rounds := filed x.plan (k.commit.val + 1)
  firm := some { G with wide := b, owners := vec (owners d.plan), tallies := snoc G.tallies k } }
theorem line_wire (h : Firm d m) (r : Rest d) {L : Line} (hL : L ∈ d.plan.lines.val) {q} (e : L.ring = .Z q) :
    ∃ y ∈ d.plan.nodes.val, y.ring = .Z q := by
  obtain ⟨-, y1, -, y2⟩ := r.lines L hL
  cases o : L.dot with
  | none =>
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ ((h.lines L hL).2.2.1 o)
    split at y2
    · have := y2.2.2.1.2.2 w hw
      exact ⟨_, mem_get this.1, this.2.1.trans e⟩
    · rw [y2.1] at e; cases e
  | some t =>
    have := (y1 t o).1.2.2.2.2
    exact ⟨_, mem_get this.1, this.2.1.trans e⟩

variable (s : Staged c d x G b k m)
include s
theorem Staged.ok : d.refused = false := s.grown.refused s.good.2.2.1
theorem Staged.newer {t : Step} (ht : t ∈ x.plan.steps.val) :
    t ∈ d.plan.steps.val ∨ Inner d.plan.parties (Takes' d (everyLine d.plan)) (k.commit.val - 1) t :=
  let ⟨_, e, y⟩ := s.inner.1; (List.mem_append.1 (e ▸ ht)).imp_right (y t)
theorem Staged.tallied : tallies (final d x G b k) = [k] := by
  simp [final, SeedEngineFirm.tallies, snoc_val (v := G.tallies) k (by simp [s.firm.2.1]), s.firm.2.1]
theorem Staged.before : Wider c.plan d.plan := { s.first.2.2.2.2.wider with firm := by simp [fixedOf, s.firm.1, s.firm.2.2.1] }
theorem Staged.after : Wider d.plan x.plan := { s.grown.wider with firm := by simp [fixedOf, s.firm.2.2.1, s.firm.2.2.2] }
theorem Staged.placed : (final d x G b k).regions.val.length = x.plan.regions.val.length ∧ ∀ r < x.plan.regions.val.length,
    let H := region (final d x G b k) r
    H = { region x.plan r with start := H.start } ∧ H.start.val + H.len.val < m ∧ blocksOf H.unit H.len.val ≤ H.len.val ∧
      ∀ i ∈ H.copy, (region (final d x G b k) i.val).start = H.start := by
  have h := s.good.1.1
  have := h.room
  have e : (final d x G b k).regions.val = Full.placedBy blocksOf x.plan.regions.val := vec_val (by rw [Full.placed_of, Full.placedBy_length]; omega)
  have hb : ∀ H ∈ x.plan.regions.val, blocksOf H.unit H.len.val ≤ H.len.val := fun H hH =>
    let ⟨r, hr, y⟩ := Full.Closed.region_mem hH; y ▸ Full.blocksOf_le (h.regions r hr).1 _
  refine ⟨by rw [e, Full.placedBy_length], fun r hr => ?_⟩
  obtain ⟨p1, p2, p3⟩ := Full.placedBy_spec blocksOf x.plan.regions.val hb (fun r hr => (h.regions r hr).2.2.1) r hr
  have v := ((List.take_sublist (r + 1) x.plan.regions.val).map fun H : Region => H.len.val + 1).sum_le_sum fun _ _ => Nat.zero_le _
  rw [List.take_succ_eq_append_getElem hr, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    ← getElem!_pos x.plan.regions.val r hr] at v
  have := h.sums.2.1
  have := hb _ (mem_get hr)
  simp only [region, e]
  generalize (Full.placedBy blocksOf x.plan.regions.val)[r]! = H at *
  refine ⟨p1, ?_, ?_, fun i hi => (p3 i ?_).symm⟩
  · rw [show H.len = x.plan.regions.val[r]!.len by rw [p1]]; omega
  · rw [p1]; exact this
  · rwa [p1] at hi
theorem Staged.settles : Settles x (final d x G b k) := by
  obtain ⟨l, p⟩ := s.placed
  exact ⟨⟨rfl, rfl, rfl, le_rfl, fun _ _ => rfl, List.prefix_rfl, List.prefix_rfl, l.ge, fun r hr => by rw [(p r hr).1]; exact ⟨rfl, le_rfl, rfl⟩,
    by simp [final, fixedOf, s.firm.2.2.2]⟩, ⟨rfl, rfl, rfl, rfl, l⟩, fun r hr => by rw [(p r hr).1]⟩
theorem Staged.stream {r : ℕ} (hr : r < x.plan.regions.val.length) : (region (final d x G b k) r).stream = (region x.plan r).stream := by
  rw [(s.placed.2 r hr).1]
/-- The check rings fit the bits of the plan. -/
theorem Staged.takes {r : Ring} (h : Takes' d (everyLine d.plan) r) : Fit b.val r ∧ ∀ j, r ≠ .Z j := by
  obtain ⟨R, hR, rfl⟩ := h
  rcases ring_cases (taking_sub.subset hR) with rfl | rfl | rfl | rfl
  iterate 3 exact ⟨fun _ => ⟨nofun, nofun⟩, nofun⟩
  refine ⟨fun j => ⟨nofun, fun e => ?_⟩, nofun⟩
  obtain ⟨-, r, -⟩ := s.first.1.2 s.ok
  rcases of_decide_eq_true (List.mem_filter.1 hR).2 with y | ⟨i, -, y⟩
  · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ y
    obtain ⟨i1, -, i2⟩ := mem_linesOf.1 hi
    have hL : line d.plan i ∈ d.plan.lines.val := mem_get (List.mem_range.1 i1)
    obtain ⟨q, hq⟩ : ∃ q, (line d.plan i).ring = .Z q := by
      refine i2.elim (·.elim (⟨_, ·⟩) (·.1)) (·.elim (fun z => ?_) (·.1))
      have := (r.lines _ hL).2.2.2
      split at this
      · exact absurd z (this.1.2.1.small _)
      · rw [this.1] at z; cases z
    obtain ⟨y, hy, z⟩ := line_wire s.first.1.1 r hL hq
    have a := (s.first.2.2.1.nodes y hy q).1 z
    have : 1 ≤ q.val := by
      have := (s.first.1.1.nodes y hy).1
      rw [z] at this
      rcases this with ((a | a | a) | ⟨-, _, a, y, -⟩) | ⟨-, _, a, -⟩ <;> first | (cases a; exact y) | simp [PlainRing] at a
    rw [← s.wide.2.1 (by omega), Ring.L.inj e]
  · unfold gapRing at y; split at y <;> cases y
theorem Staged.early {t : Step} (ht : t ∈ x.plan.steps.val) : t.round.val < k.commit.val := by
  have := s.weighed
  rcases s.newer ht with y | y
  · exact (this.2.2.2 t y).trans_lt this.2.2.1
  · have := y.1.2; omega
theorem Staged.ends (S : Sound c n) (ok : c.refused = false) (few : k.commit.val + 1 < 256) : Ends x m (final d x G b k) (k.commit.val + 1) := by
  obtain ⟨⟨h, g⟩, hm, okx, ev⟩ := s.good
  obtain ⟨g, r, run, pl⟩ := g okx
  have W := s.before.trans s.after
  obtain ⟨l, p⟩ := s.placed
  have nodes : ∀ y ∈ x.plan.nodes.val, Fit b.val y.ring := fun y hy => (s.inner.2 y hy).elim (s.first.2.2.1.nodes y) fun z => (s.takes z).1
  refine ⟨⟨h, hm⟩, ⟨g, r, ev, (S.rest ok).kind.wider W, (fixed_parts W.firm).1 ▸ S.modes.1⟩, s.settles,
    ⟨rfl, rfl, rfl, rfl, (congrArg (·.val) s.still.2.2.2.2).trans s.link.2.1⟩, ⟨rfl, few, fun t ht => (s.early ht).le.trans (Nat.le_succ _)⟩,
    ⟨s.wide.1, nodes⟩, fun t ht => ?_, fun j hj => ?_, ?_⟩
  · rcases s.newer ht with y | y
    · exact ⟨(s.first.2.2.2.1.1 t y).1, (s.first.2.2.2.1.1 t y).2, s.first.2.2.1.steps t y⟩
    · refine ⟨?_, ?_, fun j e => absurd e ((s.takes y.2.1).2 j)⟩ <;> rcases y.2.2.1 with z | z <;> simp [z.1]
  · obtain ⟨p1, p2, p3, p4⟩ := p j (l ▸ hj)
    refine ⟨by omega, ?_, fun _ => p4⟩
    rw [if_neg (by rw [show (final d x G b k).run = false from run]; simp), s.stream (l ▸ hj)]
    exact pl _ (mem_get (l ▸ hj))
  · rw [s.tallied]
    refine ⟨by simp, by simp, fun j hj => ?_⟩
    obtain rfl := List.mem_singleton.1 hj
    exact ⟨s.tally.1.mono s.settles.wider ⟨le_rfl, fun _ _ => .refl _⟩ (fun _ => .inl) ⟨rfl, rfl⟩ (fun _ _ _ => rfl) fun _ => rfl,
      Nat.lt_succ_self _, s.tally.2.1.nodup_iff.2 List.nodup_range⟩

end Refine.SeedEngineFirm.Builder.Closing
