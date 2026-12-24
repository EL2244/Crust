import Refine.SeedEngineFirm.Proof.Builder.CodePlaces
import Refine.SeedEngineFirm.Proof.Builder.Reads
import Refine.SeedEngine.Proof.Full.Runs.Grow
/-! # Wide rings and growth -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word set ruled vec snoc Makes most card need wire head told bare one addNode addShown addStep addLine Panel Starred Binary upto
  word_val word_eq vec_eq vec_val snoc_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq last_eq len_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq need_eq need_true need_need
  need_congr ext' ext'' nodeAt idxMut_last mem_at Forms.bind_eq)
open Full (Mode Firm FormRing WireRing room lone)
variable {c d : Program} {n m : ℕ}

open Full (settle place)
open Full.Code (wide_ok)

theorem opensWide_eq (s : Step) (run : Bool) (k : Usize) : firm.opens_wide s run k = ok (decide (∀ n, s.ring = .Z n →
    s.kind = .Open ∧ s.parts.val = [] ∧ (run = true → s.packed.isSome ∧ n.val = 17 ∧ k.val = 17))) := by
  unfold firm.opens_wide
  simp only [Build.Code.Forms.isOpen_eq, Local.empty_eq, ringEq_eq, bind_tc_ok]
  cases s.ring <;> simp only [bind_tc_ok] <;> refine congrArg ok (Bool.eq_iff_iff.2 ?_) <;> cases run <;>
    simp [core.option.Option.is_some, UScalar.eq_equiv (y := 17#usize), and_assoc]
theorem widened_need (c : Program) (p : Prop) : widened (need c p) = need (widened c) p := by
  unfold widened
  by_cases e : ∀ x ∈ c.plan.nodes.val, ∀ n, x.ring ≠ .Z n ∧ x.ring ≠ .L n
  · rw [if_pos e, if_pos (by exact e)]
  · rw [if_neg e, if_neg (by exact e)]
    exact ext'' rfl rfl rfl rfl rfl rfl (by simp only [Build.need_refused, onFirm]; tauto)
/-- What widened leaves as it is. -/
theorem widened_same (c : Program) : ∃ g p, widened c = need (onFirm g c) p ∧ ∀ F, g F = { F with wide := (g F).wide } := by
  unfold widened
  split
  · exact ⟨id, True, by rw [need_true _ trivial, onFirm, Option.map_id_fun, id], fun _ => rfl⟩
  · exact ⟨_, _, rfl, fun _ => rfl⟩

variable [M : Mode]
theorem within_eq {r : Ring} (hr : WireRing r) (k : Usize) :
    firm.within r k = ok (decide (∀ n, (r = .Z n → n.val ≤ k.val) ∧ (r = .L n → n = k))) := by
  unfold firm.within
  rcases wide_ok hr with ((rfl | rfl | rfl | rfl) | rfl | rfl) | ⟨-, _, rfl | rfl⟩ <;> simp [UScalar.le_equiv]
theorem firm_onFirm (h : Firm c n) (g : firm.Firm → firm.Firm)
    (hg : ∀ F, (g F).tallies = F.tallies ∧ (g F).bare = F.bare ∧ (g F).summed = F.summed ∧ (g F).appended = F.appended) : Firm (onFirm g c) n := by
  have t : Batch.tallies (onFirm g c).plan = Batch.tallies c.plan := by unfold Batch.tallies onFirm; cases c.plan.firm <;> simp [hg]
  refine { h with rounds := ⟨?_, h.rounds.2⟩, mode := by simpa [onFirm] using h.mode, extra := fun F e => ?_ }
  · unfold Full.revealOf; rw [t]; exact h.rounds.1
  · obtain ⟨G, eG, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨a1, a2, a3, a4⟩ := hg G
    have := h.extra G eG
    exact ⟨by rw [a1, a2, a3]; exact this.lengths, a1 ▸ this.tallies, a3 ▸ this.summed, a4 ▸ this.modes⟩
theorem firm_widened (h : Firm c n) : Firm (widened c) n := by
  obtain ⟨g, p, e, hg⟩ := widened_same c
  exact e ▸ (firm_onFirm h g fun F => by rw [hg F]; exact ⟨rfl, rfl, rfl, rfl⟩).need p
theorem widened_eq (hm : M.firm = true) (h : Firm c n) : Program.unmixed c = ok (widened c) := by
  obtain ⟨later, y, e⟩ := Full.Code.unmixed_any h
  rw [e, widened, y (firm_follows h hm)]
  have same : (∃ x ∈ c.plan.nodes.val, ¬ Full.Served x.ring) ↔ ¬ ∀ x ∈ c.plan.nodes.val, ∀ n, x.ring ≠ .Z n ∧ x.ring ≠ .L n := by
    simp only [not_forall, exists_prop]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    rcases wide_ok (h.nodes x hx).1 with ((r | r | r | r) | r | r) | ⟨-, _, r | r⟩ <;> simp [r, Full.Served, PlainRing]
  simp only [same, ite_not]
  split
  · rfl
  have u : core.option.Option.unwrap_or c.wide 0#usize = c.wide.getD 0#usize := by cases c.wide <;> rfl
  unfold firm.Program.widens firm.Program.widens_loop0 firm.Program.widens_loop1
  simp only [lift, bind_tc_ok, u, core.option.Option.is_some, firm_some h hm]
  generalize c.wide.getD 0#usize = k
  rw [Local.all_eq _ (fun j => ∀ n, (c.plan.nodes.val[j]!.ring = .Z n → n.val ≤ k.val) ∧ (c.plan.nodes.val[j]!.ring = .L n → n = k)) _ _
    (fun i it it' x hi z => ?_) fun it it' x z => ?_, bind_tc_ok, Local.all_eq _ (fun j => ∀ n, c.plan.steps.val[j]!.ring = .Z n →
      c.plan.steps.val[j]!.kind = .Open ∧ c.plan.steps.val[j]!.parts.val = [] ∧
        (c.plan.run = true → c.plan.steps.val[j]!.packed.isSome ∧ n.val = 17 ∧ k.val = 17)) _ _ (fun i it it' x hi z => ?_) fun it it' x z => ?_]
  · simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, bind_tc_ok, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
      Local.forall_at (p := fun x : Node => ∀ n, (x.ring = .Z n → n.val ≤ k.val) ∧ (x.ring = .L n → n = k)),
      Local.forall_at (p := fun s : Step => ∀ n, s.ring = .Z n → s.kind = .Open ∧ s.parts.val = [] ∧
        (c.plan.run = true → s.packed.isSome ∧ n.val = 17 ∧ k.val = 17))]
    rw [bind_assoc]
    refine Forms.bind_eq (a := c.plan.firm.map ({ · with wide := k })) (by cases c.plan.firm <;> rfl) ?_
    split <;> rename_i a <;> rw [bind_tc_ok] <;> refine congrArg ok (need_congr _ ?_)
    · simp only [UScalar.le_equiv, decide_eq_true_eq, Bool.true_eq_false, or_false]
      exact (and_iff_left a).symm
    · exact iff_of_false (by simp) fun x => a x.2
  · have hi : i.val < c.plan.steps.val.length := by simpa using hi
    simp only [firm.Program.widens_loop1.body, z, bind_tc_ok, unc, idx _ _ hi, opensWide_eq]
  · simp only [firm.Program.widens_loop1.body, z, bind_tc_ok, unc]
  · have hi : i.val < c.plan.nodes.val.length := by simpa using hi
    simp only [firm.Program.widens_loop0.body, z, bind_tc_ok, unc, idx _ _ hi, within_eq (h.nodes _ (mem_at hi)).1]
  · simp only [firm.Program.widens_loop0.body, z, bind_tc_ok, unc]
theorem grow_eq (W : Words64) (hm : M.firm = true) (h : Firm c n) (k : Firm (place (settle c)) n)
    (hr : c.refused = false → ∀ s ∈ c.plan.steps.val, WireRing s.ring) :
    runs.Program.grow c = ok ((grow c).1.elim (.Err .Order) .Ok, (grow c).2) := by
  have k' := firm_widened k
  have hs := h.small
  have r1 := Full.Code.lastRound_le k'
  have r2 := Full.Code.revealOf_le k'
  refine Full.Code.grow_with (Full.Code.settle_eq h) (Full.Code.place_eq W h.settle) (widened_eq hm k) k' (by omega)
    (Full.Code.lastRound_any k' (Plans.last_reveal_eq _ fun t ht => (le_most (List.mem_map_of_mem ht)).trans_lt (r2.trans_lt (by omega))))
    k'.rounds.1 (le_max_left ..) _ fun p fine _ => ?_
  obtain ⟨F, e⟩ := Option.isSome_iff_exists.1 (firm_some k' hm)
  have z := (k'.extra F e).modes.2.1
  obtain ⟨g, q, eg, -⟩ := widened_same (place (settle c))
  have y : c.refused = false ∧ (widened (place (settle c))).plan.steps = c.plan.steps := by
    rw [eg] at fine ⊢
    simp only [Build.need_refused, onFirm, Full.place, settle] at fine
    exact ⟨fine.1.1.1.1, rfl⟩
  unfold runs.Program.admits_all
  rw [if_pos (by exact (firm_some k' hm :)), Local.admits_firm_run_eq fun s m => ⟨?_, by have := (k'.steps s m).1; omega⟩]
  · exact congrArg ok (decide_eq_decide.2 (and_iff_right z))
  · rcases wide_ok (hr y.1 s (y.2 ▸ m)) with ((r | r | r | r) | r | r) | ⟨-, _, r | r⟩ <;> simp [r]

end Refine.SeedEngineFirm.Builder.Code
