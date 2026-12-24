import MoulinMajority.Sealed.Identify.Proof.CheckedStay
import MoulinMajority.Sealed.Identify.Proof.SeatPlace
/-! # Over ideal channels, each batch that has passed is checked -/
open Moulin Moulin.Proof MoulinMajority.Packed MoulinMajority.Correct
noncomputable section
namespace MoulinMajority.Sealed.Identify.Check
open Classical Finset Shared.Games Common
open Moulin.Proof.Box (Ora X)
open Common.Hop MoulinMajority.Sealed.Identify.Shape
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {a : PrepRun G} {κ : PrepResult G} {c : ℕ}

theorem checked_secrets (hG : G.Ok) (hw : w.Sane Task.plan) (hc : w.runs[c]? = some a) (hκ : a.result = some κ) {S key K} (ht : a.transcript.task = .batch S key K)
    (sound : w.Sound Task.plan a.transcript) {x : OutputShares} (e₀ : ∀ u, u ≠ .key → u ≠ .pad → u ≠ .wideMask → ∀ k, (x u k).1 = (w.secrets a κ u k).1) :
    CheckedOn a.transcript (w.holds a.transcript) x := by
  have ok := (hw.runs c a hc).task.1
  have hn : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  obtain ⟨-, one, -⟩ := total_fst hG ok hn 0 .keyMask 0
  unfold CheckedOn
  dsimp only
  split_ifs with h0
  · obtain ⟨⟨out, seen, γ⟩, hy, e, -⟩ := plain_form hG hw hc hκ ht h0
    have F := planned G hG a.transcript.task ok h0
    have low : ∀ x k, MoulinMajority.Below (if · then (Task.plan a.transcript.task).kept else 0) (out.shared x k) := by
      have hy' := hy
      rw [Option.mem_def, Plan.trace] at hy'
      split_ifs at hy'
      exact (walk_last _ _ _ _ _ _ _ _ hy' (F.within _ _)).1
    refine ⟨(sound.1 h0 hn).1, _, hy, (sound.1 h0 hn).2 _ hy, fun u n₁ n₂ n₃ k => ?_⟩
    rw [e₀ u n₁ n₂ n₃, totals_any hG hw hc hκ ht, e]
    simp only [Plan.ended, Plan.eval]
    rw [← affine_sum _ _ _ _ one]
    refine low u k _ _ fun b n lt => ?_
    cases b
    · exact absurd lt (Nat.not_lt_zero _)
    simp only [through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul]
  · have pk : Ok a.transcript.task := ⟨hG, ok, h0⟩
    obtain ⟨-, go, -, e⟩ := (done_iff hG ok h0).1 (((hw.runs c a hc).kept κ).1 hκ)
    refine ⟨sound.2 h0, fun u n₁ n₂ n₃ k => ?_⟩
    rw [e₀ u n₁ n₂ n₃, totals_any hG hw hc hκ ht, e]
    simp only [ended, Packed.eval]
    rw [← affine_sum _ _ _ _ one]
    refine ((Packed.shapes G _ pk a.transcript.reply (go 3 (by decide))).outs u k _ _ fun n _ _ => ?_).symm
    simp only [values, if_true, (core_true pk).1, through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum, Prod.fst_mul]
theorem raw_any (hG : G.Ok) (W : Well w g s ds) (hc : w.runs[c]? = some a) (hκ : a.result = some κ) {no : ℕ} {D : Due G} (hD : ds[no]? = some D)
    (len : a.transcript.past.length = D.base.past.length + 1) (up : a.transcript.upto D.base.past.length = D.base)
    {j} (hj : j ∈ a.transcript.task.signers \ G.corrupt) {x : Output} (np : x ≠ .pad) : D.raw j x = κ.out j (w.holds a.transcript j) x := by
  have P := Up.owes_get W.owes hD
  have bt : D.base.task = a.transcript.task := by rw [← up]; rfl
  have hj' : j ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt := sdiff_subset_sdiff ((Task.keepers_subset _).trans subset_union_left) (Subset.refl _) hj
  obtain ⟨b, hb, -, l, u, κ', -, raw, f⟩ := P.seats j (bt ▸ hj')
  obtain ⟨b', hb', -, -, -, f'⟩ := passed G _ w hG (planned G hG) W.sane a (List.mem_of_getElem? hc) κ hκ j hj'
  have m : w.peerRun D.base j = w.peerRun a.transcript j := Up.mate_of_rid w (by rw [← up, Transcript.rid_upto _ P.long.1]) j
  obtain rfl : b = b' := Option.some.inj ((m ▸ hb : w.peerRun a.transcript j = some b).symm.trans hb')
  obtain ⟨cb, h⟩ := List.getElem?_of_mem (mate_spec hb').1
  obtain ⟨-, k, fl⟩ := log_flight W.sane.toTidy h (n := D.base.past.length) (List.getElem?_eq_getElem (by simp; omega))
  have e1 := f {} 0 k _ (u ▸ fl)
  have e2 := f' {} 0 k _ (by rw [len, Nat.add_sub_cancel]; exact fl)
  have kp := mem_union_left a.transcript.task.receivers (mem_sdiff.1 hj).1
  rw [if_pos (bt ▸ kp)] at e1; rw [if_pos kp] at e2
  cases e1.symm.trans e2
  rw [← raw, World.holds, Option.mem_def.1 hb', Pi.add_apply, Pi.single_eq_of_ne np, add_zero]; rfl
theorem checked_at (hG : G.Ok) (W : Well w g s ds) (Gl : Glob g (w, s, false)) (st : Stays (g := g) (w, s, false)) {d h o} (sits : SitsAt (w, s) d h o) (held : HoldsAt w d h) :
    CheckedOn d h (secretOf d.task.signers d.task.f o) := by
  obtain ⟨⟨S, key, K, ht⟩, ok, all⟩ := sits
  obtain ⟨j₀, m₀⟩ := honest_nonempty hG (ok.after hG)
  rw [Task.after_old] at m₀
  obtain ⟨⟨a, ha, rfl, rfl, res, -⟩, -⟩ := all j₀ m₀
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 res
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  have hn : a.transcript.task.receivers = ∅ := by rw [ht]; rfl
  have ne : a.transcript.past ≠ [] := fun e => by have := (Glob.kept_spec W.sane.toTidy ha res).2; simp [e] at this
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 ne)
  obtain ⟨no, D, v, hD, -, en, len, up, -⟩ := enters_holds G w ds a κ I hG W.sane W.owes ha hκ hI
  have bt : D.base.task = a.transcript.task := by rw [← up]; rfl
  have P := Up.owes_get W.owes hD
  have dI : D.base.sid = some I := by rw [← up, Transcript.rid_upto _ P.long.1, hI]
  obtain ⟨K', aft, -⟩ := Task.after_batch ht
  have at' : D.base.afterCommit.task = a.transcript.task.afterCommit := by rw [Transcript.after_t, bt]
  have ne' : a.transcript.afterCommit.past ≠ [] := Transcript.rid_isSome.1 (by rw [Transcript.after_rid hI]; rfl)
  have raw (j) (hj : j ∈ a.transcript.task.signers \ G.corrupt) {x : Output} (nk : x ≠ .key) (np : x ≠ .pad) (nw : x ≠ .wideMask) : o j x = κ.out j (w.holds a.transcript j) x := by
    obtain ⟨-, b, hb, rfl, own, tk, sf⟩ := all j hj
    rw [← own, ← raw_any hG W hc hκ hD len up hj np]
    exact run_raw W Gl.zero hD (at'.trans aft) hb ((Glob.rid_suffix tk sf ne').trans ((Transcript.after_rid hI).trans (Transcript.after_rid dI).symm)) nk nw
  refine checked_own hn (fun j hj => ?_) (checked_secrets hG W.sane hc hκ ht (st.2 rfl a ha res hn) fun u nk np nw k => ?_)
  · obtain ⟨b, hb, pb, sb, own⟩ := held j hj
    rw [World.holds, mate_eq W.sane.toTidy hb pb (by rw [sb, hI]; rfl) sb, ← own]; rfl
  · have core : a.transcript.task.afterCommit.core true = a.transcript.task.core true := by
      by_cases h0 : a.transcript.task.slots = 0
      · rw [Task.after_plain h0]
      · exact (Packed.core_true ⟨hG, ok, h0⟩).2.1
    obtain ⟨e₁, -, sub⟩ := total_fst hG (ok.after hG) (by rw [Task.after_new, hn]) o u k
    rw [Task.after_old, Task.after_f, core] at e₁
    rw [Task.after_old, core] at sub
    rw [e₁, totals_any hG W.sane hc hκ ht]
    exact sum_congr rfl fun j hj => by rw [raw j (sub hj) nk np nw]
theorem squared_of {d : Transcript G} (h : d.task.plan.stage d.task d.gots = some (.inr κ)) (hn : d.task.receivers = ∅) : d.task.plan.Squared d.task (d.reply 3) := by
  have hg : d.gots = d.past.reverse.map fun r => (r, r.list) := rfl
  rcases hr : d.past.reverse with _ | ⟨r₁, _ | ⟨r₂, _ | ⟨r₃, rest⟩⟩⟩ <;> rw [hg, hr] at h
  · simp [Plan.stage] at h
  · simp [Plan.stage] at h
  · simp [Plan.stage, hn, Plan.engineStage] at h
  simp only [List.map_cons, Plan.stage, if_pos hn, Plan.engineStage] at h
  split_ifs at h with hs
  rwa [show d.reply 3 = r₃ by simp [Transcript.reply, hr]]
theorem tested_of (hG : G.Ok) {d : Transcript G} (ok : d.task.Ok) {S key K} (ht : d.task = .batch S key K) {j}
    (done : (d.task.plan.party d.task j).after d.gots = .done κ) : TestedOn d κ.revealed := by
  have hn : d.task.receivers = ∅ := by rw [ht]; rfl
  unfold TestedOn
  dsimp only
  by_cases h0 : d.task.slots = 0
  · have st := (member_done h0).1 done
    obtain ⟨y, hy, e⟩ := (stage_kept st).1 hn
    obtain ⟨a₁, a₂, a₃⟩ := squared_of st hn
    rw [if_pos h0, Task.candidates, Task.audits, if_pos h0, ← two_mul]
    exact ⟨a₂, a₃, a₁, fun y' hy' => by cases hy.symm.trans hy'; rw [e]; rfl⟩
  · obtain ⟨-, go, -, e⟩ := (done_iff hG ok h0).1 done
    have := go 3 (by decide)
    rw [Packed.Test, if_pos rfl] at this
    rw [if_neg h0, e]
    exact ⟨this.1, this.2, rfl⟩
theorem tested_at (hG : G.Ok) (hw : w.Sane Task.plan) {d h o} (sits : SitsAt (w, s) d h o) : TestedOn d (toldOf d) := by
  obtain ⟨⟨S, key, K, ht⟩, ok, all⟩ := sits
  obtain ⟨j, hj, hd⟩ := Sure.head_honest hG ok
  obtain ⟨⟨a, ha, rfl, rfl, res, -⟩, -⟩ := all j hj
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 res
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  have done : (a.transcript.task.plan.party a.transcript.task a.party).after a.transcript.gots = .done κ := ((hw.runs c a hc).kept κ).1 hκ
  rw [show toldOf a.transcript = κ.revealed by rw [toldOf, hd, Option.bind_some, done]; rfl]
  exact tested_of hG ok ht done
theorem checkedBelow : CheckedBelow := fun G α A hG =>
  (chance_le hG (fun _ z => pure (decide (unsound z))) A false fun g _ ⟨w, s, l⟩ hz kept _ => by
    cases kept
    obtain ⟨ds, W, -⟩ := keeps_of hG hz rfl
    have no : ¬ unsound (drop (g := g) (w, s, false)) := fun ⟨_, _, _, sits, held, bad⟩ => bad ⟨checked_at hG W (glob hG (planned G hG) hz) (stays_of hG hz) sits held, tested_at hG W.sane sits⟩
    rw [decide_eq_false no]; exact PMF.pure_apply_of_ne _ _ nofun).trans_eq (by simp)
end MoulinMajority.Sealed.Identify.Check
