-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.FirstBatchAll`.
import MoulinHelped.Adaptive.Static.Proof.Simulation.FirstBatchDrew
open Moulin Moulin.Proof.Box MoulinMajority MoulinMajority.IdealSigner MoulinHelped.Adaptive.Sim
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Function Finset Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.FirstBatch MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open Moulin.Proof.Up.Gate (addBlocks)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {a : PrepRun G} {κ : PrepResult G} {S : Finset (Party G)} {key : KeyInfo} {K : Size} {h : Party G}

theorem FirstBatch.mean_ideal (ht : a.transcript.task = .batch S key K) (hh : (a.transcript.task.holders \ G.corrupt).min = some h) (F : OutputShares → ℝ≥0∞) :
    avg (w.idealOn Task.blurred a κ) (fun aim => F (a.transcript.task.untagged (a.transcript.task.unguarded aim))) = avg (each 32 fun _ => a.transcript.task.excess) fun E => avg (unif (Fin 2816 → Fp)) fun m =>
      avg (each 8 fun _ => unif Drawn) fun z => avg (each 32 fun _ => normal (dev a.transcript.task.row.d1) (dev a.transcript.task.row.d2))
        fun δ => F (aimL w a κ h m z (δ + E)) := by
  have e : avg (w.idealOn Task.blurred a κ) (fun aim => F (a.transcript.task.untagged (a.transcript.task.unguarded aim))) = avg (unif (Fin 2816 → Fp)) fun m => avg (each 8 fun _ => unif Drawn) fun z =>
      avg (each 32 fun _ => a.transcript.task.blurred) fun δ => F (aimL w a κ h m z δ) := by
    obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
    subst ht
    simp only [World.idealOn, hh, Up.mean_bind', Up.mean_map', Up.mean_pure']
    refine congrArg _ (funext fun m => congrArg _ (funext fun z => congrArg _ (funext fun δ => ?_)))
    refine (congrArg _ (funext fun y => congrArg F (funext fun x => ?_))).trans (Up.mean_const ..)
    cases x <;> simp only [Task.untagged, Task.unguarded, update_self, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne] <;> rfl
  rw [e, Up.mean_comm (each 32 fun _ => a.transcript.task.excess)]
  refine congrArg _ (funext fun m => ?_)
  rw [Up.mean_comm (each 32 fun _ => a.transcript.task.excess)]
  refine congrArg _ (funext fun z => ?_)
  rw [Up.mean_comm (each 32 fun _ => a.transcript.task.excess)]
  exact Round.mean_blurred _ _
theorem FirstBatch.mean_sim (ht : a.transcript.task = .batch S key K) (hh : (a.transcript.task.holders \ G.corrupt).min = some h) (p : Passed' G) (l : List KeyState)
    (F : (Party G → OutputShares) × List KeyState → ℝ≥0∞) : avg (onBox G g (firstCommit { w with committed := p } a κ) l) F =
      avg (unif (Table G)) fun π => avg (unif (Fin 3 → Fin 5912 → Twin)) fun u => avg (each 32 fun _ => a.transcript.task.excess) fun E =>
        avg (onBox G g (each (K.attempts / 4) fun b => (·.isSome) <$> under key.keyNo (.use (.block (8 * p.length + b) fun i =>
          offset w a κ h E (4 * b + i)))) l) fun r => F (simAdds w a κ h E u π, r.2) := by
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  subst ht
  simp only [firstCommit, hh, onBox_bind, onBox_sample, onBox_pure, Up.mean_bind, Up.mean_map, Up.mean_pure, Up.mean_unif_prod]
  rfl

theorem firstBatch : FirstBatch := by
  intro firsts G g hG w₀ w s ds p γ l a κ I W J _ hs pass look sound kind ready F F' H
  obtain ⟨S, key, K, ht⟩ : ∃ S key K, a.transcript.task = .batch S key K := by
    revert kind; cases a.transcript.task <;> simp
  have hp := pass.grows.passed
  have sane : ∀ v, (w.with I v).Sane Task.plan := by simpa only [look, Option.isSome_none, Bool.false_eq_true, if_false] using pass.sane
  have owes : w.Owes ds := by unfold World.Owes; rw [hp]; exact W.owes.imp fun _ _ h => ⟨h.1, pass.grows.pays _ h.2⟩
  obtain ⟨-, -, ix, cap, -⟩ := firsts G w ds a κ I s hG sane owes pass.run.1 pass.run.2.1 pass.run.2.2
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 pass.run.1
  have ok := ((sane 0).runs c a hc).task.1
  obtain ⟨h, hh⟩ := leads_exists hG ok
  have R := ready 0 0 0
  obtain ⟨k, hk, cls, live, -⟩ : Has (G := G) g l key := by
    obtain ⟨i, hi⟩ := honest_nonempty hG (ok.after hG)
    obtain ⟨K', ta, -⟩ := Task.after_batch ht
    have := (R.well.keys ds.length (w.due a κ s) (by simp)).1 i
    rw [Transcript.after_t, due_t] at this
    exact J.has hG W (mem_recs_of_share (.inl ⟨K', ta⟩) (mem_sdiff.1 hi).1 (this hi))
  have row : k.cls.row = a.transcript.task.row := by rw [cls, ht]; rfl
  have hn : K.attempts / 4 ≤ 8 := by have := (batch_tries ok ht).1; omega
  have plen : p.length = w.committed.length := by rw [hp]; simpa using congrArg List.length J.rids
  have lt := (List.getElem?_eq_some_iff.1 hk).1
  have blocks_law (E : Fin 32 → Pair) (Φ : List KeyState → ℝ≥0∞) : avg (onBox G g (each (K.attempts / 4) fun b => (·.isSome) <$> under key.keyNo
      (.use (.block (8 * p.length + b) fun i => offset w a κ h E (4 * b + i)))) l) (fun r => Φ r.2) =
      avg (each 8 fun _ => unif FirstBatch.Drawn) fun z => avg (each 32 fun _ => normal (dev a.transcript.task.row.d1) (dev a.transcript.task.row.d2)) fun δ =>
        Φ (l.set key.keyNo (addBlocks k (FirstBatch.blocks w a κ h E w.committed.length (K.attempts / 4) hn z δ))) := by
    have self : l.set key.keyNo k = l := by rw [← (List.getElem?_eq_some_iff.1 hk).2]; exact List.set_getElem_self lt
    have counted := (J.counted _ _ hk).blocks
    conv_lhs => rw [← self]
    rw [run_blocks g lt _ _ _ k (by rw [live]; rfl) (fun b b' e => Fin.ext (Nat.add_left_cancel e))
      (fun b => List.lookup_eq_none_iff.2 fun y hy => by
        have := counted.1 y hy
        rw [← hp, ← plen] at this
        exact bne_iff_ne.2 (by omega))
      (by
        have h1 := counted.2
        have h2 : w₀.committed.countP (·.1.1.cap.1 = 1) < G.maxBatches := by rw [ht, hp] at cap; exact cap
        omega), ← mean_first _ _ 8 hn]
    refine congrArg _ (funext fun z => ?_)
    rw [row, exact4, ← mean_rows _ _ 32 (by omega), plen]
    rfl
  refine (mid_first sound ix _ F).trans_le ((mean_ideal ht hh fun aim => avg (unif (Table G)) fun π => avg (each 1301 fun _ => gauss sW)
    fun u => F (w.added a κ aim π + midOwn a.transcript.task u)).trans_le ?_)
  rw [mean_sim ht hh]
  simp only [Up.mean_comm (unif (Fin 3 → Fin 5912 → Twin)) (each 32 fun _ => a.transcript.task.excess)]
  rw [Up.mean_comm (unif (Table G))]
  refine Up.mean_mono _ fun E _ => ?_
  rw [Up.mean_comm (unif (Table G)), ← Up.mean_unif_add fun i : Fin 2816 => flat (modP k.s) i, ← Up.mean_unif_onto FirstBatch.low low_onto]
  refine Up.mean_mono _ fun u _ => ?_
  simp only [fun π => blocks_law E fun l' => F' (simAdds w a κ h E u π, l')]
  rw [Up.mean_comm (unif (Table G))]
  refine Up.mean_mono _ fun z _ => ?_
  rw [Up.mean_comm (unif (Table G))]
  refine Up.mean_mono _ fun δ _ => ?_
  obtain ⟨K', ta, -⟩ := Task.after_batch ht
  obtain ⟨cπ, terms⟩ := terms_move (g := g) (aim := aimL w a κ h (FirstBatch.low u + fun i : Fin 2816 => flat (modP k.s) i) z (δ + E)) hG ht ok
    w.committed.length (w.of w.committed.length) rfl (σ := update (aimL w a κ h (FirstBatch.low u + fun i : Fin 2816 => flat (modP k.s) i) z (δ + E) -
      aimR w a κ h E u) .key (boxKey l key.keyNo)) ⟨(update_of_ne (by nofun) ..).trans (sub_zero _), (update_of_ne (by nofun) ..).trans (sub_zero _)⟩
    (fits_of hG hs (ready _ 0 _).well (crowd_mem W hp _) ((Transcript.after_t _).trans ta))
  rw [← Up.mean_unif_add cπ]
  refine Up.mean_mono _ fun π _ => Up.mean_le _ fun wd _ => ?_
  exact H _ _ _ (drew (wd := wd) hG W J hs hp ht hk row hn rfl (ready _ _ _).well (terms π wd))
end MoulinHelped.Adaptive
