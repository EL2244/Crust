import MoulinHelped.Adaptive.Proof.LinkBatchDrew
import MoulinHelped.Adaptive.Proof.LinkLate
/-! # The first commit of a batch -/
open Moulin Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Function Finset Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.FirstBatch MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open Moulin.Proof.Up.Gate (addBlocks mean_succ)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {a : PrepRun G} {κ : PrepResult G} {S : Finset (Party G)} {key : KeyInfo} {K : Size} {h : Party G}

namespace Batch
omit [Bad] in
theorem mean_at {α : Type} : ∀ {n : ℕ} (μ : Fin n → PMF α) (i : Fin n) (F : α → ℝ≥0∞), avg (each n μ) (fun v => F (v i)) = avg (μ i) F
  | n + 1, μ, i, F => by
    rw [mean_succ]
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero, Up.mean_const]
    | succ i => simp only [Fin.cons_succ, mean_at (fun i => μ i.succ) i F, Up.mean_const]
theorem opening_eq (ht : a.transcript.task = .batch S key K) (hh : (a.transcript.task.holders \ G.corrupt).min = some h) (e : S.Nonempty)
    (q : Passed' G) (k : ℕ) (ω : Coins G) : Sim.opening { w with committed := q } a κ k ω = (do
      let _ ← each (K.attempts / 4) fun b => (·.isSome) <$> under key.keyNo (.use (.block (8 * q.length + b) fun i =>
        offset w a κ h (ω.R (S.min' e)) (4 * b + i)))
      pure (record w a κ h (ω.R (S.min' e)) k ω.u)) := by
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  subst ht
  rw [show ω.R (S.min' e) = if e : S.Nonempty then ω.R (S.min' e) else 0 by rw [dif_pos e]]
  simp only [Sim.opening, hh]
  rfl
theorem mean_free (ht : a.transcript.task = .batch S key K) (hh : (a.transcript.task.holders \ G.corrupt).min = some h) (e : S.Nonempty)
    (q : Passed' G) (n : Notes G) (l : List KeyState) (F : (Party G → OutputShares) → Notes G → List KeyState → ℝ≥0∞) :
    freeMean g { w with committed := q } n l a κ F = avg (unif (Table G)) fun π => avg (unif (Fin 3 → Fin 2968 → Twin)) fun u =>
      avg (each G.n fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess) fun R =>
        avg (onBox G g (each (K.attempts / 4) fun b => (·.isSome) <$> under key.keyNo (.use (.block (8 * q.length + b) fun i =>
          offset w a κ h (R (S.min' e)) (4 * b + i)))) l) fun r =>
            F 0 { n with
              coins := n.coins ++ [⟨0, 0, 0, π, u, R, 0⟩], moved := n.moved ++ [record w a κ h (R (S.min' e)) n.coins.length u] } r.2 := by
  have no : ¬ a.transcript.task.receivers ≠ ∅ := by rw [ht]; exact fun c => c rfl
  rw [freeMean, mean_firstLate]
  simp only [if_neg no, opening_eq ht hh e, onBox_bind, onBox_pure, Up.mean_bind, Up.mean_pure]
def low : (Fin 3 → Fin 2968 → Twin) →+ (Fin 2816 → Fp) where
  toFun u i := (u 0 (i.castLE (by decide))).1
  map_zero' := rfl
  map_add' _ _ := rfl
omit [Bad] in
theorem low_onto : Surjective low := fun m => ⟨fun _ i => (nth m i, 0), funext fun i => nth_fin m i⟩
omit [Bad] in
theorem low_longer (u : Fin 3 → Fin 2968 → Twin) : FirstBatch.low (longer u) = low u :=
  funext fun i => congrArg Prod.fst (nth_fin (u 0) (i.castLE (by decide)))
theorem mean_held (ht : a.transcript.task = .batch S key K) (hh : (a.transcript.task.holders \ G.corrupt).min = some h) (F : OutputShares → ℝ≥0∞) :
    avg (heldAim w a κ) F = avg (each 32 fun _ => a.transcript.task.excess) fun E => avg (unif (Fin 2816 → Fp)) fun m =>
      avg (each 8 fun _ => unif FirstBatch.Drawn) fun z => avg (each 32 fun _ => normal (dev a.transcript.task.row.d1) (dev a.transcript.task.row.d2))
        fun δ => F (aimL w a κ h m z (δ + E)) := by
  rw [← mean_ideal ht hh]
  refine (Up.mean_map ..).trans (congrArg _ (funext fun aim => congrArg F ?_))
  rw [ht]; rfl
end Batch

theorem firstBatch : FirstBatch := by
  intro G g hG Ξ w₀ w s ds p q γ n l a κ I W J hs pass look sound kind plen _ ready F F' H
  obtain ⟨S, key, K, ht⟩ : ∃ S key K, a.transcript.task = .batch S key K := by
    revert kind; cases a.transcript.task <;> simp
  have hp := pass.grows.passed
  have sane : ∀ v, (w.with I v).Sane Task.plan := by simpa only [look, Option.isSome_none, Bool.false_eq_true, if_false] using pass.sane
  have owes : w.Owes ds := by unfold World.Owes; rw [hp]; exact W.owes.imp fun _ _ h => ⟨h.1, pass.grows.pays _ h.2⟩
  obtain ⟨-, -, -, cap, -⟩ := firsts_holds G w ds a κ I s hG sane owes pass.run.1 pass.run.2.1 pass.run.2.2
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
  have lt := (List.getElem?_eq_some_iff.1 hk).1
  have blocks_law (E : Fin 32 → Pair) (Φ : List KeyState → ℝ≥0∞) : avg (onBox G g (each (K.attempts / 4) fun b => (·.isSome) <$> under key.keyNo
      (.use (.block (8 * q.length + b) fun i => offset w a κ h E (4 * b + i)))) l) (fun r => Φ r.2) =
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
  have ne : S.Nonempty := by have := ok.2.1; rwa [ht] at this
  have ex : (Task.keygen (G := G) (G.committee (S.min' ne))).excess = a.transcript.task.excess := by
    have : G.committee (S.min' ne) = key.committee := by
      have := ok.1 (show S.min' ne ∈ a.transcript.task.parties by rw [ht]; exact S.min'_mem ne)
      rw [ht] at this; exact (mem_filter.1 this).2
    rw [this, ht]; rfl
  rw [midMean, Batch.mean_held ht hh, Batch.mean_free ht hh ne, ← ex,
    ← Batch.mean_at (fun j => each 32 fun _ => (Task.keygen (G := G) (G.committee j)).excess) (S.min' ne)]
  simp only [Up.mean_comm (unif (Fin 3 → Fin 2968 → Twin)) (each G.n _)]
  rw [Up.mean_comm (unif (Table G))]
  refine Up.mean_mono _ fun E _ => ?_
  rw [Up.mean_comm (unif (Table G)), ← Up.mean_unif_add fun i : Fin 2816 => flat (modP k.s) i, ← Up.mean_unif_onto Batch.low Batch.low_onto]
  refine Up.mean_mono _ fun u _ => ?_
  simp only [fun π => blocks_law (E (S.min' ne)) fun l' => F' 0 { n with
    coins := n.coins ++ [⟨0, 0, 0, π, u, E, 0⟩], moved := n.moved ++ [Batch.record w a κ h (E (S.min' ne)) n.coins.length u] } l']
  rw [Up.mean_comm (unif (Table G))]
  refine Up.mean_mono _ fun z _ => ?_
  rw [Up.mean_comm (unif (Table G))]
  refine Up.mean_mono _ fun δ _ => ?_
  obtain ⟨K', ta, -⟩ := Task.after_batch ht
  obtain ⟨cπ, terms⟩ := terms_move (g := g) (aim := aimL w a κ h (Batch.low u + fun i : Fin 2816 => flat (modP k.s) i) z (δ + E (S.min' ne))) hG ht ok
    w.committed.length (w.of w.committed.length) rfl (σ := update (aimL w a κ h (Batch.low u + fun i : Fin 2816 => flat (modP k.s) i) z (δ + E (S.min' ne)) -
      Batch.aimN w a κ h (E (S.min' ne)) u) .key (boxKey l key.keyNo))
    ⟨(update_of_ne (by nofun) ..).trans (sub_zero _), (update_of_ne (by nofun) ..).trans (sub_zero _)⟩
    (fits_of hG hs (ready _ 0 _).well (crowd_mem W hp _) ((Transcript.after_t _).trans ta))
  rw [← Up.mean_unif_add cπ]
  refine Up.mean_mono _ fun π _ => Up.mean_le _ fun wd _ => ?_
  refine H _ _ _ ⟨0, 0, 0, π, u, E, 0⟩ _ (Side.tk l.length) rfl ?_
  rw [show Ξ.set l.length (Side.tk l.length) = Ξ from congrArg (Side.mk · _) (update_eq_self ..)]
  exact Batch.drawn_of hG ok ht _ ⟨0, 0, 0, π, u, E, 0⟩ (drew (wd := wd) (u := Batch.longer u) hG W J hs hp ht hk row hn
    (by rw [Batch.low_longer]) (Batch.aimN_eq u) (ready _ _ _).well (terms π wd))
end MoulinHelped.Adaptive.Link
