import MoulinHelped.Adaptive.Witness.RoundDuo
import MoulinHelped.Adaptive.Witness.RoundSums
/-! # The true replies of four rounds under pads that cancel -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness.Round
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Fast.Witness (Poised tD msq)
open MoulinHelped.Witness.Keyed (msg₁)

/-- The batch with two signers and one helper. -/
abbrev helped (key : KeyInfo) : Task duo := .batch (duo.members 0) key ⟨4, 0, 0, {1, 2}⟩
attribute [local irreducible] pickOffset least in
theorem replies {g} {w : MoulinHelped.World (duo.static ∅)} {s : MoulinHelped.State (duo.static ∅)} {key sk Ky} {D : MoulinHelped.Transcript (duo.static ∅)} {pool}
    {o : Party duo → MoulinHelped.OutputShares} {c} {ci : Party duo → ℕ} {u P σ} (h : Poised g w s key sk Ky D pool o c ci u P σ) (e : ℕ → Party duo → Vals)
    (he : ∀ k < 3, ∑ i ∈ (helped key.up).signers, e k i = 0) (j : Party duo) : let t := helped key.up; let o' (i : Party duo) := upShares (o i)
    ∃ r₁ r₂ r₃, ∀ ready run, let b : Session duo := ⟨D.up, pool.up, 0, msg₁, ready, run, r₁, r₂, r₃⟩
      b.ch g 0 = some P.c ∧ (∀ i ∈ t.signers, (b.out g 3 i).holds (term t i (b.out g 2 i) (o' i) + e 2 i)) ∧
      (∀ k < 3, ((b.replies 3).getD k {}).sum = ∑ i ∈ t.signers, (b.out g k i).shown (term t i (b.out g k i) (o' i) + e k i) + coordinatorTerm t o' (b.out g k j)) ∧
      ∑ a ∈ range 120 with Admitted t.row (r₂.sum 0).1 a, (c 0 (.noise 0) (1 + a)).1 = 1 ∧ (∀ k < 1280, (coordinatorTerm t o' (b.out g 3 j) k).1 = 1) ∧
      ∀ k : Fin (5 * 256), let Z := ∑ i ∈ t.signers, term t i (b.out g 3 i) (o' i) + coordinatorTerm t o' (b.out g 3 j)
        (((Z k).1.val : ℕ) : Fq) = (c 0 (.nonce 0) k).2 + scale P.c (modq sk.1) k ∧
        (Z k).1.val = ∑ i ∈ (tD key).signers, ((MoulinHelped.weightIn (tD key).signers i).2 * msq P.c 0 (o i) k).val := by
  intro t o'
  obtain ⟨im, img, him⟩ := h.image
  have dt : (MoulinHelped.Transcript.up (G := duo) (C := ∅) D).task = t := congrArg (MoulinHelped.Task.up (G := duo) (C := ∅)) h.task
  obtain ⟨hW, rest⟩ := Sums.replies (G := duo) (C := ∅) (t := tD key) h.part c MoulinHelped.Fast.Witness.duo0_ok h.ok ⟨_, _, _, rfl, rfl⟩ (show 0 < 4 by norm_num) h.lined
    (sum_eq_zero fun j _ => h.pad j) he j
  let W := Sums.total t o' j (fun _ => sentW pool.A [0] (pool.up.on [0])) (e 0)
  let ch := Session.ch g (⟨D.up, pool.up, 0, msg₁, 0, 0, { sum := W }, {}, {}⟩ : Session duo)
  have c0 : ch 0 = some P.c := by
    have e : tildes pool.up [0] W 0 = some (enc' 14 (MoulinHelped.imageOf pool.A fun i => (c 0 (.nonce 0) i).2 + MoulinHelped.Fast.Witness.pubOf w key D u i)) := by
      simp only [tildes, ReadyBatch.on, show pool.up.image 0 = some im from img, List.idxOf?_cons, beq_self_eq_true, if_true, Option.map_some, List.mem_singleton, Option.getD_some]
      exact congrArg (fun x => some (enc' 14 x)) (funext fun k => (congrArg (· + im k) ((congrArg (fun n => (W n).2) (Nat.zero_add _)).trans (hW k k.2))).trans (him k))
    have pick := h.picked
    rw [MoulinHelped.Correct.Picked, Up.fixed_bind, Hop.fixed_eval _ (MoulinHelped.Witness.noDraw_digest _ _), PMF.pure_bind, ← h.pK] at pick
    replace pick := (Hop.fixed_eval _ (Chain.noDraw_steer _ _ _ _)).symm.trans pick
    simp only [ch, Session.ch, picksAt, dif_pos (show 0 < 32 by norm_num), Hop.eval_each, e, Option.elim, dt]
    exact congrArg (Option.map Pick.c) (pure_inj pick)
  obtain ⟨value, test, one, last⟩ := rest ch _ c0
  let X := Sums.total t o' j (fun _ => sentGv t pool.maskedKey ch [0] [0] W) (e 1)
  refine ⟨{ sum := W }, { sum := X }, { sum := Sums.total t o' j (sentAcc t · ch [0] X) (e 2) }, fun ready run => ?_⟩
  intro b
  have bt : b.batch.task = t := dt
  refine ⟨c0, by simp only [Session.out, bt]; exact test, fun k hk => ?_, by dsimp only; rw [show (X 0).1 = _ from value]; exact h.gate,
    fun k hk => by simp only [Session.out, bt]; exact (one k hk).trans (h.helper k hk), fun k => by simp only [Session.out, bt, ← h.keyq]; exact last h.gate k⟩
  interval_cases k <;> simp only [Session.out, bt] <;> rfl
end MoulinHelped.Adaptive.Witness.Round
