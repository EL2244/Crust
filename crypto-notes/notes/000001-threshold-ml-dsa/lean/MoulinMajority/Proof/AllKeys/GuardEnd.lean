import MoulinMajority.Proof.AllKeys.ClashEnd
open Common.Hop Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.OneKey (omega0 lookup_put)
open Moulin.Proof.Chain (Good)
open scoped ENNReal
variable {C : Caps} {g : (z : Ora) → z.Ans}

theorem finL_fst (last : Box.Output → List KeyState → X Bool) (a : Box.Output) (s : Logged) :
    finL g last (fun b _ => b = true) a s = fixed g (last a s.1) true := by
  unfold finL
  dsimp only
  simp only [Bool.decide_eq_true]
  show fixed g (Prod.fst <$> Prog.serve (logger Up.watched) (last a s.1) s.2) true = _
  rw [fst_serve]
theorem strict_eq {o : Box.Output} {l : List KeyState} (hg : ∀ k ∈ l, ∀ x ∈ k.live, Good k.cls x.1.A) :
    strict false o l = strict true o l := by
  unfold strict
  simp only [Bool.false_eq_true, false_implies, decide_true, true_implies, decide_eq_true hg]
def guardAt (g : (z : Ora) → z.Ans) (i : ℕ) (w : Plants) : ℝ≥0∞ := atOne (fun x => fixed g (guardTest x.2.1) true) i w
theorem guard_step {w : Plants} (a : Box.Output) {s : Logged} (h : Inv C g w s) :
    fixed g (strict false a s.1) true ≤ fixed g (strict true a s.1) true + ∑ i ∈ range C.keys, guardAt g i w := by
  by_cases hg : ∀ k ∈ s.1, ∀ x ∈ k.live, Good k.cls x.1.A
  · rw [strict_eq hg]; exact le_self_add
  · simp only [not_forall] at hg
    obtain ⟨k, hk, x, hx, hbad⟩ := hg
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hk
    have hki : s.1[i]? = some k := by rw [List.getElem?_eq_getElem hi, e]
    obtain ⟨v, hv, hok, -⟩ := h.2.2 i k hki
    have hA : x.1.A = g (.a (rhoOf v.2.1)) := by rw [(hok.2.2 x hx).1]; rfl
    have h1 : guardAt g i w = 1 := by
      simp only [guardAt, atOne, hv, Option.elim]
      show (PMF.pure (decide (∃ cls, ¬ Good cls (g (.a (rhoOf v.2.1)))))) true = 1
      rw [decide_eq_true ⟨k.cls, hA ▸ hbad⟩]; simp
    calc fixed g (strict false a s.1) true ≤ 1 := PMF.coe_le_one _ _
      _ = guardAt g i w := h1.symm
      _ ≤ ∑ i ∈ range C.keys, guardAt g i w :=
        Finset.single_le_sum (f := fun i => guardAt g i w) (fun _ _ => by positivity)
          (mem_range.2 (lt_of_lt_of_le hi h.1))
      _ ≤ _ := le_add_self

theorem guard_end : GuardEnd := by
  intro C g B
  rw [val_planted, val_planted]
  have step (w : Plants) (hw : Full C w) :
      Hop.val (hostG C g w) (finL g (strict false) fun b _ => b = true) (B ()) ([], []) ≤
        Hop.val (hostG C g w) (finL g (strict true) fun b _ => b = true) (B ()) ([], []) + ∑ i ∈ range C.keys, guardAt g i w := by
    rw [← val_const (hostG C g w) (∑ i ∈ range C.keys, guardAt g i w) (B ()) ([], []), ← val_add]
    exact val_le_inv _ (Inv C g w) (fun x s h => inv_keep hw x s h)
      (fun a s h => by rw [finL_fst, finL_fst]; exact guard_step a h) (B ()) _ (inv_start w)
  refine le_trans (planted_le_on C step) ?_
  rw [planted_add, planted_sum]
  refine add_le_add le_rfl ?_
  rcases Nat.eq_zero_or_pos C.keys with h0 | hK
  · simp [h0]
  have e1 (i : ℕ) (hi : i ∈ range C.keys) : planted C (guardAt g i) = avg lateLaw fun x => fixed g (guardTest x.2.1) true :=
    planted_one C i (mem_range.1 hi) _
  rw [Finset.sum_congr rfl e1, Finset.sum_const, card_range, nsmul_eq_mul]
  refine le_of_eq (congrArg _ ?_)
  have : NeZero C.keys := ⟨Nat.pos_iff_ne_zero.1 hK⟩
  rw [pickKey, dif_pos hK]
  show _ = ((unif (Fin C.keys)).bind fun _ => fixed g guardDraw) true
  rw [PMF.bind_const, avg_lateLaw]
  show _ = ((unif Omega).bind fun ω => fixed g (guardTest ω)) true
  rw [PMF.bind_apply]
  simp only [avg_const']
  rfl
end MoulinMajority.AllKeys
