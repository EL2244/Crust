import Gyre.Async.Proof.Arith.Base4
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith
open Classical Finset
open scoped ENNReal

variable {Q Q' α β γ σ : Type} {n : ℕ}

theorem whole_fresh (H : Bytes → Coin.P Out) (f : (Fin n → Fq) → Circ Fq β) :
    whole H (fresh n >>= f) = Coin.unif (Fin n → Fq) >>= fun v => whole H (f v) := rfl
theorem whole_reveal (H : Bytes → Coin.P Out) (v : Fin n → Fq) (f : (Fin n → Fq) → Circ Fq β) :
    whole H (reveal v >>= f) = (fun r => (List.ofFn v :: r.1, r.2)) <$> whole H (f v) := rfl
theorem whole_multiply (H : Bytes → Coin.P Out) (x y l : Fin n → Fq) (f : (Fin n → Fq) → Circ Fq β) :
    whole H (multiply x y l >>= f) = (fun r => (List.ofFn (x * y - l) :: r.1, r.2)) <$> whole H (f (x * y - l)) := rfl
theorem whole_product (H : Bytes → Coin.P Out) (x y : Fin n → Fq) (f : (Fin n → Fq) → Circ Fq β) :
    Eqv (whole H (product x y >>= f))
      (Coin.unif (Fin n → Fq) >>= fun g => (fun r => (List.ofFn g :: r.1, r.2)) <$> whole H (f (x * y))) := by
  refine Eqv.trans (Eqv.of_eq ?_) (Eqv.unif_equiv (Equiv.subLeft (x * y)) _).symm
  show (Coin.unif _ >>= fun l => _ <$> whole H (f fun i => (x * y - l) i • (1 : Fq) + l i)) = _
  refine congrArg _ (funext fun l => ?_)
  rw [show (fun i => (x * y - l) i • (1 : Fq) + l i) = x * y from funext fun i => by simp]
  rfl
theorem passing_spec {m : ℕ} {p : Fin n → Prop} {place : ℕ → ℕ} (h : passing m p = some place) :
    (∀ i < m, ∃ hi : place i < n, p ⟨place i, hi⟩) ∧ ∀ i j, i < j → j < m → place i < place j := by
  unfold passing at h
  simp only at h
  generalize hl : ((List.finRange n).filter fun i => decide (p i)).map Fin.val = l at h
  split at h
  · rename_i hm
    obtain rfl := Option.some.inj h
    have hs : l.Pairwise (· < ·) := by
      rw [← hl, List.pairwise_map]
      exact (List.sortedLT_finRange n).pairwise.filter _
    beta_reduce
    refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
    · have : l.getD i 0 ∈ l := by rw [List.getD_eq_getElem _ _ (hi.trans_le hm)]; exact List.getElem_mem _
      generalize l.getD i 0 = a at this
      rw [← hl, List.mem_map] at this
      obtain ⟨a, ha, rfl⟩ := this
      exact ⟨a.isLt, of_decide_eq_true (List.mem_filter.1 ha).2⟩
    · rw [List.getD_eq_getElem _ _ (hij.trans (hj.trans_le hm)), List.getD_eq_getElem _ _ (hj.trans_le hm)]
      exact List.pairwise_iff_getElem.1 hs _ _ _ _ hij
  · cases h

end Gyre.Async.Arith
