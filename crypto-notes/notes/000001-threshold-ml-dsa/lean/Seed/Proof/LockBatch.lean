import Seed.Proof.LockBatchMap
import Seed.Proof.LockBound
/-! The reduction from the game with batches to the lock is exact, and keeps the counts of calls. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Common Finset
variable {Ω D Q Q' α St σ τ : Type} {R : Q → Type} {R' : Q' → Type}
/-- A reduction whose first state reads its own draw. -/
theorem chance_reduction' [Fintype Ω] [Nonempty Ω] [Fintype D] [Nonempty D] (I : Fintype (Ω × D))
    (H : Ω → (y : Q') → τ → R' y × τ) (t₀ : τ) (hd : (x : Q) → σ → Prog Q' R' (R x × σ)) (s₀ : D → σ)
    (E : α → Ω → Prop) (rep : Rep (Ω × D) Q R) (Rel : Ω × D → List Q → σ → τ → Prop) (h₀ : ∀ z, Rel z [] (s₀ z.2) t₀)
    (hstep : ∀ z xs s t x, Rel z xs s t → ∃ s' t',
      lawWith (fun y t => .pure (H z.1 y t)) (hd x s) t = .pure ((rep z xs x, s'), t') ∧ Rel z (x :: xs) s' t')
    (𝒜 : Prog Q R α) :
    chance H t₀ (sample (unif D) >>= fun e => 𝒜.serve hd (s₀ e) >>= fun r => pure r.1) (fun b ω _ => E b ω) =
      (@prob _ _ _ _ I rep 𝒜 fun a z _ => E a z.1).toReal := by
  obtain rfl : I = instFintypeProd _ _ := Subsingleton.elim _ _
  unfold chance prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, mul_comm,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_sample_seq, PMF.map_bind, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  rw [lawWith_seq, PMF.map_bind]
  have := law_sim (H ω) hd (rep (ω, e)) (Rel (ω, e)) (hstep (ω, e)) (fun a => E a ω) 𝒜 [] (s₀ e) t₀ (h₀ (ω, e))
  rw [← this]
  congr 1
  simp only [lawWith_pure, PMF.pure_map]
  rfl
end Seed.Tree

namespace Seed.Setup
open Classical Finset Common Seed.Keys
variable {S U V P K Y Lb C R : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop) {L : p.Layout R}
  [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
  [Fintype C] [Fintype Lb] [Fintype R]

theorem batchClaim : BatchClaim K Y Lb k L keyed := by
  intro 𝒜
  have f1 : Finite (Bt.Both K Y Lb C L) := Finite.instProd
  let I1 : Fintype (Bt.Both K Y Lb C L) := .ofFinite _
  have f2 : Finite (S → V → Vals) := Pi.finite
  have f3 : Finite (BatchDraws K Y Lb C L × (S → V → Vals)) := Finite.instProd
  let I2 : Fintype (BatchDraws K Y Lb C L × (S → V → Vals)) := .ofFinite _
  have n1 : Nonempty (BatchDraws K Y Lb C L) := inferInstance
  have n2 : Nonempty (BatchDraws K Y Lb C L × (S → V → Vals)) := n1.map fun d => (d, 0)
  let e : Bt.Both K Y Lb C L ≃ BatchDraws K Y Lb C L × (S → V → Vals) :=
    ⟨fun z => ((z.1.1, z.2, z.1.2.2), z.1.2.1), fun y => ((y.1.1, y.2, y.1.2.2), y.1.2.1), fun _ => rfl, fun _ => rfl⟩
  have n3 : Nonempty (Bt.Both K Y Lb C L) := n2.map e.symm
  have h1 : batchWin k keyed 𝒜 = _ := Tree.chance_host (fun x σ => batchStep keyed σ x) {}
    (fun d σ x => batchReply k keyed σ d x) 𝒜 fun b d => b = d.2.2.2.1
  have h2 : lockWin k keyed (fromBatch k keyed 𝒜) = _ := Tree.chance_reduction' I1
    (fun d y t => (lockAnswer k keyed d t y, lockStep keyed y t)) {} _ _ (fun b d => b = d.2.2.2.1)
    (fun z xs x => (Bt.served k keyed z.1 (Bt.bst keyed xs) (Bt.rows k keyed z xs) x).1)
    (fun z xs st t => st = (Bt.bst keyed xs, Bt.rows k keyed z xs) ∧ t = (Bt.bst keyed xs).lock)
    (fun _ => ⟨rfl, rfl⟩) (fun z xs st t x h => by
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨_, _, ?_, rfl, rfl⟩
      rw [map_eq_pure_bind, lawWith_seq, Bt.law_served, PMF.pure_bind]
      rfl) 𝒜
  rw [h1, h2, ← Tree.prob_comp (Equiv.refl (BatchDraws K Y Lb C L × (S → V → Vals)))]
  refine (Tree.prob_eq_of_paths (Fintype.card_congr e) (Bt.pathMap k keyed) Bt.pathMap_inj (fun xs z x ys hs => ?_)
    (fun b z => b = z.1.2.2.2.1) (fun b y => b = y.1.2.2.2.1) (fun _ _ _ => Iff.rfl) 𝒜).symm
  refine Bt.reply_eq _ x fun s v => ?_
  have := Bt.fin_spec (k := k) (keyed := keyed) z xs s v
  exact this.1.symm ▸ Bt.keeps_suffix hs this.2.1

theorem fromBatch_calls (o : p.LockCall K Lb C → Bool) (o' : BatchCall K Lb C L → Bool)
    (h1 : ∀ y, o (.game y) = o' (.game y)) (h2 : ∀ u, o (.seal u) = o' (.seal u)) (h3 : ∀ s v, o (.name s v) = false)
    (h4 : ∀ s v, o (.keys s v) = false) (h5 : ∀ s h, o (.game (.inspect s h)) = false)
    (h6 : ∀ s v, o (.game (.tail s v)) = false) {𝒜 : BatchAdversary K Y Lb C L} {n : ℕ} (hn : 𝒜.Calls o' n) :
    (fromBatch k keyed 𝒜).Calls o n := by
  unfold fromBatch
  refine Prog.Calls.sample_bind fun e => Prog.Calls.bind_le (Prog.Calls.serve (k := 1) (fun x st => ?_) hn _)
    (fun _ => Prog.Calls.pure _ 0) (by omega)
  rw [one_mul]
  refine Prog.Calls.map ?_
  cases x with
  | game y => exact h1 y ▸ (Prog.Calls.call _).map
  | name s v => exact (Prog.Calls.call_zero (h3 s v) _).map
  | «seal» u =>
    refine Prog.Calls.map (Prog.Calls.ite (h2 u ▸ Prog.Calls.call _) ?_)
    cases u <;> first | exact Prog.Calls.pure _ _ | exact h2 _ ▸ Prog.Calls.call _
  | look s v h => exact Prog.Calls.ite (Prog.Calls.call_zero (h5 s h.1) _).map (Prog.Calls.pure _ _)
  | keys s v E =>
    exact Prog.Calls.ite (Prog.Calls.map (Prog.Calls.ite (Prog.Calls.call_zero (h4 s v) _).map
      (Prog.Calls.call_zero (h6 s v) _).map)) (Prog.Calls.pure _ _)

theorem batch_bound (hseal : Timelock.Hidden (Lb := Lb) k) (N : ℕ) (ε : ℝ) : BatchEndToEnd K Y Lb k L keyed N ε := by
  intro hp ht 𝒜 n m h r hn hm hh hr
  rw [batchClaim k keyed 𝒜]
  exact lock_bound k keyed hp ht hseal _ n m h r
    (fromBatch_calls k keyed _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hn)
    (fromBatch_calls k keyed _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hm)
    (fromBatch_calls k keyed _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hh)
    (fromBatch_calls k keyed _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hr)
end Seed.Setup
