import GyreHelped.Proof.Layer.KStep
import GyreHelped.Proof.Layer.Groups
/-! # The shared step, one nonce at a time

An ask that names nonce `n` reads and writes only nonce `n`'s part of the honest holders' state. So the shared step follows
from its form for that part alone, with the parts of the other nonces held fixed. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open Common.Subgaussian (pi)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

theorem getElem?_mid {α : Type} {xs ys : List α} {n : ℕ} (h : xs.length = n) (b : α) : (xs ++ b :: ys)[n]? = some b := by
  subst h; simp
theorem getElem?_mid_ne {α : Type} {xs ys : List α} {n i : ℕ} (h : xs.length = n) (hi : i ≠ n) (b b' : α) :
    (xs ++ b :: ys)[i]? = (xs ++ b' :: ys)[i]? := by
  subst h
  rcases lt_or_gt_of_ne hi with hi | hi
  · rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
  · rw [List.getElem?_append_right hi.le, List.getElem?_append_right hi.le]
    obtain ⟨k, hk⟩ : ∃ k, i - xs.length = k + 1 := ⟨i - xs.length - 1, by omega⟩
    rw [hk, List.getElem?_cons_succ, List.getElem?_cons_succ]

/-- The pads under a digest, as a law: those in the table, or fresh ones, which the table then keeps. -/
theorem law_padAt (H : Bytes → Out) (expandA : Rho → Mat) {N : ℕ} {D Γ : Type} [AddCommGroup Γ] [Fintype Γ] [Nonempty Γ]
    (P : Finset (Fin N)) (tab : D → Option (Fin N → Γ)) (k : D) :
    law (padAt P tab k : (W H expandA).Prog _) = (padLaw P (tab k)).map fun p => (p, putAt tab k p) := by
  unfold padAt
  split
  · rename_i p h
    rw [lawW_pure, h, padLaw, PMF.pure_map, putAt_of_some h]
  · rename_i h
    rw [lawW_bind, lawW_sample, h, padLaw, ← PMF.bind_pure_comp]
    congr 1; funext p
    rw [lawW_pure]
    congr 2; funext k'
    by_cases e : k' = k
    · subst e; rw [update_self, putAt_self]
    · rw [update_of_ne e, putAt_ne _ e]

section Frame
variable (L : LockField) {N : ℕ} {u : MidSt L N} {n : ℕ} {r : SimNonce L N} {xs ys : List (NData L N)}

theorem assemble_nonce (hr : u.1.1.nonces[n]? = some r) (hx : xs.length = n) (b : NData L N) :
    (assemble L u (xs ++ b :: ys)).nonces[n]? = some ⟨r.d, r.S, b.share, r.msg1, r.e2, r.v3⟩ := by
  simp only [assemble, List.getElem?_zipWith, hr, getElem?_mid hx]
theorem assemble_pads1 (hx : xs.length = n) (b : NData L N) (k : Bytes) :
    (assemble L u (xs ++ b :: ys)).pads1 (n, k) = b.p1 k := by
  simp only [assemble, getElem?_mid hx, Option.bind_some]
theorem assemble_pads2 (hx : xs.length = n) (b : NData L N) (k : Bytes × (Fin 308 → Fq)) :
    (assemble L u (xs ++ b :: ys)).pads2 (n, k) = b.p2 k := by
  simp only [assemble, getElem?_mid hx, Option.bind_some]
theorem assemble_pads3 (hx : xs.length = n) (b : NData L N) (k : Bytes × (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) :
    (assemble L u (xs ++ b :: ys)).pads3 (n, k) = b.p3 k := by
  simp only [assemble, getElem?_mid hx, Option.bind_some]
theorem assemble_table (hr : u.1.1.nonces[n]? = some r) (hx : xs.length = n) (b : NData L N) {k : D3 × Fin N × L.F}
    (hk : k.1.1 = n) : (assemble L u (xs ++ b :: ys)).table k = (seedEntry L n r b k).or (u.1.1.table k) := by
  simp only [assemble, hk, hr, getElem?_mid hx]

/-- The honest holders' state after nonce `n`'s record and part change, from the state before. -/
theorem assemble_set {u' : MidSt L N} {r' : SimNonce L N} (hr : u.1.1.nonces[n]? = some r) (hx : xs.length = n)
    (hn : u'.1.1.nonces = u.1.1.nonces.set n r') (hT : ∀ k, k.1.1 ≠ n → u'.1.1.table k = u.1.1.table k)
    (b b' : NData L N) :
    assemble L u' (xs ++ b' :: ys) =
      ⟨(assemble L u (xs ++ b :: ys)).nonces.set n ⟨r'.d, r'.S, b'.share, r'.msg1, r'.e2, r'.v3⟩,
        fun k => if k.1 = n then b'.p1 k.2 else (assemble L u (xs ++ b :: ys)).pads1 k,
        fun k => if k.1 = n then b'.p2 k.2 else (assemble L u (xs ++ b :: ys)).pads2 k,
        fun k => if k.1 = n then b'.p3 k.2 else (assemble L u (xs ++ b :: ys)).pads3 k,
        fun k => if k.1.1 = n then (seedEntry L n r' b' k).or (u'.1.1.table k)
          else (assemble L u (xs ++ b :: ys)).table k⟩ := by
  have hl : n < u.1.1.nonces.length := (List.getElem?_eq_some_iff.1 hr).1
  have hr' : u'.1.1.nonces[n]? = some r' := by rw [hn]; simp [hl]
  have hz : n < (assemble L u (xs ++ b :: ys)).nonces.length := (List.getElem?_eq_some_iff.1 (assemble_nonce L hr hx b)).1
  have e : assemble L u' (xs ++ b' :: ys) = ⟨(assemble L u' (xs ++ b' :: ys)).nonces, (assemble L u' (xs ++ b' :: ys)).pads1,
    (assemble L u' (xs ++ b' :: ys)).pads2, (assemble L u' (xs ++ b' :: ys)).pads3, (assemble L u' (xs ++ b' :: ys)).table⟩ := rfl
  rw [e]
  congr 1
  · refine List.ext_getElem? fun i => ?_
    by_cases hi : i = n
    · subst hi; rw [assemble_nonce L hr' hx, List.getElem?_set_self hz]
    · rw [List.getElem?_set_ne (Ne.symm hi)]
      simp only [assemble, List.getElem?_zipWith, hn, List.getElem?_set_ne (Ne.symm hi), getElem?_mid_ne hx hi b' b]
  · funext k; split
    · rename_i h; rw [← assemble_pads1 L (u := u') (ys := ys) hx b' k.2, ← h]
    · rename_i h; simp only [assemble, getElem?_mid_ne hx h b' b]
  · funext k; split
    · rename_i h; rw [← assemble_pads2 L (u := u') (ys := ys) hx b' k.2, ← h]
    · rename_i h; simp only [assemble, getElem?_mid_ne hx h b' b]
  · funext k; split
    · rename_i h; rw [← assemble_pads3 L (u := u') (ys := ys) hx b' k.2, ← h]
    · rename_i h; simp only [assemble, getElem?_mid_ne hx h b' b]
  · funext k; split
    · rename_i h; exact assemble_table L hr' hx b' h
    · rename_i h
      simp only [assemble, hn, List.getElem?_set_ne (Ne.symm h), getElem?_mid_ne hx h b' b, hT k h]
end Frame

section Local
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-- **The shared step from its form at one nonce.** Let every outcome of the middle host's step change only nonce `n`'s
records, to `R` of the outcome, and the table of `G` only at the nonce's digests. If the step is shared for nonce `n`'s part
beside every fixed part of the other nonces, it is shared. -/
theorem stepOK_of_local (x : (W H expandA).Q ⊕ Ask L N) {u : MidSt L N} {n : ℕ} {r : SimNonce L N}
    (hr : u.1.1.nonces[n]? = some r) (R : Two (W H expandA).R Ask.Reply x × MidSt L N → SimNonce L N)
    (hR : ∀ ρ ∈ (midHostK H expandA L T a s C K key x u).support, ρ.2.1.1.nonces = u.1.1.nonces.set n (R ρ) ∧
      (∀ m ≠ n, gAt L ρ.2 m = gAt L u m) ∧ (∀ m ≠ n, finOf L ρ.2 m = finOf L u m) ∧
      ∀ k, k.1.1 ≠ n → ρ.2.1.1.table k = u.1.1.table k)
    (hloc : ∀ xs ys : List (NData L N), xs.length = n → ∀ F : Two (W H expandA).R Ask.Reply x × State L N → ℝ≥0∞,
      mean (kf H L a s C K key u (r, n)) (fun b => mean (realHost H expandA L T a s C K key x (assemble L u (xs ++ b :: ys))) F) =
      mean (midHostK H expandA L T a s C K key x u) fun ρ =>
        mean (kf H L a s C K key ρ.2 (R ρ, n)) fun b => F (ρ.1, assemble L ρ.2 (xs ++ b :: ys))) :
    StepOK H expandA L T a s C K key x u := by
  have hl : n < u.1.1.nonces.length := (List.getElem?_eq_some_iff.1 hr).1
  refine ext_mean fun F => ?_
  rw [mean_bind, mean_bind, kappa_pick H L a s C K key u hr]
  rw [mean_congr (midHostK H expandA L T a s C K key x u) fun ρ hρ => by
    rw [mean_map, kappa_set_pick H L a s C K key u ρ.2 hr (R ρ) (hR ρ hρ).1 (hR ρ hρ).2.1 (hR ρ hρ).2.2.1 (hR ρ hρ).2.2.2]]
  simp only [mean_bind, mean_map]
  rw [mean_comm (midHostK H expandA L T a s C K key x u)]
  refine mean_congr _ fun xs hxs => ?_
  rw [mean_comm (midHostK H expandA L T a s C K key x u)]
  refine congrArg _ (funext fun ys => hloc xs ys ?_ F)
  rw [mem_mapM_length _ _ xs hxs, List.length_take, List.length_zipIdx, min_eq_left hl.le]

/-- A step that both sides refuse, from every state behind `u`, is shared. -/
theorem stepOK_of_refused (x : (W H expandA).Q ⊕ Ask L N) {u : MidSt L N} (ρ : Two (W H expandA).R Ask.Reply x)
    (hm : midHostK H expandA L T a s C K key x u = PMF.pure (ρ, u))
    (hreal : ∀ ds, ds.length = u.1.1.nonces.length →
      realHost H expandA L T a s C K key x (assemble L u ds) = PMF.pure (ρ, assemble L u ds)) :
    StepOK H expandA L T a s C K key x u := by
  refine ext_mean fun F => ?_
  rw [mean_bind, mean_bind, hm, mean_pure, mean_map, kappa_eq, mean_map, mean_map]
  refine mean_congr _ fun ds hds => ?_
  rw [hreal ds (by rw [mem_mapM_length _ _ ds hds, List.length_zipIdx]), mean_pure]

/-- The law of an attempt's values behind an online record: the kept draws, or fresh ones. -/
def hidLaw (o : GNonce) : PMF Hidden := match o.hid with
  | some h => PMF.pure h
  | none => hidPrior

/-- A nonce's part, as iterated means. -/
theorem mean_nDraw (n : ℕ) (r : SimNonce L N) (o : GNonce) (fin : Option (Closed L N))
    (tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq)) (G : NData L N → ℝ≥0∞) :
    mean (nDraw H L a s C K key n r o fin tbl) G =
      mean (hidLaw o) fun h => mean (fill (r.S \ C) (totalOf L a K r.d h - r.corrupt C)) fun share =>
        mean (unif (Fin N → L.F)) fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr =>
          mean (pi (comp1Law L C r share)) fun c1 => mean (pi (comp2Law H L a s C key r share)) fun c2 =>
            mean (pi (comp3Law H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr))) fun c3 =>
              G ⟨share, pads1Of L C r share c1, pads2Of H L a s C key r share c2,
                pads3Of H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr) c3,
                seedAt H L a s C K n r fin tbl gs fr⟩ := by
  unfold nDraw hidLaw
  cases o.hid <;> simp only [mean_bind', mean_pure']
end Local

end GyreHelped.Layer
