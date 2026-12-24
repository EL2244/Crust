import GyreHelped.Proof.Layer.Kappa
import GyreHelped.Proof.Layer.Lists
import GyreHelped.Proof.Layer.KHandoff
/-! # Each nonce's part of the honest holders' state, apart

The law `kappa` draws each nonce's part independently. A step of the middle host that changes one nonce's records, and the
table of `G` only at that nonce's digests, leaves every other nonce's law as it was; so the law of the whole state is the
law of the changed nonce's part beside the unchanged draws of the others. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open scoped BigOperators

section Frame
variable (H : Bytes → Out) (L : LockField) {N : ℕ} (a : Rho × Mat) (s : Pair) (C : Finset (Fin N))
  (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-- The online record of nonce `n`, or an empty one. -/
def gAt (u : MidSt L N) (n : ℕ) : GNonce := (u.1.2.nonces[n]?).getD ⟨0, none, none⟩

/-- The law of nonce `p.2`'s part, for its record `p.1`, in the state `u`. -/
def kf (u : MidSt L N) (p : SimNonce L N × ℕ) : PMF (NData L N) :=
  nDraw H L a s C K key p.2 p.1 (gAt L u p.2) (finOf L u p.2) u.1.1.table

theorem kappa_eq (u : MidSt L N) :
    kappa H L a s C K key u = (u.1.1.nonces.zipIdx.mapM (kf H L a s C K key u)).map (assemble L u) := rfl

/-- A nonce's seeds read the table of `G` only at the nonce's digests. -/
theorem seedAt_congr (n : ℕ) (r : SimNonce L N) (fin : Option (Closed L N)) {T T' : D3 × Fin N × L.F → Option (Fin 640 → Fq)}
    (hT : ∀ k, k.1.1 = n → T k = T' k) (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq) :
    seedAt H L a s C K n r fin T gs fr = seedAt H L a s C K n r fin T' gs fr := by
  funext j
  unfold seedAt
  split
  · split
    · split
      · split
        · rfl
        · rw [hT _ rfl]
      · rw [hT _ rfl]
    · rfl
  · rfl

/-- A nonce's law reads the table of `G` only at the nonce's digests. -/
theorem nDraw_congr (n : ℕ) (r : SimNonce L N) (o : GNonce) (fin : Option (Closed L N))
    {T T' : D3 × Fin N × L.F → Option (Fin 640 → Fq)} (hT : ∀ k, k.1.1 = n → T k = T' k) :
    nDraw H L a s C K key n r o fin T = nDraw H L a s C K key n r o fin T' := by
  unfold nDraw
  simp only [seedAt_congr H L a s C K n r fin hT]

/-- Nonce `m`'s law is the same in two states with the same records of `m` and the same table at its digests. -/
theorem kf_congr {u u' : MidSt L N} (m : ℕ) (r : SimNonce L N) (hg : gAt L u' m = gAt L u m)
    (hf : finOf L u' m = finOf L u m) (hT : ∀ k, k.1.1 = m → u'.1.1.table k = u.1.1.table k) :
    kf H L a s C K key u' (r, m) = kf H L a s C K key u (r, m) := by
  unfold kf
  rw [hg, hf]
  exact nDraw_congr H L a s C K key m r _ _ hT

/-- The places of a list of indexed records before `n` carry indices below `n`. -/
theorem mem_take_zipIdx {α : Type} {l : List α} {n : ℕ} {p : α × ℕ} (hp : p ∈ (l.zipIdx.take n)) :
    p.2 < n ∧ l[p.2]? = some p.1 := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
  have hi' : i < n := by simp at hi; omega
  have hz : l.zipIdx[i]? = some p := by rw [← e, List.getElem_take]; simp
  rw [List.getElem?_zipIdx] at hz
  simp only [Option.map_eq_some_iff] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨by simpa using hi', by simpa using hx⟩

/-- The places of a list of indexed records after `n` carry indices above `n`. -/
theorem mem_drop_zipIdx {α : Type} {l : List α} {n : ℕ} {p : α × ℕ} (hp : p ∈ (l.zipIdx.drop (n + 1))) :
    n < p.2 ∧ l[p.2]? = some p.1 := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
  have hz : l.zipIdx[n + 1 + i]? = some p := by rw [← e, List.getElem_drop]; simp
  rw [List.getElem?_zipIdx] at hz
  simp only [Option.map_eq_some_iff] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨by simp; omega, by simpa using hx⟩

/-- **The law of the honest holders' state, with nonce `n`'s part drawn apart.** -/
theorem kappa_pick (u : MidSt L N) {n : ℕ} {r : SimNonce L N} (hr : u.1.1.nonces[n]? = some r) :
    kappa H L a s C K key u = ((u.1.1.nonces.zipIdx.take n).mapM (kf H L a s C K key u)).bind fun xs =>
      ((u.1.1.nonces.zipIdx.drop (n + 1)).mapM (kf H L a s C K key u)).bind fun ys =>
        (kf H L a s C K key u (r, n)).map fun b => assemble L u (xs ++ b :: ys) := by
  have hn : n < u.1.1.nonces.zipIdx.length := by
    rw [List.length_zipIdx]; exact (List.getElem?_eq_some_iff.1 hr).1
  have hz : u.1.1.nonces.zipIdx[n] = (r, n) := by
    have := List.getElem?_zipIdx (l := u.1.1.nonces) (i := 0) (j := n)
    rw [hr, List.getElem?_eq_getElem hn] at this
    simpa using this
  rw [kappa_eq, mapM_pick _ _ n hn, hz]
  refine ext_mean fun g => ?_
  simp only [mean_map, mean_bind]
  rw [mean_comm]
  congr 1; funext xs
  rw [mean_comm]

/-- **The law of a state whose nonce `n` alone changed**, with the other nonces drawn as in the state before. -/
theorem kappa_set_pick (u u' : MidSt L N) {n : ℕ} {r : SimNonce L N} (hr : u.1.1.nonces[n]? = some r) (r' : SimNonce L N)
    (hn : u'.1.1.nonces = u.1.1.nonces.set n r') (hg : ∀ m ≠ n, gAt L u' m = gAt L u m)
    (hf : ∀ m ≠ n, finOf L u' m = finOf L u m) (hT : ∀ k, k.1.1 ≠ n → u'.1.1.table k = u.1.1.table k) :
    kappa H L a s C K key u' = ((u.1.1.nonces.zipIdx.take n).mapM (kf H L a s C K key u)).bind fun xs =>
      ((u.1.1.nonces.zipIdx.drop (n + 1)).mapM (kf H L a s C K key u)).bind fun ys =>
        (kf H L a s C K key u' (r', n)).map fun b => assemble L u' (xs ++ b :: ys) := by
  have hlen : n < u.1.1.nonces.length := (List.getElem?_eq_some_iff.1 hr).1
  have hr' : u'.1.1.nonces[n]? = some r' := by rw [hn]; simp [hlen]
  rw [kappa_pick H L a s C K key u' hr']
  have ht : u'.1.1.nonces.zipIdx.take n = u.1.1.nonces.zipIdx.take n := by
    rw [hn, zipIdx_set, List.take_set_of_le (by simp)]
  have hd : u'.1.1.nonces.zipIdx.drop (n + 1) = u.1.1.nonces.zipIdx.drop (n + 1) := by
    rw [hn, zipIdx_set, List.drop_set_of_lt (by simp)]
  have congr_at : ∀ p : SimNonce L N × ℕ, p.2 ≠ n → kf H L a s C K key u' p = kf H L a s C K key u p := fun p hp =>
    kf_congr H L a s C K key p.2 p.1 (hg _ hp) (hf _ hp) fun k hk => hT k (hk ▸ hp)
  rw [ht, hd, mapM_congr' fun p hp => congr_at p (mem_take_zipIdx hp).1.ne,
    mapM_congr' fun p hp => congr_at p (mem_drop_zipIdx hp).1.ne']

end Frame
end GyreHelped.Layer
