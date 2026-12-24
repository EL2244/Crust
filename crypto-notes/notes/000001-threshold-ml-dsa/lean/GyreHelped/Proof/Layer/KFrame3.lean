import GyreHelped.Proof.Layer.KLocal
import GyreHelped.Proof.Layer.KClose3
/-! # Round 3 of the honest holders, at one nonce

The honest holders' round 3 as draws, the seeds in the law `kappa`, and the honest holders' state after a round-3 step as a
state assembled from nonce `n`'s new part. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open Common.Subgaussian (pi)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

/-- A call of `G`, as a law: the value in the table, or a fresh one, which the table then holds. -/
theorem law_oracleAt_put (H : Bytes → Out) (expandA : Rho → Mat) {D : Type} (tab : D → Option (Fin 640 → Fq)) (k : D) :
    law (oracleAt tab k : (W H expandA).Prog _) =
      (unif (Fin 640 → Fq)).map fun v => ((tab k).getD v, putAt tab k ((tab k).getD v)) := by
  unfold oracleAt
  split
  · rename_i v h
    simp only [h, Option.getD_some, putAt_of_some h]
    rw [lawW_pure, map_unif_const]
  · rename_i h
    simp only [h, Option.getD_none]
    rw [lawW_bind, lawW_sample, ← PMF.bind_pure_comp]
    congr 1; funext v
    rw [lawW_pure]
    congr 2; funext k'
    by_cases e : k' = k
    · subst e; rw [update_self, putAt_self]
    · rw [update_of_ne e, putAt_ne _ e]

section Real
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)
  {st : State L N} {n : ℕ} {rr : NonceRec L N} {j : Fin N} {msg : Bytes} {e : Fin 308 → Fq} (psi : Vec 5 Fq) (psi' : Vec 6 Fq)

theorem real3_none (h : st.nonces[n]? = none) (j : Fin N) :
    realHost H expandA L T a s C K key (.inr (.round3 n j psi psi')) st = PMF.pure (none, st) := by
  unfold realHost
  rw [parties]
  simp only [h]
  exact lawW_pure _

theorem real3_refused (h : st.nonces[n]? = some rr) (hg : ¬ (rr.msg1 j ≠ none ∧ rr.e2 j ≠ none ∧ rr.v3 j = none)) :
    realHost H expandA L T a s C K key (.inr (.round3 n j psi psi')) st = PMF.pure (none, st) := by
  unfold realHost
  rw [parties]
  simp only [h]
  split
  · rename_i hm he
    rw [if_neg fun hv => hg ⟨by simp [hm], by simp [he], hv⟩]
    exact lawW_pure _
  · exact lawW_pure _

theorem real3_fail (h : st.nonces[n]? = some rr) (hm : rr.msg1 j = some msg) (he : rr.e2 j = some e) (hv : rr.v3 j = none)
    (hp : ¬ Passes rr.d (image a.2 s) (Wrapped.chal H (muOf H (PK.of a (image a.2 s)) msg) (highOfPacked rr.d e))
      (highOfPacked rr.d e, psi, psi')) :
    realHost H expandA L T a s C K key (.inr (.round3 n j psi psi')) st =
      PMF.pure (none, { st with nonces := st.nonces.set n { rr with v3 := update rr.v3 j (some (psi, psi')) } }) := by
  unfold realHost
  rw [parties]
  simp only [h, hm, he, if_pos hv, digest_fixed, pure_bind, if_neg hp]
  exact lawW_pure _

theorem mean_real3 (h : st.nonces[n]? = some rr) (hm : rr.msg1 j = some msg) (he : rr.e2 j = some e) (hv : rr.v3 j = none)
    (hp : Passes rr.d (image a.2 s) (Wrapped.chal H (muOf H (PK.of a (image a.2 s)) msg) (highOfPacked rr.d e))
      (highOfPacked rr.d e, psi, psi')) (F : Option (Third L N) × State L N → ℝ≥0∞) :
    mean (realHost H expandA L T a s C K key (.inr (.round3 n j psi psi')) st) F =
      mean (unif L.F) fun g => mean (unif (Fin 640 → Fq)) fun v =>
        mean (padLaw (rr.S \ C) (st.pads3 (n, msg, e, psi, psi'))) fun p =>
          F (some (((rr.share j).2.2.2.1 + (st.table ((n, msg, e, psi, psi'), j, g)).getD v,
              lockOf L rr.S j (rr.share j) (key j) (K j) g
                (Wrapped.chal H (muOf H (PK.of a (image a.2 s)) msg) (highOfPacked rr.d e)) (image a.2 s)
                (L.pack (e, psi, psi'))) + p j),
            ⟨st.nonces.set n { rr with v3 := update rr.v3 j (some (psi, psi')) }, st.pads1, st.pads2,
              putAt st.pads3 (n, msg, e, psi, psi') p,
              putAt st.table ((n, msg, e, psi, psi'), j, g) ((st.table ((n, msg, e, psi, psi'), j, g)).getD v)⟩) := by
  unfold realHost
  rw [parties]
  simp only [h, hm, he, if_pos hv, digest_fixed, pure_bind, if_pos hp]
  simp only [lawW_bind, lawW_sample, lawW_pure, law_oracleAt_put, law_padAt, mean_bind, mean_map, mean_pure]
end Real

/-! ## Seeds -/

section Seeds
variable {H : Bytes → Out} {L : LockField} {N : ℕ} {a : Rho × Mat} {s : Pair} {C : Finset (Fin N)}
  {K : Fin N → Fin L.ℓ → L.F} {n : ℕ} {r : SimNonce L N} {tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq)}
  {gs : Fin N → L.F} {fr : Fin N → Fin 640 → Fq} {i : Fin N}

theorem seedAt_of_none {fin : Option (Closed L N)} (h : i ∉ r.S \ C ∨ dg3 H L a s r i = none) :
    seedAt H L a s C K n r fin tbl gs fr i = none := by
  unfold seedAt
  split
  · rename_i m e v h1 h2 h3
    refine if_neg fun hc => h.elim (fun h' => h' hc.1) fun h' => ?_
    have : dg3 H L a s r i = some (m, e, v.1, v.2) := dg3_eq_some.2 ⟨⟨h1, h2, h3⟩, hc.2⟩
    rw [h'] at this; cases this
  · rfl

theorem seedAt_pending {d : Tail3} (hi : i ∈ r.S \ C) (hd : dg3 H L a s r i = some d) :
    seedAt H L a s C K n r none tbl gs fr i = some (seedsAt tbl (n, d) gs fr i) := by
  obtain ⟨⟨h1, h2, h3⟩, hp⟩ := dg3_eq_some.1 hd
  unfold seedAt
  rw [h1, h2, h3]
  exact if_pos ⟨hi, hp⟩

theorem seedAt_closed {d : Tail3} {f : Closed L N} (hi : i ∈ r.S \ C) (hd : dg3 H L a s r i = some d) (hf : f.d3 = (n, d)) :
    seedAt H L a s C K n r (some f) tbl gs fr i = some (f.seed K i, f.G i) := by
  obtain ⟨⟨h1, h2, h3⟩, hp⟩ := dg3_eq_some.1 hd
  unfold seedAt
  rw [h1, h2, h3]
  exact (if_pos ⟨hi, hp⟩).trans (if_pos hf)

/-- The pending seeds read the records only through the digests sent, and the draws only at their own signer. -/
theorem seedAt_pending_congr {r' : SimNonce L N} {gs' : Fin N → L.F} {fr' : Fin N → Fin 640 → Fq} (hS : r'.S = r.S)
    (hd : dg3 H L a s r' i = dg3 H L a s r i) (hg : dg3 H L a s r i ≠ none → gs' i = gs i ∧ fr' i = fr i) :
    seedAt H L a s C K n r' none tbl gs' fr' i = seedAt H L a s C K n r none tbl gs fr i := by
  by_cases hi : i ∈ r.S \ C
  · rcases e : dg3 H L a s r i with _ | d
    · rw [seedAt_of_none (Or.inr e), seedAt_of_none (Or.inr (hd.trans e))]
    · obtain ⟨h1, h2⟩ := hg (by simp [e])
      rw [seedAt_pending hi e, seedAt_pending (hS ▸ hi) (hd.trans e), seedsAt, seedsAt, h1, h2]
  · rw [seedAt_of_none (Or.inl hi), seedAt_of_none (Or.inl (hS ▸ hi))]

variable {b : NData L N} {k : D3 × Fin N × L.F}
theorem seedEntry_of_v3 (h : r.v3 k.2.1 = none) : seedEntry L n r b k = none := by
  unfold seedEntry; split
  · rename_i h4; rw [h] at h4; cases h4
  · rfl
theorem seedEntry_of_seed (h : b.seed k.2.1 = none) : seedEntry L n r b k = none := by
  unfold seedEntry; split
  · rename_i h1 _ _ _; rw [h] at h1; cases h1
  · rfl
theorem seedEntry_pos {d : Tail3} {z : L.F × (Fin 640 → Fq)} (h1 : r.msg1 k.2.1 = some d.1) (h2 : r.e2 k.2.1 = some d.2.1)
    (h3 : r.v3 k.2.1 = some (d.2.2.1, d.2.2.2)) (h4 : b.seed k.2.1 = some z) (hk : k.1 = (n, d) ∧ k.2.2 = z.1) :
    seedEntry L n r b k = some z.2 := by
  unfold seedEntry; rw [h1, h2, h3, h4]; exact if_pos hk
theorem seedEntry_neg {d : Tail3} {z : L.F × (Fin 640 → Fq)} (h1 : r.msg1 k.2.1 = some d.1) (h2 : r.e2 k.2.1 = some d.2.1)
    (h3 : r.v3 k.2.1 = some (d.2.2.1, d.2.2.2)) (h4 : b.seed k.2.1 = some z) (hk : ¬ (k.1 = (n, d) ∧ k.2.2 = z.1)) :
    seedEntry L n r b k = none := by
  unfold seedEntry; rw [h1, h2, h3, h4]; exact if_neg hk
theorem seedEntry_took_ne {j : Fin N} {psi : Vec 5 Fq} {psi' : Vec 6 Fq} {sent : Fin N → Third L N} {b' : NData L N}
    (hj : k.2.1 ≠ j) (hb : b'.seed k.2.1 = b.seed k.2.1) :
    seedEntry L n (r.took3 j psi psi' sent) b' k = seedEntry L n r b k := by
  unfold seedEntry
  have : (r.took3 j psi psi' sent).v3 k.2.1 = r.v3 k.2.1 := update_of_ne hj _ _
  rw [this, hb]; rfl
end Seeds

/-! ## The honest holders' state after round 3 -/

section Frame
variable {L : LockField} {N : ℕ} {u : MidSt L N} {n : ℕ} {r : SimNonce L N} {xs ys : List (NData L N)} {j : Fin N}
  {psi : Vec 5 Fq} {psi' : Vec 6 Fq}

/-- The state of the middle host after signer `j` takes round 3, with nothing else changed. -/
def MidSt.took3 (u : MidSt L N) (n : ℕ) (r : SimNonce L N) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) : MidSt L N :=
  u.setSim n (r.took3 j psi psi' r.sent3)

theorem assemble_took3 (hr : u.1.1.nonces[n]? = some r) (hx : xs.length = n) (b : NData L N)
    (p3 : Tail3 → Option (Fin N → Third L N)) (sds : Fin N → Option (L.F × (Fin 640 → Fq))) :
    assemble L (u.took3 n r j psi psi') (xs ++ ⟨b.share, b.p1, b.p2, p3, sds⟩ :: ys) =
      ⟨(assemble L u (xs ++ b :: ys)).nonces.set n ⟨r.d, r.S, b.share, r.msg1, r.e2, update r.v3 j (some (psi, psi'))⟩,
        (assemble L u (xs ++ b :: ys)).pads1, (assemble L u (xs ++ b :: ys)).pads2,
        fun k => if k.1 = n then p3 k.2 else (assemble L u (xs ++ b :: ys)).pads3 k,
        fun k => if k.1.1 = n then
          (seedEntry L n (r.took3 j psi psi' r.sent3) ⟨b.share, b.p1, b.p2, p3, sds⟩ k).or (u.1.1.table k)
          else (assemble L u (xs ++ b :: ys)).table k⟩ := by
  rw [assemble_set L (u' := u.took3 n r j psi psi') (r' := r.took3 j psi psi' r.sent3) hr hx rfl (fun _ _ => rfl) b]
  congr 1
  · funext k; split
    · rename_i h; rw [← assemble_pads1 L (u := u) (ys := ys) hx b k.2, ← h]
    · rfl
  · funext k; split
    · rename_i h; rw [← assemble_pads2 L (u := u) (ys := ys) hx b k.2, ← h]
    · rfl

/-- A signer that takes round 3 and sends nothing. -/
theorem assemble_fail3 (hr : u.1.1.nonces[n]? = some r) (hx : xs.length = n) {b : NData L N} (hv : r.v3 j = none)
    (hb : b.seed j = none) :
    assemble L (u.took3 n r j psi psi') (xs ++ b :: ys) = { assemble L u (xs ++ b :: ys) with
      nonces := (assemble L u (xs ++ b :: ys)).nonces.set n
        ⟨r.d, r.S, b.share, r.msg1, r.e2, update r.v3 j (some (psi, psi'))⟩ } := by
  refine (assemble_took3 hr hx b b.p3 b.seed).trans ?_
  congr 1
  · funext k; split
    · rename_i h; rw [← assemble_pads3 L (u := u) (ys := ys) hx b k.2, ← h]
    · rfl
  · funext k; split
    · rename_i h
      rw [assemble_table L hr hx b h]
      by_cases hj : k.2.1 = j
      · rw [seedEntry_of_seed (hj ▸ hb), seedEntry_of_v3 (hj ▸ hv)]
      · rw [seedEntry_took_ne (b := b) hj rfl]
    · rfl

/-- A signer that sends round 3 with the seed `g`, its mask and the pads `p`. -/
theorem assemble_send3 (hr : u.1.1.nonces[n]? = some r) (hx : xs.length = n) (b : NData L N) {msg : Bytes}
    {e : Fin 308 → Fq} (hm : r.msg1 j = some msg) (he : r.e2 j = some e) (hv : r.v3 j = none) (g : L.F) (v : Fin 640 → Fq)
    (p : Fin N → Third L N) :
    assemble L (u.took3 n r j psi psi') (xs ++ ⟨b.share, b.p1, b.p2, putAt b.p3 (msg, e, psi, psi') p,
        update b.seed j (some (g, (u.1.1.table ((n, msg, e, psi, psi'), j, g)).getD v))⟩ :: ys) =
      ⟨(assemble L u (xs ++ b :: ys)).nonces.set n ⟨r.d, r.S, b.share, r.msg1, r.e2, update r.v3 j (some (psi, psi'))⟩,
        (assemble L u (xs ++ b :: ys)).pads1, (assemble L u (xs ++ b :: ys)).pads2,
        putAt (assemble L u (xs ++ b :: ys)).pads3 (n, msg, e, psi, psi') p,
        putAt (assemble L u (xs ++ b :: ys)).table ((n, msg, e, psi, psi'), j, g)
          ((u.1.1.table ((n, msg, e, psi, psi'), j, g)).getD v)⟩ := by
  rw [assemble_took3 hr hx b]
  congr 1
  · funext k
    obtain ⟨m, k⟩ := k
    by_cases h : m = n
    · subst h
      rw [if_pos rfl]
      by_cases hk : k = (msg, e, psi, psi')
      · subst hk; rw [putAt_self, putAt_self]
      · rw [putAt_ne _ hk, putAt_ne _ (fun e' => hk (Prod.mk.inj e').2), assemble_pads3 L hx b]
    · rw [if_neg h, putAt_ne _ fun e' => h (Prod.mk.inj e').1]
  · funext k
    by_cases hk : k = ((n, msg, e, psi, psi'), j, g)
    · subst hk
      rw [if_pos rfl, putAt_self, seedEntry_pos (d := (msg, e, psi, psi')) hm he (update_self ..) (update_self ..) ⟨rfl, rfl⟩]
      rfl
    rw [putAt_ne _ hk]
    split
    · rename_i h
      rw [assemble_table L hr hx b h]
      by_cases hj : k.2.1 = j
      · obtain ⟨d3, i, g'⟩ := k
        obtain rfl : i = j := hj
        rw [seedEntry_of_v3 (r := r) hv, seedEntry_neg (d := (msg, e, psi, psi')) hm he (update_self ..) (update_self ..)
          fun h' => hk (by rw [show d3 = _ from h'.1, show g' = _ from h'.2])]
      · rw [seedEntry_took_ne (b := b) hj (update_of_ne hj _ _)]
    · rfl

/-- After round 3, the honest holders' state reads the middle host's table only off the seeds of nonce `n`. -/
theorem assemble_after3 (hr : u.1.1.nonces[n]? = some r) (hx : xs.length = n) {u' : MidSt L N} {sent : Fin N → Third L N}
    (hn : u'.1.1.nonces = u.1.1.nonces.set n (r.took3 j psi psi' sent)) (b : NData L N)
    (hT : ∀ k, (k.1.1 = n → seedEntry L n (r.took3 j psi psi' r.sent3) b k = none) → u'.1.1.table k = u.1.1.table k) :
    assemble L u' (xs ++ b :: ys) = assemble L (u.took3 n r j psi psi') (xs ++ b :: ys) := by
  rw [assemble_set L hr hx hn (fun k hk => hT k fun h => absurd h hk) b,
    assemble_set L (u' := u.took3 n r j psi psi') (r' := r.took3 j psi psi' r.sent3) hr hx rfl (fun _ _ => rfl) b]
  congr 1
  funext k; split
  · have e : seedEntry L n (r.took3 j psi psi' sent) b k = seedEntry L n (r.took3 j psi psi' r.sent3) b k := rfl
    rw [e]
    rcases h : seedEntry L n (r.took3 j psi psi' r.sent3) b k with _ | w
    · exact congrArg _ (hT k fun _ => h)
    · rfl
  · rfl
end Frame

end GyreHelped.Layer
