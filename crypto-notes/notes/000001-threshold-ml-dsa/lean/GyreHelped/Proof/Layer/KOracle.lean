import GyreHelped.Proof.Layer.KLocal
import GyreHelped.Proof.Layer.UntilBad
/-! # The shared step on a call of `G`

A call of `G` reads the honest holders' table: the value at a seed that an honest signer drew, or the value of an earlier
call, or a fresh one. The middle host keeps only the calls and, for a closed round, the seeds; `kappa` draws the seeds of
digests that have not closed. A call at a seed that `kappa` would draw is answered by the middle host with a fresh value,
which `kappa` then reads as the mask at that seed: the value is uniform either way. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open Common.Subgaussian (pi)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

/-- One coordinate of a uniform vector and a fresh uniform value may trade places. -/
theorem mean_swap_coord {N : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] [DecidableEq (Fin N)] (j : Fin N)
    (Φ : (Fin N → Γ) → Γ → ℝ≥0∞) :
    mean (unif (Fin N → Γ)) (fun fr => mean (unif Γ) fun v => Φ (update fr j v) v) =
      mean (unif (Fin N → Γ)) fun fr => Φ fr (fr j) := by
  let e : (Fin N → Γ) × Γ ≃ (Fin N → Γ) × Γ :=
    { toFun := fun p => (update p.1 j p.2, p.1 j)
      invFun := fun p => (update p.1 j p.2, p.1 j)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  have h1 := mean_unif_equiv e (fun p => Φ p.1 (p.1 j))
  rw [mean_unif_prod, mean_unif_prod] at h1
  simp only [e, Equiv.coe_fn_mk, update_self] at h1
  rw [h1]
  simp only [mean_const]

section Oracle
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-- The honest holders' answer to a call of `G`. -/
theorem realHost_oracle (st : State L N) (d : D3) (j : Fin N) (g : L.F) :
    realHost H expandA L T a s C K key (.inr (.oracle d j g)) st = match st.table (d, j, g) with
      | some w => PMF.pure (w, st)
      | none => (unif (Fin 640 → Fq)).map fun v => (v, { st with table := update st.table (d, j, g) (some v) }) := by
  unfold realHost
  rw [parties]
  unfold oracleAt
  split
  · rename_i w hw
    simp only [hw, lawW_bind, lawW_pure, PMF.pure_bind]
  · rename_i hw
    simp only [hw, lawW_bind, lawW_sample, lawW_pure, PMF.bind_bind, PMF.pure_bind]
    rw [← PMF.bind_pure_comp]
    congr 1; funext v
    simp only [Function.comp_apply]
    congr!

/-- The middle host's answer to a call of `G`, with keys. -/
theorem midHostK_oracle (u : MidSt L N) (d : D3) (j : Fin N) (g : L.F) :
    midHostK H expandA L T a s C K key (.inr (.oracle d j g)) u = (unif (Fin 640 → Fq)).map (finishO L (some K) d j g u) :=
  law_midOracle H expandA L (some K) d j g u

/-- A call at a digest of no nonce is a plain call of the random oracle on both sides. -/
theorem stepOK_oracle_far (u : MidSt L N) (hu : MidInv H L T a s C key u) (d : D3) (j : Fin N) (g : L.F)
    (hd : u.1.1.nonces.length ≤ d.1) : StepOK H expandA L T a s C K key (.inr (.oracle d j g)) u := by
  have hhit : hitAt (some K) u.2 d j g = none := by
    simp only [hitAt, Option.map_eq_none_iff, List.find?_eq_none]
    intro f hf hp
    have := hu.bound f hf
    simp only [decide_eq_true_eq] at hp
    obtain ⟨-, hd3, -⟩ := hp
    rw [hd3] at this; omega
  have hnone : u.1.1.nonces[d.1]? = none := List.getElem?_eq_none hd
  have htab : ∀ ds : List (NData L N), (assemble L u ds).table (d, j, g) = u.1.1.table (d, j, g) := by
    intro ds; simp only [assemble, hnone, Option.none_or]
  cases hT : u.1.1.table (d, j, g) with
  | some w =>
    refine stepOK_of_refused H expandA L T a s C K key _ w ?_ fun ds _ => ?_
    · rw [midHostK_oracle]
      have : finishO L (some K) d j g u = fun _ => (w, u) := by
        funext v; simp only [finishO, hhit, hT]
      rw [this, map_unif_const]
    · rw [realHost_oracle, htab, hT]
  | none =>
    refine ext_mean fun F => ?_
    have hf : finishO L (some K) d j g u = fun v =>
        (v, (({ u.1.1 with table := update u.1.1.table (d, j, g) (some v) }, u.1.2), u.2)) := by
      funext v; simp only [finishO, hhit, hT]
    rw [mean_bind, mean_bind, midHostK_oracle, hf, mean_map]
    simp only [mean_map]
    rw [kappa_eq, mean_map]
    simp only [realHost_oracle, htab, hT, mean_map]
    rw [mean_comm]
    congr 1; funext v
    rw [kappa_eq, mean_map]
    have hk : ∀ p ∈ u.1.1.nonces.zipIdx, kf H L a s C K key
        (({ u.1.1 with table := update u.1.1.table (d, j, g) (some v) }, u.1.2), u.2) p = kf H L a s C K key u p := by
      intro p hp
      have hlt : p.2 < u.1.1.nonces.length := by
        have := List.mem_zipIdx (x := p.1) (i := p.2) (by simpa using hp); omega
      refine kf_congr H L a s C K key p.2 p.1 rfl rfl fun k hk => ?_
      dsimp only
      rw [update_of_ne]
      intro e; rw [e] at hk; simp at hk; omega
    rw [show (({ u.1.1 with table := update u.1.1.table (d, j, g) (some v) }, u.1.2), u.2) =
      ((({ u.1.1 with table := update u.1.1.table (d, j, g) (some v) } : Sim L N), u.1.2), u.2) from rfl]
    simp only [mapM_congr' hk]
    congr 1; funext ds
    congr 2
    simp only [assemble]
    congr 1
    funext k
    by_cases e : k = (d, j, g)
    · subst e; simp [hnone]
    · rw [update_of_ne e, update_of_ne e]

/-- Signer `j` of nonce `n` has taken round 3 under the digest `d`, passes there, and the nonce's closed round, if any, is
not under `d`: `kappa` draws its seed. -/
def PendAt (r : SimNonce L N) (fin : Option (Closed L N)) (n : ℕ) (d : D3) (j : Fin N) : Prop :=
  ∃ msg e psi psi', r.msg1 j = some msg ∧ r.e2 j = some e ∧ r.v3 j = some (psi, psi') ∧ d = (n, msg, e, psi, psi') ∧
    j ∈ r.S \ C ∧ pass3 H L a s r msg e psi psi' ∧ ∀ f, fin = some f → f.d3 ≠ d

theorem seedAt_pend {r : SimNonce L N} {fin : Option (Closed L N)} {n : ℕ} {d : D3} {j : Fin N}
    (hp : PendAt H L a s C r fin n d j) (T' : D3 × Fin N × L.F → Option (Fin 640 → Fq)) (gs : Fin N → L.F)
    (fr : Fin N → Fin 640 → Fq) : seedAt H L a s C K n r fin T' gs fr j = some (gs j, (T' (d, j, gs j)).getD (fr j)) := by
  obtain ⟨msg, e, psi, psi', h1, h2, h3, rfl, hj, hpass, hf⟩ := hp
  unfold seedAt
  simp only [h1, h2, h3, hj, hpass, and_self, if_true]
  cases hfin : fin with
  | none => rfl
  | some f => simp only [if_neg (hf f hfin)]

/-- A change of the table at signer `j`'s points leaves the other signers' seeds. -/
theorem seedAt_update_ne {r : SimNonce L N} {fin : Option (Closed L N)} {n : ℕ} (T' : D3 × Fin N × L.F → Option (Fin 640 → Fq))
    {k : D3 × Fin N × L.F} (x : Option (Fin 640 → Fq)) (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq) {j' : Fin N}
    (hj : j' ≠ k.2.1) : seedAt H L a s C K n r fin (update T' k x) gs fr j' = seedAt H L a s C K n r fin T' gs fr j' := by
  have e : ∀ dd : D3, update T' k x (dd, j', gs j') = T' (dd, j', gs j') := fun dd =>
    update_of_ne (fun h => hj (by rw [← h])) _ _
  unfold seedAt
  split
  · split
    · split
      · split
        · rfl
        · rw [e]
      · rw [e]
    · rfl
  · rfl

/-- A change of the table at a point that is no drawn seed of signer `j` leaves its seed. -/
theorem seedAt_update_npend {r : SimNonce L N} {fin : Option (Closed L N)} {n : ℕ} {d : D3} {j : Fin N} {g : L.F}
    (hp : ¬ PendAt H L a s C r fin n d j) (T' : D3 × Fin N × L.F → Option (Fin 640 → Fq)) (x : Option (Fin 640 → Fq))
    (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq) :
    seedAt H L a s C K n r fin (update T' (d, j, g) x) gs fr j = seedAt H L a s C K n r fin T' gs fr j := by
  unfold seedAt
  split
  · rename_i msg e v h1 h2 h3
    split
    · rename_i hc
      have hne : ∀ gg, (d, j, g) ≠ ((n, msg, e, v.1, v.2), j, gg) → update T' (d, j, g) x ((n, msg, e, v.1, v.2), j, gg) =
          T' ((n, msg, e, v.1, v.2), j, gg) := fun gg h => update_of_ne (Ne.symm h) _ _
      have hd : d ≠ (n, msg, e, v.1, v.2) ∨ ∃ f, fin = some f ∧ f.d3 = d := by
        by_contra hc'
        simp only [not_or, not_not, not_exists, not_and] at hc'
        exact hp ⟨msg, e, v.1, v.2, h1, h2, h3, hc'.1, hc.1, hc.2, fun f hf hf' => hc'.2 f hf hf'⟩
      rcases fin with _ | f
      · dsimp only
        rw [hne]
        intro heq; simp only [Prod.mk.injEq] at heq
        rcases hd with hd | ⟨f', hf', -⟩
        · exact hd heq.1
        · exact absurd hf' (by simp)
      · dsimp only
        split
        · rfl
        · rename_i hfd
          rw [hne]
          intro heq; simp only [Prod.mk.injEq] at heq
          rcases hd with hd | ⟨f', hf', hfd'⟩
          · exact hd heq.1
          · cases hf'; exact hfd (hfd'.trans heq.1)
    · rfl
  · rfl

/-- The mask that `kappa` reads at the point `(d, j, g)` of nonce `n`'s part: a drawn seed of `j` there, or a closed one. -/
theorem seedEntry_cases {n : ℕ} {r : SimNonce L N} {fin : Option (Closed L N)} {T' : D3 × Fin N × L.F → Option (Fin 640 → Fq)}
    {gs : Fin N → L.F} {fr : Fin N → Fin 640 → Fq} {b : NData L N} (hb : b.seed = seedAt H L a s C K n r fin T' gs fr)
    {d : D3} {j : Fin N} {g : L.F} {G : Fin 640 → Fq} (he : seedEntry L n r b (d, j, g) = some G) :
    (PendAt H L a s C r fin n d j ∧ gs j = g ∧ G = (T' (d, j, g)).getD (fr j)) ∨
      (∃ f, fin = some f ∧ f.d3 = d ∧ g = f.seed K j ∧ G = f.G j ∧ j ∈ r.S \ C) := by
  unfold seedEntry at he
  rw [hb] at he
  dsimp only at he
  split at he
  · rename_i z msg e v hz h1 h2 h3
    split at he
    · rename_i hc
      cases he
      obtain ⟨hd, hg⟩ := hc
      unfold seedAt at hz
      simp only [h1, h2, h3] at hz
      split at hz
      · rename_i hjp
        rcases fin with _ | f
        · left
          cases hz
          refine ⟨⟨msg, e, v.1, v.2, h1, h2, h3, hd, hjp.1, hjp.2, fun f hf => by simp at hf⟩, hg.symm, ?_⟩
          rw [hd, hg]
        · dsimp only at hz
          split at hz
          · rename_i hfd
            cases hz
            exact Or.inr ⟨f, rfl, hfd.trans hd.symm, hg, rfl, hjp.1⟩
          · rename_i hfd
            cases hz
            left
            refine ⟨⟨msg, e, v.1, v.2, h1, h2, h3, hd, hjp.1, hjp.2, fun f' hf' => ?_⟩, hg.symm, ?_⟩
            · cases hf'; rw [hd]; exact hfd
            · rw [hd, hg]
      · cases hz
    · cases he
  · cases he

/-- A nonce's part reads the table of `G` only through its signers' seeds. -/
theorem nDraw_congr_seeds (n : ℕ) (r : SimNonce L N) (o : GNonce) (fin : Option (Closed L N))
    {T₁ T₂ : D3 × Fin N × L.F → Option (Fin 640 → Fq)}
    (h : ∀ gs fr, seedAt H L a s C K n r fin T₁ gs fr = seedAt H L a s C K n r fin T₂ gs fr) :
    nDraw H L a s C K key n r o fin T₁ = nDraw H L a s C K key n r o fin T₂ := by
  unfold nDraw
  simp only [h]

/-- Each part that `kappa` draws for a nonce has the seeds of some draws `gs` and `fr`. -/
theorem mem_nDraw_seed (n : ℕ) (r : SimNonce L N) (o : GNonce) (fin : Option (Closed L N))
    (T' : D3 × Fin N × L.F → Option (Fin 640 → Fq)) (b : NData L N) (hb : b ∈ (nDraw H L a s C K key n r o fin T').support) :
    ∃ gs fr, b.seed = seedAt H L a s C K n r fin T' gs fr := by
  unfold nDraw at hb
  rcases o with ⟨dd, att, _ | hh⟩ <;>
  · simp only [Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hb
    obtain ⟨h, -, share, -, gs, -, fr, -, c1, -, c2, -, c3, -, rfl⟩ := hb
    exact ⟨gs, fr, rfl⟩

theorem hitAt_some {fins : List (Closed L N)} {K' : Fin N → Fin L.ℓ → L.F} {d : D3} {j : Fin N} {g : L.F}
    {w : Fin 640 → Fq} (hh : hitAt (some K') fins d j g = some w) :
    ∃ f ∈ fins, f.shut = true ∧ f.d3 = d ∧ j ∈ f.honest ∧ g = f.seed K' j ∧ w = f.G j := by
  simp only [hitAt, Option.map_eq_some_iff] at hh
  obtain ⟨f, hf, rfl⟩ := hh
  have hmem := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [decide_eq_true_eq] at hp
  exact ⟨f, hmem, by simpa using hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, rfl⟩

theorem hitAt_none_of {fins : List (Closed L N)} {K' : Fin N → Fin L.ℓ → L.F} {d : D3} {j : Fin N} {g : L.F}
    (hh : hitAt (some K') fins d j g = none) {f : Closed L N} (hf : f ∈ fins) (hs : f.shut = true) (hd : f.d3 = d)
    (hj : j ∈ f.honest) (hg : g = f.seed K' j) : False := by
  simp only [hitAt, Option.map_eq_none_iff, List.find?_eq_none] at hh
  have := hh f hf
  simp [hs, hd, hj, hg] at this

variable {H L a s C T K key} in
theorem finOf_of_mem {u : MidSt L N} (hu : MidInv H L T a s C key u) {f : Closed L N} (hf : f ∈ u.2) :
    finOf L u f.d3.1 = some f := by
  unfold finOf
  cases h : u.2.find? (fun f' => decide (f'.d3.1 = f.d3.1)) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp) (h f hf)
  | some f' =>
    have hmem := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [decide_eq_true_eq] at hp
    rw [hu.fin_unique hmem hf hp]

theorem seedEntry_at_seed {n : ℕ} {r : SimNonce L N} {b : NData L N} {j : Fin N} {z : L.F × (Fin 640 → Fq)} {msg : Bytes}
    {e : Fin 308 → Fq} {psi : Vec 5 Fq} {psi' : Vec 6 Fq} (hb : b.seed j = some z) (h1 : r.msg1 j = some msg)
    (h2 : r.e2 j = some e) (h3 : r.v3 j = some (psi, psi')) :
    seedEntry L n r b ((n, msg, e, psi, psi'), j, z.1) = some z.2 := by
  unfold seedEntry
  simp [hb, h1, h2, h3]

variable {H L a s C T K key} in
/-- A seed behind a closed round, as `kappa` reads it. -/
theorem seedAt_closed_rec {u : MidSt L N} (hu : MidInv H L T a s C key u) {n : ℕ} {r : SimNonce L N}
    (hr : u.1.1.nonces[n]? = some r) {f : Closed L N} (hf : f ∈ u.2) (hfn : f.d3.1 = n) {j : Fin N} (hj : j ∈ f.honest)
    (T' : D3 × Fin N × L.F → Option (Fin 640 → Fq)) (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq) :
    ∃ msg e psi psi', f.d3 = (n, msg, e, psi, psi') ∧ r.msg1 j = some msg ∧ r.e2 j = some e ∧
      r.v3 j = some (psi, psi') ∧ seedAt H L a s C K n r (some f) T' gs fr j = some (f.seed K j, f.G j) := by
  obtain ⟨o, -, hi⟩ := hu.nonce hr
  obtain ⟨msg, e, psi, psi', hd, ⟨hall, hpass⟩, hhon, -⟩ := hi.fits f hf hfn
  rw [hhon] at hj
  obtain ⟨h1, h2, h3⟩ := hall j hj
  refine ⟨msg, e, psi, psi', hd, h1, h2, h3, ?_⟩
  unfold seedAt
  simp only [h1, h2, h3, hj, hpass, and_self, if_true]
  rw [if_pos hd]

/-- The middle host's state with its table of `G` replaced. -/
def MidSt.withTable (u : MidSt L N) (T' : D3 × Fin N × L.F → Option (Fin 640 → Fq)) : MidSt L N :=
  (({ u.1.1 with table := T' }, u.1.2), u.2)

/-- The seeds' part of the assembled table of `G`. -/
def seedPart (u : MidSt L N) (ds : List (NData L N)) (k : D3 × Fin N × L.F) : Option (Fin 640 → Fq) :=
  match u.1.1.nonces[k.1.1]?, ds[k.1.1]? with
  | some r, some nd => seedEntry L k.1.1 r nd k
  | _, _ => none

theorem assemble_table_eq (u : MidSt L N) (ds : List (NData L N)) (k : D3 × Fin N × L.F) :
    (assemble L u ds).table k = (seedPart L u ds k).or (u.1.1.table k) := rfl

/-- A change of the table of `G` at a point that a seed covers changes nothing of the honest holders' state. -/
theorem assemble_withTable_covered (u : MidSt L N) (ds : List (NData L N)) {k : D3 × Fin N × L.F} {z : Fin 640 → Fq}
    (hz : seedPart L u ds k = some z) (T' : D3 × Fin N × L.F → Option (Fin 640 → Fq))
    (hT : ∀ k', k' ≠ k → T' k' = u.1.1.table k') : assemble L (u.withTable L T') ds = assemble L u ds := by
  have e : ∀ k', (assemble L (u.withTable L T') ds).table k' = (assemble L u ds).table k' := by
    intro k'
    rw [assemble_table_eq, assemble_table_eq]
    change (seedPart L u ds k').or (T' k') = _
    by_cases hk : k' = k
    · subst hk; rw [hz]; rfl
    · rw [hT k' hk]
  simp only [assemble] at e ⊢
  congr 1
  funext k'
  exact e k'

/-- A new value of `G` at a point that no seed covers is a new value of the honest holders' table. -/
theorem assemble_withTable_new (u : MidSt L N) (ds : List (NData L N)) {k : D3 × Fin N × L.F}
    (hz : seedPart L u ds k = none) (v : Fin 640 → Fq) :
    assemble L (u.withTable L (update u.1.1.table k (some v))) ds =
      { assemble L u ds with table := update (assemble L u ds).table k (some v) } := by
  have e : ∀ k', (assemble L (u.withTable L (update u.1.1.table k (some v))) ds).table k' =
      update (assemble L u ds).table k (some v) k' := by
    intro k'
    rw [assemble_table_eq]
    change (seedPart L u ds k').or (update u.1.1.table k (some v) k') = _
    by_cases hk : k' = k
    · subst hk; rw [hz, update_self, update_self]; rfl
    · rw [update_of_ne hk, update_of_ne hk]; rfl
  simp only [assemble] at e ⊢
  congr 1
  funext k'
  exact e k'

theorem seedPart_mid {u : MidSt L N} {n : ℕ} {r : SimNonce L N} (hr : u.1.1.nonces[n]? = some r) {xs ys : List (NData L N)}
    (hx : xs.length = n) (b : NData L N) {k : D3 × Fin N × L.F} (hk : k.1.1 = n) :
    seedPart L u (xs ++ b :: ys) k = seedEntry L n r b k := by
  simp only [seedPart, hk, hr, getElem?_mid hx]

theorem finishO_frame (mode : Option (Fin N → Fin L.ℓ → L.F)) (d : D3) (j : Fin N) (g : L.F) (u : MidSt L N)
    (v : Fin 640 → Fq) : ∃ T', (finishO L mode d j g u v).2 = u.withTable L T' ∧
      ∀ k', k' ≠ (d, j, g) → T' k' = u.1.1.table k' := by
  unfold finishO
  split
  · exact ⟨_, rfl, fun k' hk => update_of_ne hk _ _⟩
  · split
    · exact ⟨u.1.1.table, rfl, fun _ _ => rfl⟩
    · exact ⟨_, rfl, fun k' hk => update_of_ne hk _ _⟩

/-- What `kappa` draws for a nonce after its shares and seeds: the pads, and a test of the part. -/
def restMean (r : SimNonce L N) (share : Fin N → Share L N) (seeds : Fin N → Option (L.F × (Fin 640 → Fq)))
    (G : NData L N → ℝ≥0∞) : ℝ≥0∞ :=
  mean (pi (comp1Law L C r share)) fun c1 => mean (pi (comp2Law H L a s C key r share)) fun c2 =>
    mean (pi (comp3Law H L a s C K key r share seeds)) fun c3 =>
      G ⟨share, pads1Of L C r share c1, pads2Of H L a s C key r share c2, pads3Of H L a s C K key r share seeds c3, seeds⟩

theorem mean_nDraw' (n : ℕ) (r : SimNonce L N) (o : GNonce) (fin : Option (Closed L N))
    (tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq)) (G : NData L N → ℝ≥0∞) :
    mean (nDraw H L a s C K key n r o fin tbl) G =
      mean (hidLaw o) fun h => mean (fill (r.S \ C) (totalOf L a K r.d h - r.corrupt C)) fun share =>
        mean (unif (Fin N → L.F)) fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr =>
          restMean H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr) G :=
  mean_nDraw H L a s C K key n r o fin tbl G

theorem restMean_congr (r : SimNonce L N) (share : Fin N → Share L N) (seeds : Fin N → Option (L.F × (Fin 640 → Fq)))
    {G G' : NData L N → ℝ≥0∞} (h : ∀ b : NData L N, b.seed = seeds → G b = G' b) :
    restMean H L a s C K key r share seeds G = restMean H L a s C K key r share seeds G' := by
  unfold restMean
  congr 1; funext c1; congr 1; funext c2; congr 1; funext c3
  exact h _ rfl

theorem restMean_comm {β : Type} (μ : PMF β) (r : SimNonce L N) (share : Fin N → Share L N)
    (seeds : Fin N → Option (L.F × (Fin 640 → Fq))) (G : β → NData L N → ℝ≥0∞) :
    mean μ (fun v => restMean H L a s C K key r share seeds (G v)) =
      restMean H L a s C K key r share seeds fun b => mean μ fun v => G v b := by
  unfold restMean
  rw [mean_comm]; congr 1; funext c1
  rw [mean_comm]; congr 1; funext c2
  rw [mean_comm]

/-- The seeds of other signers read only their own draws. -/
theorem seedAt_update_fr (n : ℕ) (r : SimNonce L N) (fin : Option (Closed L N))
    (T' : D3 × Fin N × L.F → Option (Fin 640 → Fq)) (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq) {j j' : Fin N} (hj : j' ≠ j)
    (v : Fin 640 → Fq) : seedAt H L a s C K n r fin T' gs (update fr j v) j' = seedAt H L a s C K n r fin T' gs fr j' := by
  unfold seedAt
  simp only [update_of_ne hj]

/-- **The shared step on a call of `G` at a digest of an existing nonce.** -/
theorem stepOK_oracle_near (u : MidSt L N) (hu : MidInv H L T a s C key u) (d : D3) (j : Fin N) (g : L.F)
    {r : SimNonce L N} (hr : u.1.1.nonces[d.1]? = some r) :
    StepOK H expandA L T a s C K key (.inr (.oracle d j g)) u := by
  refine stepOK_of_local H expandA L T a s C K key (.inr (.oracle d j g)) hr (fun _ => r) ?_ ?_
  · intro ρ hρ
    rw [midHostK_oracle, PMF.mem_support_map_iff] at hρ
    obtain ⟨v, -, rfl⟩ := hρ
    obtain ⟨T', e, hT'⟩ := finishO_frame L (some K) d j g u v
    rw [e]
    refine ⟨(set_self_of_getElem? hr).symm, fun _ _ => rfl, fun _ _ => rfl, fun k hk => hT' k ?_⟩
    rintro rfl; exact hk rfl
  · intro xs ys hx F
    have htab : ∀ b, (assemble L u (xs ++ b :: ys)).table (d, j, g) =
        (seedEntry L d.1 r b (d, j, g)).or (u.1.1.table (d, j, g)) := fun b => by
      rw [assemble_table_eq, seedPart_mid L hr hx b rfl]
    rw [midHostK_oracle, mean_map]
    simp only [realHost_oracle, htab]
    by_cases hp : PendAt H L a s C r (finOf L u d.1) d.1 d j
    · have hh : hitAt (some K) u.2 d j g = none := by
        cases hh : hitAt (some K) u.2 d j g with
        | none => rfl
        | some w =>
          exfalso
          obtain ⟨f, hf, -, hd, -, -, -⟩ := hitAt_some L hh
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hlast⟩ := hp
          have h2 := finOf_of_mem hu hf
          rw [hd] at h2
          exact hlast f h2 hd
      cases hT : u.1.1.table (d, j, g) with
      | some w =>
        have hf : ∀ v, finishO L (some K) d j g u v = (w, u) := fun v => by simp only [finishO, hh, hT]
        simp only [hf, mean_const]
        refine mean_congr _ fun b hb => ?_
        obtain ⟨gs, fr, hbs⟩ := mem_nDraw_seed H L a s C K key _ _ _ _ _ b hb
        have e : (seedEntry L d.1 r b (d, j, g)).or (some w) = some w := by
          cases he : seedEntry L d.1 r b (d, j, g) with
          | none => rfl
          | some G =>
            rcases seedEntry_cases H L a s C K hbs he with ⟨-, -, hG⟩ | ⟨f, hfin, hfd, -, -, -⟩
            · rw [hG, hT]; rfl
            · obtain ⟨_, _, _, _, _, _, _, _, _, _, hlast⟩ := hp
              exact absurd hfd (hlast f hfin)
        simp only [e, mean_pure]
      | none =>
        obtain ⟨msg, e, psi, psi', h1, h2, h3, hd, hjh, hpass, hlast⟩ := hp
        have hp' : PendAt H L a s C r (finOf L u d.1) d.1 d j := ⟨msg, e, psi, psi', h1, h2, h3, hd, hjh, hpass, hlast⟩
        have hf : ∀ v, finishO L (some K) d j g u v = (v, u.withTable L (update u.1.1.table (d, j, g) (some v))) :=
          fun v => by simp only [finishO, hh, hT]; rfl
        simp only [hf]
        -- the seed entry at the point, for a part with the seeds of draws gs and fr
        have hentry : ∀ (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq) (tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq))
            (b : NData L N), b.seed = seedAt H L a s C K d.1 r (finOf L u d.1) tbl gs fr →
            seedEntry L d.1 r b (d, j, g) = if gs j = g then some ((tbl (d, j, gs j)).getD (fr j)) else none := by
          intro gs fr tbl b hb
          have hbj : b.seed j = some (gs j, (tbl (d, j, gs j)).getD (fr j)) := by
            rw [hb]; exact seedAt_pend H L a s C K hp' tbl gs fr
          unfold seedEntry
          rw [hbj, h1, h2, h3]
          dsimp only
          by_cases hg : gs j = g
          · rw [if_pos ⟨hd, hg.symm⟩, if_pos hg]
          · rw [if_neg (fun h => hg h.2.symm), if_neg hg]
        have hS : ∀ (v : Fin 640 → Fq) (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq),
            seedAt H L a s C K d.1 r (finOf L u d.1) (update u.1.1.table (d, j, g) (some v)) gs fr =
              seedAt H L a s C K d.1 r (finOf L u d.1) u.1.1.table gs (if gs j = g then update fr j v else fr) := by
          intro v gs fr
          funext j'
          by_cases hj' : j' = j
          · subst hj'
            rw [seedAt_pend H L a s C K hp', seedAt_pend H L a s C K hp']
            by_cases hg : gs j' = g
            · rw [if_pos hg, hg, update_self, update_self, hT]; rfl
            · rw [if_neg hg, update_of_ne (by simp [hg])]
          · rw [seedAt_update_ne H L a s C K _ _ _ _ (k := (d, j, g)) hj']
            split
            · rw [seedAt_update_fr H L a s C K _ _ _ _ _ _ hj']
            · rfl
        show mean (nDraw H L a s C K key d.1 r (gAt L u d.1) (finOf L u d.1) u.1.1.table) _ =
          mean (unif (Fin 640 → Fq)) fun v => mean (nDraw H L a s C K key d.1 r (gAt L u d.1) (finOf L u d.1)
            (update u.1.1.table (d, j, g) (some v))) _
        simp only [mean_nDraw']
        -- move the fresh value inside
        conv_rhs => rw [mean_comm]
        congr 1; funext h
        rw [mean_comm (unif (Fin 640 → Fq)) (fill (r.S \ C) (totalOf L a K r.d h - r.corrupt C))]
        refine congrArg (mean _) (funext fun share => ?_)
        rw [mean_comm (unif (Fin 640 → Fq)) (unif (Fin N → L.F))]
        refine congrArg (mean _) (funext fun gs => ?_)
        rw [mean_comm (unif (Fin 640 → Fq)) (unif (Fin N → Fin 640 → Fq))]
        simp only [hS]
        by_cases hg : gs j = g
        · simp only [if_pos hg]
          rw [mean_swap_coord j (fun fr' v => restMean H L a s C K key r share
            (seedAt H L a s C K d.1 r (finOf L u d.1) u.1.1.table gs fr') fun b =>
              F (v, assemble L (u.withTable L (update u.1.1.table (d, j, g) (some v))) (xs ++ b :: ys)))]
          congr 1; funext fr
          refine restMean_congr H L a s C K key r share _ fun b hb => ?_
          have he := hentry gs fr u.1.1.table b hb
          rw [if_pos hg, hg, hT] at he
          rw [he]
          simp only [Option.some_or, Option.getD_none, mean_pure]
          rw [assemble_withTable_covered L u _ (k := (d, j, g)) (by rw [seedPart_mid L hr hx b rfl]; exact he) _
            fun k' hk' => update_of_ne hk' _ _]
        · simp only [if_neg hg]
          congr 1; funext fr
          rw [restMean_comm]
          refine restMean_congr H L a s C K key r share _ fun b hb => ?_
          have he := hentry gs fr u.1.1.table b hb
          rw [if_neg hg] at he
          rw [he]
          simp only [Option.none_or, mean_map]
          congr 1; funext v
          rw [assemble_withTable_new L u _ (k := (d, j, g)) (by rw [seedPart_mid L hr hx b rfl]; exact he) v]
    · have hseeds : ∀ x gs fr, seedAt H L a s C K d.1 r (finOf L u d.1) (update u.1.1.table (d, j, g) x) gs fr =
          seedAt H L a s C K d.1 r (finOf L u d.1) u.1.1.table gs fr := by
        intro x gs fr
        funext j'
        by_cases hj' : j' = j
        · subst hj'; exact seedAt_update_npend H L a s C K hp _ _ _ _
        · exact seedAt_update_ne H L a s C K _ _ _ _ (k := (d, j, g)) hj'
      have hkf : ∀ x, kf H L a s C K key (u.withTable L (update u.1.1.table (d, j, g) x)) (r, d.1) =
          kf H L a s C K key u (r, d.1) := fun x =>
        nDraw_congr_seeds H L a s C K key d.1 r _ _ (hseeds x)
      cases hh : hitAt (some K) u.2 d j g with
      | some w =>
        obtain ⟨f, hf, hs, hd, hj, hg, hw⟩ := hitAt_some L hh
        have hf' : ∀ v, finishO L (some K) d j g u v =
            (w, u.withTable L (update u.1.1.table (d, j, g) (some w))) := fun v => by
          simp only [finishO, hh]; rfl
        simp only [hf', hkf, mean_const]
        refine mean_congr _ fun b hb => ?_
        obtain ⟨gs, fr, hbs⟩ := mem_nDraw_seed H L a s C K key _ _ _ _ _ b hb
        have hfn : f.d3.1 = d.1 := by rw [hd]
        have hfin : finOf L u d.1 = some f := by rw [← hfn]; exact finOf_of_mem hu hf
        obtain ⟨msg, e, psi, psi', hd3, h1, h2, h3, hseed⟩ := seedAt_closed_rec hu hr hf hfn hj u.1.1.table gs fr
        have hbj : b.seed j = some (f.seed K j, f.G j) := by rw [hbs, hfin]; exact hseed
        have he : seedEntry L d.1 r b (d, j, g) = some w := by
          rw [hg, hw, ← hd, hd3]; exact seedEntry_at_seed L hbj h1 h2 h3
        rw [he]
        simp only [Option.some_or, mean_pure]
        rw [assemble_withTable_covered L u _ (k := (d, j, g)) (by rw [seedPart_mid L hr hx b rfl]; exact he) _
          fun k' hk' => update_of_ne hk' _ _]
      | none =>
        cases hT : u.1.1.table (d, j, g) with
        | some w =>
          have hf : ∀ v, finishO L (some K) d j g u v = (w, u) := fun v => by simp only [finishO, hh, hT]
          simp only [hf, mean_const]
          refine mean_congr _ fun b hb => ?_
          obtain ⟨gs, fr, hbs⟩ := mem_nDraw_seed H L a s C K key _ _ _ _ _ b hb
          have e : (seedEntry L d.1 r b (d, j, g)).or (some w) = some w := by
            cases he : seedEntry L d.1 r b (d, j, g) with
            | none => rfl
            | some G =>
              rcases seedEntry_cases H L a s C K hbs he with ⟨hp', -⟩ | ⟨f, hfin, hfd, hg, hG, hjh⟩
              · exact absurd hp' hp
              · have hfm : f ∈ u.2 := List.mem_of_find?_eq_some hfin
                have hfn : f.d3.1 = d.1 := by rw [hfd]
                obtain ⟨o, -, hi⟩ := hu.nonce hr
                obtain ⟨-, -, -, -, -, -, hhon, -⟩ := hi.fits f hfm hfn
                have hjf : j ∈ f.honest := by rw [hhon]; exact hjh
                cases hs : f.shut with
                | true => exact absurd (hitAt_none_of L hh hfm hs hfd hjf hg) id
                | false =>
                  have ho := hu.opens f hfm hs j hjf
                  have hg' : g = f.v j := by rw [hg]; simp [Closed.seed, hs]
                  rw [hfd, ← hg', hT] at ho
                  cases ho; rw [hG]; rfl
          simp only [e, mean_pure]
        | none =>
          have hf : ∀ v, finishO L (some K) d j g u v = (v, u.withTable L (update u.1.1.table (d, j, g) (some v))) :=
            fun v => by simp only [finishO, hh, hT]; rfl
          simp only [hf, hkf]
          rw [mean_comm]
          refine mean_congr _ fun b hb => ?_
          obtain ⟨gs, fr, hbs⟩ := mem_nDraw_seed H L a s C K key _ _ _ _ _ b hb
          have he : seedEntry L d.1 r b (d, j, g) = none := by
            cases he : seedEntry L d.1 r b (d, j, g) with
            | none => rfl
            | some G =>
              exfalso
              rcases seedEntry_cases H L a s C K hbs he with ⟨hp', -⟩ | ⟨f, hfin, hfd, hg, hG, hjh⟩
              · exact hp hp'
              · have hfm : f ∈ u.2 := List.mem_of_find?_eq_some hfin
                have hfn : f.d3.1 = d.1 := by rw [hfd]
                obtain ⟨o, -, hi⟩ := hu.nonce hr
                obtain ⟨-, -, -, -, -, -, hhon, -⟩ := hi.fits f hfm hfn
                have hjf : j ∈ f.honest := by rw [hhon]; exact hjh
                cases hs : f.shut with
                | true => exact hitAt_none_of L hh hfm hs hfd hjf hg
                | false =>
                  have ho := hu.opens f hfm hs j hjf
                  have hg' : g = f.v j := by rw [hg]; simp [Closed.seed, hs]
                  rw [hfd, ← hg', hT] at ho
                  cases ho
          rw [he]
          simp only [Option.none_or, mean_map]
          congr 1; funext v
          rw [assemble_withTable_new L u _ (k := (d, j, g)) (by rw [seedPart_mid L hr hx b rfl]; exact he) v]

/-- **The shared step on a call of `G`.** -/
theorem stepOK_oracle (u : MidSt L N) (hu : MidInv H L T a s C key u) (d : D3) (j : Fin N) (g : L.F) :
    StepOK H expandA L T a s C K key (.inr (.oracle d j g)) u := by
  cases hr : u.1.1.nonces[d.1]? with
  | none => exact stepOK_oracle_far H expandA L T a s C K key u hu d j g (List.getElem?_eq_none_iff.1 hr)
  | some r => exact stepOK_oracle_near H expandA L T a s C K key u hu d j g hr

end Oracle
end GyreHelped.Layer
