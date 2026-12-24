import GyreHelped.Proof.Layer.KFrame3
/-! # The shared step on round 3

An honest signer that passes the test draws its seed, reads `G` there and adds its pad. The law `kappa` of the state after the
step draws that seed with the other open ones, so the seed may be read from those draws. The pad then makes the message
uniform, or, for the last signer of its digest, what the sum of the honest parts lacks. At that last message the middle host
draws all honest seeds itself, or the sums of the honest locks, which differ from the seeds by a fixed offset. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open Common.Subgaussian (pi)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

/-- Two pairs of independent draws in either order. -/
theorem mean_comm_pairs {α β γ δ : Type} (p : PMF α) (q : PMF β) (p' : PMF γ) (q' : PMF δ) (X : α → β → γ → δ → ℝ≥0∞) :
    (mean p fun a => mean q fun b => mean p' fun c => mean q' fun d => X a b c d) =
      mean p' fun c => mean q' fun d => mean p fun a => mean q fun b => X a b c d :=
  calc _ = mean p fun a => mean p' fun c => mean q fun b => mean q' fun d => X a b c d :=
        congrArg _ (funext fun _ => mean_comm _ _ _)
    _ = mean p' fun c => mean p fun a => mean q fun b => mean q' fun d => X a b c d := mean_comm _ _ _
    _ = mean p' fun c => mean p fun a => mean q' fun d => mean q fun b => X a b c d :=
        congrArg _ (funext fun _ => congrArg _ (funext fun _ => mean_comm _ _ _))
    _ = _ := congrArg _ (funext fun _ => mean_comm _ _ _)

/-- One coordinate of a uniform vector over the holders may be drawn anew. -/
theorem mean_unif_redraw_fin {N : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] (j : Fin N) (F : (Fin N → Γ) → ℝ≥0∞) :
    mean (unif (Fin N → Γ)) F = mean (unif Γ) fun u => mean (unif (Fin N → Γ)) fun p => F (update p j u) := by
  convert mean_unif_update j F

/-- Two fresh draws beside uniform vectors that are not read at `j` are those vectors' values at `j`. -/
theorem mean_read_at {N : ℕ} {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (j : Fin N)
    (Φ : (Fin N → A) → (Fin N → B) → A → B → ℝ≥0∞)
    (hΦ : ∀ gs gs' fr fr' g v, (∀ i ≠ j, gs' i = gs i ∧ fr' i = fr i) → Φ gs' fr' g v = Φ gs fr g v) :
    (mean (unif (Fin N → A)) fun gs => mean (unif (Fin N → B)) fun fr => mean (unif A) fun g => mean (unif B) fun v =>
      Φ gs fr g v) = mean (unif (Fin N → A)) fun gs => mean (unif (Fin N → B)) fun fr => Φ gs fr (gs j) (fr j) := by
  rw [mean_comm_pairs, mean_unif_redraw_fin j fun gs => mean (unif (Fin N → B)) fun fr => Φ gs fr (gs j) (fr j)]
  refine congrArg _ (funext fun g => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun gs => ?_)
  rw [mean_unif_redraw_fin j]
  refine congrArg _ (funext fun v => congrArg _ (funext fun fr => ?_))
  rw [update_self, update_self]
  exact (hΦ _ _ _ _ _ _ fun i hi => ⟨update_of_ne hi _ _, update_of_ne hi _ _⟩).symm

section Core
variable {H : Bytes → Out} {expandA : Rho → Mat} {L : LockField} {N : ℕ} {T : ℕ} {a : Rho × Mat} {s : Pair}
  {C : Finset (Fin N)} {K : Fin N → Fin L.ℓ → L.F} {key : Fin N → KeyShare L N} {n : ℕ} {r : SimNonce L N} {j : Fin N}
  {msg : Bytes} {e : Fin 308 → Fq} {psi : Vec 5 Fq} {psi' : Vec 6 Fq}

/-- A nonce's part after a signer takes round 3, as iterated means, with the seeds and the pads of round 3 drawn last. -/
theorem mean_nDraw_took3 (sent : Fin N → Third L N) (o : GNonce) (fin : Option (Closed L N))
    (tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq)) (G : NData L N → ℝ≥0∞) :
    mean (nDraw H L a s C K key n (r.took3 j psi psi' sent) o fin tbl) G =
      mean (hidLaw o) fun h => mean (fill (r.S \ C) (totalOf L a K r.d h - r.corrupt C)) fun share =>
        mean (pi (comp1Law L C r share)) fun c1 => mean (pi (comp2Law H L a s C key r share)) fun c2 =>
          mean (unif (Fin N → L.F)) fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr =>
            mean (pi (comp3Law H L a s C K key (r.took3 j psi psi' sent) share
              (seedAt H L a s C K n (r.took3 j psi psi' sent) fin tbl gs fr))) fun c3 =>
              G ⟨share, pads1Of L C r share c1, pads2Of H L a s C key r share c2,
                pads3Of H L a s C K key (r.took3 j psi psi' sent) share
                  (seedAt H L a s C K n (r.took3 j psi psi' sent) fin tbl gs fr) c3,
                seedAt H L a s C K n (r.took3 j psi psi' sent) fin tbl gs fr⟩ := by
  rw [mean_nDraw]
  exact congrArg _ (funext fun h => congrArg _ (funext fun share => mean_comm_pairs _ _ _ _ _))

/-- A nonce's part, as iterated means, with the seeds and the pads of round 3 drawn last. -/
theorem mean_nDraw_last3 (o : GNonce) (fin : Option (Closed L N)) (tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq))
    (G : NData L N → ℝ≥0∞) :
    mean (nDraw H L a s C K key n r o fin tbl) G =
      mean (hidLaw o) fun h => mean (fill (r.S \ C) (totalOf L a K r.d h - r.corrupt C)) fun share =>
        mean (pi (comp1Law L C r share)) fun c1 => mean (pi (comp2Law H L a s C key r share)) fun c2 =>
          mean (unif (Fin N → L.F)) fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr =>
            mean (pi (comp3Law H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr))) fun c3 =>
              G ⟨share, pads1Of L C r share c1, pads2Of H L a s C key r share c2,
                pads3Of H L a s C K key r share (seedAt H L a s C K n r fin tbl gs fr) c3,
                seedAt H L a s C K n r fin tbl gs fr⟩ := by
  rw [mean_nDraw]
  exact congrArg _ (funext fun h => congrArg _ (funext fun share => mean_comm_pairs _ _ _ _ _))

theorem dg3_took_ne {i : Fin N} (hi : i ≠ j) (sent : Fin N → Third L N) :
    dg3 H L a s (r.took3 j psi psi' sent) i = dg3 H L a s r i := by
  unfold dg3
  have : (r.took3 j psi psi' sent).v3 i = r.v3 i := update_of_ne hi _ _
  rw [this]; rfl

variable (hj : j ∈ r.S \ C) (hm : r.msg1 j = some msg) (he : r.e2 j = some e) (hv : r.v3 j = none)
  (hp : pass3 H L a s r msg e psi psi') {tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq)}
  {sd : (Fin N → L.F) → (Fin N → Fin 640 → Fq) → Fin N → L.F × (Fin 640 → Fq)}
  (hsd : ∀ gs fr, ∀ i ∈ r.S \ C, dg3 H L a s (r.took3 j psi psi' r.sent3) i ≠ none →
    seedAt H L a s C K n (r.took3 j psi psi' r.sent3) none tbl gs fr i = some (sd gs fr i))
include hj hm he hv hp hsd

/-- The seed and mask that signer `j` draws are those that the law of the state after the step draws for it. -/
theorem mean_send3 (share : Fin N → Share L N)
    (Ψ : Third L N → (Tail3 → Option (Fin N → Third L N)) → (Fin N → Option (L.F × (Fin 640 → Fq))) → ℝ≥0∞) :
    (mean (unif (Fin N → L.F)) fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr =>
      mean (pi (comp3Law H L a s C K key r share (seedAt H L a s C K n r none tbl gs fr))) fun c3 =>
        mean (unif L.F) fun g => mean (unif (Fin 640 → Fq)) fun v =>
          mean (padLaw (r.S \ C) (pads3Of H L a s C K key r share (seedAt H L a s C K n r none tbl gs fr) c3
            (msg, e, psi, psi'))) fun p =>
            Ψ (known3 L a s K key r share (chalAt H L a s r msg e) e psi psi'
                (g, (tbl ((n, msg, e, psi, psi'), j, g)).getD v) j + p j)
              (putAt (pads3Of H L a s C K key r share (seedAt H L a s C K n r none tbl gs fr) c3) (msg, e, psi, psi') p)
              (update (seedAt H L a s C K n r none tbl gs fr) j (some (g, (tbl ((n, msg, e, psi, psi'), j, g)).getD v)))) =
    mean (unif (Fin N → L.F)) fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr =>
      mean (pi (gComp (r.S \ C) (dg3 H L a s r) r.sent3 (kn3 H L a s K key r share (sd gs fr)))) fun c3 =>
        mean (padLaw (r.S \ C) (gPads (r.S \ C) (dg3 H L a s r) r.sent3 (kn3 H L a s K key r share (sd gs fr)) c3
          (msg, e, psi, psi'))) fun p =>
          Ψ (kn3 H L a s K key r share (sd gs fr) (msg, e, psi, psi') j + p j)
            (putAt (gPads (r.S \ C) (dg3 H L a s r) r.sent3 (kn3 H L a s K key r share (sd gs fr)) c3) (msg, e, psi, psi') p)
            (seedAt H L a s C K n (r.took3 j psi psi' r.sent3) none tbl gs fr) := by
  have hd : dg3 H L a s r j = none := dg3_of_v3 hv
  have hne : ∀ i, dg3 H L a s r i ≠ none → i ≠ j := fun i h e' => h (e' ▸ hd)
  have hoff : ∀ gs fr i, i ≠ j → seedAt H L a s C K n (r.took3 j psi psi' r.sent3) none tbl gs fr i =
      seedAt H L a s C K n r none tbl gs fr i := fun gs fr i hi =>
    seedAt_pending_congr rfl (dg3_took_ne hi _) fun _ => ⟨rfl, rfl⟩
  have hat : ∀ gs fr, seedAt H L a s C K n (r.took3 j psi psi' r.sent3) none tbl gs fr j =
      some (gs j, (tbl ((n, msg, e, psi, psi'), j, gs j)).getD (fr j)) := fun gs fr =>
    seedAt_pending (d := (msg, e, psi, psi')) hj (by rw [dg3_took hm he hp, update_self])
  refine Eq.trans (congrArg _ (funext fun gs => congrArg _ (funext fun fr =>
    (mean_comm _ _ _).trans (congrArg _ (funext fun g => mean_comm _ _ _))))) ?_
  refine (mean_read_at j _ fun gs gs' fr fr' g v h => ?_).trans (congrArg _ (funext fun gs => congrArg _ (funext fun fr => ?_)))
  · have e' : seedAt H L a s C K n r none tbl gs' fr' = seedAt H L a s C K n r none tbl gs fr :=
      funext fun i => seedAt_pending_congr rfl rfl fun hi => h i (hne i hi)
    simp only [e']
  · have hs : ∀ i ∈ r.S \ C, dg3 H L a s r i ≠ none → seedAt H L a s C K n r none tbl gs fr i = some (sd gs fr i) :=
      fun i hi h => (hoff gs fr i (hne i h)).symm.trans (hsd gs fr i hi (by rwa [dg3_took_ne (hne i h)]))
    have hsj : sd gs fr j = (gs j, (tbl ((n, msg, e, psi, psi'), j, gs j)).getD (fr j)) :=
      Option.some.inj ((hsd gs fr j hj (by rw [dg3_took hm he hp, update_self]; simp)).symm.trans (hat gs fr))
    have hup : update (seedAt H L a s C K n r none tbl gs fr) j
        (some (gs j, (tbl ((n, msg, e, psi, psi'), j, gs j)).getD (fr j))) =
        seedAt H L a s C K n (r.took3 j psi psi' r.sent3) none tbl gs fr := by
      funext i
      by_cases hi : i = j
      · subst hi; rw [update_self, hat]
      · rw [update_of_ne hi, hoff gs fr i hi]
    simp only [comp3Law_eq hs, pads3Of_eq hs, hup, kn3, hsj]

/-- The honest holders' round 3 of a signer that passes the test, from nonce `n`'s part. -/
theorem mean_real3_local {u : MidSt L N} (hr : u.1.1.nonces[n]? = some r) (htbl : u.1.1.table = tbl)
    (hf : finOf L u n = none) {xs ys : List (NData L N)} (hx : xs.length = n) (F : Option (Third L N) × State L N → ℝ≥0∞) :
    mean (kf H L a s C K key u (r, n)) (fun b =>
      mean (realHost H expandA L T a s C K key (.inr (.round3 n j psi psi')) (assemble L u (xs ++ b :: ys))) F) =
    mean (hidLaw (gAt L u n)) fun h => mean (fill (r.S \ C) (totalOf L a K r.d h - r.corrupt C)) fun share =>
      mean (pi (comp1Law L C r share)) fun c1 => mean (pi (comp2Law H L a s C key r share)) fun c2 =>
        mean (unif (Fin N → L.F)) fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr =>
          mean (pi (gComp (r.S \ C) (dg3 H L a s r) r.sent3 (kn3 H L a s K key r share (sd gs fr)))) fun c3 =>
            mean (padLaw (r.S \ C) (gPads (r.S \ C) (dg3 H L a s r) r.sent3 (kn3 H L a s K key r share (sd gs fr)) c3
              (msg, e, psi, psi'))) fun p =>
              F (some (kn3 H L a s K key r share (sd gs fr) (msg, e, psi, psi') j + p j),
                assemble L (u.took3 n r j psi psi') (xs ++ ⟨share, pads1Of L C r share c1, pads2Of H L a s C key r share c2,
                  putAt (gPads (r.S \ C) (dg3 H L a s r) r.sent3 (kn3 H L a s K key r share (sd gs fr)) c3)
                    (msg, e, psi, psi') p,
                  seedAt H L a s C K n (r.took3 j psi psi' r.sent3) none tbl gs fr⟩ :: ys)) := by
  subst htbl
  unfold kf
  dsimp only
  rw [hf, mean_nDraw_last3]
  refine congrArg _ (funext fun h => congrArg _ (funext fun share => congrArg _ (funext fun c1 =>
    congrArg _ (funext fun c2 => ?_))))
  refine Eq.trans ?_ (mean_send3 hj hm he hv hp hsd share fun out p3 sds => F (some out,
    assemble L (u.took3 n r j psi psi') (xs ++ ⟨share, pads1Of L C r share c1, pads2Of H L a s C key r share c2, p3, sds⟩ :: ys)))
  refine congrArg _ (funext fun gs => congrArg _ (funext fun fr => congrArg _ (funext fun c3 => ?_)))
  rw [mean_real3 H expandA L T a s C K key psi psi' (assemble_nonce L hr hx _) hm he hv hp]
  refine congrArg _ (funext fun g => congrArg _ (funext fun v => ?_))
  rw [assemble_pads3 L hx, assemble_table L hr hx _ rfl, seedEntry_of_v3 hv, Option.none_or]
  exact congrArg _ (funext fun p => congrArg F (Prod.ext rfl (assemble_send3 hr hx _ hm he hv g v p).symm))
end Core

/-! ## The state after the step -/

section After
variable {H : Bytes → Out} {expandA : Rho → Mat} {L : LockField} {N : ℕ} {T : ℕ} {a : Rho × Mat} {s : Pair}
  {C : Finset (Fin N)} {K : Fin N → Fin L.ℓ → L.F} {key : Fin N → KeyShare L N} {n : ℕ} {r : SimNonce L N} {j : Fin N}
  {msg : Bytes} {e : Fin 308 → Fq} {psi : Vec 5 Fq} {psi' : Vec 6 Fq} {u : MidSt L N}

/-- A pair of draws may follow a third draw that does not read them. -/
theorem mean_comm_pair {α β γ : Type} (p : PMF α) (q : PMF β) (p' : PMF γ) (X : α → β → γ → ℝ≥0∞) :
    (mean p fun a => mean q fun b => mean p' fun c => X a b c) = mean p' fun c => mean p fun a => mean q fun b => X a b c :=
  (congrArg _ (funext fun _ => mean_comm _ _ _)).trans (mean_comm _ _ _)

/-- Three uniform draws of which the last is read, in the form of means. -/
theorem mean_unif_third {A B D : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype D] [Nonempty D]
    (G : D → ℝ≥0∞) : mean (unif (A × B × D)) (fun z => G z.2.2) = mean (unif D) G := by
  simp only [mean_unif_prod, mean_const]

theorem seedAt_pending_some {tbl : D3 × Fin N × L.F → Option (Fin 640 → Fq)} (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq) :
    ∀ i ∈ r.S \ C, dg3 H L a s r i ≠ none →
      seedAt H L a s C K n r none tbl gs fr i = some ((seedAt H L a s C K n r none tbl gs fr i).getD (0, 0)) := by
  intro i hi hd
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hd
  rw [seedAt_pending hi hd, Option.getD_some]

theorem finOf_eq_none (h : ∀ f ∈ u.2, f.d3.1 ≠ n) : finOf L u n = none :=
  List.find?_eq_none.2 fun f hf => by simpa using h f hf

theorem finOf_concat {u' : MidSt L N} {f : Closed L N} (h : u'.2 = u.2 ++ [f]) (m : ℕ) :
    finOf L u' m = (finOf L u m).or (if f.d3.1 = m then some f else none) := by
  unfold finOf
  rw [h, List.find?_append]
  congr 1
  by_cases e : f.d3.1 = m <;> simp [e]

/-- The shared step from its form at one nonce, for a step of the middle host that draws and then computes. -/
theorem stepOK_of_draws (x : (W H expandA).Q ⊕ Ask L N) (hr : u.1.1.nonces[n]? = some r) {Z : Type} (μ : PMF Z)
    (nxt : Z → Two (W H expandA).R Ask.Reply x × MidSt L N) (r' : Z → SimNonce L N)
    (hmid : midHostK H expandA L T a s C K key x u = μ.map nxt)
    (hR : ∀ z, (nxt z).2.1.1.nonces = u.1.1.nonces.set n (r' z) ∧ (∀ m ≠ n, gAt L (nxt z).2 m = gAt L u m) ∧
      (∀ m ≠ n, finOf L (nxt z).2 m = finOf L u m) ∧ ∀ k, k.1.1 ≠ n → (nxt z).2.1.1.table k = u.1.1.table k)
    (hloc : ∀ xs ys : List (NData L N), xs.length = n → ∀ F : Two (W H expandA).R Ask.Reply x × State L N → ℝ≥0∞,
      mean (kf H L a s C K key u (r, n)) (fun b => mean (realHost H expandA L T a s C K key x (assemble L u (xs ++ b :: ys))) F) =
      mean μ fun z => mean (kf H L a s C K key (nxt z).2 (r' z, n)) fun b => F ((nxt z).1, assemble L (nxt z).2 (xs ++ b :: ys))) :
    StepOK H expandA L T a s C K key x u := by
  have hz : ∀ z, ((nxt z).2.1.1.nonces[n]?).getD r = r' z := fun z => by rw [(hR z).1, getElem?_set_at hr]; rfl
  refine stepOK_of_local H expandA L T a s C K key x hr (fun ρ => (ρ.2.1.1.nonces[n]?).getD r) (fun ρ hρ => ?_)
    fun xs ys hx F => ?_
  · rw [hmid, PMF.mem_support_map_iff] at hρ
    obtain ⟨z, -, rfl⟩ := hρ
    rw [hz]; exact hR z
  · rw [hloc xs ys hx F, hmid, mean_map]
    simp only [hz]

/-- The law of nonce `n`'s part after signer `j` has sent round 3. -/
theorem mean_kf_after3 {u' : MidSt L N} (hr : u.1.1.nonces[n]? = some r) {sent : Fin N → Third L N}
    (hn : u'.1.1.nonces = u.1.1.nonces.set n (r.took3 j psi psi' sent)) (hg : gAt L u' n = gAt L u n)
    (hm : r.msg1 j = some msg) (he : r.e2 j = some e) (hp : pass3 H L a s r msg e psi psi')
    {sds : (Fin N → L.F) → (Fin N → Fin 640 → Fq) → Fin N → Option (L.F × (Fin 640 → Fq))}
    {sd : (Fin N → L.F) → (Fin N → Fin 640 → Fq) → Fin N → L.F × (Fin 640 → Fq)}
    (hsds : ∀ gs fr, seedAt H L a s C K n (r.took3 j psi psi' sent) (finOf L u' n) u'.1.1.table gs fr = sds gs fr)
    (hs : ∀ gs fr, ∀ i ∈ r.S \ C, dg3 H L a s (r.took3 j psi psi' sent) i ≠ none → sds gs fr i = some (sd gs fr i))
    (hT : ∀ gs fr (b : NData L N), b.seed = sds gs fr → ∀ k,
      (k.1.1 = n → seedEntry L n (r.took3 j psi psi' r.sent3) b k = none) → u'.1.1.table k = u.1.1.table k)
    {xs ys : List (NData L N)} (hx : xs.length = n) (G : State L N → ℝ≥0∞) :
    mean (kf H L a s C K key u' (r.took3 j psi psi' sent, n)) (fun b => G (assemble L u' (xs ++ b :: ys))) =
    mean (hidLaw (gAt L u n)) fun h => mean (fill (r.S \ C) (totalOf L a K r.d h - r.corrupt C)) fun share =>
      mean (pi (comp1Law L C r share)) fun c1 => mean (pi (comp2Law H L a s C key r share)) fun c2 =>
        mean (unif (Fin N → L.F)) fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr =>
          mean (pi (gComp (r.S \ C) (update (dg3 H L a s r) j (some (msg, e, psi, psi'))) sent
            (kn3 H L a s K key r share (sd gs fr)))) fun c3 =>
            G (assemble L (u.took3 n r j psi psi') (xs ++ ⟨share, pads1Of L C r share c1, pads2Of H L a s C key r share c2,
              gPads (r.S \ C) (update (dg3 H L a s r) j (some (msg, e, psi, psi'))) sent
                (kn3 H L a s K key r share (sd gs fr)) c3, sds gs fr⟩ :: ys)) := by
  unfold kf
  dsimp only
  rw [hg, mean_nDraw_took3]
  refine congrArg _ (funext fun h => congrArg _ (funext fun share => congrArg _ (funext fun c1 =>
    congrArg _ (funext fun c2 => congrArg _ (funext fun gs => congrArg _ (funext fun fr => ?_))))))
  rw [hsds, comp3Law_eq (r := r.took3 j psi psi' sent) (hs gs fr)]
  simp only [pads3Of_eq (r := r.took3 j psi psi' sent) (hs gs fr), dg3_took hm he hp]
  exact congrArg _ (funext fun c3 => congrArg G (assemble_after3 hr hx hn _ (hT gs fr _ rfl)))

variable (hu : MidInv H L T a s C key u) (hr : u.1.1.nonces[n]? = some r) (hm : r.msg1 j = some msg)
  (he : r.e2 j = some e) (hv : r.v3 j = none)
include hr hm he hv

theorem midHostK_round3 : midHostK H expandA L T a s C K key (.inr (.round3 n j psi psi')) u =
    (unif (Draws3 L N)).map fun z => step3 H L a s C K key (shutG L (some K) u.1.1.table z) n j psi psi' u z r msg e := by
  refine (law_midRound3 H expandA L a s C K key (some K) n j psi psi' u).trans (congrArg (fun f => PMF.map f _) ?_)
  funext z
  unfold finish3 finish3With
  simp only [hr, hm, he, if_pos hv]

include hu
/-- Round 3 on replies whose test fails. -/
theorem stepOK_round3_fail (hp : ¬ pass3 H L a s r msg e psi psi') :
    StepOK H expandA L T a s C K key (.inr (.round3 n j psi psi')) u := by
  obtain ⟨o, -, hi⟩ := hu.nonce hr
  have hf : finOf L u n = none := finOf_eq_none (hi.no_fin (hi.honest hm) hv)
  refine stepOK_of_draws _ hr (unif (Draws3 L N)) (fun _ => (none, u.took3 n r j psi psi')) (fun _ => r.took3 j psi psi' r.sent3)
    ((midHostK_round3 hr hm he hv).trans (congrArg (fun f => PMF.map f _) (funext fun z => if_neg hp)))
    (fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) fun xs ys hx F => ?_
  rw [mean_const]
  unfold kf
  dsimp only
  rw [show finOf L (u.took3 n r j psi psi') n = none from hf, hf, mean_nDraw_last3, mean_nDraw_took3]
  refine congrArg _ (funext fun h => congrArg _ (funext fun share => congrArg _ (funext fun c1 =>
    congrArg _ (funext fun c2 => congrArg _ (funext fun gs => congrArg _ (funext fun fr => ?_))))))
  have hd := dg3_took_fail (H := H) (a := a) (s := s) hm he hv hp r.sent3
  have hs : seedAt H L a s C K n (r.took3 j psi psi' r.sent3) none (u.took3 n r j psi psi').1.1.table gs fr =
      seedAt H L a s C K n r none u.1.1.table gs fr :=
    funext fun i => seedAt_pending_congr rfl (congrFun hd i) fun _ => ⟨rfl, rfl⟩
  have h1 := seedAt_pending_some (H := H) (a := a) (s := s) (C := C) (K := K) (n := n) (r := r) (tbl := u.1.1.table) gs fr
  have h2 : ∀ i ∈ (r.took3 j psi psi' r.sent3).S \ C, dg3 H L a s (r.took3 j psi psi' r.sent3) i ≠ none → _ :=
    fun i hi' h' => h1 i hi' (hd ▸ h')
  rw [hs, comp3Law_eq h1, comp3Law_eq h2]
  simp only [pads3Of_eq h1, pads3Of_eq h2, hd]
  refine congrArg _ (funext fun c3 => ?_)
  rw [real3_fail H expandA L T a s C K key psi psi' (assemble_nonce L hr hx _) hm he hv hp, mean_pure]
  have hb : seedAt H L a s C K n r none u.1.1.table gs fr j = none := seedAt_of_none (Or.inr (dg3_of_v3 hv))
  exact congrArg F (Prod.ext rfl (assemble_fail3 hr hx hv hb).symm)

/-- A message of round 3 that does not close its digest. -/
theorem stepOK_round3_open (hp : pass3 H L a s r msg e psi psi')
    (hc : ¬ ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg ∧ r.e2 i = some e ∧
      update r.v3 j (some (psi, psi')) i = some (psi, psi')) :
    StepOK H expandA L T a s C K key (.inr (.round3 n j psi psi')) u := by
  obtain ⟨o, -, hi⟩ := hu.nonce hr
  have hj := hi.honest hm
  have hf : finOf L u n = none := finOf_eq_none (hi.no_fin hj hv)
  let nx (out : Third L N) : MidSt L N :=
    ((⟨u.1.1.nonces.set n (r.took3 j psi psi' (update r.sent3 j out)), u.1.1.table⟩, u.1.2), u.2)
  refine stepOK_of_draws _ hr (unif (Draws3 L N)) (fun z => (some z.2.2, nx z.2.2))
    (fun z => r.took3 j psi psi' (update r.sent3 j z.2.2))
    ((midHostK_round3 hr hm he hv).trans (congrArg (fun f => PMF.map f _) (funext fun z => ?_)))
    (fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩) fun xs ys hx F => ?_
  · refine (if_pos hp).trans ?_
    unfold send3
    rw [if_neg hc]
    exact Prod.ext rfl (Prod.ext rfl (List.append_nil _))
  have hsd := fun gs fr => seedAt_pending_some (H := H) (a := a) (s := s) (C := C) (K := K) (n := n)
    (r := r.took3 j psi psi' r.sent3) (tbl := u.1.1.table) gs fr
  have hc' : ¬ ∀ i ∈ (r.S \ C).erase j, dg3 H L a s r i = some (msg, e, psi, psi') := fun h => hc fun i hi' => by
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := dg3_eq_some.1 (h i hi')
    exact ⟨h1, h2, by rw [update_of_ne (ne_of_mem_erase hi')]; exact h3⟩
  have hR := fun out => mean_kf_after3 (K := K) (key := key) (u' := nx out) (sent := update r.sent3 j out) hr rfl rfl hm he hp
    (sds := fun gs fr => seedAt H L a s C K n (r.took3 j psi psi' r.sent3) none u.1.1.table gs fr)
    (fun gs fr => by rw [show finOf L (nx out) n = none from hf]; rfl) hsd (fun _ _ _ _ _ _ => rfl) (ys := ys) hx
    fun st => F (some out, st)
  rw [mean_real3_local hj hm he hv hp hsd hr rfl hf hx F]
  refine Eq.trans ?_ ((mean_unif_third _).trans (congrArg _ (funext hR))).symm
  simp only [mean_comm (unif (Third L N))]
  refine congrArg _ (funext fun h => congrArg _ (funext fun share => congrArg _ (funext fun c1 =>
    congrArg _ (funext fun c2 => congrArg _ (funext fun gs => congrArg _ (funext fun fr => ?_))))))
  exact mean_send_open hj (dg3_of_v3 hv) (msg, e, psi, psi') hc' fun out pads => F (some out,
    assemble L (u.took3 n r j psi psi') (xs ++ ⟨share, pads1Of L C r share c1, pads2Of H L a s C key r share c2, pads,
      seedAt H L a s C K n (r.took3 j psi psi' r.sent3) none u.1.1.table gs fr⟩ :: ys))

/-- The message that closes round 3. -/
theorem stepOK_round3_close (hk : KeysFit L T a s K key) (hp : pass3 H L a s r msg e psi psi')
    (hc : ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg ∧ r.e2 i = some e ∧
      update r.v3 j (some (psi, psi')) i = some (psi, psi')) :
    StepOK H expandA L T a s C K key (.inr (.round3 n j psi psi')) u := by
  obtain ⟨o, ho, hi⟩ := hu.nonce hr
  have hj := hi.honest hm
  have hf : finOf L u n = none := finOf_eq_none (hi.no_fin hj hv)
  have hall : ∀ i ∈ r.S \ C, r.msg1 i = some msg ∧ r.e2 i = some e ∧ update r.v3 j (some (psi, psi')) i = some (psi, psi') :=
    fun i hi' => by
      by_cases e' : i = j
      · subst e'; exact ⟨hm, he, update_self ..⟩
      · exact hc i (mem_erase.2 ⟨e', hi'⟩)
  have hdg : ∀ sent, ∀ i ∈ r.S \ C, dg3 H L a s (r.took3 j psi psi' sent) i = some (msg, e, psi, psi') :=
    fun sent i hi' => dg3_eq_some.2 ⟨hall i hi', hp⟩
  obtain ⟨h, off, hh, hz⟩ := close3_eq (j := j) hk hi ho (fun i hi' => ⟨(hall i hi').1, (hall i hi').2.1⟩) hp
    (update r.v3 j (some (psi, psi')))
  generalize hres : (fun z : Draws3 L N => close3 L a s C K key (shutG L (some K) u.1.1.table z) n j psi psi' u z
    { r with v3 := update r.v3 j (some (psi, psi')) } msg e (chalAt H L a s r msg e)) = res
  have hres' := fun z => congrFun hres z
  simp only [hres'] at hz
  choose hout htab f hf1 hf2 hf3 using hz
  let nx (z : Draws3 L N) : MidSt L N :=
    ((⟨u.1.1.nonces.set n (r.took3 j psi psi' (update r.sent3 j (res z).1)), (res z).2.1⟩, u.1.2), u.2 ++ [f z])
  have hfn : ∀ z, (f z).d3.1 = n := fun z => by rw [hf2]
  refine stepOK_of_draws _ hr (unif (Draws3 L N)) (fun z => (some (res z).1, nx z))
    (fun z => r.took3 j psi psi' (update r.sent3 j (res z).1))
    ((midHostK_round3 hr hm he hv).trans (congrArg (fun f => PMF.map f _) (funext fun z => ?_)))
    (fun z => ⟨rfl, fun _ _ => rfl, fun m hm' => ?_, fun k hk' => htab z k fun h' => hk' (by rw [h'.1])⟩) fun xs ys hx F => ?_
  · refine (if_pos hp).trans ?_
    unfold send3
    rw [if_pos hc]
    have e' := hres' z
    have e'' : (res z).2.2.toList = [f z] := by rw [hf1]; rfl
    simp only [nx, ← e'', ← e']
    rfl
  · rw [finOf_concat (u := u) (u' := nx z) rfl, if_neg (by rw [hfn]; exact hm'.symm), Option.or_none]
  have hsd : ∀ gs fr, ∀ i ∈ r.S \ C, dg3 H L a s (r.took3 j psi psi' r.sent3) i ≠ none →
      seedAt H L a s C K n (r.took3 j psi psi' r.sent3) none u.1.1.table gs fr i =
        some (seedsAt u.1.1.table (n, msg, e, psi, psi') gs fr i) :=
    fun gs fr i hi' _ => seedAt_pending (r := r.took3 j psi psi' _) hi' (hdg _ i hi')
  have hc' : ∀ i ∈ (r.S \ C).erase j, dg3 H L a s r i = some (msg, e, psi, psi') := fun i hi' =>
    (dg3_took_ne (ne_of_mem_erase hi') r.sent3).symm.trans (hdg _ i (mem_of_mem_erase hi'))
  have hR := fun z => mean_kf_after3 (K := K) (key := key) (u' := nx z) (sent := update r.sent3 j (res z).1) hr rfl rfl hm he hp
    (sds := fun _ _ => seedAt H L a s C K n (r.took3 j psi psi' r.sent3) none u.1.1.table (z.1 + off) z.2.1)
    (sd := fun _ _ => seedsAt u.1.1.table (n, msg, e, psi, psi') (z.1 + off) z.2.1)
    (fun gs fr => by
      rw [finOf_concat (u := u) (u' := nx z) rfl, hf, if_pos (hfn z), Option.none_or]
      funext i
      by_cases hi' : i ∈ r.S \ C
      · rw [seedAt_closed (r := r.took3 j psi psi' _) hi' (hdg _ i hi') (hf2 z), hf3 z i hi',
          seedAt_pending (r := r.took3 j psi psi' _) hi' (hdg _ i hi')]
      · rw [seedAt_of_none (r := r.took3 j psi psi' _) (Or.inl hi'), seedAt_of_none (r := r.took3 j psi psi' _) (Or.inl hi')])
    (fun _ _ i hi' _ => hsd _ _ i hi' (by rw [hdg _ i hi']; simp))
    (fun _ _ b hb k hk' => htab z k fun h' => by
      have h1 := hall _ h'.2.1
      have h2 : b.seed k.2.1 = some (seedsAt u.1.1.table (n, msg, e, psi, psi') (z.1 + off) z.2.1 k.2.1) := by
        rw [hb]; exact seedAt_pending (r := r.took3 j psi psi' _) h'.2.1 (hdg _ _ h'.2.1)
      have h3 := seedEntry_pos (r := r.took3 j psi psi' r.sent3) (n := n) (d := (msg, e, psi, psi')) h1.1 h1.2.1 h1.2.2 h2
        ⟨h'.1, h'.2.2⟩
      rw [hk' (by rw [h'.1])] at h3
      cases h3)
    (ys := ys) hx fun st => F (some (res z).1, st)
  have hh' : hidLaw (gAt L u n) = PMF.pure h := by simp only [hidLaw, gAt, ho, Option.getD_some, hh]
  let out (share : Fin N → Share L N) (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq) : Third L N :=
    ∑ i ∈ r.S \ C, kn3 H L a s K key r share (seedsAt u.1.1.table (n, msg, e, psi, psi') gs fr) (msg, e, psi, psi') i -
      ∑ i ∈ (r.S \ C).erase j, r.sent3 i
  let Y (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq) (share : Fin N → Share L N) (c1 : Fin N → Fin N → Fin 308 → Fq)
      (c2 : Fin N → Fin N → Vec 5 Fq × Vec 6 Fq) : ℝ≥0∞ :=
    mean (pi (gComp (r.S \ C) (update (dg3 H L a s r) j (some (msg, e, psi, psi'))) (update r.sent3 j (out share gs fr))
      (kn3 H L a s K key r share (seedsAt u.1.1.table (n, msg, e, psi, psi') gs fr)))) fun c3 =>
      F (some (out share gs fr), assemble L (u.took3 n r j psi psi') (xs ++ ⟨share, pads1Of L C r share c1,
        pads2Of H L a s C key r share c2, gPads (r.S \ C) (update (dg3 H L a s r) j (some (msg, e, psi, psi')))
          (update r.sent3 j (out share gs fr)) (kn3 H L a s K key r share (seedsAt u.1.1.table (n, msg, e, psi, psi') gs fr)) c3,
        seedAt H L a s C K n (r.took3 j psi psi' r.sent3) none u.1.1.table gs fr⟩ :: ys))
  let Z (gs : Fin N → L.F) (fr : Fin N → Fin 640 → Fq) : ℝ≥0∞ :=
    mean (fill (r.S \ C) (totalOf L a K r.d h - r.corrupt C)) fun share =>
      mean (pi (comp1Law L C r share)) fun c1 => mean (pi (comp2Law H L a s C key r share)) fun c2 => Y gs fr share c1 c2
  calc _ = mean (fill (r.S \ C) (totalOf L a K r.d h - r.corrupt C)) fun share =>
        mean (pi (comp1Law L C r share)) fun c1 => mean (pi (comp2Law H L a s C key r share)) fun c2 =>
          mean (unif (Fin N → L.F)) fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr => Y gs fr share c1 c2 := by
        rw [mean_real3_local hj hm he hv hp hsd hr rfl hf hx F, hh', mean_pure]
        refine congrArg _ (funext fun share => congrArg _ (funext fun c1 =>
          congrArg _ (funext fun c2 => congrArg _ (funext fun gs => congrArg _ (funext fun fr => ?_)))))
        exact mean_send_close hj (dg3_of_v3 hv) (msg, e, psi, psi') hc' fun out pads => F (some out,
          assemble L (u.took3 n r j psi psi') (xs ++ ⟨share, pads1Of L C r share c1, pads2Of H L a s C key r share c2, pads,
            seedAt H L a s C K n (r.took3 j psi psi' r.sent3) none u.1.1.table gs fr⟩ :: ys))
    _ = mean (unif (Fin N → L.F)) fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr => Z gs fr :=
        ((mean_comm_pair _ _ _ _).trans (congrArg _ (funext fun _ => mean_comm_pairs _ _ _ _ _))).symm
    _ = mean (unif (Fin N → L.F)) fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr => Z (gs + off) fr :=
        (mean_unif_add off fun gs => mean (unif (Fin N → Fin 640 → Fq)) fun fr => Z gs fr).symm
    _ = mean (unif (Draws3 L N)) fun z => Z (z.1 + off) z.2.1 := by simp only [mean_unif_prod, mean_const]
    _ = _ := by
        refine congrArg _ (funext fun z => ?_)
        refine Eq.trans ?_ (hR z).symm
        rw [hh', mean_pure]
        refine mean_congr _ fun share hsh => ?_
        rw [hout z share (fill_sum hi.nonempty hsh)]
        simp only [mean_const]
        rfl
end After

/-- **The shared step on round 3.** -/
theorem stepOK_round3 {H : Bytes → Out} {expandA : Rho → Mat} {L : LockField} {N : ℕ} {T : ℕ} {a : Rho × Mat} {s : Pair}
    {C : Finset (Fin N)} {K : Fin N → Fin L.ℓ → L.F} {key : Fin N → KeyShare L N} (hk : KeysFit L T a s K key)
    {u : MidSt L N} (hu : MidInv H L T a s C key u) (n : ℕ) (j : Fin N) (psi : Vec 5 Fq) (psi' : Vec 6 Fq) :
    StepOK H expandA L T a s C K key (.inr (.round3 n j psi psi')) u := by
  have hmid : (∀ z, finish3 H L a s C K key (some K) n j psi psi' u z = (none, u)) →
      midHostK H expandA L T a s C K key (.inr (.round3 n j psi psi')) u = PMF.pure (none, u) := fun h =>
    (law_midRound3 H expandA L a s C K key (some K) n j psi psi' u).trans (by rw [funext h, map_unif_const])
  rcases hr : u.1.1.nonces[n]? with _ | r
  · refine stepOK_of_refused H expandA L T a s C K key _ none (hmid fun z => by simp only [finish3, finish3With, hr])
      fun ds _ => real3_none H expandA L T a s C K key psi psi' ?_ j
    simp only [assemble, List.getElem?_zipWith, hr]
  by_cases hg : r.msg1 j ≠ none ∧ r.e2 j ≠ none ∧ r.v3 j = none
  · obtain ⟨msg, hm⟩ := Option.ne_none_iff_exists'.1 hg.1
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hg.2.1
    by_cases hp : pass3 H L a s r msg e psi psi'
    · by_cases hc : ∀ i ∈ (r.S \ C).erase j, r.msg1 i = some msg ∧ r.e2 i = some e ∧
          update r.v3 j (some (psi, psi')) i = some (psi, psi')
      · exact stepOK_round3_close hu hr hm he hg.2.2 hk hp hc
      · exact stepOK_round3_open hu hr hm he hg.2.2 hp hc
    · exact stepOK_round3_fail hu hr hm he hg.2.2 hp
  · refine stepOK_of_refused H expandA L T a s C K key _ none (hmid fun z => ?_) fun ds hds => ?_
    · simp only [finish3, finish3With, hr]
      split
      · rename_i hm he
        exact if_neg fun hv => hg ⟨by simp [hm], by simp [he], hv⟩
      · rfl
    · have hn : n < ds.length := hds ▸ (List.getElem?_eq_some_iff.1 hr).1
      refine real3_refused H expandA L T a s C K key psi psi' (rr := ⟨r.d, r.S, ds[n].share, r.msg1, r.e2, r.v3⟩) ?_ hg
      simp only [assemble, List.getElem?_zipWith, hr, List.getElem?_eq_getElem hn]

end GyreHelped.Layer
