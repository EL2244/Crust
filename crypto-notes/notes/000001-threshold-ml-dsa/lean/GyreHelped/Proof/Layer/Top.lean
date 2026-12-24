import GyreHelped.Proof.Layer.KStep
import GyreHelped.Proof.Layer.KHand
import GyreHelped.Proof.Layer.Abs
import GyreHelped.Proof.Layer.Potential
import GyreHelped.Proof.Layer.UntilBad
import GyreHelped.Proof.Layer.Kernel
/-! # The reduction of the signing layer, put together

The honest holders' run is the middle host's run with keys, read through `kappa` (the shared step at every ask). The middle
host with keys wins at most as often as without keys, plus the chance that a call of `G` reaches the seed of an honest holder
behind a shut lock, which is at most `Q/|F|` on average over the honest keys. Without keys the middle host is the reduction's
simulator above the online game. The corrupt holders' key shares are uniform, as the reduction draws them. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open scoped BigOperators ENNReal

section Run
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

theorem kappa_empty : kappa H L a s C K key (MidSt.empty L) = PMF.pure State.empty := by
  rw [kappa_eq]
  simp only [MidSt.empty]
  rw [show ([] : List (SimNonce L N)).zipIdx = [] from rfl, mapM_nil', PMF.pure_map]
  congr 1

/-- **The honest holders' run is the middle host's run with keys, read through `kappa`.** -/
theorem real_run_eq (hC : #C < T)
    (hstep : ∀ x u, MidInv H L T a s C key u → StepOK H expandA L T a s C K key x u) {α : Type}
    (p : Prog ((W H expandA).Q ⊕ Ask L N) (Two (W H expandA).R Ask.Reply) α) :
    lawWith (realHost H expandA L T a s C K key) p State.empty =
      (lawWith (midHostK H expandA L T a s C K key) p (MidSt.empty L)).bind fun r =>
        (kappa H L a s C K key r.2).map (r.1, ·) := by
  have e := lawWith_kernel (kappa H L a s C K key) (MidInv H L T a s C key)
    (fun x t ht => midInv_step (H := H) (expandA := expandA) (K := K) hC (some K) x t ht)
    (fun x t ht => hstep x t ht) p midInv_empty
  rw [kappa_empty, PMF.pure_bind] at e
  exact e

/-- In a state that `kappa` gives, a message is signed exactly when the online game logged it. -/
theorem signed_iff (u : MidSt L N) (hu : MidInv H L T a s C key u) (st : State L N)
    (hst : st ∈ (kappa H L a s C K key u).support) (m : Bytes) : st.Signed C m ↔ m ∈ u.1.2.log := by
  rw [kappa_eq, PMF.mem_support_map_iff] at hst
  obtain ⟨ds, hds, rfl⟩ := hst
  have hlen : ds.length = u.1.1.nonces.length := by rw [mem_mapM_length _ _ ds hds, List.length_zipIdx]
  rw [hu.mem_log_iff]
  simp only [State.Signed, assemble, Closed1]
  constructor
  · rintro ⟨nr, hnr, hall⟩
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hnr
    rw [List.getElem_zipWith] at e
    refine ⟨u.1.1.nonces[i]'(by simp at hi; omega), List.getElem_mem _, fun j hj => ?_⟩
    rw [← e] at hall
    exact hall j hj
  · rintro ⟨r, hr, hall⟩
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hr
    refine ⟨_, List.getElem_mem (l := List.zipWith _ u.1.1.nonces ds) (n := i) (by simp; omega), ?_⟩
    rw [List.getElem_zipWith]
    simpa [e] using hall

end Run

section Congr
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (held : Fin N → KeyShare L N)

/-- The closing message of round 3 reads the keys of corrupt holders alone. -/
theorem close3_congrK {K K' : Fin N → Fin L.ℓ → L.F} (hK : ∀ i ∈ C, K i = K' i) (g : ShutG L N) (n : ℕ) (j : Fin N)
    (psi : Vec 5 Fq) (psi' : Vec 6 Fq) (u : MidSt L N) (z : Draws3 L N) (r : SimNonce L N) (msg : Bytes)
    (e : Fin 308 → Fq) (c : Fin 256 → ℤ) :
    close3 L a s C K held g n j psi psi' u z r msg e c = close3 L a s C K' held g n j psi psi' u z r msg e c := by
  have hf : ∀ (V : Fin L.ℓ → L.F) (lc w : Fin N → L.F),
      (fun i => if i ∈ r.S then (if i ∈ C then dot L (K i) V - lc i else w i) else 0) =
      (fun i => if i ∈ r.S then (if i ∈ C then dot L (K' i) V - lc i else w i) else 0) := by
    intro V lc w; funext i
    by_cases hi : i ∈ C
    · simp [hi, hK i hi]
    · simp [hi]
  unfold close3
  dsimp only
  split
  · rw [hf]
  · rw [hf]

/-- **The middle host reads the keys of corrupt holders alone**, apart from its mode. -/
theorem midParties_congrK {K K' : Fin N → Fin L.ℓ → L.F} (hK : ∀ i ∈ C, K i = K' i)
    (mode : Option (Fin N → Fin L.ℓ → L.F)) :
    midParties H expandA L T a s C K held mode = midParties H expandA L T a s C K' held mode := by
  funext x u
  rcases x with y | x
  · exact y.elim
  cases x with
  | round3 n j psi psi' =>
    have e : finish3 H L a s C K held mode n j psi psi' u = finish3 H L a s C K' held mode n j psi psi' u := by
      funext z
      unfold finish3 finish3With step3 send3
      simp only [close3_congrK L a s C held hK (K := K) (K' := K')]
    simp only [midParties, midRound3, e]
  | _ => rfl

/-- The simulator reads the key shares of corrupt holders alone. -/
theorem simulator_congrHeld (pk : (Rho × Mat) × Vec 6 Fq) (K : Fin N → Fin L.ℓ → L.F) {held held' : Fin N → KeyShare L N}
    (hh : ∀ i ∈ C, held i = held' i) :
    simulator H expandA L T pk C K held = simulator H expandA L T pk C K held' := by
  have e1 : ∀ (S : Finset (Fin N)) (c : Fin 256 → ℤ),
      (∑ i ∈ S ∩ C, ((8 • scale c (weight S i • (held i).1), 16 • pk.1.2.app (scale c (weight S i • (held i).1))) :
        Vec 5 Fq × Vec 6 Fq)) =
      ∑ i ∈ S ∩ C, (8 • scale c (weight S i • (held' i).1), 16 • pk.1.2.app (scale c (weight S i • (held' i).1))) :=
    fun S c => Finset.sum_congr rfl fun i hi => by rw [hh i (mem_inter.1 hi).2]
  have e2 : ∀ (S : Finset (Fin N)) (c : Fin 256 → ℤ) (i : Fin N),
      ∑ i' ∈ S ∩ C, ∑ k, c k • (weight S i' • (held i').2 i k) = ∑ i' ∈ S ∩ C, ∑ k, c k • (weight S i' • (held' i').2 i k) :=
    fun S c i => Finset.sum_congr rfl fun i' hi' => by rw [hh i' (mem_inter.1 hi').2]
  funext x st
  rcases x with y | x
  · rfl
  cases x with
  | round2 n j e => simp only [simulator, e1]
  | round3 n j psi psi' => simp only [simulator, e2]
  | _ => rfl

theorem lockCorrupt_congrHeld {held held' : Fin N → KeyShare L N} (hh : ∀ i ∈ C, held i = held' i) :
    lockCorrupt L C held = lockCorrupt L C held' := by
  funext r c i
  unfold lockCorrupt
  congr 1
  exact Finset.sum_congr rfl fun i' hi' => by rw [hh i' (mem_inter.1 hi').2]

/-- **The middle host reads the key shares of corrupt holders alone.** -/
theorem midParties_congrHeld (K : Fin N → Fin L.ℓ → L.F) {held held' : Fin N → KeyShare L N}
    (hh : ∀ i ∈ C, held i = held' i) (mode : Option (Fin N → Fin L.ℓ → L.F)) :
    midParties H expandA L T a s C K held mode = midParties H expandA L T a s C K held' mode := by
  have hs := simulator_congrHeld H expandA L T C (a, image a.2 s) K hh
  have hl := lockCorrupt_congrHeld L C hh
  funext x u
  rcases x with y | x
  · exact y.elim
  cases x with
  | round3 n j psi psi' =>
    have e : finish3 H L a s C K held mode n j psi psi' u = finish3 H L a s C K held' mode n j psi psi' u := by
      funext z
      unfold finish3 finish3With step3 send3 close3
      simp only [hl]
    simp only [midParties, midRound3, e]
  | oracle d j g => rfl
  | _ => simp only [midParties, viaSim, hs]

end Congr

end GyreHelped.Layer
