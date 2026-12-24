import GyreHelped.Proof.Layer.Top
import GyreHelped.Proof.Layer.Locks
/-! # The reduction for one choice of the corrupt holders

With the seed, the key and the corrupt holders fixed, the honest holders' run wins at most as often as the reduction's
simulator above the online game, plus `Q/|F|`. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

/-- What the adversary is shown of the key shares: those of the corrupt holders. -/
def viewOf {L : LockField} {N : ℕ} (C : Finset (Fin N)) (key : Fin N → KeyShare L N) : Fin N → Option (KeyShare L N) :=
  fun j => if j ∈ C then some (key j) else none

/-- The verdict of the stock verifier under a fixed hash. -/
theorem accepts_pure (H : Bytes → Out) (expandA : Rho → Mat) (pk : PK) (m : Bytes) (σ : Sig) :
    ∃ P : Prop, law (accepts (W H expandA).hash 55 pk m σ) = PMF.pure P := ⟨_, LowerBounds.Exact.law_pure _⟩
/-- The stock verifier's verdict on a message and signature, under fixed functions. -/
def accP (H : Bytes → Out) (expandA : Rho → Mat) (pk : PK) (m : Bytes) (σ : Sig) : Prop :=
  Classical.choose (accepts_pure H expandA pk m σ)
theorem law_accepts (H : Bytes → Out) (expandA : Rho → Mat) (pk : PK) (m : Bytes) (σ : Sig) :
    law (accepts (W H expandA).hash 55 pk m σ) = PMF.pure (accP H expandA pk m σ) :=
  Classical.choose_spec (accepts_pure H expandA pk m σ)

section Inner
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N))

/-- The honest holders' win, read in the middle host with keys. -/
theorem real_win_eq (hC : #C < T) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)
    (hstep : ∀ x u, MidInv H L T a s C key u → StepOK H expandA L T a s C K key x u)
    (p : Prog ((W H expandA).Q ⊕ Ask L N) (Two (W H expandA).R Ask.Reply) (Bytes × Sig)) (acc : Bytes × Sig → Prop) :
    mean (lawWith (realHost H expandA L T a s C K key) p State.empty) (fun r => ind (acc r.1 ∧ ¬ r.2.Signed C r.1.1)) =
      mean (lawWith (fun x u => law (midParties H expandA L T a s C K key (some K) x u)) p (MidSt.empty L))
        (fun r => ind (acc r.1 ∧ r.1.1 ∉ r.2.1.2.log)) := by
  rw [real_run_eq H expandA L T a s C K key hC hstep p, mean_bind]
  refine mean_congr _ fun r hr => ?_
  have hinv := midInv_run (H := H) (expandA := expandA) (K := K) hC (some K) p midInv_empty r hr
  rw [mean_map]
  calc _ = mean (kappa H L a s C K key r.2) (fun _ => ind (acc r.1 ∧ r.1.1 ∉ r.2.1.2.log)) :=
        mean_congr _ fun st hst => by rw [signed_iff H L T a s C K key r.2 hinv st hst]
    _ = _ := mean_const _ _

/-- The key shares of the game from its coefficients, for the keys `K`. -/
def gameKey (K : Fin N → Fin L.ℓ → L.F) (c1 : Fin (T - 1) → Vec 5 Fq) (cσ : Fin N → Fin (T - 1) → Fin 256 → L.F) :
    Fin N → KeyShare L N :=
  fun j => (shamir (modq s.1) c1 j, fun i => shamir (sigma L a.2 s (K i)) (cσ i) j)

theorem keysFit_gameKey (hN : N < q) (hT : 1 ≤ T) (K : Fin N → Fin L.ℓ → L.F) (c1 : Fin (T - 1) → Vec 5 Fq)
    (cσ : Fin N → Fin (T - 1) → Fin 256 → L.F) : KeysFit L T a s K (gameKey L T a s K c1 cσ) := by
  refine ⟨fun S hS => ?_, fun S hS i k => ?_⟩
  · exact game_key_fst L hN (k := T - 1) (by omega) (modq s.1) _ c1 cσ
  · exact game_key_snd L hN (k := T - 1) (by omega) (modq s.1) (fun i => sigma L a.2 s (K i)) c1 cσ i k

/-- **The reduction for one choice of the corrupt holders**, for the honest keys `Kf K₀` beside the named ones. -/
theorem inner_le (hN : N < q) (hC : #C < T) (named : Fin N → Fin L.ℓ → L.F)
    (Kf : (Fin N → Fin L.ℓ → L.F) → Fin N → Fin L.ℓ → L.F) (hKf : ∀ K₀, Kf K₀ = fun i => if i ∈ C then named i else K₀ i)
    (rest : (Fin N → Option (KeyShare L N)) → Prog ((W H expandA).Q ⊕ Ask L N) (Two (W H expandA).R Ask.Reply) (Bytes × Sig))
    {Q : ℕ} (hQ : ∀ v, (rest v).Calls (Sum.elim (fun _ => false) Ask.isOracle) Q) (acc : Bytes × Sig → Prop)
    (hstep : ∀ K key, KeysFit L T a s K key → ∀ x u, MidInv H L T a s C key u → StepOK H expandA L T a s C K key x u) :
    mean (unif (Fin N → Fin L.ℓ → L.F)) (fun K₀ =>
      mean (unif (Fin (T - 1) → Vec 5 Fq)) fun c1 => mean (unif (Fin N → Fin (T - 1) → Fin 256 → L.F)) fun cσ =>
        mean (lawWith (realHost H expandA L T a s C (Kf K₀) (gameKey L T a s (Kf K₀) c1 cσ))
          (rest (viewOf C (gameKey L T a s (Kf K₀) c1 cσ))) State.empty)
          (fun r => ind (acc r.1 ∧ ¬ r.2.Signed C r.1.1))) ≤
      mean (unif (Fin N → KeyShare L N)) (fun held =>
        mean (lawWith (fun x u => law (midParties H expandA L T a s C named held none x u)) (rest (viewOf C held))
          (MidSt.empty L)) (fun r => ind (acc r.1 ∧ r.1.1 ∉ r.2.1.2.log))) + Q * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
  have hKC : ∀ K₀, ∀ i ∈ C, Kf K₀ i = named i := fun K₀ i hi => by rw [hKf]; simp [hi]
  let F : (Bytes × Sig) × MidSt L N → ℝ≥0∞ := fun r => ind (acc r.1 ∧ r.1.1 ∉ r.2.1.2.log)
  let hyb (held : Fin N → KeyShare L N) : (x : (W H expandA).Q ⊕ Ask L N) → MidSt L N →
      PMF (Two (W H expandA).R Ask.Reply x × MidSt L N) :=
    fun x u => law (midParties H expandA L T a s C named held none x u)
  let A (held : Fin N → KeyShare L N) : ℝ≥0∞ := mean (lawWith (hyb held) (rest (viewOf C held)) (MidSt.empty L)) F
  let B (K₀ : Fin N → Fin L.ℓ → L.F) (held : Fin N → KeyShare L N) : ℝ≥0∞ :=
    mean (lawWith (hyb held) (rest (viewOf C held)) (MidSt.empty L)) fun r => ind (Bad (Kf K₀) r.2)
  have hG : ∀ K₀ key key', (∀ j ∈ C, key j = key' j) → A key + B K₀ key = A key' + B K₀ key' := by
    intro K₀ key key' h
    have e1 : hyb key = hyb key' := by
      funext x u; simp only [hyb, midParties_congrHeld H expandA L T a s C named h]
    have e2 : viewOf C key = viewOf C key' := by
      funext j; simp only [viewOf]; split
      · rw [h j (by assumption)]
      · rfl
    simp only [A, B, e1, e2]
  have step1 : ∀ K₀ c1 cσ,
      mean (lawWith (realHost H expandA L T a s C (Kf K₀) (gameKey L T a s (Kf K₀) c1 cσ))
          (rest (viewOf C (gameKey L T a s (Kf K₀) c1 cσ))) State.empty) (fun r => ind (acc r.1 ∧ ¬ r.2.Signed C r.1.1)) ≤
        A (gameKey L T a s (Kf K₀) c1 cσ) + B K₀ (gameKey L T a s (Kf K₀) c1 cσ) := by
    intro K₀ c1 cσ
    have hfit := keysFit_gameKey L T a s hN (by omega) (Kf K₀) c1 cσ
    rw [real_win_eq H expandA L T a s C hC (Kf K₀) _ (hstep _ _ hfit) _ acc]
    have e := mid_until_bad H expandA L T a s C (Kf K₀) (gameKey L T a s (Kf K₀) c1 cσ) (Kf K₀)
      (rest (viewOf C (gameKey L T a s (Kf K₀) c1 cσ))) (MidSt.empty L) (F := F) fun r => ind_le_one _
    have e3 := midParties_congrK H expandA L T a s C (gameKey L T a s (Kf K₀) c1 cσ) (hKC K₀) none
    simp only [e3] at e
    exact e
  have step2 : ∀ K₀, mean (unif (Fin N → KeyShare L N)) (fun held => A held + B K₀ held) =
      mean (unif (Fin (T - 1) → Vec 5 Fq)) fun c1 => mean (unif (Fin N → Fin (T - 1) → Fin 256 → L.F)) fun cσ =>
        A (gameKey L T a s (Kf K₀) c1 cσ) + B K₀ (gameKey L T a s (Kf K₀) c1 cσ) := fun K₀ =>
    (mean_keyShares L hN (k := T - 1) (by omega) (modq s.1) (fun i => sigma L a.2 s (Kf K₀ i))
      (fun held => A held + B K₀ held) (hG K₀)).symm
  have step3 : ∀ held, mean (unif (Fin N → Fin L.ℓ → L.F)) (fun K₀ => B K₀ held) ≤ Q * (Fintype.card L.F : ℝ≥0∞)⁻¹ := by
    intro held
    have e := mean_bad_le H expandA L T a s C named held none named (p := rest (viewOf C held)) (hQ _)
    simp only [B, hKf]
    exact e
  calc _ ≤ mean (unif (Fin N → Fin L.ℓ → L.F)) (fun K₀ => mean (unif (Fin N → KeyShare L N)) fun held =>
        A held + B K₀ held) := by
        refine mean_mono _ fun K₀ _ => ?_
        rw [step2 K₀]
        exact mean_mono _ fun c1 _ => mean_mono _ fun cσ _ => step1 K₀ c1 cσ
    _ = mean (unif (Fin N → KeyShare L N)) A +
        mean (unif (Fin N → KeyShare L N)) (fun held => mean (unif (Fin N → Fin L.ℓ → L.F)) fun K₀ => B K₀ held) := by
        rw [mean_comm]
        rw [← mean_add]
        congr 1; funext held
        rw [mean_add, mean_const]
    _ ≤ _ := by
        gcongr
        exact mean_le _ fun held _ => step3 held

end Inner
end GyreHelped.Layer
