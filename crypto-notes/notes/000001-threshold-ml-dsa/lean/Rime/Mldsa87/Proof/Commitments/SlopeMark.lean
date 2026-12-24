import Rime.Mldsa87.Proof.Commitments.Plan
import Rime.Mldsa87.Proof.Commitments.SlopeBase
open Rime.Lemmas.Tokens
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function
open scoped ENNReal NNReal
open Rime.Lemmas.Binding
open Rime.Lemmas.GadgetBinding (piPMF prodPMF piPMF_apply)
open Rime.Lemmas.GaussianHints (Within)
variable {𝒜 Rm X Gf U Y Cn Dm Dt Hn M : Type} {n : ℕ} [Fintype M]

theorem oneHit_single (V : Table n M U Y X Hn Dm Dt) (sh : Fin n → Bool) (w) (θ : Fin n) (m : M) :
    oneHit V sh w (fun y => decide (y = (θ, m))) =
      ind (sh θ = true) * ∑ a, onEntry V θ m (pick w fun y => decide (y = (θ, m))) a := by
  unfold oneHit
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : (∃! k, sh k = true ∧ ∃ j, a k = some j ∧ decide ((k, j) = (θ, m)) = true) ↔ sh θ = true ∧ a θ = some m := by
    constructor
    · rintro ⟨k, ⟨hs, j, hj, hd⟩, -⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (of_decide_eq_true hd)
      exact ⟨hs, hj⟩
    · rintro ⟨hs, ha⟩
      refine ⟨θ, ⟨hs, m, ha, by simp⟩, ?_⟩
      rintro k ⟨-, j, -, hd⟩
      exact (Prod.mk.inj (of_decide_eq_true hd)).1
  unfold onEntry ind
  rw [e]
  by_cases hs : sh θ = true <;> by_cases ha : a θ = some m <;> simp [hs, ha]
def seen (θ : Fin n) (m : M) (k : Fin n) (t : Twin M U Y X Hn Dm Dt) : Tape M U Y X Hn Dm Dt :=
  if k = θ then (t.1.1, t.1.2.1, update t.1.2.2 m (t.2 m)) else t.1
theorem pick_single (w : Fin n → Twin M U Y X Hn Dm Dt) (θ : Fin n) (m : M) :
    pick w (fun y => decide (y = (θ, m))) = fun k => seen θ m k (w k) := by
  funext k
  unfold pick seen
  by_cases hk : k = θ
  · subst hk
    simp only [if_true, Prod.mk.injEq, true_and, decide_eq_true_eq]
    funext j
    by_cases hj : j = m
    · subst hj; simp
    · simp [hj]
  · simp [hk]
theorem Ex_coins {β : Type} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (θ : Fin n) (S P : Fin n → PMF β) (F : (Fin n → β) → ℝ≥0∞) :
    Ex (piPMF fun _ => bias p) (fun sh => ind (sh θ = true) * Ex (piPMF fun k => if sh k then S k else P k) F) =
      ENNReal.ofReal p * Ex (piPMF (update (fun k => mix p (S k) (P k)) θ (S θ))) F := by
  rw [Ex_pi_self _ θ, Ex_bias h0 h1]
  simp only [update_self, ind, if_true, one_mul, Bool.false_eq_true, if_false, zero_mul, Ex_const, mul_zero, add_zero]
  congr 1
  have e : ∀ sh : Fin n → Bool, (fun k => if update sh θ true k then S k else P k) =
      fun k => update (fun k s => if s = true then S k else P k) θ (fun _ => S θ) k (sh k) := fun sh => by
    funext k
    by_cases hk : k = θ
    · subst hk; simp
    · simp [update_of_ne hk]
  simp only [e]
  rw [Ex_pi_bind (fun _ => bias p) (update (fun k s => if s = true then S k else P k) θ fun _ => S θ)]
  congr 2; funext k
  by_cases hk : k = θ
  · subst hk; simp
  · simp only [update_of_ne hk]; rfl

variable [AddCommGroup Rm] [AddCommGroup Dm] [Fintype Y]
namespace Hop
variable [Fintype U] [Nonempty U] [Nonempty Y] [Fintype Cn] [Nonempty Cn] [Fintype Dm] [Inhabited X] [Inhabited Gf]
  (H : Hop 𝒜 Rm X Gf U Y Cn Dm Dt Hn M n) (A : 𝒜)
local notation "T" => Tape M U Y X Hn Dm Dt

def missed (D : Dm) (u : U) (h : Hn) : PMF T :=
  ((H.S A).Px.map fun x => (H.S A).rdB x h D u).bind fun d => tape D d blank
def hit (m : M) (D : Dm) (u : U) (h : Hn) : PMF T :=
  (H.S A).Px.bind fun x => (bias H.η₂).bind fun stop => (piPMF fun _ : M => blank).bind fun f =>
    (PMF.uniformOfFinset _ H.passes).map fun y =>
      (D, (H.S A).rdB x h D u, update f m ((u, y), if stop then none else some (x, h)))
theorem shadow_missed (Ds : Dm) (q : Rm × U) (h : Hn) :
    (H.shadow A Ds q h).map Prod.fst = H.missed A (Ds + (H.S A).D false q.1) q.2 h := by
  refine pmf_ext fun F => ?_
  simp only [shadow, missed, Ex_map, Ex_bind, Ex_const]
theorem shadow_hit (m : M) (Ds : Dm) (q : Rm × U) (h : Hn) :
    (H.shadow A Ds q h).map (fun t => (t.1.1, t.1.2.1, update t.1.2.2 m (t.2 m))) =
      H.hit A m (Ds + (H.S A).D false q.1) q.2 h := by
  refine pmf_ext fun F => ?_
  simp only [shadow, hit, tape, Ex_map, Ex_bind]
  congr 1; funext x; congr 1; funext stop; congr 1; funext f
  exact Ex_pi_eval (fun _ : M => PMF.uniformOfFinset _ H.passes) m fun y =>
    F (_, _, update f m ((q.2, y), if stop then none else some (x, h)))
def run (κ : Fin n → Bool) (θ : Fin n) (m : M) (O : Fin n → PMF T) (Ds : Dm) (r : Rm × U) (h : Hn) : ℝ≥0∞ :=
  W (onEntry (H.V A) θ m) (update (fun k => mix H.η₁ (O k) (H.plain A (κ k))) θ
    (H.hit A m (Ds + (H.S A).D false r.1) r.2 h))
theorem marked_single (h0 : 0 ≤ H.η₁) (h1 : H.η₁ ≤ 1) (J : Challenge n Rm U Dm Hn) (κ) (θ : Fin n) (m : M) :
    H.marked A J κ (fun y => decide (y = (θ, m))) = ENNReal.ofReal H.η₁ *
      Ex (piPMF fun _ => prodPMF (H.PP A) (unif U)) fun q => Ex (J q) fun p =>
        H.run A κ θ m (fun k => H.missed A (p.1 + (H.S A).D false (q k).1) (q k).2 (p.2 k)) p.1 (q θ) (p.2 θ) := by
  unfold marked
  rw [Ex_comm, ← Ex_mul_left]
  congr 1; funext q
  rw [Ex_comm, ← Ex_mul_left]
  congr 1; funext p
  simp only [oneHit_single, pick_single, Ex_mul_left]
  rw [Ex_coins h0 h1 θ (fun k => H.shadow A p.1 (q k) (p.2 k)) (fun k => (H.plain A (κ k)).map fun t => (t, t.2.2))]
  congr 1
  rw [Ex_pi_map _ (seen θ m) fun ts => ∑ a, onEntry (H.V A) θ m ts a]
  unfold run W
  congr 2; funext k
  by_cases hk : k = θ
  · subst hk
    simp only [update_self, ← shadow_hit]
    congr 1; funext t; simp [seen]
  · have e : seen (U := U) (Y := Y) (X := X) (Hn := Hn) (Dm := Dm) (Dt := Dt) θ m k = Prod.fst := by
      funext t; simp [seen, hk]
    simp only [update_of_ne hk, e, ← shadow_missed]
    refine pmf_ext fun F => ?_
    simp only [Ex_map, Ex_mix h0 h1]
variable {H A}
theorem run_zero (hV : Sound (H.S A).ok H.pass (H.V A)) (κ θ m O Ds) {r : Rm × U} (hr : ¬ (H.S A).ok r.2) (h) :
    H.run A κ θ m O Ds r h = 0 := by
  unfold run
  rw [W_valueAt]
  simp only [hit, Ex_bind, Ex_map]
  refine Ex_zero _ fun x => Ex_zero _ fun stop => Ex_zero _ fun f => Ex_zero _ fun y => valueAt_zero hV θ m _ _ ?_
  simp [hr]
theorem run_le (h0 : 0 ≤ H.η₁) (h1 : H.η₁ ≤ 1) {c : ℝ≥0∞} (hc : 1 ≤ c) {O O' : Fin n → PMF T}
    (hO : ∀ k t, O k t ≤ c * O' k t) (κ θ m Ds r h) :
    H.run A κ θ m O Ds r h ≤ butOne θ c * H.run A κ θ m O' Ds r h :=
  W_le_butOne _ θ (fun k t => mix_le h0 h1 _ hc (hO k) t) _
variable (H A)
def joint (b : Bool) (κ : Fin n → Bool) (θ : Fin n) (m : M) : ℝ≥0∞ :=
  Ex (H.PS A) fun R => Ex (H.PP A) fun R' => Ex (unif U) fun u => Ex (H.S A).Pg fun g =>
    W (onEntry (H.V A) θ m) (update (H.others A κ ((H.S A).D b R) n) θ
      (H.hit A m ((H.S A).D b (R + R')) u ((H.S A).hint (R + R') u g)))
theorem joint_eq (h0 : 0 ≤ H.η₁) (h1 : H.η₁ ≤ 1) (b : Bool) (κ) (θ : Fin n) (m : M) : H.joint A b κ θ m =
    Ex (piPMF fun _ => prodPMF (H.PP A) (unif U)) fun q => Ex (H.PS A) fun R => Ex (H.S A).Pg fun g =>
      H.run A κ θ m (fun k => H.mute A ((H.S A).D b R + (H.S A).D false (q k).1)) ((H.S A).D b R) (q θ)
        ((H.S A).hint (R + (q θ).1) (q θ).2 g) := by
  rw [Ex_comm]
  unfold joint
  congr 1; funext R
  unfold run
  have hm := W_mean (onEntry (H.V A) θ m) θ (prodPMF (H.PP A) (unif U))
    (fun k r => mix H.η₁ (H.mute A ((H.S A).D b R + (H.S A).D false r.1)) (H.plain A (κ k)))
    (fun r => (H.S A).Pg.bind fun g =>
      H.hit A m ((H.S A).D b R + (H.S A).D false r.1) r.2 ((H.S A).hint (R + r.1) r.2 g))
  simp only [W_update_bind] at hm
  rw [hm, Ex_prod]
  have e : H.others A κ ((H.S A).D b R) n = fun k => (prodPMF (H.PP A) (unif U)).bind fun r =>
      mix H.η₁ (H.mute A ((H.S A).D b R + (H.S A).D false r.1)) (H.plain A (κ k)) := by
    funext k
    refine pmf_ext fun F => ?_
    simp only [others, k.isLt, if_true, Ex_bind, Ex_prod, Ex_mix h0 h1, Ex_const, Ex_add, Ex_mul_left]
  simp only [e, H.D_add]
variable {H A}
theorem marked_joint (hH : H.Fine) {b ch : ℝ≥0} (hb : 1 ≤ b) (hS : H.Smooth b) {J} (hJ : H.Hinted J ch) (hA : H.Good A)
    (s : Bool) (κ) (θ : Fin n) (m : M) :
    ENNReal.ofReal H.η₁ * H.joint A s κ θ m ≤ ch * butOne θ b * H.marked A (J s A) κ (fun y => decide (y = (θ, m))) ∧
    H.marked A (J s A) κ (fun y => decide (y = (θ, m))) ≤ ch * butOne θ b * (ENNReal.ofReal H.η₁ * H.joint A s κ θ m) := by
  have h0 := hH.η₁_pos.le
  have h1 := hH.η₁_le
  have hb' : (1 : ℝ≥0∞) ≤ b := by exact_mod_cast hb
  rw [marked_single H A h0 h1, joint_eq H A h0 h1, mul_left_comm _ (ENNReal.ofReal H.η₁),
    mul_left_comm _ (ENNReal.ofReal H.η₁)]
  have key : ∀ q : Fin n → Rm × U,
      let F := fun p : Dm × Hn => H.run A κ θ m (fun k => H.mute A (p.1 + (H.S A).D false (q k).1)) p.1 (q θ) p.2
      let real := Ex (H.PS A) fun R => Ex (H.S A).Pg fun g => F ((H.S A).D s R, (H.S A).hint (R + (q θ).1) (q θ).2 g)
      real ≤ ch * Ex (J s A q) (fun p => F (p.1, p.2 θ)) ∧ Ex (J s A q) (fun p => F (p.1, p.2 θ)) ≤ ch * real := by
    intro q F real
    by_cases hq : (H.S A).ok (q θ).2
    · have hw := hJ s A q θ hq
      have e1 := Ex_le_of_le (fun p => (hw p).2) F
      have e2 := Ex_le_of_le (fun p => (hw p).1) F
      simp only [Ex_bind, Ex_map] at e1 e2
      exact ⟨e1, e2⟩
    · have hF : ∀ p, F p = 0 := fun p => run_zero (hH.sound A) κ θ m _ _ hq _
      simp only [real, hF, Ex_const, mul_zero, le_refl, and_self]
  constructor
  · refine mul_le_mul' le_rfl ?_
    rw [← Ex_mul_left]
    refine Ex_mono _ fun q => (key q).1.trans ?_
    rw [mul_assoc, ← Ex_mul_left _ (butOne θ b)]
    refine mul_le_mul' le_rfl (Ex_mono _ fun p => run_le h0 h1 hb' (fun k t => ?_) κ θ m _ _ _)
    exact bind_le _ (fun d => (hS A hA _ _ _ d).2) t
  · refine mul_le_mul' le_rfl ?_
    rw [← Ex_mul_left]
    refine Ex_mono _ fun q => le_trans ?_ ((mul_le_mul' (le_refl (butOne θ b)) (key q).2).trans_eq (by ring))
    rw [← Ex_mul_left _ (butOne θ b)]
    refine Ex_mono _ fun p => run_le h0 h1 hb' (fun k t => ?_) κ θ m _ _ _
    exact bind_le _ (fun d => (hS A hA _ _ _ d).1) t
end Hop
end Rime.Lemmas.OneRound.Tok
