import Nilas.Witness.Network
import Nilas.Witness.Honest
import ShortLived.Witness.Controls
/-! # Parts of a run that signs: draws that can occur, a stock signer's short pass, and a quiet session -/
noncomputable section
namespace Nilas.Network
open Common ShortLived ShortLived.Witness Classical Function
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Fixed and random oracles -/
/-- A result that can occur under fixed functions can occur under random oracles that may take their values. -/
theorem mem_lazy (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (hg : ∀ z, g z ∈ (ν z).support) (p : Prog Z V α)
    (T : (z : Z) → Option (V z)) (hT : ∀ z v, T z = some v → g z = v) {a} (h : a ∈ (fixed g p).support) :
    a ∈ (lazy ν p T).support := by
  induction p generalizing T with
  | ret b => exact h
  | draw q k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b T hT h⟩
  | ask z k ih =>
    cases e : T z with
    | some v => simp only [lazy, e]; rw [← hT z v e]; exact ih _ T hT h
    | none =>
      simp only [lazy, e]
      refine (PMF.mem_support_bind_iff ..).2 ⟨g z, hg z, ih _ _ (fun y v a => ?_) h⟩
      by_cases c : y = z
      · subst c; simpa using a
      · rw [update_of_ne c] at a; exact hT y v a
theorem fixed_via {g : (z : Z) → V z} {g' : (z : Z') → V' z} {h : (z : Z') → Prog Z V (V' z)}
    (e : ∀ z, fixed g (h z) = .pure (g' z)) (p : Prog Z' V' α) : fixed g (p.via h) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (sure_bind (e z)).trans (ih _)
theorem mem_each (g : (z : Z) → V z) : ∀ {n : ℕ} (f : Fin n → Prog Z V α) (v : Fin n → α),
    (∀ i, v i ∈ (fixed g (f i)).support) → v ∈ (fixed g (each n f)).support
  | 0, _, v, _ => (PMF.mem_support_pure_iff ..).2 (Subsingleton.elim ..)
  | n + 1, f, v, h => by
    simp only [each_succ, fixed_bind, PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff]
    exact ⟨v 0, h 0, _, mem_each g _ (fun i => v i.succ) fun i => h i.succ, (Fin.cons_self_tail v).symm⟩
theorem mem_unif {β : Type} [Fintype β] [Nonempty β] (b : β) : b ∈ (unif β).support := PMF.mem_support_uniformOfFintype b

/-! ## The sampler draws each vector with values -1, 0 and 1 -/
theorem small_value (ws : List ℕ) {v : ℤ} (hv : v.natAbs ≤ 1) : v ∈ (Draw.value (1 :: ws)).support := by
  have b (x : ℤ) (u : Fin 16 → Fin 256) (e : Draw.signed (Draw.num u) = x) : x ∈ Draw.base.support :=
    (PMF.mem_support_map_iff ..).2 ⟨u, mem_unif _, e⟩
  have z := b 0 (fun _ => 255) (by decide +kernel)
  have m : v ∈ Draw.base.support := by
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = -1) with rfl | rfl | rfl
    exacts [z, b 1 (fun i => if i = 15 then 240 else 254) (by decide +kernel),
      b (-1) (fun i => if i = 15 then 240 else 255) (by decide +kernel)]
  suffices h : ∀ p : PMF ℤ, v ∈ p.support →
      v ∈ (ws.foldl (fun p (w : ℕ) => do let x ← p; let a ← Draw.base; pure (x + w * a)) p).support from
    h _ ((PMF.mem_support_bind_iff ..).2 ⟨0, (PMF.mem_support_pure_iff ..).2 rfl, (PMF.mem_support_bind_iff ..).2
      ⟨v, m, (PMF.mem_support_pure_iff ..).2 (by simp)⟩⟩)
  induction ws with
  | nil => exact fun _ h => h
  | cons w ws ih =>
    exact fun p h => ih _ ((PMF.mem_support_bind_iff ..).2 ⟨v, h, (PMF.mem_support_bind_iff ..).2
      ⟨0, z, (PMF.mem_support_pure_iff ..).2 (by simp)⟩⟩)
theorem small_pair (ws ws' : List ℕ) {y : Pair} (h1 : size y.1 ≤ 1) (h2 : size y.2 ≤ 1) :
    y ∈ (Draw.pair (1 :: ws) (1 :: ws')).support := by
  have e : ∀ n l (v : Fin n → ℤ), size v ≤ 1 → v ∈ (each n fun _ => Draw.value (1 :: l)).support := fun n l v h => by
    rw [PMF.mem_support_iff, each_apply]
    exact Finset.prod_ne_zero_iff.2 fun i _ => small_value l (size_le_iff.1 h i)
  exact (PMF.mem_support_bind_iff ..).2 ⟨y.1, e _ ws _ h1, (PMF.mem_support_bind_iff ..).2 ⟨y.2, e _ ws' _ h2,
    (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
theorem rows_small : ∀ w ∈ rows, ∀ y : Pair, size y.1 ≤ 1 → size y.2 ≤ 1 → y ∈ w.share.support ∧ y ∈ w.nonce.support := by
  intro w hw y h1 h2
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨small_pair _ _ h1 h2, small_pair _ _ h1 h2⟩

/-! ## Small vectors have no high part -/
theorem small_bits {v : Vec 6 Fq} (h : size (centred v) < 261888) : highBits v = 0 ∧ lowBits v = centred v := by
  have l : lowBits 0 = 0 := funext fun i => by simp [lowBits_form, decompose_form, modpm]
  have hb : highBits 0 = 0 := funext fun i => by simp [highBits_form, useHint_form, decompose_form, modpm, q]
  have s : size (lowBits 0) + size (centred v) < 261888 := by rwa [l, size_zero, zero_add]
  have e₁ := highBits_stable s
  have e₂ := lowBits_stable s
  rw [zero_add] at e₁ e₂
  exact ⟨e₁.trans hb, e₂.trans (by rw [l, zero_add])⟩

/-! ## A stock signer signs -/
/-- With the nonce 0, each test of a pass holds for each challenge. -/
theorem zero_pass (A : Mat) {s : Pair} (s1 : size s.1 ≤ 4) (s2 : size s.2 ≤ 4) (o : Out) :
    let c := sampleInBall o; let r := A.app (modq 0) - scale c (modq s.2); let ct0 := scale c (modq (low (image A s)))
    size (centred (modq 0 + scale c (modq s.1) : Vec 5 Fq)) < 524288 - 196 ∧ size (lowBits r) < 261888 - 196 ∧
      size (centred ct0) < 261888 ∧ weight (makeHint (-ct0) (r + ct0)) ≤ 55 := by
  intro c r ct0
  have hr : size (centred r) ≤ 196 := by
    simp only [r, modq_zero, app_zero, zero_sub, size_neg]
    exact size_scale_challenge _ ((size_centred_modq _).trans s2)
  have h0 : size (centred ct0) ≤ 200704 := size_challenge_low _ _
  clear_value r ct0
  have := size_add r ct0
  refine ⟨?_, by rw [(small_bits (by omega)).2]; omega, by omega, ?_⟩
  · rw [modq_zero, zero_add]
    exact (size_scale_challenge _ ((size_centred_modq _).trans s1)).trans_lt (by norm_num)
  · simp [weight, makeHint_form, (small_bits (v := r) (by omega)).1, (small_bits (v := r + ct0) (by omega)).1]
/-- Under any key that ML-DSA-65 draws and any fixed hash function, the pass with the nonce 0 gives a signature, and the verifier
takes it. -/
theorem stock_signs {g : (z : Z) → V z} {hash : Bytes → Prog Z V Out} {H : Bytes → Out}
    (e : ∀ x, fixed g (hash x) = .pure (H x)) (a : Rho × Mat) {s : Pair} (hs : s ∈ Stock.key.support) {L : ℕ} (hL : 0 < L)
    (m : Bytes) : ∃ σ, some σ ∈ (fixed g (Stock.sign hash 55 L a s m)).support ∧
      fixed g (accepts hash 55 (PK.of a (shown false (image a.2 s))) m σ) = .pure True := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  obtain ⟨s1, s2⟩ := Stock.key_short hs
  obtain ⟨ct, hct⟩ : ∃ ct, ct = take 48 (H (muAt H (.of a (image a.2 s)) m ++ w1Encode (highBits (a.2.app (modq 0))))) := ⟨_, rfl⟩
  have z := zero_pass a.2 s1 s2 (H ct)
  have w := Stock.w1At_attempt a s2 (modq 0) (H ct) ct z.2.1
  dsimp only at z w
  refine ⟨⟨ct, modq 0 + scale (sampleInBall (H ct)) (modq s.1), makeHint (-scale (sampleInBall (H ct)) (modq (low (image a.2 s))))
    (a.2.app (modq 0) - scale (sampleInBall (H ct)) (modq s.2) + scale (sampleInBall (H ct)) (modq (low (image a.2 s))))⟩, ?_, ?_⟩
  · simp only [Stock.sign, fixed_bind, fixed_digest e, PMF.pure_bind, firstSome_succ, Stock.attempt, fixed_sample, challengeOf, e,
      fixed_pure, PMF.bind_bind, PMF.mem_support_bind_iff]
    refine ⟨0, (PMF.mem_support_map_iff ..).2 ⟨fun _ => ⟨524287, by norm_num⟩, mem_unif _, funext fun _ => by simp⟩, ?_⟩
    rw [← hct, if_pos z]
    exact (PMF.mem_support_pure_iff ..).2 (Eq.refl _)
  · have k : PK.of a (shown false (image a.2 s)) = PK.of a (image a.2 s) := by simp [PK.of, shown, high_scaleUp]
    simp only [k, accepts, verify, fixed_bind, fixed_recompute e, e, PMF.pure_bind, fixed_pure]
    rw [w, ← hct]
    exact congrArg PMF.pure (eq_true ⟨⟨z.1, Eq.refl _⟩, z.2.2.2⟩)

/-! ## A quiet session -/
theorem size_list_sum {ι : Type} {n B : ℕ} (l : List ι) (f : ι → Fin n → ℤ) (h : ∀ x ∈ l, size (f x) ≤ B) :
    size (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp [size_zero]
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, add_comm (_ * _)]
    exact (size_add_le _ _).trans (add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy])))
theorem turned_first {R : Type} [CommRing R] (g : Fin 128 → ZMod 512) {i : ℕ} {S : List ℕ} (f : ℕ → Vec 6 R)
    (h : ∀ j ∈ S, f j = 0) : turned g ((i :: S).map f) = turned g [f i] := by
  rw [List.map_cons, turned_eq, turnedFrom_cons, turned_eq, turnedFrom_cons, turnedFrom_nil]
  refine congrArg _ (List.sum_eq_zero fun x hx => ?_)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, hj, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hy)
  rw [← e, h j hj]; exact scale_zero _
theorem pick_small {R : ℤ} {A : Mat} {W : Vec 6 Fq} (hR : R ≤ 250000) (h : size (centred (W + column A)) ≤ 8185) :
    pick R A W = 0 := by
  have z : score R (W + rot ((0 : Fin 16).val : ZMod 512) (column A)) = 0 := by
    rw [Fin.val_zero, Nat.cast_zero, rot_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := size_le_iff_abs.1 h i
    rw [← (small_bits (by omega)).2] at this
    rw [max_eq_right (by simp only [lowBits_form] at this; omega)]; rfl
  rw [pick, List.argmin_eq_some_iff.2 ⟨List.mem_finRange 0, fun κ _ => by
    rw [z]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _, fun _ _ _ => Nat.zero_le _⟩]
  rfl
/-- The nonce of the first signer, which cancels the shift of the steering once its spin has turned it. -/
def cancel (g : Fin 128 → ZMod 512) : Pair := (-rot (-turn g 0) (unit 0), 0)
theorem size_unit (κ : Fin 16) : size (unit κ) ≤ 1 := size_le_iff.2 fun i => by simp only [unit]; split_ifs <;> norm_num
theorem size_cancel (g) : size (cancel g).1 ≤ 1 := by rw [cancel, size_neg_eq, size_rot]; exact size_unit 0
/-- With a short secret, that nonce and zero for the others, the noise is under `γ₂`, `z` is short and no hint is needed. -/
theorem quiet {b : ℕ} {R : ℤ} (hb : 9 ≤ b) (hR : R ≤ 250000) (A : Mat) (o : Out) (g r : Fin 128 → ZMod 512) {i : ℕ} {S : List ℕ}
    (hi : i ∉ S) (hS : (i :: S).length ≤ 128) (s : ℕ → Pair)
    (hs : Short (secret r (i :: S) s)) :
    let y : ℕ → Pair := fun j => if j = i then cancel g else 0
    let W := ShortLived.dec (turned g ((i :: S).map fun j => enc b (image A (y j))))
    let E := noise A (sampleInBall o) g r (i :: S) s y W
    size (centred E) < 261888 ∧
      size (centred (modq ((responses g r (sampleInBall o) (i :: S) s y).sum + unit (pick R A W)))) < 524288 - 196 ∧
      weight (hintsFor (W + rot (pick R A W).val (column A) - E) (steered R A W)) ≤ 55 := by
  intro y W E
  have rest : ∀ j ∈ S, y j = 0 := fun j hj => if_neg fun e : j = i => hi (e ▸ hj)
  have two : ∀ j, (y j).2 = 0 := fun j => by simp only [y]; split_ifs <;> rfl
  have one : ∀ j, size (y j).1 ≤ 1 := fun j => by
    simp only [y]; split_ifs
    exacts [size_cancel g, by simp [size_zero]]
  have e₁ : turned g [image A (y i)] = -column A := by
    have : image A (y i) = -rot (-turn g 0) (column A) := by
      simp only [y, if_true, cancel, image, modq_zero, add_zero, modq_neg, app_neg, modq_rot, app_rot, app_unit, Fin.val_zero,
        Nat.cast_zero, rot_zero]
    rw [turned_eq, turnedFrom_cons, turnedFrom_nil, add_zero, this, ← zero_sub, rot_sub, rot_rot_neg, rot, scale_zero, zero_sub]
  have small : size (centred (W + column A)) ≤ 8185 := by
    have h := rounding b g [image A (y i)]
    rw [e₁, sub_neg_eq_add, List.map_singleton, ← turned_first g (S := S) (fun j => enc b (image A (y j)))
      fun j hj => by rw [rest j hj, image_zero, enc_zero]] at h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
    have p : 0 < 2 ^ d := by positivity
    change 2 ^ (9 + d + 1) * size (centred (W + column A)) ≤ 1 * 8380417 + 2 ^ (9 + d) at h
    generalize size (centred (W + column A)) = x at h ⊢
    rw [show 2 ^ (9 + d + 1) = 1024 * 2 ^ d by ring, show 2 ^ (9 + d) = 512 * 2 ^ d by ring] at h
    by_contra n
    have := Nat.mul_le_mul_left (1024 * 2 ^ d) (show 8186 ≤ x by omega)
    omega
  let X := scale (sampleInBall o) (turned r ((i :: S).map fun j => modq (s j).2))
  let Y := scale (sampleInBall o) (modq (low (turned r ((i :: S).map fun j => image A (s j)))))
  have hE : E = W + column A + X - Y := by
    simp only [E, noise, two, modq_zero, turned_zero, add_zero]
    rw [turned_first g (fun j => image A (y j)) fun j hj => by rw [rest j hj, image_zero], e₁, sub_neg_eq_add]
  have hX : size (centred X) ≤ 49 * 1080 := by
    refine size_scale_challenge o ?_
    rw [turned_map]
    simp only [← modq_rot]
    rw [← modq_list_sum]
    exact (size_centred_modq _).trans hs.2
  have hY : size (centred Y) ≤ 200704 := size_challenge_low _ _
  rw [steered, pick_small hR small, Fin.val_zero, Nat.cast_zero, rot_zero, hE]
  refine ⟨?_, ?_, ?_⟩
  · have := size_sub (W + column A + X) Y
    have := size_add (W + column A) X
    omega
  · have e : (responses g r (sampleInBall o) (i :: S) s y).sum = ((i :: S).zipIdx.map fun x => rot (turn g x.2) (y x.1).1).sum +
        scale (sampleInBall o) (secret r (i :: S) s).1 := by simp only [responses, response, secret, List.sum_map_add, scale_list_sum]
    have h₁ := size_list_sum (B := 1) (i :: S).zipIdx (fun x => rot (turn g x.2) (y x.1).1) fun x _ => by rw [size_rot]; exact one _
    have h₂ := size_scale_challenge_int o hs.1
    rw [List.length_zipIdx] at h₁
    refine (size_centred_modq _).trans_lt ((size_add_le _ _).trans_lt ?_)
    rw [e]
    exact (add_le_add ((size_add_le _ _).trans (add_le_add h₁ h₂)) (size_unit 0)).trans_lt (by omega)
  · have := size_sub Y X
    rw [show W + column A - (W + column A + X - Y) = Y - X by abel]
    simp [weight, hintsFor, (small_bits (v := Y - X) (by omega)).1, (small_bits (v := W + column A) (by omega)).1]
theorem image_secret (A : Mat) (r : Fin 128 → ZMod 512) (S : List ℕ) (s : ℕ → Pair) :
    turned r (S.map fun i => image A (s i)) = image A (secret r S s) := by
  simp only [turned_map, ← image_rot]
  simp only [image, secret, app_modq_list_sum, List.sum_map_add]
  rw [modq_list_sum]
end Nilas.Network
