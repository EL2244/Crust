import StagedHelpers.Statement
import StagedHelpers.Proof.Identity.Stored
/-! # Small facts on points, roles, sums of streams and locks -/
noncomputable section
namespace StagedHelpers
open Classical Finset Function Common Nunatak
open Nunatak.Protocol (Party Role Roles ModPair lackedBy lacking roleOf xi xi')

/-! ## Points -/
theorem val_point (ξ : Vec 5 Fq) (u : Top) (i : Fin (5 * 256)) : (point ξ u i).val = (ξ i).val + q * (u i - (ξ i).val).val := by
  have h1 := (ξ i).val_lt
  have h2 := (u i - (ξ i).val).val_lt
  rw [point, ZMod.val_natCast, Nat.mod_eq_of_lt]
  simp only [q] at h1 ⊢
  omega
@[simp] theorem xi_point (ξ : Vec 5 Fq) (u : Top) : xi (point ξ u) = ξ := by
  funext i
  simp only [xi, val_point, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
@[simp] theorem dither_point (ξ : Vec 5 Fq) (u : Top) : dither (point ξ u) = u := by
  funext i
  have e : ((q : ℕ) : ZMod 8) = 1 := by decide +kernel
  simp only [dither, val_point, Nat.cast_add, Nat.cast_mul, e, one_mul, ZMod.natCast_zmod_val, add_sub_cancel]
theorem point_injective : Injective fun y : Vec 5 Fq × Top => point y.1 y.2 := fun y y' h =>
  Prod.ext (by simpa using congrArg xi h) (by simpa using congrArg dither h)
theorem card_point : Fintype.card (Vec 5 Fq × Top) = Fintype.card NoncePiece := by
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [mul_pow, mul_comm]
theorem point_bijective : Bijective fun y : Vec 5 Fq × Top => point y.1 y.2 :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨point_injective, card_point⟩
/-- A point is fixed by its class modulo `q` and its low digit. -/
@[simp] theorem point_xi_dither (x : NoncePiece) : point (xi x) (dither x) = x := by
  obtain ⟨y, rfl⟩ := point_bijective.2 x
  simp
/-- Points, as pairs of a class modulo `q` and a low digit. -/
def pointEquiv : Vec 5 Fq × Top ≃ NoncePiece where
  toFun y := point y.1 y.2
  invFun x := (xi x, dither x)
  left_inv y := by simp
  right_inv := point_xi_dither
theorem unif_point : (unif (Vec 5 Fq × Top)).map (fun y => point y.1 y.2) = unif NoncePiece := unif_map_equiv pointEquiv
theorem unif_xi_dither : (unif NoncePiece).map (fun x => (xi x, dither x)) = unif (Vec 5 Fq × Top) := unif_map_equiv pointEquiv.symm

/-! ## Roles and pieces -/
@[simp] theorem lackedBy_lacking (K : Piece) : lackedBy (lacking K) = K := Fin.rev_rev K
@[simp] theorem lacking_lackedBy (r : Role) : lacking (lackedBy r) = r := Fin.rev_rev r
theorem mem_held {r : Role} {K : Piece} : K ∈ held r ↔ K ≠ lackedBy r := by simp [held]
theorem mem_held' {r : Role} {K : Piece} : K ∈ held r ↔ r ≠ lacking K := by revert r K; decide
theorem held_zero : held 0 = {0, 1} := by decide
theorem held_one : held 1 = {0, 2} := by decide
theorem held_two : held 2 = {1, 2} := by decide
theorem sends_subset (r : Role) : sends r ⊆ held r := by revert r; decide
theorem covers_subset (r : Role) (K : Piece) (h : K ∈ held r) : covers r K ⊆ held r := by revert r K; decide
theorem holders (K : Piece) : ({r | K ∈ held r} : Finset Role) = univ.erase (lacking K) := by revert K; decide
/-- The second holder of a piece is an evaluator. -/
theorem mem_held_view (K : Piece) : K ∈ held (if K = 1 then 2 else 1) ∧ (if K = 1 then (2 : Role) else 1) ≠ 0 := by revert K; decide
theorem roles_lacking_hidden (Γ : Setting) (pool : Pool) : pool.roles (lacking (Γ.hidden pool)) = Γ.corrupt := by simp [Setting.hidden]
theorem hidden_mem_held (Γ : Setting) (pool : Pool) (r : Role) : Γ.hidden pool ∈ held r ↔ pool.roles r ≠ Γ.corrupt := by
  rw [mem_held', Setting.hidden, lacking_lackedBy, Ne, Ne, Equiv.eq_symm_apply]
theorem roles_lacking_eq (Γ : Setting) (pool : Pool) (K : Piece) : pool.roles (lacking K) = Γ.corrupt ↔ K = Γ.hidden pool := by
  rw [← roles_lacking_hidden Γ pool, EmbeddingLike.apply_eq_iff_eq, Fin.rev_inj]
section Sums
variable {M : Type} [AddCommMonoid M]
/-- The dealer and one evaluator send the corrections of all three pieces. -/
theorem sum_sends (f : Piece → M) (r : Role) (hr : r ≠ 0) : ∑ I ∈ sends 0, f I + ∑ I ∈ sends r, f I = ∑ I, f I := by
  simp [sends, hr, Fin.sum_univ_three]
/-- The two parts of a lock cover all three pieces once. -/
theorem sum_covers (f : Piece → M) (K : Piece) : ∑ r with K ∈ held r, ∑ I ∈ covers r K, f I = ∑ I, f I := by
  rw [holders, Fin.sum_univ_three]
  fin_cases K
  · rw [show univ.erase (lacking ((fun i => i) ⟨0, by omega⟩)) = {0, 1} by decide]; simp [covers]
  · rw [show univ.erase (lacking ((fun i => i) ⟨1, by omega⟩)) = {0, 2} by decide]; simp [covers]
  · rw [show univ.erase (lacking ((fun i => i) ⟨2, by omega⟩)) = {1, 2} by decide]; simp [covers, add_right_comm]
theorem sum_held_add (f : Piece → M) (r : Role) : ∑ I ∈ held r, f I + f (lackedBy r) = ∑ I, f I := sum_erase_add _ _ (mem_univ _)
theorem sum_ite_held (f : Role → M) (K : Piece) : (∑ r, if K ∈ held r then f r else 0) = ∑ r with K ∈ held r, f r := (sum_filter ..).symm
/-- The pieces of the key, listed by letter, sum to the key. -/
theorem sum_roles_lacking (roles : Roles) (f : Party → M) : ∑ K, f (roles (lacking K)) = ∑ p, f p :=
  Equiv.sum_comp (Fin.revPerm.trans roles) f
variable {L : Lock}
theorem sum_share (σ : Seeds L) (S : Finset ℕ) (f : Streams L → M) : ∑ j ∈ S, σ.share j f = ∑ K, σ.total S K f := sum_comm
theorem sum_partShare (σ : Seeds L) (S : Finset ℕ) (K : Piece) (f : Role → Streams L → M) :
    ∑ j ∈ S, partShare σ j K f = ∑ r with K ∈ held r, ∑ I ∈ held r, σ.total S I (f r) := by
  simp only [partShare, Seeds.total]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_comm
theorem total_map {N : Type} [AddCommMonoid N] (φ : M →+ N) (σ : Seeds L) (S : Finset ℕ) (K : Piece) (f : Streams L → M) :
    φ (σ.total S K f) = σ.total S K fun y => φ (f y) := map_sum φ ..
theorem share_map {N : Type} [AddCommMonoid N] (φ : M →+ N) (σ : Seeds L) (j : ℕ) (f : Streams L → M) :
    φ (σ.share j f) = σ.share j fun y => φ (f y) := map_sum φ ..
theorem honest_subset (Γ : Setting) (S : Finset ℕ) : Γ.honest S ⊆ S := filter_subset ..
theorem mem_honest {Γ : Setting} {S : Finset ℕ} {j : ℕ} : j ∈ Γ.honest S ↔ j ∈ S ∧ j ∉ Γ.bad := mem_filter
/-- A sum over the signers splits into the honest ones and the others. -/
theorem sum_honest_add (Γ : Setting) (S : Finset ℕ) (f : ℕ → M) : ∑ j ∈ Γ.honest S, f j + ∑ j ∈ S \ Γ.honest S, f j = ∑ j ∈ S, f j := by
  rw [add_comm, sum_sdiff (honest_subset Γ S)]
end Sums

/-! ## Locks -/
section Locks
variable {L : Lock}
theorem dot_add_left (K K' x : Long L) : dot (K + K') x = dot K x + dot K' x := by
  simp only [dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]; ring
theorem dot_add_right (K x x' : Long L) : dot K (x + x') = dot K x + dot K x' := by
  simp only [dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib]; ring
theorem dot_smul_left (a : L.F) (K x : Long L) : dot (a • K) x = a * dot K x := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_assoc]
theorem dot_comm (K x : Long L) : dot K x = dot x K := by simp only [dot, mul_comm]
/-- The inner product as a bilinear map. -/
def dotLin : Long L →ₗ[L.F] Long L →ₗ[L.F] L.F :=
  LinearMap.mk₂ L.F dot dot_add_left (fun a K x => dot_smul_left a K x) dot_add_right
    fun a K x => by rw [dot_comm, dot_smul_left, dot_comm, smul_eq_mul]
@[simp] theorem dot_zero_left (x : Long L) : dot 0 x = 0 := by simp [dot]
@[simp] theorem dot_zero_right (K : Long L) : dot K 0 = 0 := by simp [dot]
theorem dot_sub_left (K K' x : Long L) : dot (K - K') x = dot K x - dot K' x := map_sub (dotLin.flip x) K K'
theorem dot_sub_right (K x x' : Long L) : dot K (x - x') = dot K x - dot K x' := map_sub (dotLin K) x x'
theorem dot_sum_left {ι : Type} (s : Finset ι) (K : ι → Long L) (x : Long L) : dot (∑ i ∈ s, K i) x = ∑ i ∈ s, dot (K i) x :=
  map_sum (dotLin.flip x) K s
theorem dot_sum_right {ι : Type} (s : Finset ι) (K : Long L) (x : ι → Long L) : dot K (∑ i ∈ s, x i) = ∑ i ∈ s, dot K (x i) :=
  map_sum (dotLin K) x s
theorem dot₂_add_left (M M' δ : L.F × L.F) : dot₂ (M + M') δ = dot₂ M δ + dot₂ M' δ := by
  simp only [dot₂, Prod.fst_add, Prod.snd_add]; ring
theorem dot₂_sub_left (M M' δ : L.F × L.F) : dot₂ (M - M') δ = dot₂ M δ - dot₂ M' δ := by
  simp only [dot₂, Prod.fst_sub, Prod.snd_sub]; ring
theorem dot₂_sub_right (M δ δ' : L.F × L.F) : dot₂ M (δ - δ') = dot₂ M δ - dot₂ M δ' := by
  simp only [dot₂, Prod.fst_sub, Prod.snd_sub]; ring
@[simp] theorem dot₂_zero_left (δ : L.F × L.F) : dot₂ 0 δ = 0 := by simp [dot₂]
theorem dot₂_sum_left {ι : Type} (s : Finset ι) (M : ι → L.F × L.F) (δ : L.F × L.F) : dot₂ (∑ i ∈ s, M i) δ = ∑ i ∈ s, dot₂ (M i) δ := by
  simp only [dot₂, Prod.fst_sum, Prod.snd_sum, sum_mul, sum_add_distrib]
/-- `⟨ĉ, ·⟩` as a linear map. -/
def alongLin (c : Chal) : (Fin 256 → L.F) →ₗ[L.F] L.F where
  toFun := along c
  map_add' σ σ' := by simp only [along, Pi.add_apply, smul_add, sum_add_distrib]
  map_smul' a σ := by simp only [along, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_smul_comm]
theorem along_add (c : Chal) (σ σ' : Fin 256 → L.F) : along c (σ + σ') = along c σ + along c σ' := map_add (alongLin c) ..
theorem along_sub (c : Chal) (σ σ' : Fin 256 → L.F) : along c (σ - σ') = along c σ - along c σ' := map_sub (alongLin c) ..
theorem along_neg (c : Chal) (σ : Fin 256 → L.F) : along c (-σ) = -along c σ := map_neg (alongLin c) ..
@[simp] theorem along_zero (c : Chal) : along c (0 : Fin 256 → L.F) = 0 := map_zero (alongLin c)
theorem along_sum {ι : Type} (s : Finset ι) (c : Chal) (σ : ι → Fin 256 → L.F) : along c (∑ i ∈ s, σ i) = ∑ i ∈ s, along c (σ i) :=
  map_sum (alongLin c) σ s
/-- The challenge moves from the tags on a packed pair to the pair. -/
theorem along_mul_pack {ε : ℝ} (h : L.Ok ε) (c : Chal) (K : Long L) (v : ModPair) :
    along c (K.1 * L.pack v) = dot K (L.pack (scale c v.1, scale c v.2), 0) := by
  simp only [along, dot, h.acts, Pi.mul_apply, mul_smul_comm, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
/-- The three packed pieces of the key sum to the packed key `(8 s₁, -16 s₂)`, with `s₂ = t - A s₁`. -/
theorem sum_keyPacked (pk : Key) (key : Piece → Vec 5 Fq) :
    ∑ I, keyPacked (L := L) pk I (key I) = L.pack (8 • ∑ I, key I, -(16 • (pk.2 - pk.1.2.app (∑ I, key I)))) := by
  simp only [keyPacked, ← map_sum]
  congr 1
  refine Prod.ext (by simp [Prod.fst_sum, smul_sum]) ?_
  simp only [Prod.snd_sum, sum_neg_distrib, ← smul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, app_sum]
theorem keyPacked_add (pk : Key) (I : Piece) (s s' : Vec 5 Fq) :
    keyPacked (L := L) pk I (s + s') = keyPacked pk I s + L.pack (8 • s', 16 • pk.1.2.app s') := by
  simp only [keyPacked, ← map_add, app_add]
  congr 1
  exact Prod.ext (by simp) (by simp only [Prod.snd_add]; module)
/-- The tags on the key give the key's part `(8 c s₁, -16 c s₂)` of the opened pair. -/
theorem along_keyPacked {ε : ℝ} (h : L.Ok ε) (a : Rho × Mat) (s : Pair) (key : Piece → Vec 5 Fq) (hk : ∑ I, key I = modq s.1) (c : Chal) (K : Long L) :
    along c (K.1 * ∑ I, keyPacked (a, image a.2 s) I (key I)) = dot K (L.pack (8 • scale c (modq s.1), -(16 • scale c (modq s.2))), 0) := by
  rw [sum_keyPacked, along_mul_pack h, hk]
  simp only [Common.image, add_sub_cancel_left, scale_neg, scale_nsmul]
/-- The three vectors `x_I` sum to the packed pair of sums with the true seeds. -/
theorem sum_packed (pk : Key) (rq : Request) (σ : Seeds L) (v : Parts) (t : Ix) : ∑ I, packed pk rq σ v t I =
    (L.pack (∑ I, xi (v.X I), ∑ I, xi' pk.1.2 v.g I (v.X I) (v.P I)), fun I => σ.total rq.pool.signers I (·.reta t)) := by
  refine Prod.ext ?_ ?_
  · simp only [packed, Prod.fst_sum, ← map_sum]
    exact congrArg L.pack (Prod.ext Prod.fst_sum Prod.snd_sum)
  · simp only [packed, Prod.snd_sum]
    exact univ_sum_single _
/-- The true pair `(ψ, ψ')` is the pair of sums plus the key's part. -/
theorem opened_eq (A : Mat) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (s : Pair) (c : Chal) :
    ((psiOf X c s, psi'Of (x's A X (fun K => maskImage A (P K)) fun K => dither'Of (P K)) c s) : ModPair) =
      (∑ I, xi (X I), ∑ I, xi' A (gOf X) I (X I) (P I)) + (8 • scale c (modq s.1), -(16 • scale c (modq s.2))) := by
  rw [psiOf_eq, psi'Of_eq, lowSum_x's, sub_eq_add_neg]; rfl
end Locks

/-! ## The rows -/
theorem rowsLocal : RowsLocal := by
  intro L pk rq σ σ' key key' v v' r h hg
  have hσ {M : Type} [AddCommMonoid M] (K) (hK : K ∈ held r) (f : Streams L → M) : σ.total rq.pool.signers K f = σ'.total rq.pool.signers K f := by
    simp only [Seeds.total, (h K hK).1]
  have hx (I) (hI : I ∈ held r) (t) : xi' pk.1.2 (v t).g I ((v t).X I) ((v t).P I) = xi' pk.1.2 (v' t).g I ((v' t).X I) ((v' t).P I) := by
    rw [((h I hI).2.2 t).1, ((h I hI).2.2 t).2.1]
    by_cases h0 : r = 0
    · have : I ≠ 2 := by subst h0; exact mem_held.1 hI
      simp only [xi'_eq, if_neg this]
    · rw [hg h0]
  simp only [rowsOf, Rows.trim, Rows.mk.injEq]
  refine ⟨sum_congr rfl fun I hI => ?_, funext fun t => ?_, funext fun K => ?_, funext fun K => funext fun t => ?_, funext fun K => ?_⟩
  · rw [hσ I (sends_subset r hI), (h I (sends_subset r hI)).2.1]
  · refine if_congr Iff.rfl (sum_congr rfl fun I hI => ?_) rfl
    obtain ⟨h1, h2, h3⟩ := (h I (sends_subset r hI)).2.2 t
    rw [hx I (sends_subset r hI), h1, h2, h3]
  · refine ite_congr rfl (fun hK => ?_) fun _ => rfl
    rw [hσ K hK, sum_congr rfl fun I hI => hσ I hI _, sum_congr rfl fun I hI => by rw [(h I (covers_subset r K hK hI)).2.1]]
  · refine ite_congr rfl (fun hK => ?_) fun _ => rfl
    rw [hσ K hK.1, sum_congr rfl fun I hI => hσ I hI _]
    congr 2
    refine sum_congr rfl fun I hI => ?_
    have hI := covers_subset r K hK.1 hI
    rw [packed, packed, hx I hI, hσ I hI, ((h I hI).2.2 t).1]
  · exact ite_congr rfl (fun hK => hσ K hK.1 _) fun _ => rfl

end StagedHelpers
