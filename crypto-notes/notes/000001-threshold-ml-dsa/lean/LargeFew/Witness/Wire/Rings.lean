import LargeFew.Statement.Wire.Translator
import LargeFew.Witness.Rings
import LargeFew.Witness.Rows

/-! # The premises on messages are met at the printed rows -/
noncomputable section
namespace LargeFew.Witness
open Common Finset Function Classical Module LargeFew.Guess LargeFew.Wire
open OutsideTables.Wire (Grid)
open MoulinTables (Short)
variable {w s : ℕ} {R : Wide w s}

/-- A family with θ₀ = 1 and its dual under the trace. -/
theorem Galois.dual [NeZero w] (h : Galois R) : ∃ θ d : Fin w → R.P, θ 0 = 1 ∧ ∀ b b', R.tr (θ b * d b') = if b = b' then 1 else 0 := by
  obtain ⟨-, red, onto, -, tr⟩ := h
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (GaloisField 2 w)
  have dim : pb.dim = w := by rw [← pb.finrank, GaloisField.finrank 2 (NeZero.ne w)]
  let c := pb.basis.reindex (finCongr dim)
  obtain ⟨z, hz⟩ := onto pb.gen
  choose d hd using fun b => onto (c.traceDual b)
  let M : Matrix (Fin w) (Fin w) (ZMod (2 ^ (64 + s))) := fun b b' => R.tr (z ^ b.val * d b')
  have one : (low (show 1 ≤ 64 + s by omega)).mapMatrix M = 1 := by
    ext b b'
    have : c b = red (z ^ b.val) := by simp [c, hz]
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, low_eq, Matrix.one_apply]
    exact (tr _).symm.trans (by rw [map_mul, hd, ← this, c.trace_mul_traceDual])
  have unit : IsUnit M.det := by
    have e : ((M.det.val : ℕ) : ZMod 2) = 1 := (low_eq (show 1 ≤ 64 + s by omega) _).symm.trans (by rw [RingHom.map_det, one, Matrix.det_one])
    rw [← ZMod.natCast_zmod_val M.det]
    exact (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 (ZMod.natCast_eq_one_iff_odd.1 e)))
  refine ⟨fun b => z ^ b.val, fun b' => ∑ k, M⁻¹ k b' • d k, by simp, fun b b' => ?_⟩
  rw [← Matrix.one_apply, ← M.mul_nonsing_inv unit, Matrix.mul_apply, mul_sum, map_sum]
  exact sum_congr rfl fun k _ => by rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
/-- Points and slots from a family with unit differences. -/
def gridOf {H σ F : Type} [CommRing F] (x : H ⊕ σ → F) (h : ∀ u v, u ≠ v → IsUnit (x u - x v)) : Grid H σ F :=
  ⟨⟨fun j => x (.inl j), fun _ _ e => h _ _ (Sum.inl_injective.ne e)⟩, ⟨fun j => x (.inr j), fun _ _ e => h _ _ (Sum.inr_injective.ne e)⟩⟩
theorem gridOf_apart {H σ F : Type} [CommRing F] (x : H ⊕ σ → F) (h) : (gridOf x h).Apart := fun _ _ => h _ _ nofun
theorem field_points (ι F : Type) [Fintype ι] [Field F] [Fintype F] (h : Fintype.card ι ≤ Fintype.card F) : ∃ x : ι → F, ∀ u v, u ≠ v → IsUnit (x u - x v) :=
  let ⟨e⟩ := Embedding.nonempty_of_card_le h; ⟨e, fun _ _ ne => (sub_ne_zero.2 (e.injective.ne ne)).isUnit⟩
theorem card_field {n : ℕ} (h : n ≠ 0) [Fintype (GaloisField 2 n)] : Fintype.card (GaloisField 2 n) = 2 ^ n := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n h]
theorem Galois.points (h : Galois R) (hw : w ≠ 0) (ι : Type) [Fintype ι] (le : Fintype.card ι ≤ 2 ^ w) : ∃ x : ι → R.P, ∀ u v, u ≠ v → IsUnit (x u - x v) := by
  obtain ⟨-, red, onto, ker, -⟩ := h
  let _ := Fintype.ofFinite (GaloisField 2 w)
  obtain ⟨y, hy⟩ := field_points ι (GaloisField 2 w) (card_field hw ▸ le)
  choose x hx using fun u => onto (y u)
  exact ⟨x, fun u v ne => R.unit _ fun d => (hy u v ne).ne_zero (by rw [← hx, ← hx, ← map_sub, (ker _).2 d])⟩

variable (R) in
/-- The ring modulo 2^(17 + s). -/
abbrev Narrow := R.P ⧸ Ideal.span {(2 : R.P) ^ (17 + s)}
variable (R) in
def upOf : Narrow R →ₗ[R.P] R.P := Submodule.liftQ _ (LinearMap.mulLeft R.P (2 ^ 47)) fun y hy => by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 hy
  rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, ← mul_assoc, ← pow_add, show 47 + (17 + s) = 64 + s by omega, two_pow_top, zero_mul]
theorem tr_pow (m : ℕ) (a y : R.P) : R.tr (a * (2 ^ m * y)) = 2 ^ m * R.tr (a * y) := by
  have : a * (2 ^ m * y) = ((2 : ZMod (2 ^ (64 + s))) ^ m) • (a * y) := by rw [Algebra.smul_def, map_pow, map_ofNat]; ring
  rw [this, map_smul, smul_eq_mul]
def outOf (θ : Fin w → R.P) : Narrow R →+ Fin w → Short := QuotientAddGroup.lift _
  (AddMonoidHom.mk' (fun y b => low (show 17 ≤ 64 + s by omega) (R.tr (θ b * y))) fun _ _ => funext fun b => by simp only [mul_add, map_add, Pi.add_apply]) fun y hy => by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 hy
  funext b
  show low (show 17 ≤ 64 + s by omega) (R.tr (θ b * _)) = 0
  rw [tr_pow, map_mul, map_pow, map_ofNat, pow_add, two_pow_self, zero_mul, zero_mul]
theorem up_out (θ : Fin w → R.P) (y : Narrow R) (b) : R.number (θ b * upOf R y) = 2 ^ 47 * (outOf θ y b).val := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  show R.number (θ b * (2 ^ 47 * y)) = 2 ^ 47 * (low (show 17 ≤ 64 + s by omega) (R.tr (θ b * y))).val
  rw [Wide.number, tr_pow, ← low_eq (Nat.le_add_right 64 s), map_mul, map_pow, map_ofNat, low_eq, low_eq, ZMod.val_natCast]
  have := (ZMod.natCast_eq_natCast_iff _ _ (2 ^ 64)).2 ((Nat.mod_modEq (R.tr (θ b * y)).val (2 ^ 17)).mul_left' (2 ^ 47))
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this.symm
theorem up_injective : Injective (upOf R) := (injective_iff_map_eq_zero _).2 fun y e => by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have := cancel (R := R) (m := 64 + s) (v := 47) (by omega) le_rfl (x := y) (by rw [show 2 ^ 47 * y = 0 from e]; exact dvd_zero _)
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (by rwa [show 64 + s - 47 = 17 + s by omega] at this))
theorem up_range (y : R.P) : y ∈ Set.range (upOf R) ↔ 2 ^ 47 ∣ y := by
  refine ⟨fun ⟨x, e⟩ => ?_, fun ⟨x, e⟩ => ⟨Ideal.Quotient.mk _ x, e.symm⟩⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨x, e.symm⟩

/-- The number of senders of a row. -/
def needed {p : Profile} {κ : ℕ} (k : ℕ) : Line p κ → ℕ
  | .keyU .. | .keyGram .. | .keyRho _ | .factorScreen .. | .keyBit .. | .factorScreen₂ .. => 2 * p.f + 2 * k - 1 | .s₁ _ => p.f + 1 | .noise .. => 0 | _ => p.f + k
/-- The first n members of a set. -/
def firstOf {N : ℕ} (L : Finset (Fin N)) (n : ℕ) : Finset (Fin N) := if h : n ≤ #L then univ.map (L.orderEmbOfCardLe h).toEmbedding else ∅
theorem firstOf_spec {N n : ℕ} {L : Finset (Fin N)} (h : n ≤ #L) : #(firstOf L n) = n ∧ firstOf L n ⊆ L := by
  rw [firstOf, dif_pos h]
  exact ⟨by simp, fun a m => by obtain ⟨t, -, rfl⟩ := mem_map.1 m; exact orderEmbOfCardLe_mem ..⟩
/-- The rings of an instance: a Galois ring with its trace, a module that up maps one to one onto the multiples of 2^47, a field of 2^ℓ elements, senders in the least numbers and the
least g. -/
def True' {p : Profile} (R : Rings p) (w s ℓ κ : ℕ) : Prop := R.w = w ∧ R.s = s ∧ R.κ = κ ∧ Galois R.wide ∧ Fintype.card R.K = 2 ^ ℓ ∧
  (Injective R.up ∧ ∀ y, y ∈ Set.range R.up ↔ 2 ^ 47 ∣ y) ∧ (∀ x, Sized x → ∀ z : Row R, (∀ g t, z ≠ .noise g t) → #(z.senders x) = z.need x.slots) ∧ R.g = p.T.size
theorem rings_ok {z : Size} (ok : z.Ok) (w s ℓ : ℕ) (room : z.N + z.κ ≤ 2 ^ w) (hw : w ≤ 8) (wide : 256 ≤ w * (s + 1)) (hℓ : 256 ≤ ℓ) (N' T most : ℕ) (hT : T ≤ 256)
    (chain : Bool) (self : Fin N' → Option (Fin z.N)) : ∃ (Said : Type) (R : Rings (row z ok.2.2.2.2.1 N' T most chain self Said)), R.Ok ∧ True' R w s ℓ z.κ := by
  have w0 : w ≠ 0 := by rintro rfl; simp at wide
  have : NeZero w := ⟨w0⟩
  obtain ⟨W, G⟩ := exists_galois w s w0
  obtain ⟨θ, d, θ0, pairs⟩ := G.dual
  let _ := Fintype.ofFinite (GaloisField 2 ℓ)
  have cK := card_field (n := ℓ) (by omega)
  obtain ⟨xP, hP⟩ := G.points w0 (Fin z.N ⊕ Fin z.κ) (by simpa using room)
  obtain ⟨xK, hK⟩ := field_points (Fin z.N ⊕ Fin z.κ) (GaloisField 2 ℓ) (by
    rw [cK]; simpa using room.trans (Nat.pow_le_pow_right two_pos (by omega)))
  obtain ⟨xQ, hQ⟩ := field_points (Fin z.N ⊕ Unit) Fq (by
    rw [ZMod.card]; have := ok.2.2.2.2.2; simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, q]; omega)
  let R : Rings (row z ok.2.2.2.2.1 N' T most chain self ((Fin 16 → W.P) × (Fin 16 → W.P × GaloisField 2 ℓ))) :=
    { w := w, s := s, g := T.size, κ := z.κ, wide := W, θ := θ, dual := d, V := Narrow W, finV := .ofFinite _, up := upOf W, out := outOf θ
      inn b := Ideal.Quotient.mk _ (d b), K := GaloisField 2 ℓ, gridP := gridOf xP hP, gridK := gridOf xK hK, gridQ := gridOf xQ hQ
      senders x y := firstOf x.helpers (needed x.slots y), form := .refl _ }
  obtain ⟨-, shaped⟩ := row_ok ok N' T most chain self ((Fin 16 → W.P) × (Fin 16 → W.P × GaloisField 2 ℓ))
  have send (x) (h : Sized x) (y : Row R) (n : ∀ g t, y ≠ .noise g t) : #(y.senders x) = y.need x.slots ∧ y.senders x ⊆ x.helpers := by
    obtain ⟨a, b, -⟩ := shaped.1 _ _ h.2
    cases y <;> first | exact (n _ _ rfl).elim | exact firstOf_spec (by simp only [needed]; omega)
  refine ⟨_, R, ⟨fun M κ h => ⟨h.1, h.2.1⟩, fun x h y => ?_, fun x h a t => shaped.2 x a t h, ⟨gridOf_apart xP hP, gridOf_apart xK hK, gridOf_apart xQ hQ⟩, ⟨θ0, pairs⟩,
    ⟨fun b => funext fun b' => ?_, up_out θ⟩, ⟨cK ▸ Nat.pow_le_pow_right two_pos hℓ, wide⟩, ⟨Nat.lt_size_self T,
    Nat.size_le.2 (hT.trans_lt (by norm_num))⟩, fun M κ h => (shaped.1 M κ h).2.2.1⟩, rfl, rfl, rfl, G, cK, ⟨up_injective, up_range⟩, fun x h y n => (send x h y n).1, rfl⟩
  · by_cases n : ∃ g t, y = .noise g t
    · obtain ⟨g, t, rfl⟩ := n
      exact ⟨zero_le, fun a m => by obtain ⟨t, -, rfl⟩ := mem_image.1 m; exact shaped.2 _ _ _ h⟩
    · exact (send x h y fun g t e => n ⟨g, t, e⟩).imp Eq.ge id
  · show low (show 17 ≤ 64 + s by omega) (W.tr (θ b' * d b)) = _
    rw [pairs, Pi.single_apply]; split_ifs <;> simp

/-- The rows with their rings: w = 5, 6, 8 and 8, and s = 64, 54, 40 and 40. -/
def ringed : List (Size × ℕ × ℕ) := [(⟨25, 8, 5, 13, 19⟩, 5, 64), (⟨50, 16, 9, 25, 36⟩, 6, 54), (⟨100, 33, 17, 50, 68⟩, 8, 40), (⟨200, 66, 34, 111, 133⟩, 8, 40)]
/-- All premises on messages hold beside corrupt sets of full size, and a request on all holders fits for each set of T signers. -/
def MetOnMessages (p : Profile) (w s ℓ κ : ℕ) : Prop := Met p κ ∧ ∃ R : Rings p, True' R w s ℓ κ ∧ R.Ok ∧
  ∃ (C : Finset p.Helper) (Cs : Finset p.Signer), #Cs = p.T - 1 ∧ Fine R C Cs C ∧ ∀ j, ∀ a ∈ p.self j, j ∈ Cs ↔ a ∈ C
theorem ringed_ok : ∀ y ∈ ringed, y.1.Ok ∧ y.1.N + y.1.κ ≤ 2 ^ y.2.1 ∧ y.2.1 ≤ 8 ∧ 325 ≤ y.2.1 * (y.2.2 + 1) := by simp [ringed, Size.Ok]
theorem met_of {z : Size} (ok : z.Ok) {w s ℓ : ℕ} (room : z.N + z.κ ≤ 2 ^ w) (hw : w ≤ 8) (wide : 325 ≤ w * (s + 1)) (hℓ : 256 ≤ ℓ) {N' T most : ℕ} (h1 : 1 ≤ T)
    (h2 : T ≤ N') (hT : T ≤ 256) (hm : 1 ≤ most) (chain : Bool) (self : Fin N' → Option (Fin z.N))
    (hs : ∀ j, ∀ a ∈ self j, j.val < T - 1 ↔ a.val < z.f) : ∃ Said, MetOnMessages (row z ok.2.2.2.2.1 N' T most chain self Said) w s ℓ z.κ := by
  obtain ⟨Said, R, a, b⟩ := rings_ok ok w s ℓ room hw (by omega) hℓ N' T most hT chain self
  obtain ⟨c, d⟩ := row_ok ok N' T most chain self Said
  have e : #({t | t.val < z.f} : Finset (Fin z.N)) = z.f := card_first (by unfold Size.Ok at ok; omega)
  have e' : #({t | t.val < T - 1} : Finset (Fin N')) = T - 1 := card_first (by omega)
  have lt := e'.trans_lt (Nat.sub_lt h1 one_pos)
  have m (j) (a) (u : a ∈ self j) : j ∈ ({t | t.val < T - 1} : Finset (Fin N')) ↔ a ∈ ({t | t.val < z.f} : Finset (Fin z.N)) := by simpa using hs j a u
  exact ⟨Said, ⟨c, d, rfl, ⟨_, _, e, e', ⟨c, e.le, lt⟩, m⟩, row_fits ok _ _ _ _ _ _ hm⟩, R, b, a, _, _, e', ⟨c, a, Subset.rfl, e, lt⟩, m⟩
/-- **Inside:** 9 of 25, 17 of 50, 34 of 100 and 67 of 200, for each field of 2^256 elements or more. -/
theorem inside_wire : ∀ y ∈ ringed, ∀ (ℓ most : ℕ) (chain : Bool), 256 ≤ ℓ → 1 ≤ most → ∃ p : Profile, p.N = y.1.N ∧ p.f = y.1.f ∧ p.N' = y.1.N ∧ p.T = y.1.f + 1 ∧
    p.T₁ = y.1.T₁ ∧ p.T₂ = y.1.T₂ ∧ p.most = most ∧ p.chain = chain ∧ (∀ j, ∃ a ∈ p.self j, a.val = j.val) ∧ MetOnMessages p y.2.1 y.2.2 ℓ y.1.κ := by
  intro y hy ℓ most chain hℓ hm
  obtain ⟨ok, a, b, c⟩ := ringed_ok y hy
  have : y.1.f + 1 ≤ y.1.N ∧ y.1.N ≤ 256 := by unfold Size.Ok at ok; omega
  obtain ⟨Said, h⟩ := met_of ok a b c hℓ (T := y.1.f + 1) (Nat.le_add_left ..) this.1 (this.1.trans this.2) hm chain some (by rintro j _ ⟨⟩; simp)
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j => ⟨j, rfl, rfl⟩, h⟩
/-- **Outside:** any T from 1 to 256, among any list of T or more signers. -/
theorem outside_wire : ∀ y ∈ ringed, ∀ (ℓ N' T most : ℕ) (chain : Bool), 256 ≤ ℓ → 1 ≤ T → T ≤ N' → T ≤ 256 → 1 ≤ most → ∃ p : Profile, p.N = y.1.N ∧ p.f = y.1.f ∧
    p.N' = N' ∧ p.T = T ∧ p.T₁ = y.1.T₁ ∧ p.T₂ = y.1.T₂ ∧ p.most = most ∧ p.chain = chain ∧ (∀ j, p.self j = none) ∧ MetOnMessages p y.2.1 y.2.2 ℓ y.1.κ := by
  intro y hy ℓ N' T most chain hℓ h1 h2 h3 hm
  obtain ⟨ok, a, b, c⟩ := ringed_ok y hy
  obtain ⟨Said, h⟩ := met_of ok a b c hℓ h1 h2 h3 hm chain (fun _ => none) nofun
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, h⟩

end LargeFew.Witness
