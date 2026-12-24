import Refine.NunatakCores.Proof.View.Limits
import Refine.Mldsa.Proof.Ring
/-! # Words at places, and the low part -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
open Fips204 (R Rq ml65 real power2Round w1Encode toRq sampleInBall)
open Refine.Mldsa (vi vq rq si centre1 norm1 intProduct AllUnder AllRed used ballLoop)
variable {L : view.Limits} {p : Profile} {t : Vector Rq 6}

theorem cast32 (x : U32) : lift (UScalar.hcast .I64 x) ⦃ y => y.val = x.val ⦄ := UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)
theorem castSize (x : Usize) (h : x.val < 2 ^ 32) : lift (UScalar.hcast .I64 x) ⦃ y => y.val = x.val ⦄ :=
  UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)
theorem castQ : lift (UScalar.hcast .I64 mldsa.ring.Q) ⦃ y => y.val = 8380417 ⦄ :=
  spec_mono (cast32 _) fun y h => by rw [h]; simp [mldsa.ring.Q]
theorem widen (x : I32) : lift (IScalar.cast .I64 x) ⦃ y => y.val = x.val ⦄ := IScalar.cast_inBounds_spec .I64 x (by scalar_tac)
theorem G_val : profile.G.val = 523776 := by simp [profile.G]
theorem BETA_val : profile.BETA.val = 196 := by simp [profile.BETA]
theorem BOUND_val : profile.BOUND.val = 524091 := by simp [profile.BOUND]
theorem NONCE_val : profile.NONCE.val = 1280 := by simp [profile.NONCE]
theorem CORE_val : profile.CORE.val = 1536 := by simp [profile.CORE]
@[step] theorem GAMMA2_spec : view.GAMMA2 ⦃ r => r.val = 261888 ⦄ := by
  unfold view.GAMMA2
  have := G_val
  step as ⟨a, b⟩
  rw [b, this]; rfl
theorem place_vq' (v : List Mldsa.Poly) {n l : ℕ} (h : l < 256 * n) : place (vq v n) l = (((v[l / 256]!).val[l % 256]!).val : Fq) := by
  have h1 : l / 256 < n := by omega
  have h2 : l % 256 < 256 := by omega
  unfold place
  rw [getElem!_pos (vq v n) _ h1, Mldsa.vq_getElem v n _ h1, getElem!_pos (rq _) _ h2, rq, Vector.getElem_ofFn]
theorem place_vi' (v : List Mldsa.Poly) {n l : ℕ} (h : l < 256 * n) : place (vi v n) l = (((v[l / 256]!).val[l % 256]!).val : ℤ) := by
  have h1 : l / 256 < n := by omega
  have h2 : l % 256 < 256 := by omega
  unfold place
  rw [getElem!_pos (vi v n) _ h1, vi, Vector.getElem_ofFn, getElem!_pos (Mldsa.ri _) _ h2, Mldsa.ri_getElem _ _ h2]
theorem place_vq_val {v : List Mldsa.Poly} {n l : ℕ} (hv : AllRed v n) (h : l < 256 * n) :
    (place (vq v n) l).val = ((v[l / 256]!).val[l % 256]!).val := by
  rw [place_vq' v h]
  exact ZMod.val_natCast_of_lt (hv.2 _ (by omega) _ (by omega))
/-- The word at place l of an array of polynomials. -/
theorem word_spec {β : Type} {N : Usize} (v : Array Mldsa.Poly N) (l : Usize) (h : l.val < 256 * N.val) {f : U32 → Result β} {post : β → Prop}
    (hf : f ((v.val[l.val / 256]!).val[l.val % 256]!) ⦃ post ⦄) :
    (do let i ← l / 256#usize; let j ← l % 256#usize; let a ← v.index_usize i; let x ← a.index_usize j; f x) ⦃ post ⦄ := by
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  refine spec_bind (Mldsa.read_spec v i (by omega)) fun a ha => ?_
  refine spec_bind (Mldsa.read_spec a j (by simp; omega)) fun x hx => ?_
  rw [hx, ha, hi, hj]; exact hf
theorem nats_get {ty : UScalarTy} (v : List (UScalar ty)) {i : ℕ} (h : i < v.length) : (nats v)[i]! = v[i].val := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp [nats]
theorem lowPart_range (s : Shown) (l : ℕ) : 0 ≤ lowPart s l ∧ lowPart s l < 8380417 := by
  unfold lowPart
  have : (place s.low l + (s.x0[l]! : ℕ)).val < 8380417 := ZMod.val_lt _
  omega
@[step] theorem low_part_spec (v : view.View) (l : Usize) (hv : FitView v) (hl : l.val < 1536) :
    view.View.low_part v l ⦃ r => r.val = lowPart (shown v) l.val ⦄ := by
  unfold view.View.low_part
  refine word_spec v.low l (by simpa using hl) ?_
  have h0 := hv.x0.1
  step as ⟨x, hx⟩
  have hx' : x.val < q := hv.x0.2 _ (by rw [hx]; exact List.getElem_mem _)
  refine spec_bind (Mldsa.add_spec _ _ (hv.low.2 _ (by omega) _ (by omega)) hx') fun r hr => ?_
  refine spec_mono (cast32 r) fun y hy => ?_
  rw [hy, lowPart]
  simp only [shown]
  rw [place_vq' _ (by omega), nats_get _ (by omega), ← hx, ← hr.2, ZMod.val_natCast_of_lt hr.1]
theorem ceil16 (a : ℤ) : ⌈((a : ℤ) / 16 : ℚ)⌉ = -(-a / 16) := by simpa using Rat.ceil_intCast_div_natCast a 16
@[step] theorem ends_spec (v : view.View) (l : Usize) (h : Row p) (hL : IsLimits L p t) (hv : FitView v) (hl : l.val < 1536) :
    view.View.ends v L l ⦃ a b => (a.val, b.val) = ends p (shown v) l.val ∧ |a.val| < 2 ^ 22 ∧ |b.val| < 2 ^ 22 ⦄ := by
  unfold view.View.ends
  have r := lowPart_range (shown v) l.val
  have g := G_val
  step as ⟨i, hi⟩
  refine word_spec v.w1 l (by simpa using hl) ?_
  have hw : ((v.w1.val[l.val / 256]!).val[l.val % 256]!).val < 16 := hv.w1.2 _ (by omega) _ (by omega)
  have ew : place (shown v).w1 l.val = ((v.w1.val[l.val / 256]!).val[l.val % 256]!).val := place_vi' _ (by omega)
  generalize (v.w1.val[l.val / 256]!).val[l.val % 256]! = w at hw ew
  refine spec_bind (cast32 w) fun i4 h4 => ?_
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨x, hx⟩
  have ex : x.val = lowPart (shown v) l.val + place (shown v).w1 l.val - 8 * G := by rw [ew]; unfold G; omega
  rw [hL.profile]
  step as ⟨b, hb⟩
  unfold ends
  rw [← ex]
  split
  · step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    rw [if_pos (hb.1 ‹_›), h7, h8, Int.shiftRight_eq_div_pow]
    refine ⟨rfl, ?_, ?_⟩ <;> (rw [abs_lt]; omega)
  · have e : p.form = .Exact := by
      have := mt hb.2 ‹_›
      revert this; cases p.form <;> simp
    step as ⟨y, hy⟩
    obtain ⟨y1, y2, c0, c⟩ := y
    have hc : c.val = (atCore p l.val).centres.2 := by rw [← hy]; rfl
    have sm := (h.atCore_small l.val).2.2.2.2.2
    rw [← hc, abs_lt] at sm
    have ms := h.maskSum_le
    have fl := h.f_le
    dsimp only
    step as ⟨i7, h7⟩
    rw [Int.shiftRight_eq_div_pow] at h7
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    unfold T at h9
    refine spec_bind (castSize i9 (by omega)) fun i10 h10 => ?_
    step as ⟨i11, h11⟩
    step as ⟨i12, h12⟩
    step as ⟨i13, h13⟩
    rw [Int.shiftRight_eq_div_pow] at h13
    step as ⟨i14, h14⟩
    step as ⟨i15', i15, h15', h15⟩
    step as ⟨i16, h16⟩
    step as ⟨i17, h17⟩
    rw [if_neg (by rw [e]; simp), ceil16, ← hc]
    unfold T
    refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩ <;> (try rw [abs_lt]) <;> (try dsimp only) <;> omega

end Refine.NunatakCores.Proof
