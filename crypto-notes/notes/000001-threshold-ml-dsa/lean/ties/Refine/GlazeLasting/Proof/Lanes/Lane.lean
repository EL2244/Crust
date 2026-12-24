import Refine.GlazeLasting.Proof.Lanes.Places
/-! # One lane, on numbered values -/
noncomputable section
namespace Refine.GlazeLasting.Lanes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical
open Glaze (F Four Runs Flow cshake stream firstKept draws)
open Glaze.Argument (sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Coin (Has word_zero word_one)

open _root_.Glaze.Lasting (root)
open Finset

section
variable (L : Layout) (φ ψ ω q t : ℕ → F)
/-- The weighted sum of the formulas at atom x, the scale, and the factors on the squares of the masks. -/
def sumAt (x : ℕ) : F := ∑ j ∈ range (L.masks + 1), ψ j * φ (j * L.atoms + x)
def times : F := if L.masks / 2 < Nat.count (fun j => ¬ IsSquare (sumAt L φ ψ (L.one + 1 + j))) L.masks then 7 else 1
def gAt (j : ℕ) : F := times L φ ψ * sumAt L φ ψ (L.one + 1 + j)
def placeAt : ℕ → ℕ := placeOf L.sources L.masks fun j => ¬ IsSquare (gAt L φ ψ j)
def scaleAt (s : ℕ) : F := if s < L.sources then ω s else
  root (if ¬ IsSquare (gAt L φ ψ (s - L.sources)) then gAt L φ ψ (s - L.sources) * 7⁻¹ else gAt L φ ψ (s - L.sources))
def constantOf : F := times L φ ψ * (∑ j ∈ range (L.masks + 1), ψ j * t j - sumAt L φ ψ L.one) +
  ∑ s ∈ range L.sources, L.weight (placeAt L φ ψ s) * ω s * ω s * q s
end

theorem vec_at {v : alloc.vec.Vec U64} {n f} (h : Has v.val n f) (i : Usize) (hi : i.val < n) :
    v.index_usize i ⦃ r => Word r (f i.val) ⦄ := by
  have := h.1
  step as ⟨r, hr⟩
  rw [hr]; exact h.get _
theorem slice_at {v : Slice U64} {n f} (h : Has v.val n f) (i : Usize) (hi : i.val < n) : Slice.index_usize v i ⦃ r => Word r (f i.val) ⦄ := by
  have := h.1
  step as ⟨r, hr⟩
  rw [hr]; exact h.get _

variable {l : layout.Layout} {L : Layout} {φ ψ ω q t : ℕ → F} {forms squares opened psi omega : Slice U64} {nq nt : ℕ}
theorem row_spec (h : L.Fits) (hf : Has forms.val ((L.masks + 1) * L.atoms) φ) (hp : Has psi.val (L.masks + 1) ψ) (width j : Usize) (hw : width.val = L.atoms)
    (hj : j.val < L.masks + 1) {sum f} (hs : Has sum.val L.atoms f) :
    claims.lane_loop0_loop0 ⟨0#usize, width⟩ forms psi width sum j ⦃ r => Has r.val L.atoms fun x => f x + ψ j.val * φ (j.val * L.atoms + x) ⦄ := by
  have := h.atoms_le; have := h.masks_le
  have b := Nat.mul_le_mul_right L.atoms (Nat.succ_le_of_lt hj)
  have b' : (L.masks + 1) * L.atoms ≤ 62 * 154 := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.succ_mul] at b
  unfold claims.lane_loop0_loop0
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => Has v.val L.atoms fun x => if x < k then f x + ψ j.val * φ (j.val * L.atoms + x) else f x) _ _ _ _
    (by simp) (hs.congr (by simp)) ?_ ?_
  · intro i it it' v hi e hv
    have := hv.1
    simp only [claims.lane_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_at hv i (by omega) as ⟨a, ha⟩
    step with slice_at hp j hj as ⟨a1, ha1⟩
    step as ⟨i1, hi1⟩
    rw [hw] at hi1
    step as ⟨i2, hi2⟩
    step with slice_at hf i2 (by omega) as ⟨a2, ha2⟩
    step with MoulinUnaided.fp_mul ha1 ha2 as ⟨a3, ha3⟩
    step with MoulinUnaided.fp_add ha ha3 as ⟨a4, ha4⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine (hv.set i.val ha4).congr fun x hx => ?_
    by_cases c : x = i.val
    · subst c; simp [hi2, hi1]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' v e hv
    simp only [claims.lane_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hv.congr fun x hx => if_pos (by omega)⟩
theorem sums_spec (h : L.Fits) (hf : Has forms.val ((L.masks + 1) * L.atoms) φ) (hp : Has psi.val (L.masks + 1) ψ) (ht : Has opened.val nt t)
    (hn : L.masks + 1 ≤ nt) (width m : Usize) (hw : width.val = L.atoms) (hm : m.val = L.masks + 1) {sum} (hs : Has sum.val L.atoms fun _ => 0) :
    claims.lane_loop0 ⟨0#usize, m⟩ forms opened psi width sum moulin_core.field.Fp.ZERO ⦃ r =>
      Has r.1.val L.atoms (sumAt L φ ψ) ∧ Word r.2 (∑ j ∈ range (L.masks + 1), ψ j * t j) ⦄ := by
  unfold claims.lane_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec U64 × U64) => Has x.1.val L.atoms (fun x => ∑ j ∈ range k, ψ j * φ (j * L.atoms + x)) ∧
    Word x.2 (∑ j ∈ range k, ψ j * t j)) _ _ _ _ (by simp) ⟨hs.congr (by simp), by simpa using word_zero⟩ ?_ ?_
  · rintro j it it' ⟨v, total⟩ hj e ⟨h1, h2⟩
    simp only [claims.lane_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with row_spec h hf hp width j hw (by omega) h1 as ⟨v1, hv1⟩
    step with slice_at hp j (by omega) as ⟨a1, ha1⟩
    step with slice_at ht j (by omega) as ⟨a2, ha2⟩
    step with MoulinUnaided.fp_mul ha1 ha2 as ⟨a3, ha3⟩
    step with MoulinUnaided.fp_add h2 ha3 as ⟨a4, ha4⟩
    exact ⟨_, rfl, hv1.congr fun x _ => (sum_range_succ ..).symm, Coin.Word.congr ha4 (sum_range_succ ..).symm⟩
  · rintro it it' ⟨v, total⟩ e hv
    simp only [claims.lane_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm] at hv⟩
variable {sum : alloc.vec.Vec U64} {σ : ℕ → F} {all m : Usize}
theorem counted_spec (h : L.Fits) (hs : Has sum.val L.atoms σ) (ha : all.val = L.squares) (hm : m.val = L.masks) :
    claims.lane_loop1 ⟨0#usize, m⟩ all sum 0#usize ⦃ r => r.val = Nat.count (fun j => ¬ IsSquare (σ (L.one + 1 + j))) L.masks ⦄ := by
  have := h.atoms_le
  unfold Layout.atoms Layout.one at *
  unfold claims.lane_loop1
  refine index_loop _ (fun k (x : Usize) => x.val = Nat.count (fun j => ¬ IsSquare (σ (L.squares + 1 + 1 + j))) k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' c hj e hc
    have := Nat.count_le (p := fun j => ¬ IsSquare (σ (L.squares + 1 + 1 + j))) (n := j.val)
    simp only [claims.lane_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with vec_at hs i1 (by omega) as ⟨a, ha⟩
    step with no_square_spec ha as ⟨b, hb⟩
    rw [show i1.val = L.squares + 1 + 1 + j.val by omega] at hb
    have e2 : (UScalar.cast_fromBool .Usize b).val = if ¬ IsSquare (σ (L.squares + 1 + 1 + j.val)) then 1 else 0 := by
      cases b
      · rw [if_neg fun x => nomatch hb.2 x, UScalar.cast_fromBool_val_eq]; rfl
      · rw [if_pos (hb.1 rfl), UScalar.cast_fromBool_val_eq]; rfl
    have := usize_big
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (Usize.add_spec (by rw [e2]; split <;> omega)) fun c1 hc1 => (spec_ok _).2 ?_
    exact ⟨_, rfl, by rw [Nat.count_succ, hc1, hc, e2]⟩
  · intro it it' c e hc
    simp only [claims.lane_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm] at hc⟩
theorem odd_spec (h : L.Fits) (hs : Has sum.val L.atoms σ) (ha : all.val = L.squares) (hm : m.val = L.masks) {w y} (hw : Word w y) {v} (hv : v.val = []) :
    claims.lane_loop2 ⟨0#usize, m⟩ all sum w v ⦃ r => r.val.length = L.masks ∧ ∀ j < L.masks, r.val[j]! = true ↔ ¬ IsSquare (y * σ (L.one + 1 + j)) ⦄ := by
  have := h.atoms_le
  unfold Layout.atoms Layout.one at *
  unfold claims.lane_loop2
  refine index_loop _ (fun k (x : alloc.vec.Vec Bool) => x.val.length = k ∧ ∀ j < k, x.val[j]! = true ↔ ¬ IsSquare (y * σ (L.squares + 1 + 1 + j))) _ _ _ _
    (by simp) (by simp [hv]) ?_ ?_
  · rintro j it it' c hj e ⟨h1, h2⟩
    simp only [claims.lane_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with vec_at hs i1 (by omega) as ⟨a, ha⟩
    step with MoulinUnaided.fp_mul hw ha as ⟨a1, ha1⟩
    step with no_square_spec ha1 as ⟨b, hb⟩
    rw [show i1.val = L.squares + 1 + 1 + j.val by omega] at hb
    step as ⟨c1, hc1⟩
    refine ⟨_, rfl, by simp [hc1, h1], fun x hx => ?_⟩
    rw [hc1]
    by_cases c : x = j.val
    · subst c; rw [← hb, ← h1]; simp
    · rw [← h2 x (by omega), getElem!_pos _ x (by simp; omega), getElem!_pos _ x (by omega), List.getElem_append_left]
  · intro it it' c e hc
    simp only [claims.lane_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm] at hc⟩
theorem constant_spec (h : LayoutIs l L) (hq : Has squares.val nq q) (hn : L.sources ≤ nq) (ho : Has omega.val L.sources ω) {place : alloc.vec.Vec Usize} {pl : ℕ → ℕ}
    (hp : place.val.length = L.squares ∧ ∀ s < L.squares, place.val[s]!.val = pl s) {ns : Usize} (hs : ns.val = L.sources) {c y} (hc : Word c y) :
    claims.lane_loop3 ⟨0#usize, ns⟩ l squares omega place c ⦃ r => Word r (y + ∑ s ∈ range L.sources, L.weight (pl s) * ω s * ω s * q s) ⦄ := by
  have sq : L.squares = L.sources + L.masks := rfl
  unfold claims.lane_loop3
  refine index_loop _ (fun k (x : U64) => Word x (y + ∑ s ∈ range k, L.weight (pl s) * ω s * ω s * q s)) _ _ _ _ (by simp) (by simpa using hc) ?_ ?_
  · intro j it it' c hj e hc
    have := hp.1
    simp only [claims.lane_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    have ei : i.val = pl j.val := by rw [← hp.2 j (by omega), hi, getElem!_pos _ _ (by omega)]
    step with Coin.weight_spec h i as ⟨a, ha⟩
    step with slice_at ho j (by omega) as ⟨a1, ha1⟩
    step with MoulinUnaided.fp_mul ha ha1 as ⟨a2, ha2⟩
    step with slice_at ho j (by omega) as ⟨a3, ha3⟩
    step with MoulinUnaided.fp_mul ha2 ha3 as ⟨a4, ha4⟩
    step with slice_at hq j (by omega) as ⟨a5, ha5⟩
    step with MoulinUnaided.fp_mul ha4 ha5 as ⟨a6, ha6⟩
    step with MoulinUnaided.fp_add hc ha6 as ⟨a7, ha7⟩
    exact ⟨_, rfl, Coin.Word.congr ha7 (by rw [sum_range_succ, ei, add_assoc])⟩
  · intro it it' c e hc
    simp only [claims.lane_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hs] at hc⟩
theorem scale_spec (h : L.Fits) (hs : Has sum.val L.atoms σ) (ha : all.val = L.squares) (hm : m.val = L.masks) {w y} (hw : Word w y) {odd : alloc.vec.Vec Bool}
    (ho : odd.val.length = L.masks ∧ ∀ j < L.masks, odd.val[j]! = true ↔ ¬ IsSquare (y * σ (L.one + 1 + j))) {v} (hv : Has v.val L.sources ω) {u}
    (hu : Word u (7⁻¹ : F)) : claims.lane_loop4 ⟨0#usize, m⟩ all sum w odd v u ⦃ r => Has r.val L.squares fun s => if s < L.sources then ω s else
      root (if ¬ IsSquare (y * σ (L.one + 1 + (s - L.sources))) then y * σ (L.one + 1 + (s - L.sources)) * 7⁻¹ else y * σ (L.one + 1 + (s - L.sources))) ⦄ := by
  have := h.atoms_le
  have sq : L.squares = L.sources + L.masks := rfl
  unfold Layout.atoms Layout.one at *
  unfold claims.lane_loop4
  generalize hg : (fun s => if s < L.sources then ω s else root (if ¬ IsSquare (y * σ (L.squares + 1 + 1 + (s - L.sources))) then
    y * σ (L.squares + 1 + 1 + (s - L.sources)) * 7⁻¹ else y * σ (L.squares + 1 + 1 + (s - L.sources)))) = g
  refine index_loop _ (fun k (x : alloc.vec.Vec U64) => Has x.val (L.sources + k) g) _ _ _ _ (by simp) (hv.congr fun i hi => by simp [← hg, show i < L.sources from hi]) ?_ ?_
  · intro j it it' c hj e hc
    have := hc.1; have := ho.1
    simp only [claims.lane_loop4.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with vec_at hs i1 (by omega) as ⟨a, ha⟩
    rw [show i1.val = L.squares + 1 + 1 + j.val by omega] at ha
    step with MoulinUnaided.fp_mul hw ha as ⟨a1, ha1⟩
    step as ⟨b, hb⟩
    have hb' : b = true ↔ ¬ IsSquare (y * σ (L.squares + 1 + 1 + j.val)) := by rw [← ho.2 j (by omega), hb, getElem!_pos _ _ (by omega)]
    split
    · rename_i c1
      step with MoulinUnaided.fp_mul ha1 hu as ⟨a2, ha2⟩
      step with root_spec ha2 as ⟨a3, ha3⟩
      step as ⟨c1, hc1⟩
      refine ⟨_, rfl, hc1 ▸ hc.push (Coin.Word.congr ha3 ?_)⟩
      simp [← hg, hb'.1 ‹_›]
    · rename_i c1
      step with root_spec ha1 as ⟨a3, ha3⟩
      step as ⟨c1, hc1⟩
      refine ⟨_, rfl, hc1 ▸ hc.push (Coin.Word.congr ha3 ?_)⟩
      simp [← hg, not_not.1 fun x => ‹¬ b = true› (hb'.2 x)]
  · intro it it' c e hc
    simp only [claims.lane_loop4.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm] at hc⟩
theorem linear_spec (h : L.Fits) (hs : Has sum.val L.atoms σ) (hm : m.val = L.squares + 1) {w y} (hw : Word w y) {v} (hv : v.val = []) :
    claims.lane_loop5 ⟨0#usize, m⟩ sum w v ⦃ r => Has r.val (L.squares + 1) fun s => -(y * σ s) ⦄ := by
  have := h.atoms_le
  unfold Layout.atoms Layout.one at *
  unfold claims.lane_loop5
  refine index_loop _ (fun k (x : alloc.vec.Vec U64) => Has x.val k fun s => -(y * σ s)) _ _ _ _ (by simp) (hv ▸ Has.nil) ?_ ?_
  · intro j it it' c hj e hc
    have := hc.1
    simp only [claims.lane_loop5.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_at hs j (by omega) as ⟨a, ha⟩
    step with MoulinUnaided.fp_mul hw ha as ⟨a1, ha1⟩
    step with MoulinUnaided.fp_neg ha1 as ⟨a2, ha2⟩
    step as ⟨c1, hc1⟩
    exact ⟨_, rfl, hc1 ▸ hc.push ha2⟩
  · intro it it' c e hc
    simp only [claims.lane_loop5.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm] at hc⟩

theorem lane_spec (h : LayoutIs l L) (hf : Has forms.val ((L.masks + 1) * L.atoms) φ) (hq : Has squares.val nq q) (hn : L.sources ≤ nq) (ht : Has opened.val nt t)
    (hn' : L.masks + 1 ≤ nt) (hp : Has psi.val (L.masks + 1) ψ) (ho : Has omega.val L.sources ω) :
    claims.lane l forms squares opened psi omega ⦃ x => Has x.scale.val L.squares (scaleAt L φ ψ ω) ∧
      (x.place.val.length = L.squares ∧ ∀ s < L.squares, x.place.val[s]!.val = placeAt L φ ψ s) ∧
      Has x.linear.val (L.squares + 1) (fun s => -(times L φ ψ * sumAt L φ ψ s)) ∧ Word x.constant (constantOf L φ ψ ω q t) ⦄ := by
  have := h.fits.atoms_le
  have ea : L.atoms = L.squares + 2 + L.masks := rfl
  unfold claims.lane
  step with Coin.sources_spec h as ⟨ns, hns⟩
  step with Coin.masks_spec h as ⟨m, hm⟩
  step with Coin.squares_spec h as ⟨all, ha⟩
  step as ⟨i, hi⟩
  step as ⟨width, hw⟩
  have hw : width.val = L.atoms := by omega
  step with Coin.zeros_spec width as ⟨sum, hsum⟩
  step as ⟨i1, hi1⟩
  refine spec_bind (sums_spec h.fits hf hp ht hn' width i1 hw (by omega) (hw ▸ hsum)) ?_
  rintro ⟨sum1, total⟩ ⟨hs, htot⟩
  step with counted_spec h.fits hs ha hm as ⟨c, hc⟩
  step with Coin.sevens_spec h as ⟨i2, hi2⟩
  refine spec_bind (Pₘ := fun w => Word w (times L φ ψ)) ?_ fun w hw => ?_
  · unfold times
    split
    · rw [if_pos (by scalar_tac)]; exact Coin.seven_spec
    · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 word_one
  step with odd_spec h.fits hs ha hm hw (with_capacity_val _) as ⟨odd, ho1, ho2⟩
  step with places_spec h odd.deref (fun j => ¬ IsSquare (gAt L φ ψ j)) (by rw [deref_val]; exact ho1) (by rw [deref_val]; exact ho2) as ⟨place, hp1, hp2⟩
  refine spec_bind (Pₘ := fun v => v.val = omega.val) (spec_mono (alloc.slice.Slice.to_vec_spec _ _ fun _ _ => rfl) fun v hv => by rw [hv]; rfl) fun scale hsc => ?_
  step with Coin.seven_spec as ⟨f, hf7⟩
  step with Refine.Moulin.fp_inv_spec f hf7.okp.1 as ⟨u, u1, u2⟩
  have hu : Word u (7⁻¹ : F) := .ofp ⟨u1, by rw [u2, hf7.okp.2]⟩
  step as ⟨i3, hi3⟩
  step with vec_at hs i3 (by omega) as ⟨f1, hf1⟩
  step with MoulinUnaided.fp_sub htot hf1 as ⟨f2, hf2⟩
  step with MoulinUnaided.fp_mul hw hf2 as ⟨c0, hc0⟩
  step with constant_spec h hq hn ho ⟨hp1, hp2⟩ hns hc0 as ⟨c1, hc1⟩
  step with scale_spec h.fits hs ha hm hw ⟨ho1, ho2⟩ (hsc ▸ ho) hu as ⟨scale1, hs1⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step with linear_spec (m := i5) h.fits hs (by omega) hw (with_capacity_val _) as ⟨lin, hlin⟩
  exact ⟨hs1, hp1, hp2, hlin, Coin.Word.congr hc1 (by rw [show i3.val = L.one by unfold Layout.one; omega]; rfl)⟩

end Refine.GlazeLasting.Lanes
