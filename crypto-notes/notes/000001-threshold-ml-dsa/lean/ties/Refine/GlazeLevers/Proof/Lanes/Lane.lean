import Refine.GlazeLevers.Proof.Lanes.Reduced
/-! # One lane -/
noncomputable section
namespace Refine.GlazeLevers.Lanes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_levers Classical
open Glaze (F Four Runs Flow Words64 cshake stream draws)
open Glaze.Argument (sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (TermsAre Terms nonzero Check.ClaimsAre Check.ClaimIs)
open GlazeLasting.Coin (Has word_zero word_one)
open GlazeLasting.Lanes (placeOf vec_at slice_at vec_get terms_push minus_one while_draws firstKept_lt draw_p_runs nonzero_eq unit claims_push mapM_eq)
open _root_.Glaze.Lasting (root)
open Finset

variable {l : layout.Layout} {L : Layout} {φ ψ ω q t : ℕ → F} {forms squares opened psi omega : Slice U64} {nq nt : ℕ}
theorem row_spec (h : L.Good) (hf : Has forms.val ((L.masks + 1) * L.atoms) φ) (hp : Has psi.val (L.masks + 1) ψ) (width j : Usize) (hw : width.val = L.atoms)
    (hj : j.val < L.masks + 1) {sum f} (hs : Has sum.val L.atoms f) :
    claims.lane_loop0_loop0 ⟨0#usize, width⟩ forms psi width sum j ⦃ r => Has r.val L.atoms fun x => f x + ψ j.val * φ (j.val * L.atoms + x) ⦄ := by
  have := h.atoms_le; have := h.masks_le
  have b := Nat.mul_le_mul_right L.atoms (Nat.succ_le_of_lt hj)
  have b' : (L.masks + 1) * L.atoms ≤ 62 * 185 := Nat.mul_le_mul (by omega) (by omega)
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
theorem sums_spec (h : L.Good) (hf : Has forms.val ((L.masks + 1) * L.atoms) φ) (hp : Has psi.val (L.masks + 1) ψ) (ht : Has opened.val nt t)
    (hn : L.masks + 1 ≤ nt) (width m : Usize) (hw : width.val = L.atoms) (hm : m.val = L.masks + 1) {sum} (hs : Has sum.val L.atoms fun _ => 0) :
    claims.lane_loop0 ⟨0#usize, m⟩ forms opened psi width sum moulin_core.field.Fp.ZERO ⦃ r =>
      Has r.1.val L.atoms (fun x => ∑ j ∈ range (L.masks + 1), ψ j * φ (j * L.atoms + x)) ∧ Word r.2 (∑ j ∈ range (L.masks + 1), ψ j * t j) ⦄ := by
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
    exact ⟨_, rfl, hv1.congr fun x _ => (sum_range_succ ..).symm, GlazeLasting.Coin.Word.congr ha4 (sum_range_succ ..).symm⟩
  · rintro it it' ⟨v, total⟩ e hv
    simp only [claims.lane_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm] at hv⟩
variable {sum : alloc.vec.Vec U64} {σ : ℕ → F} {all m : Usize}
theorem counted_spec (h : L.Good) (hs : Has sum.val L.atoms σ) (ha : all.val = L.squares) (hm : m.val = L.masks) :
    claims.lane_loop1 ⟨0#usize, m⟩ all sum 0#usize ⦃ r => r.val = Nat.count (fun j => ¬ IsSquare (σ (L.one + 1 + j))) L.masks ⦄ := by
  have := h.atoms_le
  unfold Layout.atoms Layout.crossed Layout.one at *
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
theorem odd_spec (h : L.Good) (hs : Has sum.val L.atoms σ) (ha : all.val = L.squares) (hm : m.val = L.masks) {v} (hv : v.val = []) :
    claims.lane_loop3 ⟨0#usize, m⟩ all sum v ⦃ r => r.val.length = L.masks ∧ ∀ j < L.masks, r.val[j]! = true ↔ ¬ IsSquare (σ (L.one + 1 + j)) ⦄ := by
  have := h.atoms_le
  unfold Layout.atoms Layout.crossed Layout.one at *
  unfold claims.lane_loop3
  refine index_loop _ (fun k (x : alloc.vec.Vec Bool) => x.val.length = k ∧ ∀ j < k, x.val[j]! = true ↔ ¬ IsSquare (σ (L.squares + 1 + 1 + j))) _ _ _ _
    (by simp) (by simp [hv]) ?_ ?_
  · rintro j it it' c hj e ⟨h1, h2⟩
    simp only [claims.lane_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with vec_at hs i1 (by omega) as ⟨a, ha⟩
    step with no_square_spec ha as ⟨b, hb⟩
    rw [show i1.val = L.squares + 1 + 1 + j.val by omega] at hb
    step as ⟨c1, hc1⟩
    refine ⟨_, rfl, by simp [hc1, h1], fun x hx => ?_⟩
    rw [hc1]
    by_cases c : x = j.val
    · subst c; rw [← hb, ← h1]; simp
    · rw [← h2 x (by omega), getElem!_pos _ x (by simp; omega), getElem!_pos _ x (by omega), List.getElem_append_left]
  · intro it it' c e hc
    simp only [claims.lane_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm] at hc⟩
theorem linear_spec (h : L.Good) (hs : Has sum.val L.atoms σ) (hm : m.val = L.squares + 1) {v} (hv : v.val = []) :
    claims.lane_loop7 ⟨0#usize, m⟩ sum v ⦃ r => Has r.val (L.squares + 1) fun s => -σ s ⦄ := by
  have := h.atoms_le
  unfold Layout.atoms Layout.crossed Layout.one at *
  unfold claims.lane_loop7
  refine index_loop _ (fun k (x : alloc.vec.Vec U64) => Has x.val k fun s => -σ s) _ _ _ _ (by simp) (hv ▸ Has.nil) ?_ ?_
  · intro j it it' c hj e hc
    have := hc.1
    simp only [claims.lane_loop7.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_at hs j (by omega) as ⟨a, ha⟩
    step with MoulinUnaided.fp_neg ha as ⟨a2, ha2⟩
    step as ⟨c1, hc1⟩
    exact ⟨_, rfl, hc1 ▸ hc.push ha2⟩
  · intro it it' c e hc
    simp only [claims.lane_loop7.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm] at hc⟩

theorem scaled_spec {n} (hs : Has sum.val n σ) (hm : m.val = n) {x y} (hx : Word x y) : claims.lane_loop2 ⟨0#usize, m⟩ sum x ⦃ r => Has r.val n fun i => y * σ i ⦄ := by
  unfold claims.lane_loop2
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => Has v.val n fun i => if i < k then y * σ i else σ i) _ _ _ _ (by simp) (hs.congr (by simp)) ?_ ?_
  · intro i it it' v hi e hv
    have := hv.1
    simp only [claims.lane_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_at hv i (by omega) as ⟨a, ha⟩; step with MoulinUnaided.fp_mul hx ha as ⟨a1, ha1⟩; step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine (hv.set i.val ha1).congr fun j _ => ?_
    by_cases c : j = i.val
    · subst c; simp
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' v e hv
    simp only [claims.lane_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hv.congr fun x hx => if_pos (by omega)⟩
theorem weights_spec (h : LayoutIs l L) {place : alloc.vec.Vec Usize} {pl : ℕ → ℕ} (hp : place.val.length = L.squares ∧ ∀ s < L.squares, place.val[s]!.val = pl s)
    (hm : m.val = L.sources) {v} (hv : v.val = []) : claims.lane_loop4 ⟨0#usize, m⟩ l place v ⦃ r => Has r.val L.sources fun s => L.weight (pl s) ⦄ := by
  have sq : L.squares = L.sources + L.masks := rfl
  have := h.good.sources_le
  unfold claims.lane_loop4
  refine index_loop _ (fun k (x : alloc.vec.Vec U64) => Has x.val k fun s => L.weight (pl s)) _ _ _ _ (by simp) (hv ▸ Has.nil) ?_ ?_
  · intro j it it' c hj e hc
    have := hc.1; have := hp.1
    simp only [claims.lane_loop4.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    have ei : i.val = pl j.val := by rw [← hp.2 j (by omega), hi, getElem!_pos _ _ (by omega)]
    step with weight_spec h i as ⟨a, ha⟩; step as ⟨c1, hc1⟩
    exact ⟨_, rfl, hc1 ▸ hc.push (ei ▸ ha)⟩
  · intro it it' c e hc
    simp only [claims.lane_loop4.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm] at hc⟩
theorem constant_spec {n} (hq : Has squares.val nq q) (hn : n ≤ nq) (hs : Has sum.val n σ) (hm : m.val = n) {c y} (hc : Word c y) :
    claims.lane_loop5 ⟨0#usize, m⟩ squares sum c ⦃ r => Word r (y + ∑ s ∈ range n, σ s * q s) ⦄ := by
  unfold claims.lane_loop5
  refine index_loop _ (fun k (x : U64) => Word x (y + ∑ s ∈ range k, σ s * q s)) _ _ _ _ (by simp) (by simpa using hc) ?_ ?_
  · intro j it it' c hj e hc
    simp only [claims.lane_loop5.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with vec_at hs j (by omega) as ⟨a, ha⟩; step with slice_at hq j (by omega) as ⟨a1, ha1⟩
    step with MoulinUnaided.fp_mul ha ha1 as ⟨a2, ha2⟩; step with MoulinUnaided.fp_add hc ha2 as ⟨a3, ha3⟩
    exact ⟨_, rfl, GlazeLasting.Coin.Word.congr ha3 (by rw [sum_range_succ, add_assoc])⟩
  · intro it it' c e hc
    simp only [claims.lane_loop5.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm] at hc⟩
theorem masks_spec (h : L.Good) (hs : Has sum.val L.atoms σ) (ha : all.val = L.squares) (hm : m.val = L.masks) {ns : Usize} (hn : ns.val = L.sources) {odd : alloc.vec.Vec Bool}
    (ho : odd.val.length = L.masks ∧ ∀ j < L.masks, odd.val[j]! = true ↔ ¬ IsSquare (σ (L.one + 1 + j))) {v f} (hv : Forms v.val L.sources f) {u}
    (hu : Word u (7⁻¹ : F)) : claims.lane_loop6 ⟨0#usize, m⟩ ns all sum odd u v ⦃ r => Forms r.val L.squares fun s => if s < L.sources then f s else
      let x := σ (L.one + 1 + (s - L.sources)); [(s, root (if IsSquare x then x else x / 7))] ⦄ := by
  have := h.atoms_le
  have sq : L.squares = L.sources + L.masks := rfl
  unfold Layout.atoms Layout.crossed Layout.one at *
  unfold claims.lane_loop6
  generalize hg : (fun s => if s < L.sources then f s else let x := σ (L.squares + 1 + 1 + (s - L.sources)); [(s, root (if IsSquare x then x else x / 7))]) = g
  refine index_loop _ (fun k (x : alloc.vec.Vec _) => Forms x.val (L.sources + k) g) _ _ _ _ (by simp)
    ⟨hv.1, fun i hi => by have hi : i < L.sources := hi; simpa [← hg, hi] using hv.2 i hi⟩ ?_ ?_
  · intro j it it' c hj e hc
    have := hc.1; have := ho.1
    simp only [claims.lane_loop6.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨i, hi⟩; step as ⟨i1, hi1⟩
    step with vec_at hs i1 (by omega) as ⟨a, ha⟩
    rw [show i1.val = L.squares + 1 + 1 + j.val by omega] at ha
    step as ⟨b, hb⟩
    have hb' : b = true ↔ ¬ IsSquare (σ (L.squares + 1 + 1 + j.val)) := by rw [← ho.2 j (by omega), hb, getElem!_pos _ _ (by omega)]
    refine spec_bind (Pₘ := fun r => Word r (if IsSquare (σ (L.squares + 1 + 1 + j.val)) then σ (L.squares + 1 + 1 + j.val) else σ (L.squares + 1 + 1 + j.val) / 7)) ?_ fun g1 h1 => ?_
    · split
      · rw [if_neg (hb'.1 ‹_›), div_eq_mul_inv]; exact MoulinUnaided.fp_mul ha hu
      · rw [if_pos (not_not.1 fun x => ‹¬ b = true› (hb'.2 x))]; exact (spec_ok _).2 ha
    step with root_spec h1 as ⟨a3, ha3⟩; step as ⟨i2, hi2⟩; step as ⟨c1, hc1⟩
    refine ⟨_, rfl, hc1 ▸ hc.push ?_⟩
    simp only [← hg, Nat.add_sub_cancel_left, if_neg (show ¬ L.sources + j.val < L.sources by omega)]
    exact .cons ⟨by dsimp only; omega, ha3⟩ .nil
  · intro it it' c e hc
    simp only [claims.lane_loop6.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hm] at hc⟩

def timesOf (L : Layout) (σ : ℕ → F) : F := if L.masks / 2 < Nat.count (fun j => ¬ IsSquare (σ (L.one + 1 + j))) L.masks then 7 else 1
/-- The lane on the scale T and the weighted sums σ of the formulas. -/
def laneOf (L : Layout) (T : F) (σ psi omega q t : ℕ → F) : Lane :=
  let place := L.place fun j => ¬ IsSquare (T * σ (L.one + 1 + j))
  let w (s : ℕ) := L.weight (place s); let g (x : ℕ) := T * σ (L.crossed + x)
  ⟨(List.range L.sources).map (L.form g w omega) ++ (List.range L.masks).map fun j => let x := T * σ (L.one + 1 + j)
      [(L.sources + j, root (if IsSquare x then x else x / 7))],
    (List.range L.squares).map place, (List.range (L.squares + 1)).map fun s => -(T * σ s),
    T * ∑ j ∈ range (L.masks + 1), psi j * t j - T * σ L.one + ∑ s ∈ range L.sources, L.reduced g w omega s * q s⟩
theorem of_eq (L : Layout) (f : List (ℕ → F)) (ψ ω q t : ℕ → F) : Lane.of L f ψ ω q t = laneOf L (timesOf L fun x => ∑ j ∈ range (L.masks + 1), ψ j * f[j]! x)
    (fun x => ∑ j ∈ range (L.masks + 1), ψ j * f[j]! x) ψ ω q t := rfl
theorem lane_spec (v : Words64) (h : LayoutIs l L) (hc : program.crosses l ⦃ r => threes r.val = L.crosses ⦄) {f : List (ℕ → F)}
    (hf : Has forms.val ((L.masks + 1) * L.atoms) fun x => f[x / L.atoms]! (x % L.atoms)) (hq : Has squares.val nq q) (hn : L.sources ≤ nq) (ht : Has opened.val nt t)
    (hn' : L.masks + 1 ≤ nt) (hp : Has psi.val (L.masks + 1) ψ) (ho : Has omega.val L.sources ω) :
    claims.lane l forms squares opened psi omega ⦃ x => LaneIs x (Lane.of L f ψ ω q t) ⦄ := by
  have good := h.good
  have := good.atoms_le; have lf := hf.1
  have ea : L.atoms = L.squares + 2 + L.masks + L.crosses.length := rfl
  have ec : L.crossed = L.squares + 2 + L.masks := rfl
  have sq : L.squares = L.sources + L.masks := rfl
  rw [of_eq]
  unfold claims.lane
  step with Lay.sources_spec v h as ⟨ns, hns⟩
  step with Lay.masks_spec h as ⟨m, hm⟩
  step with Lay.squares_spec v h as ⟨all, ha⟩
  step as ⟨i, hi⟩
  step as ⟨width, hw⟩
  have hw : width.val = L.atoms := by rw [hw, hi, hm, Slice.len_val, Slice.length, lf]; exact Nat.mul_div_cancel_left _ (by omega)
  step with GlazeLasting.Coin.zeros_spec width as ⟨sum, hsum⟩
  step as ⟨i1, hi1⟩
  refine spec_bind (sums_spec good hf hp ht hn' width i1 hw (by omega) (hw ▸ hsum)) ?_
  rintro ⟨sum1, total⟩ ⟨hs, htot⟩
  replace hs : Has sum1.val L.atoms fun x => ∑ j ∈ range (L.masks + 1), ψ j * f[j]! x := hs.congr fun x hx => sum_congr rfl fun j _ => by
    rw [(GlazeLasting.Coin.split_at hx).1, (GlazeLasting.Coin.split_at hx).2]
  generalize (fun x => ∑ j ∈ range (L.masks + 1), ψ j * f[j]! x) = σ at hs ⊢
  step with counted_spec good hs ha hm as ⟨c, hc'⟩
  step with Lay.sevens_spec h as ⟨i2, hi2⟩
  generalize hT : timesOf L σ = T
  refine spec_bind (Pₘ := fun w => Word w T) ?_ fun w hw' => ?_
  · rw [← hT, timesOf]
    split
    · rw [if_pos (by scalar_tac)]; exact seven_spec
    · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 word_one
  step with scaled_spec hs hw hw' as ⟨sum2, hs2⟩
  step with odd_spec good hs2 ha hm (with_capacity_val _) as ⟨odd, ho1, ho2⟩
  step with places_spec v h odd.deref (fun j => ¬ IsSquare (T * σ (L.one + 1 + j))) (by rw [deref_val]; exact ho1) (by rw [deref_val]; exact ho2) as ⟨place, hp1, hp2⟩
  simp only [← place_eq] at hp2
  step with seven_spec as ⟨f7, hf7⟩
  step with Refine.Moulin.fp_inv_spec f7 hf7.okp.1 as ⟨u, u1, u2⟩
  have hu : Word u (7⁻¹ : F) := .ofp ⟨u1, by rw [u2, hf7.okp.2]⟩
  step with weights_spec h ⟨hp1, hp2⟩ hns (with_capacity_val _) as ⟨w1, hw1⟩
  step as ⟨i4, hi4⟩; step as ⟨i5, hi5⟩
  have := hs2.1
  step as ⟨s1, hs1, _⟩
  have g1 := hs2.drop i5.val
  rw [← hs1, show i5.val = L.crossed by omega] at g1
  step with reduced_spec (W := w1.deref) v h hc g1 (by omega) (by rw [deref_val]; exact hw1) ho as ⟨fs, ps, hfs, hps⟩
  step with MoulinUnaided.fp_mul hw' htot as ⟨f1, hf1⟩; step as ⟨i6, hi6⟩
  step with vec_at hs2 i6 (by omega) as ⟨f2, hf2⟩; step with MoulinUnaided.fp_sub hf1 hf2 as ⟨c0, hc0⟩
  step with constant_spec hq hn hps hns hc0 as ⟨c1, hc1⟩
  step with masks_spec good hs2 ha hm hns ⟨ho1, ho2⟩ hfs hu as ⟨fs1, hfs1⟩
  step as ⟨i7, hi7⟩; step as ⟨i8, hi8⟩
  step with linear_spec (m := i8) good hs2 (by omega) (with_capacity_val _) as ⟨lin, hlin⟩
  unfold laneOf
  refine ⟨?_, List.ext_getElem (by simp [hp1]) fun i g1 g2 => ?_, hlin.holding_map,
    GlazeLasting.Coin.Word.congr hc1 (by rw [show i6.val = L.one by unfold Layout.one; omega])⟩
  · have := hfs1.all
    rw [sq, List.range_add, List.map_append, List.map_map] at this
    convert this using 2
    · exact List.map_congr_left fun s hs => (if_pos (List.mem_range.1 hs)).symm
    · exact List.map_congr_left fun s _ => by simp
  · have g : i < L.squares := by simpa using g2
    have := hp2 i g
    rw [getElem!_pos _ i (by omega)] at this
    simpa [nats] using this

/-- The lengths, places and values of a lane. -/
def Sized (L : Layout) (x : Lane) : Prop := x.forms.length = L.squares ∧ x.place.length = L.squares ∧
  x.linear.length = L.squares + 1 ∧ (∀ i ∈ x.place, i < L.squares) ∧ ∀ f ∈ x.forms, f.length ≤ 64 ∧ ∀ z ∈ f, z.1 < L.squares
theorem sized (h : L.Good) (f) : Sized L (Lane.of L f ψ ω q t) := by
  have sq : L.squares = L.sources + L.masks := rfl
  refine ⟨by simp [Lane.of, sq], by simp [Lane.of], by simp [Lane.of], fun i hi => ?_, fun x hx => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hi
    exact place_lt L _ (List.mem_range.1 hs)
  · rcases List.mem_append.1 hx with c | c <;> obtain ⟨s, hs, rfl⟩ := List.mem_map.1 c <;> have hs := List.mem_range.1 hs
    · have := List.length_filter_le (fun x : ℕ × ℕ × ℕ => decide (x.1 = s)) L.crosses; have := h.crosses.1
      refine ⟨by simp only [Layout.form, List.length_cons, List.length_map]; omega, fun z m => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · dsimp only; omega
      · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
        have := (h.crosses.2.2 y (List.mem_filter.1 my).1).2.1
        dsimp only; omega
    · exact ⟨by simp, fun z m => by rw [List.mem_singleton.1 m]; dsimp only; omega⟩
end Refine.GlazeLevers.Lanes
