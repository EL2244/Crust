import Refine.GlazeLevers.Proof.Coin.Facts
import Refine.GlazeLasting.Proof.Lanes
import Refine.GlazeLasting.Proof.Program
/-! # Words, roots, weights and places -/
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

theorem lanes_val : claims.LANES.val = 5 := Lay.lanes_val
theorem seven_spec : claims.SEVEN ⦃ r => Word r (7 : F) ⦄ := by
  unfold claims.SEVEN; exact spec_mono (MoulinUnaided.fp_from_i64 _) fun r hr => GlazeLasting.Coin.Word.congr hr (by simp)
theorem weight_spec {l L} (h : LayoutIs l L) (i : Usize) : claims.weight l i ⦃ r => Word r (L.weight i.val) ⦄ := by
  unfold claims.weight Layout.weight Glaze.Lasting.spareWeight
  step with Lay.sevens_spec h
  split
  · rw [if_pos (by scalar_tac)]; exact seven_spec
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 word_one
theorem no_square_spec {a : U64} {x : F} (h : Word a x) : claims.no_square a ⦃ r => (r = true ↔ ¬ IsSquare x) ⦄ :=
  (show glaze_lasting.claims.no_square = claims.no_square by with_unfolding_all rfl) ▸ GlazeLasting.Lanes.no_square_spec h
theorem root_spec {a : U64} {x : F} (h : Word a x) : claims.root a ⦃ r => Word r (root x) ⦄ :=
  (show glaze_lasting.claims.root = claims.root by with_unfolding_all rfl) ▸ GlazeLasting.Lanes.root_spec h
theorem words_runs (w : Words64) {l L} (h : LayoutIs l L) (view : Std.Array U8 64#usize) (lane : Usize) (hl : lane.val < 5) :
    Runs (claims.words l view lane) (words cshake L (bytes view.val) lane.val) fun r ρ =>
      Has r.1.val (L.masks + 1) (ρ.1[·]!) ∧ Has r.2.val L.sources (ρ.2[·]!) := by
  have hm := h.good.masks_le; have hsrc := h.good.sources_le
  unfold claims.words words
  simp only [Std.lift, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (Glaze.Argument.labelled_after _ "glaze-lasting/lane" (by decide) (by decide) (by simp)) fun x hx => ?_)
  refine Glaze.Runs.step (spec_mono (Glaze.Argument.after_string x _ hx (by simp)) fun x1 hx1 => ?_)
  refine Glaze.Runs.step (spec_mono (Glaze.Argument.after_string x1 _ hx1 (by simp)) fun x2 hx2 => ?_)
  refine Glaze.Runs.step (spec_mono (Glaze.Argument.after_finish x2 hx2) fun s hs => ?_)
  have e : stream cshake "glaze-lasting/lane" [bytes view.val, le 1 lane.val] = cshake "glaze-lasting/lane" ([] ++ Fips204.Keccak.encodeString (bytes view.to_slice.val) ++
      Fips204.Keccak.encodeString (bytes (Array.make 1#usize [UScalar.cast .U8 lane]).to_slice.val)) := by
    have : (UScalar.cast .U8 lane).val = lane.val := by scalar_tac
    rw [← this, le_one]
    simp [stream, Glaze.strings]
  rw [← e] at hs
  generalize stream cshake "glaze-lasting/lane" [bytes view.val, le 1 lane.val] = f at hs
  refine Glaze.Runs.bind (Q := fun r q => Holding r.2.val q.1 ∧ Gives r.1 f q.2) ?_ ?_
  · unfold claims.words_loop0
    refine while_draws _ (sample f) some (sample f) (fun j => by cases sample f j <;> rfl) (fun j x => firstKept_lt (by omega))
      (fun j x => firstKept_lt (by omega)) (fun xs j (σ : mldsa.keccak.Stream × alloc.vec.Vec U64) => Holding σ.2.val xs ∧ Gives σ.1 f j) _ _ ?_ ?_ _ _ ⟨rfl, hs⟩
    · rintro ⟨s, v⟩ xs j ⟨h1, h2⟩ hn
      have := GlazeLasting.Coin.holding_length h1
      dsimp only at *
      unfold claims.words_loop0.body
      refine Glaze.Runs.step (spec_mono (Lay.masks_spec h) fun i1 hi1 => Glaze.Runs.step ?_)
      step as ⟨i2, hi2⟩
      rw [if_pos (by scalar_tac), ← Option.map_id' (x := sample f j)]
      refine Glaze.Runs.map (draw_p_runs s h2) ?_
      rintro ⟨u, s1⟩ q - ⟨c, g⟩
      dsimp only at *
      step as ⟨v1, hv1⟩
      exact ⟨_, rfl, hv1 ▸ GlazeLasting.Coin.holding_append h1 (congrArg (fun x => [x]) c), g⟩
    · rintro ⟨s, v⟩ xs j ⟨h1, h2⟩ hn
      have := GlazeLasting.Coin.holding_length h1
      dsimp only at *
      unfold claims.words_loop0.body
      step with Lay.masks_spec h as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
  rintro ⟨s4, psi⟩ ⟨ψ, i⟩ hψ ⟨h1, h2⟩
  dsimp only at *
  have lψ : ψ.length = L.masks + 1 := Glaze.draws_length hψ
  refine Glaze.Runs.bind (Q := fun r q => Holding r.val (q.1.map fun u : Fˣ => (u : F))) ?_ ?_
  · unfold claims.words_loop1
    refine while_draws _ (sample f) unit (nonzero f) (nonzero_eq f) (fun j x => firstKept_lt (by omega))
      (fun j x => firstKept_lt (by omega)) (fun xs j (σ : mldsa.keccak.Stream × alloc.vec.Vec U64) =>
        Holding σ.2.val (xs.map fun u : Fˣ => (u : F)) ∧ Gives σ.1 f j) _ _ ?_ ?_ _ _ ⟨rfl, h2⟩
    · rintro ⟨s, v⟩ xs j ⟨h1, h2⟩ hn
      have := GlazeLasting.Coin.holding_length h1
      rw [List.length_map] at this
      dsimp only at *
      unfold claims.words_loop1.body
      refine Glaze.Runs.step (spec_mono (Lay.sources_spec w h) fun i1 hi1 => ?_)
      rw [if_pos (by scalar_tac), ← Option.map_id' (x := sample f j)]
      refine Glaze.Runs.map (draw_p_runs s h2) ?_
      rintro ⟨u, s1⟩ q - ⟨c, g⟩
      dsimp only at *
      step with GlazeLasting.Coin.fp_ne c word_zero as ⟨b, hb⟩
      by_cases z : q.1 ≠ 0
      · rw [if_pos (hb.2 z)]
        step as ⟨v1, hv1⟩
        refine ⟨_, rfl, ?_, g⟩
        rw [hv1, unit, dif_pos z, List.map_append]
        exact GlazeLasting.Coin.holding_append h1 (congrArg (fun x => [x]) c)
      · rw [if_neg fun e => z (hb.1 e)]
        exact (spec_ok _).2 ⟨_, rfl, by rw [unit, dif_neg z]; simpa using h1, g⟩
    · rintro ⟨s, v⟩ xs j ⟨h1, h2⟩ hn
      have := GlazeLasting.Coin.holding_length h1
      rw [List.length_map] at this
      dsimp only at *
      unfold claims.words_loop1.body
      step with Lay.sources_spec w h as ⟨i1, hi1⟩
      rw [if_neg (by scalar_tac)]
      exact (spec_ok _).2 ⟨_, rfl, h1⟩
  rintro omega ⟨ω, i'⟩ hω h3
  have lω : ω.length = L.sources := Glaze.draws_length hω
  have := Has.of h3
  rw [List.length_map, lω] at this
  exact Glaze.Runs.ok ⟨lψ ▸ Has.of h1, this⟩

theorem place_eq (L : Layout) (p : ℕ → Prop) (s) : L.place p s = placeOf L.sources L.masks p s := by
  unfold Layout.place placeOf; congr
theorem place_lt (L : Layout) (p : ℕ → Prop) {s} (hs : s < L.squares) : L.place p s < L.squares := by
  have sq : L.squares = L.sources + L.masks := rfl
  rw [place_eq, placeOf]
  split
  · have := Nat.count_le (p := p) (n := s - L.sources); omega
  · rename_i c
    have a := Nat.count_strict_mono (p := fun s => ¬ (L.sources ≤ s ∧ p (s - L.sources))) c hs
    have b := Nat.count_add (fun s => ¬ (L.sources ≤ s ∧ p (s - L.sources))) L.sources L.masks
    have d := Nat.count_le (p := fun s => ¬ (L.sources ≤ s ∧ p (s - L.sources))) (n := L.sources)
    have e : Nat.count p L.masks + Nat.count (fun k => ¬ (L.sources ≤ L.sources + k ∧ p (L.sources + k - L.sources))) L.masks = L.masks := by
      generalize L.masks = n
      induction n with
      | zero => rfl
      | succ n ih => rw [Nat.count_succ, Nat.count_succ]; by_cases z : p n <;> simp [z] at ih ⊢ <;> omega
    rw [← sq] at b; omega
theorem places_spec (w : Words64) {l L} (h : LayoutIs l L) (odd : Slice Bool) (p : ℕ → Prop) (hl : odd.val.length = L.masks) (hp : ∀ j < L.masks, odd.val[j]! = true ↔ p j) :
    claims.places l odd ⦃ v => v.val.length = L.squares ∧ ∀ s < L.squares, v.val[s]!.val = placeOf L.sources L.masks p s ⦄ := by
  have hq := h.good.squares_le
  have sq : L.squares = L.sources + L.masks := rfl
  have big := usize_big
  have top : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  unfold claims.places claims.places_loop0 claims.places_loop1
  step with Lay.sources_spec w h as ⟨ns, hns⟩
  step with Lay.squares_spec w h as ⟨nq, hnq⟩
  step as ⟨v0, hv0, _⟩
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec Usize × Usize) => x.1.val.length = L.squares ∧ x.2.val = Nat.count p k ∧
      ∀ s < L.squares, x.1.val[s]!.val = if L.sources ≤ s ∧ p (s - L.sources) ∧ s - L.sources < k then Nat.count p (s - L.sources) else Usize.max)
      (fun x => x.1.val.length = L.squares ∧ x.2.val = Nat.count p L.masks ∧
      ∀ s < L.squares, x.1.val[s]!.val = if L.sources ≤ s ∧ p (s - L.sources) then Nat.count p (s - L.sources) else Usize.max) _ _ _ (by simp) ?_ ?_ ?_) ?_
  · refine ⟨by simp [hv0, hnq], by simp, fun s hs => ?_⟩
    simp [hv0, hnq, hs, top]
  · rintro j it it' ⟨v, next⟩ hj e ⟨h1, h2, h3⟩
    have hj : j.val < L.masks := by simpa [hl] using hj
    have := Nat.count_le (p := p) (n := j.val)
    simp only [claims.places_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
    step as ⟨b, hb⟩
    have hb' : b = true ↔ p j.val := by rw [← hp j hj, hb, getElem!_pos _ _ (by omega)]
    by_cases c : p j.val
    · rw [if_pos (hb'.2 c)]
      step as ⟨i, hi⟩
      step as ⟨_, back, _, hback⟩
      step as ⟨n1, hn1⟩
      refine ⟨_, rfl, by simp [hback, h1], by rw [Nat.count_succ, if_pos c]; dsimp only; omega, fun s hs => ?_⟩
      rw [hback]
      by_cases es : s = i.val
      · subst es; rw [if_pos ⟨by omega, by rwa [show i.val - L.sources = j.val by omega], by omega⟩, show i.val - L.sources = j.val by omega, ← h2]
        simp [h1, hs]
      · have := h3 s hs
        simp only [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm es)] at this ⊢
        rw [this]
        exact if_congr ⟨fun x => ⟨x.1, x.2.1, by omega⟩, fun x => ⟨x.1, x.2.1, by omega⟩⟩ rfl rfl
    · rw [if_neg fun x => c (hb'.1 x)]
      refine (spec_ok _).2 ⟨_, rfl, h1, by rw [Nat.count_succ, if_neg c]; omega, fun s hs => ?_⟩
      rw [h3 s hs]
      refine if_congr ⟨fun x => ⟨x.1, x.2.1, by omega⟩, fun x => ⟨x.1, x.2.1, ?_⟩⟩ rfl rfl
      by_contra n
      exact c (by rw [show j.val = s - L.sources by omega]; exact x.2.1)
  · rintro it it' ⟨v, next⟩ e ⟨h1, h2, h3⟩
    simp only [claims.places_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
    have : odd.len.val = L.masks := by simpa using hl
    rw [this] at h2 h3
    refine (spec_ok _).2 ⟨_, rfl, h1, h2, fun s hs => ?_⟩
    rw [h3 s hs]
    exact if_congr ⟨fun x => ⟨x.1, x.2.1⟩, fun x => ⟨x.1, x.2, by omega⟩⟩ rfl rfl
  rintro ⟨v, next⟩ ⟨g1, g2, g3⟩
  have cm := Nat.count_le (p := p) (n := L.masks)
  refine index_loop _ (fun k (x : alloc.vec.Vec Usize × Usize) => x.1.val.length = L.squares ∧
      x.2.val = Nat.count p L.masks + Nat.count (fun s => ¬ (L.sources ≤ s ∧ p (s - L.sources))) k ∧
      ∀ s < L.squares, x.1.val[s]!.val = if s < k then placeOf L.sources L.masks p s else v.val[s]!.val) _ _ _ _ (by simp) ⟨g1, by simpa using g2, by simp⟩ ?_ ?_
  · rintro j it it' ⟨u, next⟩ hj e ⟨h1, h2, h3⟩
    have hj : j.val < L.squares := by simpa [g1] using hj
    have := Nat.count_le (p := fun s => ¬ (L.sources ≤ s ∧ p (s - L.sources))) (n := j.val)
    have := Nat.count_le (p := p) (n := j.val - L.sources)
    simp only [claims.places_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
    step as ⟨i, hi⟩
    have hi' : i.val = if L.sources ≤ j.val ∧ p (j.val - L.sources) then Nat.count p (j.val - L.sources) else Usize.max := by
      rw [← g3 j hj, hi, ← getElem!_pos u.val _ (by omega), h3 j hj, if_neg (lt_irrefl _)]
    by_cases c : L.sources ≤ j.val ∧ p (j.val - L.sources)
    · rw [if_pos c] at hi'
      rw [if_neg fun x => by rw [x, top] at hi'; omega]
      refine (spec_ok _).2 ⟨_, rfl, h1, by rw [Nat.count_succ, if_neg (not_not.2 c)]; omega, fun s hs => ?_⟩
      rw [h3 s hs]
      by_cases es : s = j.val
      · subst es; rw [if_neg (lt_irrefl _), if_pos (by omega), g3 _ hs, placeOf, if_pos c, if_pos c]
      · exact if_congr (by omega) rfl rfl
    · rw [if_neg c] at hi'
      rw [if_pos (UScalar.eq_of_val_eq (hi'.trans top.symm))]
      step as ⟨_, back, _, hback⟩
      step as ⟨n1, hn1⟩
      refine ⟨_, rfl, by simp [hback, h1], by rw [Nat.count_succ, if_pos c]; dsimp only; omega, fun s hs => ?_⟩
      rw [hback]
      by_cases es : s = j.val
      · subst es; rw [if_pos (by omega), placeOf, if_neg c, ← h2]
        simp [h1, hs]
      · have := h3 s hs
        simp only [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm es)] at this ⊢
        rw [this]
        exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨u, next⟩ e ⟨h1, h2, h3⟩
    simp only [claims.places_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
    refine (spec_ok _).2 ⟨_, rfl, h1, fun s hs => ?_⟩
    rw [h3 s hs, if_pos (by simpa [g1] using hs)]

end Refine.GlazeLevers.Lanes
