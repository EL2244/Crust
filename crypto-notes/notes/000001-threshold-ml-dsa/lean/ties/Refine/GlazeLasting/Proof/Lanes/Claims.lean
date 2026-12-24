import Refine.GlazeLasting.Proof.Lanes.Calls
/-! # The list of claims -/
noncomputable section
namespace Refine.GlazeLasting.Lanes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical
open Glaze (F Four Runs Flow cshake stream firstKept draws)
open Glaze.Argument (sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Coin (Has word_zero word_one)

variable {l : layout.Layout} {L : Layout} {x : claims.Lanes} {y : Lanes} {r : program.Record} {ρ : Record} {sums : Slice U64} {df : List F}
theorem flat_range {α : Type} (n m : ℕ) (hm : 0 < m) (g : ℕ → ℕ → α) :
    (List.range n).flatMap (fun a => (List.range m).map (g a)) = (List.range (n * m)).map fun i => g (i / m) (i % m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append, List.flatMap_singleton, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    simp only [Function.comp]
    rw [Nat.add_comm (n * m), Nat.add_mul_div_right _ _ hm, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.zero_add]
theorem claims_push {v : List check.Claim} {s : List Check.Claim} (h : Check.ClaimsAre v s) {c d} (hc : Check.ClaimIs c d) : Check.ClaimsAre (v ++ [c]) (s ++ [d]) :=
  List.rel_append h (.cons hc .nil)
theorem claims_ok (lambda link : Std.Array U64 4#usize) {lam lk : Four} (hl : LayoutIs l L) (h : LanesIs x L y) (hr : RecordIs r L ρ) (hs : Holding sums.val df)
    (hd : df.length = 5 * L.squares) (h1 : Holding lambda.val (List.ofFn lam)) (h2 : Holding link.val (List.ofFn lk)) :
    claims.Lanes.claims x l r sums lambda link ⦃ c => Check.ClaimsAre c.val (y.claims L ρ df lam lk) ⦄ := by
  have := hl.fits.squares_le; have := hl.fits.used_le; have := Coin.lanes_val; have := hl.fits.sources_le
  have pos : 0 < L.squares := by unfold Layout.squares; omega
  have e3 := h.named.2.2
  have big := usize_big
  have ls := Coin.holding_length hs
  unfold claims.Lanes.claims claims.Lanes.claims_loop0 claims.Lanes.claims_loop1 claims.Lanes.claims_loop2 Lanes.claims
  rw [flat_range 5 _ pos, List.ofFn_eq_map]
  step with Coin.squares_spec hl as ⟨all, ha⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  rw [Coin.lanes_val, ha] at hi3
  generalize hg : (fun i => (⟨[(L.source y.coin (i % L.squares), y.lanes[i / L.squares]!.scale[i % L.squares]!),
    (L.spare y.group (i / L.squares) y.lanes[i / L.squares]!.place[i % L.squares]!, -1)], df[i / L.squares * L.squares + i % L.squares]!⟩ : Check.Claim)) = g
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec check.Claim) => Check.ClaimsAre v.val ((List.range j).map g))
    (fun p => p.1 = x ∧ Check.ClaimsAre p.2.val ((List.range (5 * L.squares)).map g)) _ _ _ (by simp) .nil ?_ ?_) ?_
  · intro s it it' v hj e hv
    have lo := hv.length_eq
    simp only [List.length_map, List.length_range] at lo
    have d1 : s.val / L.squares < 5 := Nat.div_lt_of_lt_mul (by omega)
    have d2 := Nat.mod_lt s.val pos
    have b1 := Layout.source_lt_used h.fits.1 d2.le
    have e1 := Layout.source_add (L := L) y.coin (s.val % L.squares)
    simp only [claims.Lanes.claims_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨k, hk⟩
    rw [ha] at hk
    step with lane_at h k (by omega) as ⟨u, rd⟩
    step as ⟨t, ht⟩
    rw [ha] at ht
    step as ⟨j1, hj1⟩
    step with vec_at rd.scale t (by omega) as ⟨w, hw⟩
    step as ⟨k', hk'⟩
    rw [ha] at hk'
    step with spare_at h k' (by omega) as ⟨j3, hj3⟩
    step with place_at rd t (by omega) as ⟨j4, hj4⟩
    have b2 := Layout.spare_lt h.fits.2.1 d1 (rd.place.2 t (by omega)).2.le
    have e2 := Layout.spare_add (L := L) y.group (s.val / L.squares) y.lanes[k.val]!.place[t.val]!
    rw [hk'] at hj3
    step as ⟨j5, hj5⟩
    step with minus_one as ⟨f1, hf1⟩
    simp only [Std.lift, bind_tc_ok]
    step with slice_at (Has.of hs) s (by omega) as ⟨f2, hf2⟩
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv1, List.range_succ, List.map_append, ← hg]
    rw [hk, ht] at hw e2 hj4
    refine claims_push (hg ▸ hv) ⟨.cons ⟨by dsimp only; omega, hw⟩ (.cons ⟨by dsimp only; omega, hf1⟩ .nil), Coin.Word.congr hf2 ?_⟩
    dsimp only
    rw [Nat.div_add_mod']
  · intro it it' v e hv
    simp only [claims.Lanes.claims_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [hi3] at hv⟩
  rintro ⟨x', o1⟩ ⟨ex, ho1⟩
  obtain rfl : x = x' := ex.symm
  have l1 : o1.val.length = 5 * L.squares := by rw [ho1.length_eq]; simp
  generalize (List.range (5 * L.squares)).map g = T at ho1
  let G (j : ℕ) : Check.Claim := ⟨[(L.mu (y.coin / L.per) j, 1), (L.plain y.coin, (List.ofFn lam)[j]!)], (List.ofFn lk)[j]!⟩
  have eG : (List.finRange 4).map (fun j : Fin 4 => (⟨[(L.mu (y.coin / L.per) j, 1), (L.plain y.coin, lam j)], lk j⟩ : Check.Claim)) = (List.range 4).map G := rfl
  rw [eG]
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec check.Claim) => Check.ClaimsAre v.val (T ++ (List.range j).map G) ∧ v.val.length = 5 * L.squares + j)
    (fun p => p.1 = x ∧ p.2.1 = l ∧ Check.ClaimsAre p.2.2.val (T ++ (List.range 4).map G) ∧ p.2.2.val.length = 5 * L.squares + 4) _ _ _ (by simp)
    ⟨by simpa using ho1, l1⟩ ?_ ?_) ?_
  · rintro j it it' v hj e ⟨hv, lo⟩
    have hj : j.val < 4 := hj
    have p1 := hl.fits.1; have p2 := hl.per; have p3 := h.named.1
    have b0 := Layout.mu_lt (Layout.block_lt h.fits.1) hj
    have b1 := Layout.plain_lt h.fits.1
    have e1 := Layout.source_add (L := L) y.coin L.squares
    unfold Layout.plain at b1
    simp only [claims.Lanes.claims_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨b, hb⟩
    rw [p2, p3] at hb
    step with Coin.mu_spec hl b j (by rw [hb]; omega) as ⟨mu, hmu⟩
    step as ⟨j1, hj1⟩
    step as ⟨f, hf⟩
    simp only [Std.lift, bind_tc_ok]
    step as ⟨f1, hf1⟩
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, ?_, by simp [hv1, lo]; omega⟩
    rw [hv1, List.range_succ, List.map_append, ← List.append_assoc]
    exact claims_push hv ⟨.cons ⟨by rw [← hb]; exact hmu, word_one⟩ (.cons ⟨show j1.val = L.source y.coin L.squares by omega, hf ▸ (Has.of h1).get _⟩ .nil), hf1 ▸ (Has.of h2).get _⟩
  · intro it it' v e hv
    simp only [claims.Lanes.claims_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, hv⟩
  rintro ⟨x', l', o2⟩ ⟨ex, el, ho2, l2⟩
  obtain rfl : x = x' := ex.symm
  obtain rfl : l = l' := el.symm
  generalize T ++ (List.range 4).map G = T' at ho2
  dsimp only at ho2 l2
  simp only [Std.uncurry_apply_pair]
  refine index_loop _ (fun j (v : alloc.vec.Vec check.Claim) => Check.ClaimsAre v.val (T' ++ (List.range j).map (y.equation L ρ df)) ∧ v.val.length = 5 * L.squares + 4 + j)
    _ _ _ _ (by simp) ⟨by simpa using ho2, l2⟩ ?_ ?_
  · rintro j it it' v hj e ⟨hv, lo⟩
    simp only [claims.Lanes.claims_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with equation_spec hl h hr hs hd j (by omega) as ⟨c, hc⟩
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, ?_, by simp [hv1, lo]; omega⟩
    rw [hv1, List.range_succ, List.map_append, ← List.append_assoc]
    exact claims_push hv hc
  · intro it it' v e hv
    simp only [claims.Lanes.claims_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv.1⟩

end Refine.GlazeLasting.Lanes
