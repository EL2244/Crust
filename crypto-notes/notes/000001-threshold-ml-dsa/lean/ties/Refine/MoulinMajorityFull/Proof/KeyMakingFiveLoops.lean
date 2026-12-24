import Refine.MoulinMajorityFull.Proof.CircuitLess
import Refine.MoulinMajorityFull.Proof.KeyMakingDefs
import Refine.MoulinMajorityFull.Proof.KeyMakingFlow
import Rust.MoulinMajorityFull.Funs.Key
open Moulin moulin_majority_full.program
open Rust moulin_majority_full.key
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem min_half {k : ℕ} (hk : k < 256) : min k (255 - k) = if k < 128 then k else 255 - k := by
  split <;> omega

theorem round7_loop_spec (h : Is c m) {x : program.Masked} {v : Wv} (hv : IsW c x.values v) (hm : m.Made v)
    (hl : v.len = 128) :
    key.round7_loop ⟨0#usize, 256#usize⟩ c x (alloc.vec.Vec.with_capacity program.Wire 256#usize)
      ⦃ b => nats b.val = (List.range 256).map fun k => v.get m.lists (min k (255 - k)) ⦄ := by
  unfold key.round7_loop
  refine span_loop _ (fun k (s : alloc.vec.Vec program.Wire) => nats s.val = (List.range k).map fun k =>
    v.get m.lists (min k (255 - k))) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_
  · intro i it it' s _ hi q hs
    have hi : i.val < 256 := hi
    have len : s.val.length = i.val := by simpa [nats] using congrArg List.length hs
    have := big
    unfold key.round7_loop.body
    simp only [q, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    have hk' : k.val = min i.val (255 - i.val) := by rw [hk]; simp [hj]
    step with at_spec h hv hm k (by rw [hl, hk']; omega) as ⟨z, hz⟩
    step with alloc.vec.Vec.push_spec s z (by scalar_tac) as ⟨s', hs'⟩
    exact ⟨_, rfl, by rw [hs', nats_append, hs, List.range_succ, List.map_append]; simp [nats, hz, hk']⟩
  · intro it it' s q hs
    unfold key.round7_loop.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem coef_gm (half : ℕ → Fp) {i : ℕ} (hi : i < 128) :
    Mapping.coefficients.apply 256 (fun k => half (min k (255 - k))) i = gmOf half i := by
  have h256 : i < 256 := by omega
  have e1 : i < 256 - 256 % Mapping.coefficients.size := by simp [Mapping.size]; omega
  have e2 : 256 * (i / 256) = 0 := by rw [Nat.div_eq_of_lt h256]
  have e3 : i % 256 = i := Nat.mod_eq_of_lt h256
  unfold Mapping.apply; rw [if_pos e1]; unfold Mapping.whole; simp only [Mapping.size, e2, e3, zero_add]
  unfold gmOf below; rw [if_pos hi]
  congr 1; funext k; rw [min_half k.isLt]

theorem FourthAt.grows {m' : Prog} {n : ℕ} {x : key.Fourth} {e : ℕ → Fp} {pv : ℕ → Ys → ℕ → Fp}
    (h : FourthAt m x e pv) (g : m.Grows m' n) : FourthAt m' x e pv :=
  ⟨h.cands, h.pairs, fun i hi =>
    let ⟨a, b, c', d⟩ := h.each i hi; ⟨a.grows g, b, c'.grows g, d⟩⟩

theorem SourcesAt.grows {m' : Prog} {n : ℕ} {x : key.Fourth} {A e : ℕ → Fp} {sq : Ys → ℕ → Fp}
    (h : SourcesAt m x A e sq) (g : m.Grows m' n) : SourcesAt m' x A e sq := ⟨h.runs, h.sources.grows g, h.squares.grows g, h.qm.grows g⟩

theorem gramRest_eq (row : Row) (half : ℕ → Fp) : gramRest row half =
    maskedOpen false 1 ((List.range 127).map fun i => ((fun _ => ((row.sc1 : Fp) ^ 2)⁻¹ • gmOf half (i + 1)),
      (fun _ => ((row.sc1 : Fp) ^ 2)⁻¹ • gmOf half (i + 1)))) 0 >>= fun r => pure (gmOf half, r 0) := rfl

theorem round5_loop_spec (h : Is c m) (f : m.Fine pts) {x : key.Fourth} {e : ℕ → Fp}
    {pv : ℕ → Ys → ℕ → Fp} (hx : FourthAt m x e pv) (hrp : ∀ i < 6, ¬ m.Waits (wv x.paired.val[i]!)) (t0 : circuit.Comparisons)
    (ht0 : segsOf t0 = []) (fit : m.Fits 264) :
    round5_loop ⟨0#usize, key.CANDIDATES⟩ c x.candidates x.paired t0 ⦃ c' t' => ∃ m', m'.kept = m.kept ∧ Added pts c m c' m' 264 ∧
      (∀ ys, m'.SegsAt ys (segsOf t') ((List.range 6).map fun i => (candNum e i (pv i ys)).segments P)) ∧
      m'.SegsFree (segsOf t') ⦄ := by
  have h6 : key.CANDIDATES.val = 6 := by simp [key.CANDIDATES]
  have lc : x.candidates.val.length = 6 := hx.cands
  have lp : x.paired.val.length = 6 := hx.pairs
  unfold round5_loop
  refine span_loop _ (fun k (s : program.Program × circuit.Comparisons) => ∃ m', m'.kept = m.kept ∧ Added pts c m s.1 m' (44 * k) ∧
      (∀ ys, m'.SegsAt ys (segsOf s.2) ((List.range k).map fun i => (candNum e i (pv i ys)).segments P)) ∧
      m'.SegsFree (segsOf s.2) ∧ (segsOf s.2).length = k) _ _ _ _ (by simp)
    ⟨m, rfl, Added.refl h f 0, fun ys => by simp [ht0, SegsAt], by simp [ht0, SegsFree], by simp [ht0]⟩ ?_ ?_
  · rintro i it it' ⟨c1, t1⟩ _ hi q ⟨m1, kp, ad, sg, sf, sl⟩
    have hi : i.val < 6 := h6 ▸ hi
    unfold round5_loop.body
    simp only [q, bind_tc_ok]
    step as ⟨w, hw'⟩
    step as ⟨w1, hw1⟩
    step as ⟨p, hp⟩
    obtain ⟨hc, -, hpa, hpl⟩ := hx.each i.val hi
    rw [getElem!_pos x.candidates.val i.val (by omega), ← hw'] at hc
    rw [getElem!_pos x.paired.val i.val (by omega), ← hw1] at hpa hpl
    have rp : ¬ m.Waits (wv w1) := by have := hrp i.val hi; rwa [getElem!_pos x.paired.val i.val (by omega), ← hw1] at this
    have g1 := ad.adds.grows
    have pm : P < 4 ^ 22 := by norm_num [P]
    step with push_kept ad.is ad.adds.fine t1 p (hc.isW c1) (isW_plain c1 rfl hpl) (hc.grows g1).has (hc.grows g1).ready
      (hpa.grows g1) (hpa.ready g1 rp) (by norm_num) (by rw [hp]; exact pm)
      (Fits.after (n := 44 * i.val) (k := 2 * 22) (fit.mono (by omega)) g1) (by rw [sl]; omega)
      as ⟨j1, t2, c2, m2, l2, ad2, hj1, e2, len2, fr2, sg2, kp2⟩
    have g2 := ad2.adds.grows
    refine ⟨_, rfl, m2, kp2.trans kp, (ad.trans ad2).mono (by omega), fun ys => ?_, ?_, by rw [e2]; simp [sl]⟩
    · rw [e2, List.range_succ, List.map_append]
      refine List.rel_append ((sg ys).grows g2) (List.Forall₂.cons ?_ .nil)
      simpa [candNum, hp] using sg2 ys
    · intro l hl
      rw [e2] at hl
      simp only [List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact (sf l hl).grows g2
      · exact fr2
  · rintro it it' ⟨c1, t1⟩ q ⟨m1, kp, ad, sg, sf, -⟩
    unfold round5_loop.body
    simp only [q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, m1, kp, ad.mono (by rw [h6]), h6 ▸ sg, sf⟩

end Refine.MoulinMajorityFull.Key
