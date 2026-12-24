import Aggregate.Circuit.Proof.Fidelity.Digest
import Aggregate.Circuit.Statement.Fidelity.Joint
open Aggregate.Circuit Aggregate.Iop.Fields

open Finset Aggregate.Circuit.Rounds
open scoped Classical

namespace Aggregate.Iop.Fidelity.Link

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Inner
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R}

theorem word_pow {i : ℕ} (h : i < 64) : Fields.word (2 ^ i) = xK ^ i := by
  rw [Fields.word, sum_eq_single i (fun k _ hk => by simp [Ne.symm hk])
    (fun hi => absurd (mem_range.2 h) hi)]
  simp

theorem tied_pow (T : Top.Tied X φ lb) {i : ℕ} (h : i < 64) : X.wd (2 ^ i) = xK ^ i := by
  rw [T.word _ (Nat.pow_lt_pow_right (by norm_num) h), word_pow h]

theorem tied_shifts (T : Top.Tied X φ lb) : Paths.Shifts X := fun i j h => by
  rw [tied_pow T h, tied_pow T (by omega), tied_pow T (by omega), pow_add]

theorem tied_basis (T : Top.Tied X φ lb) (b : Fin 64) : Fields.β b = X.wd (2 ^ (b : ℕ)) := by
  rw [tied_pow T b.2, β_apply]

theorem wordOf_tower (x : ℕ) : wordOf Fields.β x = Fields.word x := by
  rw [wordOf, Fields.word, ← Fin.sum_univ_eq_sum_range
    (fun k => if x.testBit k then xK ^ k else 0) 64]
  exact sum_congr rfl fun z _ => by rw [β_apply]

theorem shows_of {Z : Statement} {cw : List (Lc R)} (h : Top.IsDigest σ Z cw) :
    Shows φ σ Fields.β Z.l cw := by
  obtain ⟨w, hw, h⟩ := h
  have key : ∀ i < 2928, at' φ σ cw i = algebraMap K E4 (w i) := fun i hi => by
    change φ (ev σ (cw.getD i [])) = _
    rw [hw.2 i hi, φ.commutes]
  intro k hk x hx hc
  have hc' : (7 ≤ x / 16 ∧ x / 16 ≤ 14) ∨ (20 ≤ x / 16 ∧ x / 16 ≤ 24) := by
    simpa only [IsClear, mem_union, mem_Icc] using hc
  rw [wordOf_tower, h k hk x hx hc]
  by_cases h1 : x / 16 < 15
  · rw [if_pos h1, if_pos (by omega), key _ (by omega)]
  · rw [if_neg h1, if_neg (show ¬ x / 16 < 20 by omega)]
    split_ifs with h11
    · rw [key _ (by omega)]
    · exact map_zero _

theorem eqv_vals {l : List (Lc R)} {n : ℕ} {f : ℕ → E4} (h : Top.Vals φ σ l n f) (x : ℕ) :
    eqv n (at' φ σ l) x = eqv n f x := eqv_congr (fun b hb => (h.2 b hb).symm) x

theorem links_ok {G : Type} (T : Top.Tied X φ lb) (Z : Statement) (Y : Top.Parts R (Point R) G)
    (hn : 4 ≤ Z.pins.n) (hp : Y.pushLinks = pushLinks X.O Z.pins.n) (he : Y.linkEval = linkEval X.O) :
    Top.LinksOk X φ σ Y Z [drawE X φ 1 first] := by
  intro l cw
  rw [hp, he]
  refine monoT (link1 (φ := φ) (β := Fields.β) Z.pins.n l cw hn) fun _ m r m' h l₀ h0 hs => ?_
  obtain ⟨u, v, hr, hu, hv, e⟩ := h Z.l (shows_of hs)
  obtain ⟨hrow, hval, b, w, hb, hw, hwt⟩ := h0
  refine ⟨_, _, _, hr, e, ⟨hrow, rfl, rfl, hval, fun ps pj hj => ?_⟩,
    ⟨hu.1, rfl, rfl, hv, fun ps pj hj => ?_⟩⟩
  · refine (evalZero (φ := φ) r.1 l.bit l.word ps pj hj).mono fun c _ hc s j hs hj' => ?_
    rw [hc hb.1 hs.1, extension]
    exact sum_congr rfl fun i hi => sum_congr rfl fun x hx => by
      rw [eqv_vals hs, eqv_vals hj', eqv_vals hb, eqv_vals hw, hwt i (mem_range.1 hi) x (mem_range.1 hx)]
  · refine (evalOne (φ := φ) T.laws (tied_shifts T) (tied_basis T) r.1 _ ps pj hj).mono
      fun c _ hc s j hs hj' => ?_
    rw [hc _ u Z.l hu, extension]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by rw [eqv_vals hs, eqv_vals hj']

theorem links_follow (T : Top.Tied X φ lb) (Z : Statement) :
    Follows Z.parts.link1 [drawE X φ 1 first] := follows_link1 T.named.four Z.l

theorem vals_self (l : List (Lc R)) {n : ℕ} (h : l.length = n) : Top.Vals φ σ l n (at' φ σ l) :=
  ⟨h, fun _ _ => rfl⟩

theorem leaves_joint (p : Top.Pins) (Z : Statement) {n : ℕ} {g : Inner.Group} {o : Top.LinkOut R}
    {s : LinkOut E4} (h : Leaves φ σ n g o s) (hn : 6 ≤ n) (hm : g.logMsg = n + 1 + p.piRows)
    (h8 : p.piRows ≤ 8) (hk : g.kappa = p.half + 1) :
    Top.IsBlock φ σ n o.l s.link0 ∧ Top.IsClaim φ σ g (Top.onC2 p o) s.onC2 ∧
      Top.IsWire φ σ Z.data 4 o.omega s.omega := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5, b6, b7⟩, ⟨c1, c2, c3, c4⟩, -⟩ := h
  rw [show g.logMsg - 1 - n = p.piRows by omega] at b4
  refine ⟨⟨a1, a5, _, _, vals_self _ a2, vals_self _ a3, fun i _ x _ => a4 i x⟩,
    ⟨⟨at' φ σ (o.kPi.drop p.piRows), ⟨?_, fun i hi => ?_⟩, fun i _ => by rw [b4]⟩,
      ⟨at' φ σ o.kKey, ⟨by simp [b1, hn], fun i hi => ?_⟩, fun i _ => by rw [b5]⟩,
      ⟨?_, fun i hi => ?_⟩, b7⟩, c1, c2, c3, c4⟩
  · rw [hk]; simp [resize]; omega
  · change vals φ σ _ i = vals φ σ (List.take _ _) i
    rw [V.vals_take, if_pos (hk ▸ hi), V.vals_append]
    split_ifs with h
    · rfl
    · rw [V.vals_past φ (not_lt.1 h), V.vals_replicate_nil]
  · change vals φ σ _ i = vals φ σ _ i
    rw [V.vals_take, if_pos hi]
  · simp [Top.onC2, b1, b2, b3, hm]; omega
  · rw [b6.2 i (by omega)]
    have e : o.kHalf :: (o.kKey.drop 6 ++ o.kU ++ o.kPi) =
        ([o.kHalf] ++ o.kKey.drop 6 ++ o.kU ++ o.kPi.take p.piRows) ++ o.kPi.drop p.piRows := by simp
    change vals φ σ _ i = vals φ σ _ i
    rw [e, V.vals_append, if_pos (by simp [b1, b2, b3]; omega)]
    rfl

end Aggregate.Iop.Fidelity.Link
