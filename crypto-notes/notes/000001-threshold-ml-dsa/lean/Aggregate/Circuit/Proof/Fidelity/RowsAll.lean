import Aggregate.Circuit.Proof.Fidelity.DigestJoin
import Aggregate.Circuit.Proof.Fidelity.Link
import Aggregate.Circuit.Proof.Fidelity.RowsCopy
import Aggregate.Circuit.Proof.Fidelity.RowsRest
import Aggregate.Circuit.Proof.Fidelity.WalkPlays

open Finset hiding val toList

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {p : Top.Pins} {Z : Statement}

theorem vals_of {l : List (Lc R)} {n : ℕ} {f : ℕ → E4} (h : Lists φ σ l n f) : Vals φ σ l n f :=
  ⟨h.1, fun i hi => (h.2 i hi).symm⟩

theorem region_of {t : Items K} {π : Fin 2} {c : List (Lc R)} (h : IsRegion σ Z t π c) :
    Region φ σ Z.M t π c := fun j _ => by
  by_cases hj : j < c.length
  · exact V.val_of_ev φ (h.1.2 j hj)
  · rw [h.2.2.1 j (by omega), map_zero]; exact V.vals_past φ (by omega)

theorem bits_of (hn : Z.M.n = Z.pins.n) {bits sb : List (Lc R)} (h : IsCount σ Z bits sb) :
    Bits φ σ Z.M bits sb := by
  refine ⟨fun x hx => ((V.tab φ h.1).2 x (by rwa [← hn])).trans ?_, fun i hi => ?_⟩
  · by_cases c : x ∈ Z.M.bm <;> simp [c]
  exact (V.spells φ h.2.1).2 i (by omega)

theorem claim_of (hZ : Z.Fits) (hp : Agree p Z) {x : C3Claim R} {c : Inner.Claim E4}
    (h : Shows φ σ Z.M x c) : IsClaim φ σ Z.pins.g₁ (Top.onC3 p x) c := by
  obtain ⟨⟨wc, h1, h2⟩, h3, h4, h5⟩ := h
  obtain ⟨-, hM, -, -, -, hc, hk, -⟩ := hZ
  have hh := hp.nums.2.2.1
  have hl : p.kept.length = Z.M.kept.length := by rw [← hp.kept.1, List.length_map]
  have hb : Z.M.kept.length ≤ 2 ^ p.half := by
    have := hM.sizes.2.2.2.2.2.2.2.2.2.2.1; rwa [← hh] at this
  refine ⟨⟨?_, fun i hi => ?_⟩, vals_of h3, hc ▸ vals_of h4, h5.symm⟩
  · simp only [resize, List.length_take, List.length_append, List.length_replicate, List.length_map]
    rw [← hk, ← hh, pow_succ]; omega
  rw [← hk, ← hh, pow_succ] at hi
  change _ = vals φ σ (resize _ _) i
  rw [h1, resize, V.vals_take, if_pos (by omega), V.vals_append, V.vals_append, List.length_append,
    List.length_replicate, List.length_map, V.vals_replicate_nil, V.vals_replicate_nil]
  simp only [Rm.onC3, ← hh, Nat.add_sub_cancel]
  by_cases a : i < 2 ^ p.half
  · rw [if_neg (by omega), if_pos (by omega), if_pos a]
  by_cases b : i - 2 ^ p.half < p.kept.length
  · rw [if_pos ⟨by omega, hl ▸ b⟩, if_pos (by omega), if_neg a, V.vals_map φ _ _ _ b, ← hp.kept.1,
      List.getD_eq_getElem _ _ (by simpa using b), List.getElem_map]
    exact (h2.2 _ (hp.kept.2 _ (List.getElem_mem b))).symm
  · rw [if_neg (by omega), if_neg (by omega)]

theorem wire_of {w : Wire R} {c : Leaving E4} {k : Fin 5} (h : Leaves φ σ w c k (Z.data.rb k) (Z.data.cb k)) :
    IsWire φ σ Z.data k w c := ⟨h.1, vals_of h.2.1, vals_of h.2.2.1, h.2.2.2.symm⟩

theorem machine_ok {lb : R → ℕ → R} {P G : Type} {Y : Top.Parts R P G} {kw0 kw1 : List (ℕ × ℕ)}
    (T : Tied X φ lb) (hZ : Z.Fits) (hp : Agree p Z) (hW : Words X Z.M kw0 kw1)
    (y1 : Y.draw = draw X.O (shapeOf Z.M kw0 kw1)) (y2 : Y.r1 = r1 X.O (shapeOf Z.M kw0 kw1))
    (y3 : Y.link = Link.verify X.O Z.M.n) (y4 : Y.rows = rows X.O (shapeOf Z.M kw0 kw1)) :
    MachineOk X φ σ p Y Z (machineSteps X φ Z.M) := by
  intro c0 c1 bits sb
  have H : Steps X σ := Transcript.steps
  have hM := hZ.2.1
  have hn := hZ.2.2.2.1
  obtain ⟨n1, n2, n3, n4⟩ := hp.nums
  have hs : 6 ≤ Z.pins.n ∧ Z.pins.n + 1 ≤ Z.pins.g₁.logMsg ∧ Z.pins.g₁.logMsg - 1 - Z.pins.n ≤ 8 := by
    have := hZ.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> rw [h] <;> decide
  unfold machine
  rw [y1, y2, y3, y4, n1, n2]
  refine monoT (bindT (H.grind _) fun _ => bindT (t_draw φ H) fun ch => bindT (scopeT_spec (t_r1 φ H ch))
    fun b => bindT (scopeT_spec (Link.leads_xlink (φ := φ) H (Paths.round_claims H) Z.M.n Z.pins.g₁ _ _ _
      (by omega))) fun lo => bindT (scopeT_spec (t_rows φ hM hW (copy_ok hW (weights_ok φ)) ch b _ c0 c1 bits sb))
    fun o => pureT _) ?_
  rintro - m _ _ ⟨_, m1, a0, ch, m2, ⟨l, l1, d1, e1, e2, e3, e4, e5, e6, e7⟩, b, m3, ⟨b1, b2⟩, lo, m4, hl, o, m5,
    ho, rfl, rfl⟩ t r0 r1 hc
  have h11 := hM.sizes.1
  obtain ⟨lo', x1, x2⟩ := hl (fun k => if k < 11 then (valB2 φ σ b).pt k else (valB2 φ σ b).pt Z.M.lr,
    val φ σ b.ll, val φ σ b.nl) ⟨fun k hk => by
      change _ = vals φ σ _ k
      rw [V.vals_append, List.length_take, b1, min_eq_left (by omega), V.vals_take, V.vals_drop]
      dsimp only
      split_ifs with c
      · rfl
      · rw [show k - 11 = 0 by omega]; rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4⟩ := x2.bases
  obtain ⟨s, s1, s2, s3, s4, w1, w2, w3, s5, s6, s7, s8, s9⟩ := ho _ lo' t e1.1 e1.2 e2 e3 e4 e5 e6
    (fun k hk => (if_pos hk).symm.trans (g1.2 k (by omega)))
    ((if_neg (lt_irrefl _)).symm.trans (g1.2 (Z.M.n + 2) (by omega)))
    (fun k hk => (if_pos hk).symm.trans (g2.2 k (by omega)))
    ((if_neg (lt_irrefl _)).symm.trans (g2.2 Z.M.n (by omega))) g3 g4 (region_of r0) (region_of r1)
    (bits_of hn hc)
  obtain ⟨j1, j2, j3⟩ := Link.leaves_joint p Z x2 (by omega) (by omega) (by omega)
    (by rw [← hZ.2.2.2.2.2.2.1, n3])
  have r1' := b2 _ e7
  rw [show vals φ σ ch.eta 0 = _ from e2.2 0 (by omega)] at r1'
  refine ⟨s, ?_, hn ▸ s2 ▸ j1, s3 ▸ j2, ?_, by simp [s5], fun k => ?_⟩
  · change Runs X (Z.M.machine (XLink.xlink Z.pins.n Z.pins.g₁) t) _ _ _ _
    rw [← hn]
    refine Draws.ground T.named a0 d1 l1 ?_
    rw [point_vec l1]
    exact chk e1 (Runs.bind r1' (Runs.bind x1 s1))
  · rw [List.forall₂_map_left_iff]; exact s4.imp fun _ _ h => claim_of hZ hp h
  · rw [s5]; fin_cases k
    exacts [wire_of s6, wire_of s7, wire_of s8, (s9 ▸ j3 :)]

theorem rows_all : RowsStmt := fun _ _ _ _ φ _ Z T hZ =>
  ⟨fun _ _ _ _ _ _ _ hp hW y1 y2 y3 y4 => machine_ok T hZ hp hW y1 y2 y3 y4, fun t => by
    change Follows (Z.M.machine (XLink.xlink Z.pins.n Z.pins.g₁) t) _
    rw [← hZ.2.2.2.1]
    exact fo_machine φ T.laws T.named hZ.2.1 _ t⟩

end Aggregate.Iop.Fidelity.Rows
