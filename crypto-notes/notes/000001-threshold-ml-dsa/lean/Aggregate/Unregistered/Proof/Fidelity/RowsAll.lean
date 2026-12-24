import Aggregate.Circuit.Proof.Fidelity.RowsAll
import Aggregate.Unregistered.Proof.Fidelity.RowsRest
open Aggregate.Iop.Inner.Any

open Finset hiding val toList

namespace Aggregate.Iop.Fidelity.Rows.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Top hiding GClaims LinkOut Parts
open Aggregate.Iop.Inner hiding Rm LinkOut Machine Parts
open Aggregate.Iop.Inner.Any (Rm LinkOut Machine)

open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {p : Top.Pins} {Z : Digested}

theorem region_of {t : Items K} {π : Fin 2} {c : List (Lc R)} (h : Top.Any.IsRegion σ Z t π c) :
    Region φ σ (older Z.M) t π c := fun j _ => by
  by_cases hj : j < c.length
  · exact V.val_of_ev φ (h.1.2 j hj)
  · refine (V.vals_past φ (by omega)).trans ?_
    exact ((congrArg _ (h.2.2.1 j (by omega))).trans (map_zero _)).symm

theorem claim_of (hZ : Z.Fits) (hp : Agree p Z) {x : C3Claim R} {c : Inner.Claim E4}
    (h : Shows φ σ Z.M x c) : IsClaim φ σ Z.pins.g₁ (Top.onC3 p x) c := by
  obtain ⟨⟨wc, h1, h2⟩, h3, h4, h5⟩ := h
  obtain ⟨-, -, -, hc, hk⟩ := hZ.sizes
  have hh := hp.nums.2.2.1
  have hl : p.kept.length = Z.M.kept.length := by rw [← hp.kept.1, List.length_map]
  have hb : Z.M.kept.length ≤ 2 ^ p.half := by
    have := hZ.ok.sizes.2.2.2.2.2.2.2.2.2.2.1; rwa [← hh] at this
  refine ⟨⟨?_, fun i hi => ?_⟩, vals_of h3, hc ▸ vals_of h4, h5.symm⟩
  · simp only [resize, List.length_take, List.length_append, List.length_replicate, List.length_map]
    rw [← hk, ← hh, pow_succ]; omega
  rw [← hk, ← hh, pow_succ] at hi
  change _ = vals φ σ (resize _ _) i
  rw [h1, resize, V.vals_take, if_pos (by omega), V.vals_append, V.vals_append, List.length_append,
    List.length_replicate, List.length_map, V.vals_replicate_nil, V.vals_replicate_nil]
  simp only [Any.Rm.onC3, ← hh, Nat.add_sub_cancel]
  by_cases a : i < 2 ^ p.half
  · rw [if_neg (by omega), if_pos (by omega), if_pos a]
  by_cases b : i - 2 ^ p.half < p.kept.length
  · rw [if_pos ⟨by omega, hl ▸ b⟩, if_pos (by omega), if_neg a, V.vals_map φ _ _ _ b, ← hp.kept.1,
      List.getD_eq_getElem _ _ (by simpa using b), List.getElem_map]
    exact (h2.2 _ (hp.kept.2 _ (List.getElem_mem b))).symm
  · rw [if_neg (by omega), if_neg (by omega)]

theorem wire_of {w : Wire R} {c : Leaving E4} {k : Fin 5} (h : Leaves φ σ w c k (Z.data.rb k) (Z.data.cb k)) :
    IsWire φ σ Z.data k w c := ⟨h.1, vals_of h.2.1, vals_of h.2.2.1, h.2.2.2.symm⟩

open Aggregate.Iop.Fidelity.Link (vals_self) in
theorem leaves_joint (p : Top.Pins) (Z : Digested) {n : ℕ} {g : Inner.Group} {o : Top.Any.LinkOut R}
    {s : LinkOut E4} (h : Link.Any.Leaves φ σ n g o s) (hn : 6 ≤ n) (hm : g.logMsg = n + 1 + p.piRows)
    (h8 : p.piRows ≤ 8) (hk : g.kappa = p.half + 1) :
    Top.Any.IsBlock φ σ n o.l s.link0 ∧ Top.Any.IsLane φ σ n o.a s.link2 ∧
      IsClaim φ σ g (Top.onC2 p o.toLinkOut) s.onC2 ∧ IsWire φ σ Z.data 4 o.omega s.omega := by
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨d1, d2, d3, d4, d5⟩, ⟨b1, b2, b3, b4, b5, b6, b7⟩, ⟨c1, c2, c3, c4⟩, -⟩ := h
  rw [show g.logMsg - 1 - n = p.piRows by omega] at b4
  refine ⟨⟨a1, a5, _, _, vals_self _ a2, vals_self _ a3, fun i _ x _ => a4 i x⟩,
    ⟨d1, d5, _, _, vals_self _ d2, vals_self _ d3, fun i _ x _ => d4 i x⟩,
    ⟨⟨Link.at' φ σ (o.kPi.drop p.piRows), ⟨?_, fun i hi => ?_⟩, fun i _ => by rw [b4]⟩,
      ⟨Link.at' φ σ o.kKey, ⟨by simp [b1, hn], fun i hi => ?_⟩, fun i _ => by rw [b5]⟩,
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

theorem machine_ok (hX : Link.Any.XLinkStmt) {lb : R → ℕ → R} {P G : Type} {Y : Top.Any.Parts R P G}
    {kw0 kw1 : List (ℕ × ℕ)} (T : Tied X φ lb) (hZ : Z.Fits) (hp : Agree p Z) (hW : Words X Z.M kw0 kw1)
    (y1 : Y.draw = draw X.O (shapeOf Z.M kw0 kw1).toShape) (y2 : Y.r1 = r1 X.O (shapeOf Z.M kw0 kw1))
    (y3 : Y.link = Link.Any.verify X.O Z.M.n) (y4 : Y.rows = rows X.O (shapeOf Z.M kw0 kw1)) :
    Top.Any.MachineOk X φ σ p Y Z (machineSteps X φ Z.M) := by
  intro c0 c1
  have H : Steps X σ := Transcript.steps
  have hM := hZ.ok
  have hn := hZ.sizes.2.1
  obtain ⟨n1, n2, n3, n4⟩ := hp.nums
  have hs : 6 ≤ Z.pins.n ∧ Z.pins.n + 1 ≤ Z.pins.g₁.logMsg ∧ Z.pins.g₁.logMsg - 1 - Z.pins.n ≤ 8 := by
    have := hZ.pin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> rw [h] <;> decide
  unfold Top.Any.machine
  rw [y1, y2, y3, y4, n1, n2]
  refine monoT (bindT (H.grind _) fun _ => bindT (t_draw φ (M := older Z.M) H) fun ch =>
    bindT (scopeT_spec (t_r1 φ H ch)) fun b => bindT (scopeT_spec ((hX K R E4 X φ lb T.laws).1 σ Z.M.n Z.pins.g₁ _ _ _
      (by omega))) fun lo => bindT (scopeT_spec (t_rows φ hM hW ch b _ c0 c1)) fun o => pureT _) ?_
  rintro - m _ _ ⟨_, m1, a0, ch, m2, ⟨l, l1, d1, e1, e2, -, -, -, e6, e7⟩, b, m3, ⟨b1, b2⟩, lo, m4, hl, o, m5,
    ho, rfl, rfl⟩ t r0 r1
  have h12 := hM.sizes.1
  obtain ⟨lo', x1, x2⟩ := hl (fun k => if k < 12 then (valB2 φ σ b).pt k else (valB2 φ σ b).pt Z.M.lr,
    val φ σ b.ll, val φ σ b.nl) ⟨fun k hk => by
      change _ = vals φ σ _ k
      rw [V.vals_append, List.length_take, b1, min_eq_left (by omega), V.vals_take, V.vals_drop]
      dsimp only
      split_ifs with c
      · rfl
      · rw [show k - 12 = 0 by omega]; rfl, rfl⟩
  obtain ⟨g1, g2, g5, g3, g4, g6⟩ := x2.bases
  obtain ⟨s, s1, s2, s2', s3, s4, su, w1, w2, w3, s5, s6, s7, s8, s9⟩ := ho _ lo' t e1.1 e2 e6
    (fun k hk => (if_pos hk).symm.trans (g1.2 k (by omega)))
    ((if_neg (lt_irrefl _)).symm.trans (g1.2 (Z.M.n + 2) (by omega)))
    (fun k hk => (if_pos hk).symm.trans (g2.2 k (by omega)))
    ((if_neg (lt_irrefl _)).symm.trans (g2.2 Z.M.n (by omega)))
    (fun k hk => (if_pos hk).symm.trans (g5.2 k (by omega)))
    ((g5.2 (Z.M.n + 3) (by omega)).symm.trans (if_neg (lt_irrefl _))) g3 g4 g6 (region_of r0) (region_of r1)
  obtain ⟨j1, j4, j2, j3⟩ := leaves_joint p Z x2 (by omega) (by omega) (by omega)
    (by rw [← hZ.sizes.2.2.2.2, n3])
  have r1' := b2 _ e7
  rw [show vals φ σ ch.eta 0 = _ from e2.2 0 (by omega)] at r1'
  refine ⟨s, ?_, hn ▸ s2 ▸ j1, hn ▸ s2' ▸ j4, s3 ▸ j2, ?_, by simp [s5], fun k => ?_,
    congrArg Prod.fst su, congrArg Prod.snd su⟩
  · change Runs X (Z.M.machine (Any.XLink.xlink Z.pins.n Z.pins.g₁) t) _ _ _ _
    rw [← hn]
    refine Draws.ground T.named a0 d1 l1 ?_
    rw [point_vec l1]
    exact chk e1 (Runs.bind r1' (Runs.bind x1 s1))
  · rw [List.forall₂_map_left_iff]; exact s4.imp fun _ _ h => claim_of hZ hp h
  · rw [s5]; fin_cases k
    exacts [wire_of s6, wire_of s7, wire_of s8, (s9 ▸ j3 :)]

theorem rows_of_link (hX : Link.Any.XLinkStmt) : RowsStmt := fun R _ _ X φ lb Z T hZ =>
  ⟨fun _ _ _ _ _ _ _ hp hW y1 y2 y3 y4 => machine_ok hX T hZ hp hW y1 y2 y3 y4, fun t => by
    change Follows (Z.M.machine (Any.XLink.xlink Z.pins.n Z.pins.g₁) t) _
    rw [← hZ.sizes.2.1]
    exact fo_machine φ T.laws T.named hZ.ok ((hX K R E4 X φ lb T.laws).2 (bij φ T.named) _ _) t⟩

end Aggregate.Iop.Fidelity.Rows.Any
