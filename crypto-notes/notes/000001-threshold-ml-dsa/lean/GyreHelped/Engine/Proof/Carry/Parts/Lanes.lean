import GyreHelped.Engine.Proof.Carry.Parts.Levels
/-! # A lane handed off carries its draw

What an honest sender hands off is a function of low degree of its point: on the game's table, through the honest helpers'
outputs and key levels, which fit their degrees with no luck; on the simulator's table, the same less the polynomials that the
parts of the link give, which are zero at the corrupt helpers. The senders are more than that degree, so their weights read the
change at the lane: the game's lane, which is the draw under the named keys, less the simulator's own (`lanes_of_parts`). -/
noncomputable section
namespace GyreHelped.Engine.Parts
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField} {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {gp n : ℕ}
  {π s : State p L} {r : Run p} {ω₁ : Table p L} {x : Draws p L n}

/-- The values of a group's outputs at the point `y`, from polynomials. -/
def evalLane (Q : LanePoly) (y : Fq) : Circuit.Lane :=
  ⟨fun i => (Q.1 i).eval y, fun i => (Q.2.1 i).eval y, fun i => (Q.2.2.1 i).eval y, fun i => (Q.2.2.2 i).eval y⟩
/-- The values of a group's outputs at a helper. -/
def outLane (o : Circuit.Out p.κ Fq) : Circuit.Lane := ⟨o.xi, o.x, o.e, fun i => (o.m i).value⟩
/-- The degrees of a group's outputs. -/
def LaneDeg (p : Setup) (Q : LanePoly) : Prop := (∀ i, (Q.1 i).natDegree ≤ p.D₀) ∧ (∀ i, (Q.2.1 i).natDegree ≤ p.D₀) ∧
  (∀ i, (Q.2.2.1 i).natDegree ≤ p.D₀) ∧ ∀ i, (Q.2.2.2 i).natDegree ≤ p.D₀ + p.κ - 1

/-- With no luck, the outputs of a group of a batch that an honest helper passed lie on polynomials of their degrees. -/
theorem outs_poly (hp : p.Ok) (hH : Holds expandA sl ω₁ π) {rid : Rid p} {a : Fin p.M} (ha : a ∉ p.Ch) {y : Proc p p.κ}
    (hy : π.member rid a = some y) {outs : Fin y.task.val → Circuit.Out p.κ Fq} (h : y.signAt expandA ω₁ y.view = .pass outs)
    {g : ℕ} (hg : g < rid.task.val) : ∃ Q : LanePoly, LaneDeg p Q ∧
      ∀ b, b ∉ p.Ch → ∀ o, outAt expandA ω₁ π rid b g = some o → outLane o = evalLane Q (helperPt b) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := State.member_spec hy
  have hO := hH.outputs y (List.mem_of_getElem? h0) a _ h1 ha h2 (by rw [h]; trivial)
  have hrid : (⟨y.run, y.task, rid.nonces⟩ : Rid p) = rid := by rw [h3, h4]
  rw [hrid] at hO
  have fold : ∀ b, ((π.member rid b).bind fun x => (lastOut (x.signAt expandA ω₁) x.view).bind fun o =>
      if h : g < x.task.val then some (o ⟨g, h⟩) else none) = outAt expandA ω₁ π rid b g := fun _ => rfl
  have hO' := hO ⟨g, hg⟩
  dsimp only at hO'
  simp only [fold] at hO'
  obtain ⟨d1, d2, d3, d4⟩ := hO'
  refine ⟨(fun i => honestPoly fun b => ((outAt expandA ω₁ π rid b g).map (·.xi i)).getD 0,
    fun i => honestPoly fun b => ((outAt expandA ω₁ π rid b g).map (·.x i)).getD 0,
    fun i => honestPoly fun b => ((outAt expandA ω₁ π rid b g).map (·.e i)).getD 0,
    fun i => honestPoly fun b => ((outAt expandA ω₁ π rid b g).map fun o => (o.m i).value).getD 0),
    ?_, fun b hb o ho => ?_⟩
  · unfold LaneDeg
    dsimp only
    exact ⟨fun i => (d1 i).1, fun i => (d2 i).1, fun i => (d3 i).1, fun i => (d4 i).1⟩
  simp only [outLane, evalLane, honestPoly_eval hp _ hb, ho, Option.map_some, Option.getD_some]

/-- Through the honest helpers, outputs on polynomials of their degrees give the polynomials' values at the lane. -/
theorem simLane_eq (hp : p.Ok) {ω : Table p L} {rid : Rid p} {g : ℕ} {Q : LanePoly} (hQ : LaneDeg p Q)
    (h : ∀ b, b ∉ p.Ch → ∃ o, outAt expandA ω s rid b g = some o ∧ outLane o = evalLane Q (helperPt b)) (l : Fin p.κ) :
    simLane expandA ω s rid g l = evalLane Q (lanePt l) := by
  have hκ : 1 ≤ p.κ := hp.1.1
  have hM : 2 * (p.h + p.κ - 1) < p.M := hp.1.2.2.1
  have hD : p.D₀ = p.h + p.κ - 1 := rfl
  obtain ⟨d1, d2, d3, d4⟩ := hQ
  unfold simLane evalLane
  dsimp only
  congr 1
  · refine through_low hp (f := fun y i => (Q.1 i).eval y) (Low.pi fun i => Low.eval (d1 i)) (by omega) (by omega)
      (fun b hb => ?_) _
    obtain ⟨o, ho, e⟩ := h b hb
    rw [ho]; exact congrArg Circuit.Lane.xi e
  · refine through_low hp (f := fun y i => (Q.2.1 i).eval y) (Low.pi fun i => Low.eval (d2 i)) (by omega) (by omega)
      (fun b hb => ?_) _
    obtain ⟨o, ho, e⟩ := h b hb
    rw [ho]; exact congrArg Circuit.Lane.x e
  · refine through_low hp (f := fun y i => (Q.2.2.1 i).eval y) (Low.pi fun i => Low.eval (d3 i)) (by omega) (by omega)
      (fun b hb => ?_) _
    obtain ⟨o, ho, e⟩ := h b hb
    rw [ho]; exact congrArg Circuit.Lane.e e
  · refine through_low hp (f := fun y i => (Q.2.2.2 i).eval y) (Low.pi fun i => Low.eval (d4 i)) (by omega) (by omega)
      (fun b hb => ?_) _
    obtain ⟨o, ho, e⟩ := h b hb
    rw [ho]; exact congrArg Circuit.Lane.m e

theorem shareAt_eq (S : Finset (Fin p.N)) (Q : LanePoly) (K : Fin p.N → Fin L.ℓ → Fin sl.d → Fq[X]) (y : Fq) {v : Circuit.Lane}
    {K' : Fin p.N → Fin L.ℓ → L.F} (hv : v = evalLane Q y) (hK : ∀ i e, K' i e = sl.elt fun c => (K i e c).eval y) :
    shareOfVals L S v.xi v.x v.e v.m K' = shareAt sl S Q K y := by
  rw [hv, (funext fun i => funext (hK i) : K' = _)]
  rfl

/-- **A lane handed off carries its draw.** -/
theorem lanes_of_parts (hp : p.Ok) (hH : Holds expandA sl ω₁ π) (hrπ : Reached H expandA sl ω₁ π)
    (hK : KeyLinked H expandA sl gp n π r ω₁ x) (hS : ∀ rid ∈ handedBatches π r n, SignLinked H expandA sl gp n π r rid ω₁ x)
    (hr : Reached H expandA sl ω₁ s) (hl : Later H expandA sl ω₁ s π) {k : ℕ} (hk : k < n) {a : Name p}
    (ha : (s.lanes r)[k]? = some a) :
    Deal.handoffHeld a.1.req.senders (fun b => if b ∈ p.Ch then 0 else
        sentShare expandA sl ω₁ π a.1 a.2.1 b - sentShare expandA sl x.1 π a.1 a.2.1 b) a.2.2 =
      onSigners a.1.req.signers (bareTotal expandA x (namedK expandA sl x s r) a k) - laneVal expandA sl x.1 s a := by
  obtain ⟨lab, g, l⟩ := a
  dsimp only
  have e := hl.extends
  have bs := hr.basic
  have bπ := hrπ.basic
  -- the lane in the cell, its take and its batch
  have hπk : (π.lanes r)[k]? = some (lab, g, l) := by
    obtain ⟨t, ht⟩ := lanes_prefix e r
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1, ha]
  obtain ⟨hlab, hrun, hlive⟩ := mem_lanesFrom.1 (lanes_eq s r ▸ List.mem_of_getElem? ha)
  dsimp only at hlab hrun hlive
  have hg : g ∈ lab.req.groups := by
    simp only [Label.live, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hlive
    obtain ⟨g', hg', l', -, -, rfl, -⟩ := hlive
    exact hg'
  obtain ⟨⟨i₀, lab', named⟩, ht, rfl⟩ := List.mem_map.1 hlab
  dsimp only at hrun hg hπk ha ⊢
  obtain ⟨-, rules, -, hsaid, -⟩ := bs.takes i₀ lab' named ht
  have hts : ∃ y ∈ s.takes, y.2.1.rid.run = r := ⟨_, ht, hrun⟩
  have htπ : ∃ y ∈ π.takes, y.2.1.rid.run = r := ⟨_, e.takes.subset ht, hrun⟩
  have hSL := hS lab'.rid (by
    simp only [handedBatches, List.mem_dedup, List.mem_map]
    exact ⟨_, List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hk]; exact hπk), rfl⟩)
  have hκ : 1 ≤ p.κ := hp.1.1
  obtain ⟨hκl, hlM⟩ := hp.2.2.2.2.2.2.1 _ rules.2.2.2.1
  have hD : p.D₀ = p.h + p.κ - 1 := rfl
  have hcard := rules.2.2.2.2.1
  -- an honest sender, which passed in `s` and in the cell
  obtain ⟨b₀, hb₀s, hb₀⟩ : ∃ b ∈ lab'.req.senders, b ∉ p.Ch :=
    exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hp.2.2.2.2.1 (by omega))
  obtain ⟨z, hz, outz, hzp, -, -, hzg, -⟩ := (bs.said _ _ (hsaid b₀ hb₀s hb₀)).2
  have hz : s.member lab'.rid b₀ = some z := hz
  have hgt : g < lab'.rid.task.val := (State.member_spec hz).2.2.2.2 ▸ (hzg g hg).1
  have sender : ∀ b ∈ lab'.req.senders, b ∉ p.Ch → ∃ y, π.member lab'.rid b = some y ∧
      ∃ outs, y.signAt expandA ω₁ y.view = .pass outs := fun b hb hb' => by
    obtain ⟨y, hy, outs, hy', -⟩ := (bπ.said _ _ (e.said.subset (hsaid b hb hb'))).2
    exact ⟨y, hy, outs, hy'⟩
  obtain ⟨y₀, hy₀, out₀, hy₀p⟩ := sender b₀ hb₀s hb₀
  obtain ⟨m0, m1, m2, m3, m4⟩ := State.member_spec hy₀
  have hstored : ∀ b, b ∉ p.Ch → ∃ o, helperKey expandA sl ω₁ π b r = some o := fun b hb => by
    obtain ⟨o, ho, -⟩ := hH.stored y₀ (List.mem_of_getElem? m0) b₀ _ m1 hb₀ m2 (by rw [hy₀p]; trivial) b hb
    exact ⟨o, by rw [← hrun, ← m3]; exact ho⟩
  -- the polynomials of both tables
  obtain ⟨Q, hQ, hQo⟩ := outs_poly hp hH hb₀ hy₀ hy₀p hgt
  obtain ⟨P, d1, d2, d3, d4, hP0, hPo, hPl⟩ := hSL.outs g
  obtain ⟨QL, PL, k1, k2, k3, k4, k5, k6, k7⟩ := levels_polys hp hH hrπ hK htπ hstored rules.2.2.2.1
  have hQ₂ : LaneDeg p (Q - P) := ⟨fun i => natDegree_sub_le' (hQ.1 i) (d1 i), fun i => natDegree_sub_le' (hQ.2.1 i) (d2 i),
    fun i => natDegree_sub_le' (hQ.2.2.1 i) (d3 i), fun i => natDegree_sub_le' (hQ.2.2.2 i) (d4 i)⟩
  have hsim : ∀ b, b ∉ p.Ch → ∀ o, outAt expandA x.1 π lab'.rid b g = some o → outLane o = evalLane (Q - P) (helperPt b) := by
    intro b hb o ho
    obtain ⟨o₁, ho₁⟩ := outAt_passed hp bπ hy₀ hy₀p hb ω₁ hgt
    obtain ⟨e1, e2, e3, e4⟩ := hPo b hb o₁ o ho₁ ho
    have f := hQo b hb o₁ ho₁
    simp only [outLane, evalLane, Circuit.Lane.mk.injEq] at f ⊢
    obtain ⟨f1, f2, f3, f4⟩ := f
    refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
    · have := congrFun (f1.symm.trans e1) i
      simp only [Pi.add_apply, Prod.fst_sub, Pi.sub_apply, eval_sub] at this ⊢
      rw [this, add_sub_cancel_right]
    · have := congrFun (f2.symm.trans e2) i
      simp only [Pi.add_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, eval_sub] at this ⊢
      rw [this, add_sub_cancel_right]
    · have := congrFun (f3.symm.trans e3) i
      simp only [Pi.add_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, eval_sub] at this ⊢
      rw [this, add_sub_cancel_right]
    · have := congrFun (f4.symm.trans e4) i
      simp only [Pi.add_apply, Prod.snd_sub, Pi.sub_apply, eval_sub] at this ⊢
      rw [this, add_sub_cancel_right]
  have simπ : simLane expandA x.1 π lab'.rid g l = evalLane (Q - P) (lanePt l) := simLane_eq hp hQ₂ (fun b hb => by
    obtain ⟨o, ho⟩ := outAt_passed hp bπ hy₀ hy₀p hb x.1 hgt
    exact ⟨o, ho, hsim b hb o ho⟩) l
  have sims : simLane expandA x.1 s lab'.rid g l = evalLane (Q - P) (lanePt l) := simLane_eq hp hQ₂ (fun b hb => by
    obtain ⟨o, ho⟩ := outAt_passed hp bs hz hzp hb x.1 hgt
    exact ⟨o, ho, hsim b hb o (outAt_stable hr e ho)⟩) l
  -- the senders' changes are the values of one function of low degree
  have low : Low (p.D₀ + p.h + lab'.req.level - 1)
      fun y => shareAt sl lab'.req.signers Q QL y - shareAt sl lab'.req.signers (Q - P) (QL - PL) y :=
    (low_shareAt sl _ hQ.1 hQ.2.1 hQ.2.2.1 (fun i => (hQ.2.2.2 i).trans (by omega)) k1 (by omega)).sub
      (low_shareAt sl _ hQ₂.1 hQ₂.2.1 hQ₂.2.2.1 (fun i => (hQ₂.2.2.2 i).trans (by omega))
        (fun i e c => natDegree_sub_le' (k1 i e c) (k2 i e c)) (by omega))
  have each : ∀ b ∈ lab'.req.senders, (if b ∈ p.Ch then 0 else
      sentShare expandA sl ω₁ π lab' g b - sentShare expandA sl x.1 π lab' g b) =
      shareAt sl lab'.req.signers Q QL (helperPt b) - shareAt sl lab'.req.signers (Q - P) (QL - PL) (helperPt b) := by
    intro b hb
    split_ifs with hc
    · obtain ⟨z1, z2, z3, z4⟩ := hP0 b hc
      rw [eq_comm, sub_eq_zero]
      simp only [shareAt, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, eval_sub, z1, z2, z3, z4, k3 _ _ _ b hc, sub_zero]
    · obtain ⟨y, hy, o₁, hy₁⟩ := sender b hb hc
      obtain ⟨n0, -, n2, n3, n4⟩ := State.member_spec hy
      obtain ⟨o₂, hy₂⟩ := (hSL.passes π y hrπ .refl (List.mem_of_getElem? n0) n3 n4 n2).1.1 ⟨o₁, hy₁⟩
      have hgy : g < y.task.val := n4 ▸ hgt
      obtain ⟨c₁, hc₁⟩ := hstored b hc
      have hpub := helperKey_pub expandA sl ω₁ x.1 π b r
      rw [hc₁] at hpub
      obtain ⟨c₂, hc₂, -⟩ := Option.map_eq_some_iff.1 hpub.symm
      have hyr : y.run = r := n3.trans hrun
      rw [sentShare_eq expandA sl ω₁ π hy hy₁ (hyr ▸ hc₁) hgy, sentShare_eq expandA sl x.1 π hy hy₂ (hyr ▸ hc₂) hgy]
      congr 1
      · exact shareAt_eq _ Q QL _ (hQo b hc _ (outAt_pass hy hy₁ hgy)) fun i e => by
          congr 1; funext c; exact k4 b hc c₁ hc₁ i e c
      · exact shareAt_eq _ (Q - P) (QL - PL) _ (hsim b hc _ (outAt_pass hy hy₂ hgy)) fun i e => by
          congr 1; funext c; exact k5 b hc c₂ hc₂ i e c
  unfold Deal.handoffHeld
  dsimp only
  rw [sum_congr rfl fun b hb => by rw [each b hb], low.sum_weight (M_le_q hp) hcard (lanePt l),
    bareTotal_eq expandA x _ (lab', g, l) hk, laneVal_eq, ← namedK_stable x hr e hts]
  dsimp only
  rw [hrun, ← heldKey_stable hr e hts]
  congr 1
  · have hrho : y₀.pk.1 = x.2.1 := by
      rw [OneKey.member_pk hp bπ hy₀, hrun, hK.keyIs]
      rfl
    obtain ⟨e1, e2, e3, e4⟩ := hPl k (lab', g, l) hk hπk rfl rfl b₀ y₀ hb₀ hy₀
    dsimp only at e1 e2 e3 e4
    rw [hrho, simπ] at e1 e2 e3 e4
    refine (shareAt_eq _ Q QL _ ?_ fun i e => (k7 l i e).symm).symm
    simp only [evalLane, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, eval_sub] at e1 e2 e3 e4
    have fix : ∀ {m : ℕ} {u v w : Fin m → Fq}, v = w - (fun i => u i - v i) → w = u := fun {m u v w} h => funext fun i => by
      have := congrFun h i
      simp only [Pi.sub_apply] at this
      linear_combination -this
    exact congr (congr (congr (congrArg Circuit.Lane.mk (fix e1)) (fix e2)) (fix e3)) (fix e4)
  · exact (shareAt_eq _ (Q - P) (QL - PL) _ sims fun i e => by rw [k6 i]; rfl).symm
end GyreHelped.Engine.Parts
