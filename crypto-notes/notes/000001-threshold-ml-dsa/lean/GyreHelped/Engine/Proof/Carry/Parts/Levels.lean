import GyreHelped.Engine.Proof.Carry.Parts.Low
import GyreHelped.Engine.Proof.Carry.Parts.Kept
import GyreHelped.Engine.Proof.Carry.Step.Lanes
import GyreHelped.Engine.Proof.Carry.ThetaJoin
/-! # What a sender hands off, as a function of its point

What a sender hands off is a function of its values and of the levels of the holders' keys (`shareOfVals`), so with polynomials
through them it is a function of low degree of the sender's point (`shareAt`, `low_shareAt`). The levels of the holders' keys lie on
such polynomials on both tables: on the game's table, with no luck, through the honest helpers' points, with the named key at each
lane; and on the simulator's, the same less the polynomials that the key generation's part of the link gives (`levels_polys`). -/
noncomputable section
namespace GyreHelped.Engine.Parts
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

theorem card_J (hp : p.Ok) {m : ℕ} (hm : m + p.h ≤ p.M) : #(p.J m) = m := by
  have hC : #p.Ch ≤ p.h := hp.2.2.2.2.1
  have h1 : #(firstOut p.Ch (p.h - #p.Ch)) = p.h - #p.Ch := OneKey.card_firstOut _ (by omega)
  have h2 : #p.C' ≤ p.h := (Finset.card_union_le _ _).trans (by omega)
  exact OneKey.card_firstOut _ (by omega)
theorem M_le_q (hp : p.Ok) : p.M ≤ q := by have := hp.1.small; omega
/-- Through `m` honest helpers, values of a function of degree below `m` give the function. -/
theorem through_low (hp : p.Ok) {V : Type} [AddCommGroup V] [Module Fq V] {d m : ℕ} {f : Fq → V} (hf : Low d f) (hd : d < m)
    (hm : m + p.h ≤ p.M) {v : Fin p.M → V} (hv : ∀ b, b ∉ p.Ch → v b = f (helperPt b)) (pt : Fq) :
    through (p.J m) pt v = f pt := by
  rw [← hf.sum_weight (M_le_q hp) (J := p.J m) (by rw [card_J hp hm]; exact hd) pt]
  exact sum_congr rfl fun b hb => by rw [hv b (mem_J_honest hb)]

/-- What is handed off at the point `y`, from polynomials of the values and of the keys' coordinates. -/
def shareAt (sl : Key.Slots L) (S : Finset (Fin p.N)) (Q : LanePoly) (K : Fin p.N → Fin L.ℓ → Fin sl.d → Fq[X]) (y : Fq) :
    Layer.Share L p.N :=
  shareOfVals L S (fun i => (Q.1 i).eval y) (fun i => (Q.2.1 i).eval y) (fun i => (Q.2.2.1 i).eval y)
    (fun i => (Q.2.2.2 i).eval y) fun i e => sl.elt fun c => (K i e c).eval y
theorem low_elt (sl : Key.Slots L) {d : ℕ} {K : Fin sl.d → Fq[X]} (h : ∀ c, (K c).natDegree ≤ d) :
    Low d fun y => sl.elt fun c => (K c).eval y :=
  (Low.pi fun c => Low.eval (h c)).map sl.basis.equivFun.symm.toLinearMap
theorem low_shareAt (sl : Key.Slots L) (S : Finset (Fin p.N)) {Q : LanePoly} {K : Fin p.N → Fin L.ℓ → Fin sl.d → Fq[X]}
    {d d₁ d₂ : ℕ} (h1 : ∀ i, (Q.1 i).natDegree ≤ d₁) (h2 : ∀ i, (Q.2.1 i).natDegree ≤ d₁) (h3 : ∀ i, (Q.2.2.1 i).natDegree ≤ d₁)
    (h4 : ∀ i, (Q.2.2.2 i).natDegree ≤ d) (h5 : ∀ i e c, (K i e c).natDegree ≤ d₂) (hd : d₂ + d₁ ≤ d) :
    Low d (shareAt sl S Q K) :=
  low_share L S (Low.pi fun i => Low.eval (h1 i)) (Low.pi fun i => Low.eval (h2 i)) (Low.pi fun i => Low.eval (h3 i))
    (Low.pi fun i => Low.eval (h4 i)) (fun i _ e => low_elt sl (h5 i e)) hd
theorem natDegree_sub_le' {P Q : Fq[X]} {d : ℕ} (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) : (P - Q).natDegree ≤ d :=
  (natDegree_sub_le _ _).trans (max_le hP hQ)
theorem elt_sub (sl : Key.Slots L) (u w : Fin sl.d → Fq) : sl.elt (u - w) = sl.elt u - sl.elt w := map_sub _ u w

section Reads
variable (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) (s : State p L)
/-- What a sender that passed and keeps the key hands off. -/
theorem sentShare_eq {lab : Label p} {g : ℕ} {b : Fin p.M} {y : Proc p p.κ} (hy : s.member lab.rid b = some y)
    {outs : Fin y.task.val → Circuit.Out p.κ Fq} (h : y.signAt expandA ω y.view = .pass outs) {key : KeyOut p L sl}
    (hk : helperKey expandA sl ω s b y.run = some key) (hg : g < y.task.val) :
    sentShare expandA sl ω s lab g b = shareOfVals L lab.req.signers (outs ⟨g, hg⟩).xi (outs ⟨g, hg⟩).x (outs ⟨g, hg⟩).e
      (fun i => ((outs ⟨g, hg⟩).m i).value) fun i e => sl.elt (key.levels lab.req.level i e) := by
  unfold sentShare
  simp only [hy, h, hk, dif_pos hg]
  rfl
theorem laneVal_eq (a : Name p) : laneVal expandA sl ω s a =
    shareOfVals L a.1.req.signers (simLane expandA ω s a.1.rid a.2.1 a.2.2).xi (simLane expandA ω s a.1.rid a.2.1 a.2.2).x
      (simLane expandA ω s a.1.rid a.2.1 a.2.2).e (simLane expandA ω s a.1.rid a.2.1 a.2.2).m
      fun i => heldKey expandA sl ω s a.1.rid.run a.1.req.level i (lanePt a.2.2) := rfl
end Reads
theorem bareTotal_eq (expandA : Rho → Mat) {n : ℕ} (x : Draws p L n) (K : Fin p.N → Fin L.ℓ → L.F) (a : Name p) {k : ℕ}
    (hk : k < n) : onSigners a.1.req.signers (bareTotal expandA x K a k) =
      let dl := Circuit.Draw.lane (expandA x.2.1) ((a.pub.map (·.2)).getD 0) (x.2.2.2.2 ⟨k, hk⟩)
      shareOfVals L a.1.req.signers dl.xi dl.x dl.e dl.m K := by
  unfold bareTotal drawAt
  rw [dif_pos hk]
  rfl

variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {gp n : ℕ} {π s : State p L} {r : Run p} {ω₁ : Table p L}
  {x : Draws p L n}

/-- The levels of the holders' keys on both tables, as polynomials: through the honest helpers' points on the game's table, with
the named key at each lane, and less the link's polynomials on the simulator's, where they give what its helpers hold. -/
theorem levels_polys (hp : p.Ok) (hH : Holds expandA sl ω₁ π) (hr : Reached H expandA sl ω₁ π)
    (hK : KeyLinked H expandA sl gp n π r ω₁ x) (ht : ∃ y ∈ π.takes, y.2.1.rid.run = r)
    (hs : ∀ b, b ∉ p.Ch → ∃ o, helperKey expandA sl ω₁ π b r = some o) {l : ℕ} (hl : l ∈ p.levels) :
    ∃ Q P : Fin p.N → Fin L.ℓ → Fin sl.d → Fq[X], (∀ i e c, (Q i e c).natDegree ≤ l + p.h - 1) ∧
      (∀ i e c, (P i e c).natDegree ≤ l + p.h - 1) ∧ (∀ i e c, ∀ b ∈ p.Ch, (P i e c).eval (helperPt b) = 0) ∧
      (∀ b, b ∉ p.Ch → ∀ o, helperKey expandA sl ω₁ π b r = some o → ∀ i e c, o.levels l i e c = (Q i e c).eval (helperPt b)) ∧
      (∀ b, b ∉ p.Ch → ∀ o, helperKey expandA sl x.1 π b r = some o → ∀ i e c,
        o.levels l i e c = (Q i e c - P i e c).eval (helperPt b)) ∧
      (∀ i y, heldKey expandA sl x.1 π r l i y = fun e => sl.elt fun c => (Q i e c - P i e c).eval y) ∧
      ∀ (t : Fin p.κ) i e, (sl.elt fun c => (Q i e c).eval (lanePt t)) = namedK expandA sl x π r i e := by
  have hκ : 1 ≤ p.κ := hp.1.1
  obtain ⟨hκl, hlM⟩ := hp.2.2.2.2.2.2.1 l hl
  obtain ⟨b₀, hb₀⟩ : ∃ b, b ∉ p.Ch := by
    obtain ⟨b, hb⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hp.D₀_lt_honest)
    exact ⟨b, Setup.mem_honest.1 hb⟩
  obtain ⟨o₀, ho₀⟩ := hs b₀ hb₀
  have hF := (hH.forms r (rhoAccepted_of_helperKey hb₀ ho₀)).1
  have hQ : ∀ i e c, ∃ Q : Fq[X], Q.natDegree ≤ l + p.h - 1 ∧
      (∀ b, b ∉ p.Ch → Q.eval (helperPt b) = (keyForms sl ω₁ π r b).keyAt l i e c) ∧
      ∀ t : Fin p.κ, Q.eval (lanePt t) = Q.eval 0 := by
    intro i e c
    obtain ⟨P₀, -, -, h⟩ := hF i e c
    obtain ⟨Q, h1, h2, h3⟩ := h l hl
    refine ⟨Q, h1, fun b hb => h2 b (Setup.mem_honest.2 hb), fun t => ?_⟩
    have h0 := h3 0 (by omega)
    rw [Nat.cast_zero, neg_zero] at h0
    rw [h0]
    exact h3 t.val (by have := t.2; omega)
  choose Q hQ1 hQ2 hQ3 using hQ
  choose P hP1 hP2 hP3 hP4 using hK.levels l hl
  have real : ∀ b, b ∉ p.Ch → ∀ o, helperKey expandA sl ω₁ π b r = some o → ∀ i e c,
      o.levels l i e c = (Q i e c).eval (helperPt b) := fun b hb o ho i e c => by rw [helperKey_levels ho, hQ2 i e c b hb]
  have sim : ∀ b, b ∉ p.Ch → ∀ o, helperKey expandA sl x.1 π b r = some o → ∀ i e c,
      o.levels l i e c = (Q i e c - P i e c).eval (helperPt b) := fun b hb o ho i e c => by
    obtain ⟨o₁, ho₁⟩ := hs b hb
    rw [eval_sub, ← real b hb o₁ ho₁, hP4 i b hb o₁ o ho₁ ho e c, add_sub_cancel_right]
  have held : ∀ i y, heldKey expandA sl x.1 π r l i y = fun e => sl.elt fun c => (Q i e c - P i e c).eval y := by
    intro i y
    refine through_low hp (f := fun y e => sl.elt fun c => (Q i e c - P i e c).eval y)
      (Low.pi fun e => low_elt sl fun c => natDegree_sub_le' (hQ1 i e c) (hP1 i e c)) (by omega) (by omega) (fun b hb => ?_) y
    obtain ⟨t, htm, rfl⟩ := ht
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1
      (helperHeld_of_holderKey hr (hr.core.takes t.1 t.2.1 t.2.2 htm).2.2 x.1 hb)
    obtain ⟨o₁, ho₁⟩ := hs b hb
    have hpub := helperKey_pub expandA sl ω₁ x.1 π b t.2.1.rid.run
    rw [ho₁] at hpub
    obtain ⟨o₂, ho₂, -⟩ := Option.map_eq_some_iff.1 hpub.symm
    rw [ho, Option.map_some, Option.getD_some]
    funext e
    congr 1
    funext c
    rw [← sim b hb o₂ ho₂ i e c, helperHeld_levels ho, helperKey_levels ho₂]
  refine ⟨Q, P, hQ1, hP1, hP2, real, sim, held, fun t i e => ?_⟩
  have h0 := hP3 i ⟨0, by omega⟩ e
  have z : lanePt (⟨0, by omega⟩ : Fin l) = 0 := by simp [lanePt]
  rw [z, held i 0] at h0
  have e1 : (fun c => (Q i e c - P i e c).eval 0) = (fun c => (Q i e c).eval 0) - fun c => (P i e c).eval 0 :=
    funext fun c => eval_sub _ _ _
  dsimp only at h0
  rw [e1, elt_sub] at h0
  simp only [hQ3]
  linear_combination h0
end GyreHelped.Engine.Parts
