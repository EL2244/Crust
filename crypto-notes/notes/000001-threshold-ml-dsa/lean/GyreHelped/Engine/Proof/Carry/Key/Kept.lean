import GyreHelped.Engine.Proof.Carry.Key.Sends
/-! # What the helpers keep, read from the cell

What a helper keeps of a run's key at a state on the way to the cell, on any table, is what the cell's plan keeps at its last echo
(`Kept`). Once the dealings are well formed on the game's table, they are on the simulator's too, so the key that its helpers hold
for each holder at any level, at 0, is the share form's value at 0 (`Ctx.heldKey_sim`). -/
noncomputable section
namespace GyreHelped.Engine.KeyLink
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

section Kept
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {π s : State p L} {r : Run p} {ω₁ : Table p L}
  (hπ : Reached H E sl ω₁ π) (hs : Reached H E sl ω₁ s) (e : Extends s π) (ω : Table p L) {b : Fin p.M}
include hπ hs e
theorem keyAt_eq_cell {z : Proc p 1} (hz : s.keyProc (.inl b) r = some z) {W : List (Input 1)} (hW : W <+: z.view)
    (h5 : 5 ≤ takesIn W) : ∃ y, π.keyProc (.inl b) r = some y ∧ W <+: y.view ∧ z.keyAt E sl ω W = (cellPlan E sl ω π r b).run W := by
  obtain ⟨y, hy, g⟩ := e.keyProc hz
  refine ⟨y, hy, hW.trans g.view, ?_⟩
  rw [← keyAt_stable E sl ω g (hs.core.key z (keyProc_mem hz).1).counted (takesIn_mono hW), keyAt_cell hπ hy ω (hW.trans g.view) h5]
theorem kept_of_last {z : Proc p 1} (hz : s.keyProc (.inl b) r = some z) {W : List (Input 1)} (hW : W <+: z.view)
    {o : KeyOut p L sl} (h : z.keyAt E sl ω W = .echo (.pass o)) : Kept sl E π r ω b o := by
  have k := keyAt_skel E sl ω (keyProc_mem hz).2.1 W
  rw [h] at k
  obtain ⟨y, hy, hWy, e'⟩ := keyAt_eq_cell hπ hs e ω hz hW (five_takes_of_last k.symm)
  exact ⟨y, W, hy, hWy, e'.symm.trans h⟩
theorem kept_of_pass {z : Proc p 1} (hz : s.keyProc (.inl b) r = some z) {W : List (Input 1)} (hW : W <+: z.view)
    {o : KeyOut p L sl} (h : z.keyAt E sl ω W = .pass o) : Kept sl E π r ω b o := by
  have k := keyAt_skel E sl ω (keyProc_mem hz).2.1 W
  rw [h] at k
  obtain ⟨W₀, o₀, rfl, h₀⟩ := keySkel_pass E sl k.symm
  obtain ⟨y, hy, hWy, e'⟩ := keyAt_eq_cell hπ hs e ω hz hW
    ((five_takes_of_last h₀).trans (takesIn_mono (List.prefix_append _ _)))
  exact ⟨y, W₀, hy, (List.prefix_append _ _).trans hWy, echo_of_pass (e'.symm.trans h)⟩
theorem kept_of_helperKey {o : KeyOut p L sl} (h : helperKey E sl ω s b r = some o) : Kept sl E π r ω b o := by
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨W, hW, h⟩ := List.exists_of_findSome?_eq_some h
  refine kept_of_pass hπ hs e ω hz ((List.mem_inits _ _).1 hW) ?_
  revert h
  cases z.keyAt E sl ω W <;> simp
theorem kept_of_helperHeld {o : KeyOut p L sl} (h : helperHeld E sl ω s b r = some o) : Kept sl E π r ω b o := by
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨W, hW, h⟩ := List.exists_of_findSome?_eq_some h
  have hW' := (List.mem_inits _ _).1 hW
  split at h
  · rename_i o' e'
    exact kept_of_last hπ hs e ω hz hW' (by rw [e', Option.some.inj h])
  · rename_i o' e'
    exact kept_of_pass hπ hs e ω hz hW' (by rw [e', Option.some.inj h])
  · cases h
omit hs e in
/-- Once an honest helper has passed key generation, every honest helper keeps its part of the key on any table. -/
theorem held_of_helperKey {ω' : Table p L} {a : Fin p.M} {o : KeyOut p L sl} (h : helperKey E sl ω' π a r = some o) (hb : b ∉ p.Ch) :
    (helperHeld E sl ω π b r).isSome := by
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨W, hW, h⟩ := List.exists_of_findSome?_eq_some h
  have hp : z.keyAt E sl ω' W = .pass o := by
    revert h
    cases z.keyAt E sl ω' W <;> simp
  have k := keyAt_skel E sl ω' (keyProc_mem hz).2.1 W
  rw [hp] at k
  obtain ⟨W₀, o₀, rfl, h₀⟩ := keySkel_pass E sl k.symm
  obtain ⟨y, hy, hWy⟩ := keyEcho_binds hπ hz ((List.mem_inits _ _).1 hW) hb
  obtain ⟨o', e'⟩ := keyAt_last E sl ω (keyProc_mem hy).2.1 h₀
  unfold helperHeld
  rw [hy]
  exact lastOut_isSome hWy e'
end Kept

section Shape
variable {E : Rho → Mat} {sl : Key.Slots L} {π : State p L} {r : Run p} {U₁ : List (Input 1)} {pc pf pr pt : List Fq[X]}
  {δ : Ext Fq} (hc : CellShape π r U₁ pc δ pf pr pt) {ω : Table p L} {b : Fin p.M} (hb : b ∉ p.Ch) {o : KeyOut p L sl}
include hc hb
theorem Kept.spec (h : Kept sl E π r ω b o) : o.levels = (cellForms sl ω π r b).keyAt ∧
    (o.rho, o.t) = (Key.rhoOf (Key.atZero 32 pr), Key.atZero (6 * 256) pt) ∧ RhoAccepted π r := by
  obtain ⟨y, W, hy, hW, e⟩ := h
  obtain ⟨U, x, rfl, -, rfl⟩ := last_form hc hb hy hW e
  exact ⟨rfl, rfl, b, y, .dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed, .listed pf]), pr, hb, hy,
    List.IsPrefix.trans ⟨.sealed pt :: U, by simp [twoPre]⟩ hW⟩
omit o in
theorem keyForms_cell (ω : Table p L) : keyForms sl ω π r b = cellForms sl ω π r b := by
  obtain ⟨y, R, hy, hv⟩ := hc.views b hb
  rw [keyForms, hy, Option.map_some, Option.getD_some, forms_cell hy ω (by rw [hv, takesIn_head]; omega)]
end Shape

theorem through_elt (sl : Key.Slots L) (J : Finset (Fin p.M)) (x : Fq) (v : Fin p.M → Fin sl.d → Fq) :
    through (p := p) J x (fun b => sl.elt (v b)) = sl.elt fun c => through (p := p) J x fun b => v b c := by
  simp only [through, Key.elt_smul, Key.elt_sum]
  congr 1
  funext c
  simp [Finset.sum_apply]

namespace Ctx
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {π : State p L} {r : Run p} {U₁ : List (Input 1)}
  {pc : List Fq[X]} {δ : Ext Fq} {pf pr pt : List Fq[X]} {e₁ : Key.Tape} {eK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq}
  {k : Gyre.Circuit.KeyDraw} {ω₂ ω₁ : Table p L} (C : Ctx H E sl π r U₁ pc δ pf pr pt e₁ eK k ω₂ ω₁)
include C

/-- On the game's table, the polynomial through the honest helpers' shares of a key value has the share form's value at 0. -/
theorem share_zero (ha : RhoAccepted π r) (i : Fin p.N) (e : Fin L.ℓ) (c : Fin sl.d) :
    (honestPoly fun b => (keyForms sl ω₁ π r b).key i e c).eval 0 = valKey sl π r ω₁ i e c := by
  obtain ⟨P, hP, hv, -⟩ := (C.holds.forms r ha).1 i e c
  have hv' : ∀ b ∉ p.Ch, P.eval (helperPt b) = (keyForms sl ω₁ π r b).key i e c := fun b hb => hv b (Setup.mem_honest.2 hb)
  rw [honestPoly_eq C.ok (hP.trans_lt C.ok.h_lt_honest) hv', valKey,
    through_fit C.ok hP fun b hb => by rw [hv' b hb, keyForms_cell C.shape hb]]

/-- On the simulator's table, the key that the helpers hold at a level, at 0, is the share form's value at 0. -/
theorem heldKey_sim (hh : ∀ b ∉ p.Ch, (helperHeld E sl ω₂ π b r).isSome) {l : ℕ} (hl : l ∈ p.levels) (i : Fin p.N) :
    heldKey E sl ω₂ π r l i 0 = fun e => sl.elt (valKey sl π r ω₂ i e) := by
  have kept : ∀ b ∉ p.Ch, ∃ o, helperHeld E sl ω₂ π b r = some o ∧ Kept sl E π r ω₂ b o := fun b hb => by
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hh b hb)
    exact ⟨o, ho, kept_of_helperHeld C.reach C.reach (Extends.refl π) ω₂ ho⟩
  obtain ⟨a, ha⟩ := exists_honest C.ok
  obtain ⟨o, -, ko⟩ := kept a ha
  have hR := (Kept.spec C.shape ha ko).2.2
  have hp := C.ok
  obtain ⟨⟨hκ, -, -, hM⟩, -, -, -, -, -, hlv, -⟩ := hp
  have hl1 : 1 ≤ l := hκ.trans (hlv l hl).1
  have hl2 : l ≤ 1024 := by have := (hlv l hl).2; omega
  funext e
  have e1 : heldKey E sl ω₂ π r l i 0 e =
      through (p.J (l + p.h)) 0 fun b => sl.elt ((cellForms sl ω₂ π r b).keyAt l i e) := by
    simp only [heldKey, through, Finset.sum_apply, Pi.smul_apply]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨o, ho, ko⟩ := kept b (mem_J_honest hb)
    rw [ho, Option.map_some, Option.getD_some, (Kept.spec C.shape (mem_J_honest hb) ko).1]
  rw [e1, through_elt]
  congr 1
  funext c
  obtain ⟨P, hP, hv, hq⟩ := (C.holds.forms r hR).1 i e c
  obtain ⟨Q, hQ, hw, h0⟩ := hq l hl
  obtain ⟨d1, -, d3⟩ := Deal.lift_holds p.M l p.C' (fun _ => eK i e c) hM hl2
  have hdeg : (Q - Deal.lift p.C' fun _ : Fin l => eK i e c).degree < #(p.J (l + p.h)) :=
    Deal.degree_lt_of_natDegree_le (d := l + p.h - 1) ((natDegree_sub_le _ _).trans (max_le hQ (d1.trans (by
      rw [Key.card_C' p C.ok]; omega)))) (by rw [Key.card_J p C.ok hl]; omega)
  refine (sum_helperWeight_of_fit (by unfold q; omega) hdeg (fun b hb => ?_) 0).trans ?_
  · have hb' := mem_J_honest hb
    rw [eval_sub, hw b (Setup.mem_honest.2 hb'), lift_const]
    simp only [keyForms_cell C.shape hb', (C.moved.held b hb').2.1 l hl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, formWeight]
    ring
  · have l0 := d3 ⟨0, hl1⟩
    have q0 := h0 0 hl1
    simp only [lanePt, Nat.cast_zero, neg_zero] at l0 q0
    rw [eval_sub, l0, q0, ← through_fit C.ok hP (v := fun b => (cellForms sl ω₁ π r b).key i e c) fun b hb => by
      rw [hv b (Setup.mem_honest.2 hb), ← keyForms_cell C.shape hb]]
    exact sub_eq_of_eq_add (valKey_moved C.ok (fun b hb => (C.moved.held b hb).1) i e c)

/-- Once a label of the run is taken, the own secret on any table stays as the state grows to the cell. -/
theorem ownSecret_stable {s : State p L} (hs : Reached H E sl ω₁ s) (e : Extends s π) (ht : ∃ y ∈ s.takes, y.2.1.rid.run = r)
    {ω : Table p L} : ownSecret E sl ω π r = ownSecret E sl ω s r := by
  obtain ⟨a, ha⟩ := exists_honest C.ok
  obtain ⟨t, ht', hr⟩ := ht
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1
    (helperHeld_of_holderKey hs (hr ▸ (hs.core.takes t.1 t.2.1 t.2.2 ht').2.2) ω ha)
  obtain ⟨z, hz, ho⟩ := Option.bind_eq_some_iff.1 ho
  obtain ⟨W, hW, ho⟩ := List.exists_of_findSome?_eq_some ho
  have h5 : 5 ≤ takesIn z.view := by
    refine le_trans ?_ (takesIn_mono ((List.mem_inits _ _).1 hW))
    have k0 := keyAt_skel E sl ω (keyProc_mem hz).2.1 W
    split at ho
    · rename_i o' e'
      rw [e'] at k0
      exact five_takes_of_last k0.symm
    · rename_i o' e'
      rw [e'] at k0
      obtain ⟨W₀, o₀, rfl, h₀⟩ := keySkel_pass E sl k0.symm
      exact (five_takes_of_last h₀).trans (takesIn_mono (List.prefix_append _ _))
    · cases ho
  obtain ⟨y, hy, g⟩ := e.keyProc hz
  obtain ⟨y', R, hy', hv⟩ := C.shape.views a ha
  obtain rfl := Option.some.inj (hy'.symm.trans hy)
  have hV : .dealt :: .taken :: U₁ ++ [.echoed] <+: z.view := by
    rcases List.prefix_or_prefix_of_prefix g.view (show .dealt :: .taken :: U₁ ++ [.echoed] <+: y'.view from
      ⟨.listed pc :: .coin δ :: R, by rw [hv]; simp⟩) with h | h
    · have h3 := C.shape.takesIn_twoPre
      have := takesIn_mono (h.trans (show .dealt :: .taken :: U₁ ++ [.echoed] <+: twoPre U₁ pc δ pf pr pt from
        ⟨[.listed pc, .coin δ, .echoed, .listed pf, .sealed pr, .sealed pt], by simp [twoPre]⟩))
      omega
    · exact h
  unfold ownSecret
  unfold through
  refine congrArg₂ Prod.mk (sum_congr rfl fun b hb => ?_) (sum_congr rfl fun b hb => ?_) <;> dsimp only
  · rw [batch1Out_eq_cell hs e C.reach C.shape hz hV ω (mem_J_honest hb)]
  · rw [helperHeld_taken hs e ⟨t, ht', hr⟩ ω (mem_J_honest hb)]
end Ctx
end GyreHelped.Engine.KeyLink
