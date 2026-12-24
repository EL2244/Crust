import Refine.MoulinMajorityFull.Proof.Class
import Refine.MoulinMajorityFull.Proof.KeyRunMade
import Refine.MoulinMajorityFull.Proof.KeyRunOnBase
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Classical Shared.Games Moulin.Proof
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def keyKeep (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (out : Outputs Affine) (r : Broadcast G) (pad wide : Vals) : OutputShares :=
  (Batch.keptOf t out r).out i o + Pi.single .pad pad + Pi.single .wideMask wide

omit X in
theorem made_of_outputs {t : MoulinMajority.Task G} (htry : t.attempts = 0) {i : Party G} {o : PartyState G} {out : Outputs Affine} {outs : key.Outputs}
    {sz : dealt.Sizes} {pts0 pts : dealt.Points} {c prog : program.Program} (r : Broadcast G) (pad wide : Vals)
    (hA : Key.OutputsAt t i o out outs pts prog) (hsm : SizesMade sz pts0 c pts) (hD : Key.DealtAt t i o pts0)
    (hc1 : 33 ≤ (t.plan.count t true).1) (hc2 : 1301 ≤ (t.plan.count t true).2) :
    outs.keep pts prog ⦃ m => MadeIs m (keyKeep t i o out r pad wide) ⦄ := by
  obtain ⟨tf, hf, bf, ht, hh, hb, hkey, hgm, hbits, hmb, hom, -, -, -⟩ := hA
  have hk : pts.kept = pts0.kept ∧ pts.kept_q = pts0.kept_q := by
    by_cases hp : (pts0.plain : alloc.vec.Vec field.Fp).val = []
    · rw [(hsm.1 hp).2]; exact ⟨rfl, rfl⟩
    · exact ⟨(hsm.2 hp).2.2.2.1, (hsm.2 hp).2.2.2.2⟩
  have tk : Check.Tab Check.IsP pts.kept.val (t.plan.count t true).1 (fun k => (t.plan.points t i o true k).1) := by
    rw [hk.1]; exact hD.1
  have tq : Check.Tab Check.IsQ pts.kept_q.val (t.plan.count t true).2 (fun k => (t.plan.points t i o true k).2) := by
    rw [hk.2]; exact hD.2.1
  refine key_keep_spec outs pts prog (keyKeep t i o out r pad wide) ht hh hb (by rw [tk.1]; exact hc1)
    (fun a ha => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha; exact (tk.2 k hk).1) (by rw [tq.1]; exact hc2)
    (fun a ha => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha; exact (tq.2 k hk).1) ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have e := hkey k hk
    by_cases h : k < 2816 <;> simp [keyKeep, Batch.keptOf, h] at e ⊢ <;> exact e
  · intro k hk
    simpa [keyKeep, Batch.keptOf] using hgm k hk
  · intro k hk
    simpa [keyKeep, Batch.keptOf] using hbits k hk
  · intro k hk
    have hk' : k < pts.kept.val.length := by rw [tk.1]; omega
    have e := (tk.2 k hk').2
    simp [keyKeep, Batch.keptOf]
    rw [List.getElem?_eq_getElem hk', Option.getD_some, e]
    exact hmb k hk
  · intro l hl
    have hk' : 21 + l < pts.kept.val.length := by rw [tk.1]; omega
    have e := (tk.2 (21 + l) hk').2
    simp [keyKeep, Batch.keptOf]
    rw [List.getElem?_eq_getElem hk', Option.getD_some, e]
    exact hom l hl
  · intro k hk
    have hk' : k < pts.kept_q.val.length := by rw [tq.1]; omega
    have e := (tq.2 k hk').2
    simp [keyKeep, Batch.keptOf, htry, hk]
    rw [List.getElem?_eq_getElem hk', Option.getD_some, e]
omit X in
theorem keep_om_cut {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {out : Outputs Affine} {outs : key.Outputs} {pts : dealt.Points}
    {prog : program.Program} (r : Broadcast G) (pad wide : Vals) (hA : Key.OutputsAt t i o out outs pts prog) :
    cut (12, 0) (keyKeep t i o out r pad wide .seedCoin) = keyKeep t i o out r pad wide .seedCoin := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -, -⟩ := hA
  funext k
  by_cases hk : k < 12 <;> simp [cut, keyKeep, Batch.keptOf, hk]
  exact (h12 k (by omega)).symm
omit X in
theorem keep_pad_wide {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {out : Outputs Affine} {outs : key.Outputs} {pts : dealt.Points}
    {prog : program.Program} (r : Broadcast G) (pad wide : Vals) (hA : Key.OutputsAt t i o out outs pts prog) :
    keyKeep t i o out r pad wide .pad = pad ∧ keyKeep t i o out r pad wide .wideMask = wide := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hp, hw⟩ := hA
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · simp [keyKeep, Batch.keptOf, hp k]
  · simp [keyKeep, Batch.keptOf, hw k]

omit X in
theorem madeIs_keyKeep {m : key.Made} {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {out : Outputs Affine} {r : Broadcast G}
    {pad wide pad' wide' : Vals} (h : MadeIs m (keyKeep t i o out r pad wide)) : MadeIs m (keyKeep t i o out r pad' wide') := by
  obtain ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3, e1, e2, e3, f1, f2, f3⟩ := h
  exact ⟨a1, a2, fun k hk => by simpa [keyKeep] using a3 k hk, b1, b2, fun k hk => by simpa [keyKeep] using b3 k hk,
    c1, c2, fun k hk => by simpa [keyKeep] using c3 k hk, d1, d2, fun k hk => by simpa [keyKeep] using d3 k hk,
    e1, e2, fun k hk => by simpa [keyKeep] using e3 k hk, f1, f2, fun k hk => by simpa [keyKeep] using f3 k hk⟩
end Refine.MoulinMajorityFull
