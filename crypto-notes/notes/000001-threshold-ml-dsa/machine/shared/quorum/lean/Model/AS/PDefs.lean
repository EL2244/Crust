import Model.AS.DefL
import Model.AB.Gen
import Model.SKC.LaW1
/-! The parts of the proof of StmtL. -/
namespace E2E.AS
open Lean.Grind MM Fields Classical Skel E2E.AL E2E.AD E2E.AD.UB E2E.AB
open E2E.SKC (TK)
open E2E.SKC.W (FR)
open E2E.PB (PH Tb lz)
open E2E.PC (TieBad sdOf Fits sideDeg)

/-- The chance of an event on output, history and vault, under the guard. -/
noncomputable def valS (G : End) (E : Env) (nC : Nat) (cap : Caps) (S : Sys NQ EA) {α : Type} (W : α → VHA → VSt → Prop)
    (T : Prog VQA VAA α) : Rat := (guardA G E nC cap (vaultSysA G E S cap.run)).init.E fun s =>
  (T.run (guardA G E nC cap (vaultSysA G E S cap.run)).step s).Pr fun r => decide (W r.1 r.2.1 r.2.2.1)
noncomputable def gv (E : Env) (nC : Nat) (cap : Caps) : VHA × S1 → VQA → PH (VAA × (VHA × S1)) :=
  guarded .one E nC cap (AB.core1 theX .one E none 0)
def StE : Prop := ∀ (E : Env) (nC : Nat) (cap : Caps) (α : Type) (W : α → VHA → VSt → Prop) (T : Prog VQA VAA α),
  valS .one E nC cap engA W T ≤
    ((T.via (gv E nC cap) ([], {})).run lz []).Pr (fun r => decide (W r.1.1 r.1.2.1 r.1.2.2.v)) + cap.run * (((nC + 2 ^ 110 : Nat) : Rat) / 2 ^ 384)

/-- The secret of a key generation that has passed. -/
noncomputable def secAt (g : S1) (n : Nat) : Option Sec :=
  (g.runs[n]?).bind fun r => if r.1.R.kind = .keygen ∧ r.1.cs.isSome then some (secOf olds r.2.O) else none
structure Truth (E : Env) (h : VH) (g : S1) : Prop where
  passed : ∀ n i cs R, h.pars[n]? = some R → R.kind = .keygen → h.Passed n i cs → ∃ a, secAt g n = some a
  kg : ∀ n R a, h.pars[n]? = some R → R.kind = .keygen → secAt g n = some a →
    (∀ w e, h.All R n w e → w.lin → Fits R e (form E a .zero w)) ∧ ∃ a0 w0 d, keyDraw.Supp d ∧ a = newK a0 w0 d ∧
      ∀ i p k d', h.Stored n i p k d' → rowL.KeyTest d.s ∧ k.t = moveT (E.xa k.ρ) (form E a .zero (.tz k.ρ d')).q (dOf d')
  disk : ∀ m n R i p k d, h.Root m n → h.pars[m]? = some R → h.Stored m i p k d →
    ∃ a i0 p0 d0 fam, secAt g n = some a ∧ h.Stored n i0 p0 k d0 ∧ FitS (sideDeg R) (PC.side R) fam (stored .keygen a d0).sec ∧
      ∀ i' p' k', h.Stored m i' p' k' d → (g.v.disk p').sec = fam i'
def StV : Prop := ∀ (E : Env) (nC : Nat) (cap : Caps), ∃ I : VHA × S1 → Prop, I ([], {}) ∧ Keeps (gv E nC cap) I ∧
  ∀ s, I s → Base .one E nC cap s.1 s.2 ∧ Truth E (flat s.1) s.2

inductive XQ | v (q : VQA) | tie (c : TK) | fix (n : Nat) (r : Rid) (d : Vec)
inductive XA | v (a : VAA) | vb (x : VB)
def XQ.isTie : XQ → Nat | .tie _ => 1 | _ => 0
def Seed (q : VQA) (n : Nat) : Prop := ∃ i N, q = .q (.form n i .seed) N
noncomputable def fixed (fr : FR) (n : Nat) (r : Rid) (d : Vec) : FR := if fr n = none then E2E.upd fr n (some (r, d)) else fr
structure XS where
  h : VHA := []
  g : S1 := {}
  τ : Tb := []
  tab : TieTab := []
  fr : FR := fun _ => none
/-- No share of the seed leaves before the Sum is named, and it is named after a pass. -/
noncomputable def xstep (E : Env) (nC : Nat) (cap : Caps) (s : XS) : XQ → Dist (XA × XS)
  | .v q => if ∃ n, Seed q n ∧ s.fr n = none then .zero else
      ((gv E nC cap (s.h, s.g) q).run lz s.τ).map fun r => (.v r.1.1, { s with h := r.1.2.1, g := r.1.2.2, τ := r.2 })
  | .tie c => (lazy (univ VB) s.tab c).map fun r => (.vb r.1, { s with tab := r.2 })
  | .fix n r d => if ∃ i cs, (flat s.h).Passed n i cs then .pure (.v (.a (.bit true)), { s with fr := fixed s.fr n r d }) else .zero
def BadX (j : Nat) (s : XS) : Prop := ∃ n r d a V, ((flat s.h).firsts .keygen)[j]? = some n ∧ s.fr n = some (r, d) ∧
  secAt s.g n = some a ∧ look s.tab (r, sdOf a) = some V ∧ TieBad a d V
def StP : Prop := ∀ (E : Env) (nC : Nat) (cap : Caps) (j : Nat) (α : Type) (T : Prog XQ XA α) (q : Nat), Prog.Budget XQ.isTie T q →
  (T.run (xstep E nC cap) {}).Pr (fun r => decide (BadX j r.2)) ≤ 1 / 2 ^ 258 + q / 2 ^ 407

end E2E.AS
