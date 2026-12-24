import LedgerRules.SpanDeviceHashSigner
import LedgerRules.TableNode
/-! R is idle in the device's end: Screened and Kept at R rows are those of the node's own family. The node under the table (checkRow) meets the premise AcceptedN. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.ChainCircuits.DevicePress
theorem arch_re {W} [DecidableEq W] {o : LedgerRules.Ops W} {P Hs G} {c c' : Sched} (e : ∀ t, (c t).1 = (c' t).1) : ∀ l, archS o P (Hist.re Hs G) c' l = archS o P Hs c l
  | [] => rfl
  | a :: l => by
    have i := arch_re (o := o) (P := P) (Hs := Hs) (G := G) e l
    unfold archS; dsimp only; rw [i, e]; generalize archS o P Hs c l = x; unfold Arch.push
    have : apply o (P.re (c' x.st.n).1) ((Hs.re G).re (c' x.st.n).2) x.st a.1 a.2 = apply o (P.re (c' x.st.n).1) (Hs.re (c x.st.n).2) x.st a.1 a.2 := rfl
    rw [this]; cases apply o (P.re (c' x.st.n).1) (Hs.re (c x.st.n).2) x.st a.1 a.2 <;> rfl
variable {cs : ℕ → Cfg} (h : ∀ t, (cs 0).next (cs t) = true) (R : ℕ)
theorem kept_R (A J ch ms) : Kept (famR h R) A J ch ms = Kept (fam h QuadByteHash.p12) A J ch ms := by
  have e : ∀ l, archS (I0 h).o (cs 0).P (H0 fun t => { cs t with K := R }) (famR h R).sch l = archS (I0 h).o (cs 0).P (H0 cs) (fam h QuadByteHash.p12).sch l :=
    (arch_re (o := (I0 h).o) (P := (cs 0).P) (Hs := H0 cs) (G := H0 fun t => { cs t with K := R }) (c := (fam h QuadByteHash.p12).sch) (c' := (famR h R).sch) (fun _ => rfl) :)
  funext au vr g; unfold Kept; dsimp only; erw [e]; rfl
theorem screened_R {A J ch ms d V N Rd} {L : List (DevicePress.Rel Rd)} (s : Screened (I0 h).o (cs 0).P (H0 fun t => { cs t with K := R }) d (Kept (famR h R) A J ch ms) V J ch N L) :
    Screened (I0 h).o (cs 0).P (H0 cs) d (Kept (fam h QuadByteHash.p12) A J ch ms) V J ch N L := kept_R h R A J ch ms ▸ s
omit h R in
/-- for any authority: sealOk is a separate test (nodeR reads the open words) -/
theorem row_node {σ τ ρ} {b : Ln3 σ τ ρ} {l ex m cap au cbLn body} (k : tabOk b l = true) (o : rowsOk b l ex m cap au cbLn body = true) {L Lb Ck xs ch s} (a : AcceptedR (fam (tab_el k) QuadByteHash.p12) (tableOf b l ex m cap) L Lb Ck xs ch s) :
    (∃ Ck', AcceptedN (I0 (tab_el k)).o (cfg b l 0).P (H0 (cfg b l)) (schC (cfg b l)) L Lb Ck' xs ch s) ∧ ∀ y r, y :: r <:+ ch → (brAt b l ex r.length).takes y.1 = true :=
  ⟨⟨_, a.node.1⟩, fun y r u => by obtain ⟨B, e, t⟩ := a.node.2 y r u; cases Option.some.inj ((rows_at o r.length).1.symm.trans e); exact t⟩
#print axioms row_node
#print axioms screened_R
end CompiledCircuits.Cfg
