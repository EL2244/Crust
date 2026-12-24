import LedgerRules.SpanDevice
/-! Joins: a release of the device meets RelA; Screened and LaneSafe feed joined. -/
set_option linter.defProp false
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.DevicePress TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
theorem ok_relA {cs : ℕ → Cfg} {h : ∀ t, (cs 0).next (cs t) = true} {A R d} {ρ : DevicePress.Rel R} (k : ρ.Ok (fam h QuadByteHash.p12).boxed A d) : RelA h A ρ := by
  obtain ⟨_, B, mB, br, _⟩ := Table.press_inv k.pr
  have z := (k.rows B mB br).1
  refine ⟨k.1, k.2, ?_, k.4, k.5, k.6⟩
  rw [← br, z]; exact congrArg Par.branch (next_el h ρ.t).2.2.1
variable {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l : List (Ln3 σ τ ρ)} {ex : TowerProofs.Rows.D → Ex} {m : PS W4} {cap cbLn : ℕ}
theorem rel_relA {au body} (k : tabOk b l = true) (o : rowsOk b l ex m cap au cbLn body = true) {nt c KL occ seed T' t M L g br kd en ys q lq ps sg} {who : List (DefaultFormat.Mean W4)}
  (h : SingleDevice.release nt (I0 (tab_el k)).o T' KL c occ seed (.pay M L g) br (.press kd en ys q lq) = some (.sigs ps sg)) (s : T'.rows ⊆ (tableOf b l ex m cap).rows)
  (bt : (cfg b l t).P.branch = q.hd.branch) (hm : ∀ x ∈ who, x.Z ∈ DefaultFormat.all (tableOf b l ex m cap).tab ∧ x.Z.s.has x.j = true) :
  ∃ r : DevicePress.Rel (TransparentLane.reads c), RelA (tab_el k) (tableOf b l ex m cap) r ∧ r.c = kd ∧ r.en = en ∧ r.ys = ys ∧ r.F.q = q := by
  obtain ⟨r, ok, e, -⟩ := rel_of (t := t) (who := who) h (tied_rows k o) s ((congrArg Par.branch (next_el (tab_el k) t).2.2.1).trans bt) hm
  simp only [Prod.mk.injEq] at e
  exact ⟨r, ok_relA ok, e.2.2.2.1, e.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1⟩
def jn (k : tabOk b l = true) {ln v0 sub must nt KL occ seed T' Cr Ver J ch N BL Sh lz st M L g br ps sg lq bd} {Lg : List (DevicePress.Rel (TransparentLane.reads (laneC b l ln v0 sub must)))} {r}
  (sc : Screened (I0 (tab_el k)).o (cfg b l 0).P (H0 (cfg b l)) (cfg b l 0).d Cr Ver J ch N Lg)
  (ls : LaneSafe (I0 (tab_el k)).o (cfg b l 0).P (laneC b l ln v0 sub must) ((laneC b l ln v0 sub must).lim BL) Sh lz ch st) (mr : r ∈ Lg) (s : T'.rows ⊆ (tableOf b l ex m cap).rows)
  (h : SingleDevice.release nt (I0 (tab_el k)).o T' KL (laneC b l ln v0 sub must) occ seed (.pay M L g) br (.press r.c r.en r.ys r.F.q lq) = some (.sigs ps sg)) (sh) (mb : bd ∈ bodies (ch.map (·.1))) (e) :=
  joined sc ls mr (fun B v => up_rows k B (s v)) h sh mb e
#print axioms rel_relA
#print axioms jn
end CompiledCircuits.Cfg
