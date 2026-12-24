import TwinCircuits.MovedBlocksSlice
import LedgerRules.RegistryClosedLinked
/-! The end with history and service under one closed test: the slots' pairs are part of what a closed set shows, the children's tables part of the end. The twin only. -/
open Finset
namespace RecursiveGate.Gt
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep CompiledCircuits TwinCircuits.FileTests LedgerRules.ChainCircuits RecursiveGate.RootCheck LedgerRules.RecursiveRows
open ChildLayoutSteps (Cell)
/-- ids with a slot, which of them are the service's, their relations, the fixed files; then advice -/
structure Hx where
  H : List ℕ
  sv : ℕ → Bool
  R : ℕ → Rel LedgerRules.ChainCircuits.Ck
  (P Q b J : ℕ → ByteArray)
  (ν μ n : ℕ → ℕ → ℕ)
  j : ℕ → ℕ
  a : ℕ → DerivationTables.AdQ
  s : ℕ → List Dv × List (ℕ × TwinCircuits.FileTests.St)
variable (g : Gt) (kg : Bool) (c : CompiledCircuits.Cfg) (h : c.ts = 1) (x : Hx) (D : Finset (Wi × Cell)) (G : Cfg.Lg) (i : ℕ) (w : Asg)
def kidOk : Bool := let a := x.a i; (if x.sv i then c.checkSv else c.checkQ) (x.R i) (x.b i) (g.cap i) (x.j i) a.p.1 a.p.2 a.gh a.hm a.he
def closedH : Bool := (x.H.all fun i => sliceOk (x.μ i) (x.b i) (g.cap i) (x.s i).1 (x.s i).2) && ((g.okT kg && g.twinOfH kg x.H x.P x.Q x.b x.ν x.μ x.n x.J) && ((HiddenChild.okAll (HiddenChild.chid c.chid) && CompiledPolyTest.omOk (HiddenChild.SP c.chid) && (ServiceTables.okAll (ServiceTables.chid c.chid) && ServicePolyTest.omOk (ServiceTables.SP c.chid))) && x.H.all (g.kidOk c x)))
/-- in every table with the rows a block keeps all its outputs, or is a switched-on call on the slice with all that it gives moved -/
def OnSl : Prop := ∀ i ∈ x.H, ∀ w, (glueC (x.b i)).Sat w → w 168 = 1#64 → ∀ j < g.cap i, let z := RowChecker.blk w j; let μ := x.μ i
  (∀ i < 8, μ (256 * j + 180 + i) = 256 * j + 180 + i) ∨ Moved μ j ∧ (z 167).getLsbD 56 = true ∧ CompiledCircuits.MaskedVerifierText.Slice (z 166) (z 167 &&& 0xff000000ff) ∧ (z 167).getLsbD 63 = Hi μ j
/-- tagged pairs are true and logged -/
def ExA : Prop := i ∈ x.H → g.ExH i (x.μ i) G w
/-- the child's table, decoded from the log, and the relation over it -/
def Got : Prop := i ∈ x.H → let v := w ∘ x.μ i; let a := x.a i; let R := x.R i; let u := wit a.p.2 decW v; ∃ T, if x.sv i then c.DecSK G (v ∘ a.hm.c) T ∧ Cfg.Chains (Cfg.ox h) (R.port (val (Cfg.ox h)) u) (c.tabSv T) else
  let o := (c.instQ h c.chid QuadByteHash.p12).o; c.DecK G (v ∘ a.hm.c) T ∧ (∀ z ∈ R.cks (val o) u, z.2.ok = true) ∧ c.cut.inn o (R.port (val o) u) (DerivationTables.rowsT c a T v)
/-- Ends; one step for slots; and from Check on bytes: each member has its child's table -/
def EndsH : Prop := (g.Ends kg D ∧ ∀ y, g.R.Acc (· ∈ D) y → g.ExA x G y.id (g.tab D y) → Got c h x G y.id (g.tab D y)) ∧ ∀ f kk r o e one many blk s, [r.top, one, many].all (g.top r) = true → RootCheck.check f e o r one many (RootCheck.Vf f g.R (g.VT kk)) blk s = true →
  ∃ a ws, RootCheck.parse s = some (a, ws) ∧ form o r blk a ws e = true ∧ let n := name f g.R (g.VT kk) e o r one many blk a ws; let E := g.ExA x G; let F := fun y => g.Fine kg (xh f) E D y ∧ Got c h x G y.id (g.tab D y)
    (∀ z ∈ calls f g.R (g.VT kk) e o r one many blk a ws, Has f (· ∈ D) z) → ∀ S, g.Closed kg (xh f) E D S → S n → (n.id = idH r one many blk ws ∧ F n) ∧ ∃ L : List _, (L.Nodup ∧ L.length ≤ #D) ∧ (g.rdT kg (xh f) E).Lk ((n.id, g.tab D n) :: L) ∧
      ∀ z ∈ L, ∃ y, z = (y.id, g.tab D y) ∧ Relation.ReflTransGen (fun a b => b ∈ (g.rdT kg (xh f) E).kd a.id (g.tab D a)) n y ∧ F y
variable {g kg c x D G} (N : ∀ i, (x.R i).Natural) (t : g.closedH kg c x = true)
include t
attribute [local irreducible] sliceOk okT twinOfH HiddenChild.okAll CompiledPolyTest.omOk ServiceTables.okAll ServicePolyTest.omOk Cfg.checkQ Cfg.checkSv Cfg.DecK Cfg.DecSK name calls RootCheck.check tab ExH hisOk
theorem spH : (g.okT kg = true ∧ g.twinOfH kg x.H x.P x.Q x.b x.ν x.μ x.n x.J = true) ∧ (HiddenChild.okAll (HiddenChild.chid c.chid) && CompiledPolyTest.omOk (HiddenChild.SP c.chid) && (ServiceTables.okAll (ServiceTables.chid c.chid) && ServicePolyTest.omOk (ServiceTables.SP c.chid))) = true ∧ ∀ i ∈ x.H, g.kidOk c x i = true :=
  have ⟨a, b⟩ := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 t).2; ⟨Bool.and_eq_true_iff.1 a, (Bool.and_eq_true_iff.1 b).imp_right List.all_eq_true.1⟩
include N
theorem endsH (e : g.Ends kg D) (s : g.Slots c h D G) : g.EndsH kg c h x D G := by
  have k : ∀ y, g.R.Acc (· ∈ D) y → g.ExA x G y.id (g.tab D y) → Got c h x G y.id (g.tab D y) := fun y a p m => by
    have q := (spH t).2.2 _ m; have z := fun j p' L gh u v => s y _ _ _ j p' L gh u v a ((twinH_of (spH t).1.1 (spH t).1.2).2 _ m).1 (N y.id) (p m)
    unfold kidOk at q; dsimp only at q ⊢; split_ifs at q ⊢; exacts [(z ..).2 q, (z ..).1 q]
  refine ⟨⟨e, k⟩, fun f kk r o y one many blk s a b => (e.2 f kk r o y one many blk s a b).imp fun _ => .imp fun _ => .imp_right <| .imp_right fun u v S p m => ?_⟩
  obtain ⟨i, -, u⟩ := u v; obtain ⟨z, u⟩ := u _ S p m
  exact ⟨⟨i, z, k _ z.1.1 z.2.2.1.2⟩, u.imp fun _ => .imp_right <| .imp_right fun u z m => (u z m).imp fun _ => .imp_right <| .imp_right fun z => ⟨z, k _ z.1.1 z.2.2.1.2⟩⟩
/-- Extraction with history and service proofs, assuming that the mechanical check accepts the circuit files; no files are shown here to pass it. The error terms are, in order, for proofs, folds, order with late pairs, history and service. -/
theorem endClosed : (g.TwinH kg x.H x.P x.Q x.b x.ν x.μ ∧ g.OnSl x ∧ type_of% @RecursiveGate.one_O) ∧ type_of% (@stayH g) ∧ ∀ Q : ℕ, let n : ℝ := #g.R.ids.toFinset
    (rf (Wi ⊕ Rows.In) Cell).Rare (fun E => ¬ g.EndsH kg c h x (pull .inl E) (pull .inr E)) ∅ Q ((Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) +
    (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) + ((2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 + Q ^ 2 / 2 / 2 ^ 256) + (Q * (1 / 2 ^ 160) + Q ^ 2 / 2 / 2 ^ 256) + (Q * (1 / 2 ^ 140) + Q ^ 2 / 2 / 2 ^ 256)) :=
  ⟨⟨twinH_of (spH t).1.1 (spH t).1.2, fun i m _ u v _ => slice (List.all_eq_true.1 (Bool.and_eq_true_iff.1 t).1 i m) u v, RecursiveGate.one_O⟩, @stayH g, fun Q => CipherLift.Rare.imp (fun _ => mt fun u => endsH h N t u.1 u.2.1) (twinH h (spH t).1.1 (spH t).2.1 Q)⟩
omit t N
/-- the ledger model's relations: pay's cut (id p), the files of the two caches (s: the service's) -/
def rlH (c : CompiledCircuits.Cfg) (p s i : ℕ) : Rel LedgerRules.ChainCircuits.Ck := if i = p then c.cut.R else CachedHistory.hR (i = s)
include h in
theorem rlH_nat (p s i) : (rlH c p s i).Natural := by unfold rlH; split; exacts [(cutQuad_ok (o := (c.instQ h c.chid QuadByteHash.p12).o) c.vt_nat).natural, CachedHistory.h_nat _]
#print axioms endClosed
#print axioms rlH_nat
end RecursiveGate.Gt
