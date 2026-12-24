import LedgerRules.SafeNonVacuity
import LedgerRules.CoFundingSafety
/-! An instance of the co-funding theorems: a mined payment in two ranges, one of which pays part of an output of the other.
    Small sizes and the toy hash mix. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
variable {W : Type} [DecidableEq W] (k : Kit W)
/-- A deposit makes notes of 60 and 7. Range 0 spends 60, pays an output of 50 and gives 10 to an output of 12;
    range 1 spends 7, pays the other 2 of that output and the fee cap of 5. -/
def shared : Option (Scn W × List (W × FReq W)) := do
  let pk (sd j : Nat) := (key k sd j).pk k.o k.P
  let (p, s) ← Scn.plan k {} 1 (pay k [] [(pk 1 1, 60)] (-70) 10 (pk 1 0) 2)
  let (b, s) ← s.prove k (HS k) (nks k 1) p 3
  let old := [← p.dr.outs[0]?, atFee (← p.q.chg k.o k.P) 3]
  let s := s.mine [b]
  let (p, _) ← s.plan k 1 (pay k ([1, 0].zip old) [(pk 2 1, 50), (pk 2 2, 12), (pk 1 0, 0)] 0 5 (pk 1 0) 0) [0, 2, 1, 3, 4]
  let tb (n : Note W) : Sh := if n.v = 12 then [(0, 10, 0)] else []
  let op (c : Cell W) := Plan.opens tb [] { p with q := { p.q with cells := [c] } }
  let u0 ← p.q.cells[0]?; let u1 ← p.q.cells[1]?
  let c0 := u0.wrap k.o k.P tb []; let c1 := u1.wrap k.o k.P tb []
  let l0 := c0.link k.o k.P p.au 0 1; let l1 := c1.link k.o k.P p.au 1 2
  let hd := { p.q.hd with As := [l0, l1].map (·.cell (val k.o) k.P) }
  let p0 := { p with q := { p.q with hd, cells := [c0] }, hx := p.hx.take 1, prev := l1 }
  let p1 := { p with q := { p.q with hd, lo := 1, cells := [c1] }, hx := p.hx.drop 1, prev := l0, nw := false }
  let S := [askF p0 (op u0) [p1.hand k.o k.P (op u1) 0], askF p1 (op u1) [p0.hand k.o k.P (op u0) 1]]
  let d ← S.mapM (signF k.o k.P box (fun _ _ => true) (k.o.num 1))
  let a := arch k.o k.P (HS k) s.ch; let an ← a.ancs.getLast?; let x := an.word k.o k.P
  let w (p : Plan W) := p.wits k.o k.P (nks k 1) an (a.find k.o k.P an.n) ((HS k).build k.o a.views) []
  let ws := (← w p0) ++ (← w p1)
  let b := p1.body k.o k.P (HS k) (k.P.x an.n) 2 ws
  let X := ws.zipIdx.flatMap fun (y, j) => [(.v (b.vpub k.o k.P x j), .v [] y.1), (.s (b.spub k.o k.P j), .s y.2)]
  pure (Scn.mine { s with X := X ++ s.X, log := d.flatMap (·.2) ++ s.log } [[(b, an.n, x)]], S.map (box.au k.o (k.o.num 1), ·))
def sharedC (S : List (W × FReq W)) : List (Call W) := S.flatMap fun p => devC (NS k).sc p.1 p.2.q ++ fundC k.o k.P p.2
def PreF (t : BT W) (x : Scn W × List (W × FReq W)) : Prop := bareOk k x.1 = true ∧ t.ok k (calls k (sharedC k x.2) x.1) = true ∧
  (∃ b ∈ bodies x.1.ch, ∀ p ∈ x.2, p.1 = box.au k.o (k.o.num 1) ∧ (signF k.o k.P box (fun _ _ => true) (k.o.num 1) p.2).isSome = true ∧ p.2.q.hd = b.toHd) ∧
  x.2.map (rng ·.2.q) = [[0], [1]] ∧ (∃ p ∈ x.2, ∃ y ∈ p.2.pays k.o k.P, y.1.v.toNat = 12 ∧ x.2.map (into k.o k.P (y.1.cm k.o) ·.2) = [10, 2]) ∧ x.2.map (fun p => ((p.2.pays k.o k.P).map (·.2), p.2.tail k.o k.P)) = [([50, 10], 0, 0), ([2], 5, 0)]
set_option synthInstance.maxSize 1000 in
instance (t x) : Decidable (PreF k t x) := by unfold PreF; infer_instance
/-- the hypotheses of out_once, tail_once and no_sink, with what each press pays -/
def Funded : Prop := ∃ D z Sg, ∃ S : List (W × FReq W), Cx k.o k.P D ∧ BOk box (NS k) Sg D z ∧ (∀ p ∈ S, RanF k.o k.P D p ∧ p.2.q.hd = z.b.toHd) ∧ S.Pairwise Apart ∧
  (∃ t ∈ (z.mv k.o k.P).outs, t.2 = 12 ∧ S.map (into k.o k.P t.1 ·.2) = [10, 2]) ∧
  S.map (fun p => ((p.2.pays k.o k.P).map (·.2), p.2.tail k.o k.P)) = [([50, 10], 0, 0), ([2], 5, 0)]
theorem funded_of {t} (h : (shared k).any (PreF k t ·) = true) : Funded k := by
  obtain ⟨⟨s, S⟩, -, h⟩ := (Option.any_eq_true ..).1 h
  obtain ⟨ok, n, ⟨b, mb, u⟩, r, ⟨p, mp, y, my, sh⟩, v⟩ := of_decide_eq_true h
  obtain ⟨c, Z, e, H, -⟩ := (bare_ex ok _).of_nc (BT.nc n)
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (e ▸ mb)
  have rs : ∀ p ∈ S, RanF k.o k.P (calls k (sharedC k S) s) p ∧ p.2.q.hd = z.b.toHd := fun p m => by
    obtain ⟨a, g, hd⟩ := u p m
    obtain ⟨y, g⟩ := Option.isSome_iff_exists.1 g
    exact ⟨(Prod.ext a rfl : p = (_, p.2)) ▸ (c.ranF (N := NS k) g fun _ q =>
      mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨p, m, a ▸ q⟩))).1, hd⟩
  refine ⟨_, z, _, S, c, (H.body z mz).1, rs, ?_, ⟨svn k.o y.1, (c.pays (H.body z mz).1 (rs p mp).1 (rs p mp).2).subset (mem_map_of_mem my), sh⟩, v⟩
  · have : (S.map (rng ·.2.q)).Pairwise fun a b => ∀ j ∈ a, j ∉ b := r ▸ by decide
    exact (pairwise_map (f := fun p : W × FReq W => rng p.2.q)).1 this
def tF : BT Nat := eval% BT.of (kitN mix) (((shared (kitN mix)).map fun x => calls (kitN mix) (sharedC (kitN mix) x.2) x.1).getD [])
theorem funded_twoWord : Funded (kitN mix) := funded_of _ (t := tF) (by decide +kernel)
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.funded_twoWord
