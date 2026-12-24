import LedgerRules.GlueRowsToSteps
import TerminalJoin.HeaderCollision
/-! The lower half of bytes_R (the tower design's recursive module), for any block check Vs on (anchor, words, bytes). It assumes, for each accepted stamp, header words m that hold the stamp's root, and linked satisfying assignments ob, one of them under the header's hash. All their circuits carry the trapdoor constants kt, t0, t1. It concludes safety, unless two headers collide, an assignment holds the trapdoor, or another hash is broken (OrBreak). Assignments of null and sgx are not among ob (glue_not_app); one of sgt enters as a leaf (sgt_enters), and one of sig beside it by sig_enters. -/
namespace LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits LedgerRules.Safe CompiledCircuits CompiledCircuits.FrameRows List
variable {net chid pk Kp P a} {v : Nat → Dial} (k : DialOk P v) {Ver : W4 × W4 → Prop} {X : List (Ub W4)} (tr : AllTrue (famQ net chid pk Kp a k) Ver X)
  {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Win W4 × Ch W4)} {B : Cs W4} (hB : Tg B) {hon : Hon W4} (ho : hon.Ok a (famQ net chid pk Kp a k))
include tr hB ho
theorem short_module {Lg} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {cv re L Check xs} {g : Nat → Rgy} {kt t0 t1 : Leaf.Dg} {Vs : Nat → W4 → List (List W4) → Bytes → Bool}
    (ob : Nat × Pack W4 × Bytes → List Ob) (m : Nat × Pack W4 × Bytes → Nat → TowerField.K)
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls a F J); let Q := stamps F.at' xs ch
    let ws := fun q : Nat × Pack W4 × Bytes => opens o (F.at' q.1) q.2.1
    (∀ t, 128 < (g t).n ∧ (g t).n ≤ 256) → (∀ q ∈ Q, (∀ y ∈ q.2.1, y.2.2 = anc o q.2.1) ∧ Vs q.1 (anc o q.2.1) (ws q) q.2.2) → (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Fresh ch) →
    (∀ q ∈ Q, Vs q.1 (anc o q.2.1) (ws q) q.2.2 → (∀ x ∈ ob q, FrameRows.Good Lg ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (F.at' q.1) (upH ((v 0).h P) (F.h q.1)) (F.Au q.1) (g q.1).n (g q.1).ka x) ∧ (∀ x ∈ ob q, Pin kt t0 t1 x) ∧ Links (ob q) ∧
      (∃ y ∈ ob q, kh (fV realC) 0 (g q.1).n (m q) (g q.1).ka = Leaf.d4 y.2 169) ∧ decW (Leaf.d4 (m q) 6) = o.H DomainTagNumber.it [tree1 o (ws q), anc o q.2.1] ∧ units q.1 (steps (ob q)) ⊆ X) →
    (∃ q ∈ Q, Collide (g q.1).ka ((m q :: heads (ob q)).map ((g q.1).n, ·)) ∨ ∃ x ∈ ob q, Pre kt t0 t1 x) ∨
    (∃ q ∈ Q, OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (stC o (F.at' q.1) 4094 [(ws q).map fun l => (full o false l).1] (anc o q.2.1) q.2.1) (steps (ob q)) (·.calls o) False) ∨
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
      (hon.Safe o P ((v 0).h P) a Ver J ch)) := fun l c f e => Classical.or_iff_not_imp_left.2 fun n =>
  whole_R k tr hB ho h.toNode (fun q => (steps (ob q), [_], _)) (cover h) f fun q u => by
    obtain ⟨e1, p, e2, ⟨y, w, e3⟩, e5, e4⟩ := e q u (c q u).2
    have d := (derived hL e1 e2 w e3).resolve_left fun z => n ⟨q, u, z.real p (l _)⟩
    rw [e5] at d
    exact ⟨d.1, e4, (c q u).1, d.2, by simp [els, opens, unit, Function.comp_def]⟩
end LedgerRules.RecursiveRows
namespace CompiledCircuits.FrameRows
open TowerField Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe
variable {Lg : Calls} {I : Inst} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {d n : Nat} {sg : W4 → W4 → Bool} {ka kt t0 t1 : Dg} {P : LedgerRules.ChainCircuits.Par} {Hs : Hist}
include hL
/-- An assignment of sgt, above checked and linked assignments l of null and sgx, is Good as a leaf (pub = false) for quorums of r ≥ 2^d rows, on rows whose signatures pass sg. The exceptions are a collision of headers, the trapdoor, or a break among the calls of y and l. -/
theorem sgt_enters (hd : d < 64) (s : 128 < n ∧ n ≤ 256) (on : P.off .sSig = false) {r} (hr : 2 ^ d ≤ r ∧ r < 2 ^ 64) {y : Gl} {l : List Gl} (g : y.Good Lg I d 1 sg n ka) (k2 : y.k = 2)
    (gl : ∀ z ∈ l, z.Good Lg I d 1 sg n ka ∧ z.k < 2) (k : LinksG (y :: l)) (pn : ∀ z ∈ y :: l, Pin kt t0 t1 z.x) {j ds p L}
    (c : ((sR P box).moved j true).checkD I.cv y.x.1.b y.x.1.cap ds p L = true) (f : p.port.map (·.2) = y.x.1.F.take 4 ++ ((y.p.port.map (·.2)).drop 4).take 8) :
    (Collide ka ((y.x.σ 0 :: heads ((y :: l).map (·.x))).map (n, ·)) ∨ ∃ x ∈ (y :: l).map (·.x), Pre kt t0 t1 x) ∨ OrBad I.o.H (zero I.o) [] (y :: l) (fun z => Gw.calls I.o d 1 (z.step I d 1))
      (∃ i w, Good Lg I P Hs (quorum r d) n ka ({ y.x.1 with read := fun _ => [.s i w], pub := false }, y.x.2) ∧ ∀ a ∈ SIn.ports (val I.o) P (quorum r d) (i, w), sg a.1 a.2) :=
  (sgt_app hL (Hs := Hs) hd g k2 gl k c f).imp (·.real (List.forall_mem_map.2 pn) s) <| .imp_left fun ⟨e, t, ht, h⟩ =>
    let ⟨_, _, _, v, a⟩ := signed_app (x := ({ y.x.1 with pub := false }, y.x.2)) (h r (Nat.le_trans ht hr.1) hr.2) e on
    ⟨_, _, ⟨g.1, g.2.1, a, g.2.2.1, g.2.2.2.1⟩, v⟩
/-- An assignment of sig, whose file has r0 rows, is Good for quorums of r ≥ r0 rows, as on a branch that admits sgt, if the signatures on its own rows pass sg. -/
theorem sig_enters {r0 r Gs j p L gs} {x : Ob} (s : x.Sat Lg) (k : check x.1.g x.1.b x.1.cap x.1.p x.1.L = true) (e : x.1.g.n = n ∧ x.1.g.ka = ka) (on : ∀ c, P.off c = false) (hr : r0 ≤ r ∧ r < 2 ^ 64)
    (c : (sR P (quorum r0 d)).checkCL I.cv Gs x.1.b x.1.cap j true p L gs = true) (f : (p.port.map (·.2)).take 4 = x.1.F.take 4)
    (g : ∀ a ∈ SIn.ports (val I.o) P (quorum r0 d) (Tr.sin.ofVars (.blank P (quorum r0 d)) (wit L decW x.2)), sg a.1 a.2) :
    ∃ i w, Good Lg I P Hs (quorum r d) n ka ({ x.1 with read := fun _ => [.s i w] }, x.2) ∧ ∀ a ∈ SIn.ports (val I.o) P (quorum r d) (i, w), sg a.1 a.2 :=
  have h := sig_signed hL (Hs := Hs) s k on hr.1 hr.2 c f g
  let ⟨_, _, _, v, a⟩ := signed_app h.2 h.1 (on _)
  ⟨_, _, ⟨s, k, a, e⟩, v⟩
/-- An assignment of null or sgx, under any reading, cannot meet App once the steps us of its children are at hand, unless the root of a step is 0 or collides with its own root. So neither is among the assignments that short_module takes. -/
theorem glue_not_app {Au} {y : Gl} (g : y.Good Lg I d 1 sg n ka) (k : y.k < 2) {rd b} (a : Ob.App I P Hs Au ({ y.x.1 with read := rd, pub := b }, y.x.2))
    {us} (v : valid I.o P Hs Au us) (c : b → ∀ o ∈ y.x.1.g.ks, decW (d4 (y.x.σ o) 6) ∈ us.map (·.root I.o)) :
    ∃ s ∈ rd y.x.2 ++ us, ¬ NC I.o.H (zero I.o) [(DomainTagNumber.it, [(s.pre I.o).1, (s.pre I.o).2]), (y.step I d 1).1.top I.o (y.step I d 1).2] := by
  have e : decW (d4 (y.x.σ 0) 300) = Gw.root I.o (y.step I d 1) := by
    obtain ⟨s, c, -, -, e, u, ⟨r, q⟩, -⟩ := g
    have b := (glue_ok (sg := sg) (relD hL (glue_nat _ _ _ _) s e) (kn := [_]) fun _ => .head _).2.2
    rw [q, List.map_append, List.map_drop, List.map_take, (fr hL s c).2.2] at b
    simp only [ite_eq_left k] at b; exact (List.cons.inj b).1
  obtain ⟨s, m, z⟩ := List.mem_map.1 (a us v c).2
  refine ⟨s, m, fun nc => ?_⟩
  replace z := z.trans e; unfold Gw.root at z; split at z
  · exact nc.nz _ (.head _) z
  · exact absurd (Prod.mk.inj (nc.inj _ (.head _) _ (.tail _ (.head _)) z)).1 (by decide)
end CompiledCircuits.FrameRows
#print axioms LedgerRules.RecursiveRows.short_module
#print axioms CompiledCircuits.FrameRows.sgt_enters
#print axioms CompiledCircuits.FrameRows.sig_enters
#print axioms CompiledCircuits.FrameRows.glue_not_app
