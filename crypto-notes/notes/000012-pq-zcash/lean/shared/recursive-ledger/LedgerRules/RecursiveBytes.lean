import LedgerRules.NodeStampCheck
import LedgerRules.RecursiveStatement
import LedgerRules.JoinedDerivation
/-! The recursive back end on bytes: blocks that the model's node accepts and whose stamps pass nodeR. An extractor of linked, satisfying assignments is assumed. -/
namespace LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits LedgerRules.Safe CompiledCircuits CompiledCircuits.FrameRows List
theorem cover {o : Ops W4} {P Hs} {F : Fam o P Hs} {L Ln Check xs ch s} (h : AcceptedO o P Hs F.sch L Ln Check xs ch s) : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ e, (r.length, p, e) ∈ stamps F.at' xs ch := by
  induction h with
  | nil => simp
  | @cons _ ch s _ _ b _ z a ih =>
    obtain ⟨b, ms⟩ := b
    have n : s.n = ch.length := by simpa using z.toNode.split.1.n F.sch_ok
    refine fun l' r e => (suffix_cons_iff.1 e).elim (fun e p m => ?_) fun e p m => (ih l' r e p m).imp fun _ => mem_append_right _
    cases e; obtain ⟨y, my, -⟩ := (check_evs a).2 p m; rw [n] at my
    exact ⟨y, mem_append_left _ (mem_map_of_mem my)⟩
theorem kh_congr {f z n k} {m m' : Nat → TowerField.K} (e : ∀ i < n, m i = m' i) : kh f z n m k = kh f z n m' k := by
  have q : q4 z n m = q4 z n m' := by funext o; simp only [q4]; congr 1 <;> exact ite_congr rfl (e _) fun _ => rfl
  have : ∀ c i s, go f z n m i c s = go f z n m' i c s := fun c => by induction c <;> simp [go, *]
  simp only [kh, this]
theorem digest_eq {o g b a ws ev} : digest o g b a ws ev = kh (fV realC) 0 g.n (hdr o g b a ws ev) g.ka := by
  rw [← fB_eq]; unfold digest; exact kh_congr fun i l => by simp [l]
variable {net chid pk Kp P a} {v : Nat → Dial} (k : DialOk P v) {Ver : W4 × W4 → Prop} {X : List (Ub W4)} (tr : AllTrue (famQ net chid pk Kp a k) Ver X)
  {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Win W4 × Ch W4)} {B : Cs W4} (hB : Tg B) {hon : Hon W4} (ho : hon.Ok a (famQ net chid pk Kp a k))
include tr hB ho
/-- The final theorem for the recursive back end, on bytes. ex: for a stamp that Vf accepts, the objects ob q are checked, linked, and one of them shows the digest. -/
theorem bytes_R {Lg} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {cv re L Check xs} {g : Nat → Rgy} {Vf : Nat → _} (ob : Nat × Pack W4 × Bytes → List Ob)
    (h : AcceptedO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls a F J); let Q := stamps F.at' xs ch
    let ws := fun q : Nat × Pack W4 × Bytes => opens o (F.at' q.1) q.2.1
    (∀ q ∈ Q, nodeR o (F.at' q.1) (g q.1) true q.2.2 (Vf q.1) q.2.1) → (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Fresh ch) →
    (∀ q ∈ Q, ∀ d, Vf q.1 (g q.1).top ((g q.1).rk + 2) d q.2.2 → (∀ x ∈ ob q, FrameRows.Good Lg ⟨o, cv, re, opsQuad_num _ _ _ _⟩ (F.at' q.1) (upH ((v 0).h P) (F.h q.1)) (F.Au q.1) (g q.1).n (g q.1).ka x) ∧ Links (ob q) ∧
      (∃ y ∈ ob q, d = Leaf.d4 y.2 169) ∧ units q.1 (steps (ob q)) ⊆ X) →
    (∃ q ∈ Q, Lost (g q.1).n (g q.1).ka (hdr o (g q.1) true (anc o q.2.1) (ws q) q.2.2) (ob q)) ∨
    (∃ q ∈ Q, OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (stC o (F.at' q.1) 4094 [(ws q).map fun l => (full o false l).1] (anc o q.2.1) q.2.1) (steps (ob q)) (·.calls o) False) ∨
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
      (hon.Safe o P ((v 0).h P) a Ver J ch)) := fun c f e => Classical.or_iff_not_imp_left.2 fun n =>
  whole_R k tr hB ho h.toNode (fun q => (steps (ob q), [_], _)) (cover h) f fun q m => by
    have c := c q m; simp only [nodeR, Bool.and_eq_true, all_eq_true, beq_iff_eq] at c
    obtain ⟨e1, e2, ⟨y, u, e3⟩, e4⟩ := e q m _ c.2
    have d := (derived hL e1 e2 u (digest_eq.symm.trans e3)).resolve_left fun z => n ⟨q, m, z⟩
    exact ⟨d.1, e4, c.1.1, d.2, by simp [els, opens, unit, Function.comp_def]⟩
end LedgerRules.RecursiveRows
#print axioms LedgerRules.RecursiveRows.bytes_R
