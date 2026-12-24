import Aggregate.Kernel.Proof.Follows.TreeRecorder
import Aggregate.Kernel.Proof.RingJoin
import Aggregate.Kernel.Proof.TreeBytes
import Aggregate.Trees.Statement.Node
/-! # The tests on the lists of the tree, from their parts

The numbers 300 + N and 400 + N name the join and the wrap of the size class N, and an outer system goes by its byte. -/
open Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Transcript

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Tree.Rec (Size Wrapped sizes outers wholeJoin wholeWrap wholeOuter)

variable {S : StackData} {D : Dat} {c : Size} {k nP nG nL w u n : ℕ}

theorem join_of_run {a} (hok : D.ok = true)
    (h : Ev (@Fast.Rules.wholeJoin Q iA iM (D.chkK nmul).ck fops c) (stt [] 0 0 0 0 0 0) a (stt [] nP nG nL w u n)) :
    Stands D (wholeJoin ops c {}).2 := by
  have e : @wholeJoin Q ⟨fAdd⟩ ⟨fMul⟩ fops c = wholeJoin ops c := by rw [fAdd_fun, fMul_fun, fops_eq]
  exact e ▸ (of_run hok (@sim_Tree_wholeJoin Q ⟨fAdd⟩ ⟨fMul⟩ (D.chkK nmul).ck fops c) h).2

theorem outer_of_run {a} (hok : D.ok = true)
    (h : Ev (@Fast.Rules.wholeOuter Q iA iM (D.chkK nmul).ck fops c k) (stt [] 0 0 0 0 0 0) a (stt [] nP nG nL w u n)) :
    Stands D (wholeOuter ops c k {}).2 := by
  have e : @wholeOuter Q ⟨fAdd⟩ ⟨fMul⟩ fops c k = wholeOuter ops c k := by rw [fAdd_fun, fMul_fun, fops_eq]
  exact e ▸ (of_run hok (@sim_Tree_wholeOuter Q ⟨fAdd⟩ ⟨fMul⟩ (D.chkK nmul).ck fops c k) h).2

/-- The test on sizes, on the value of a wrap's run. -/
def wrapOk (a : Wrapped Q (Top.Leaves Q (Out Q) × Lc Q × List (Lc Q) × Tr Q) × Tr Q) : Bool :=
  let r := a.1.left.rest
  Built.shortLog r.2.2.2 && (r.1.opened ++ r.1.rest.opened).all fun o => Built.shortPath o.row o.kids

theorem wrap_of_run {a} (hok : D.ok = true)
    (h : Ev (@Fast.Rules.wholeWrap Q iA iM (D.chkK nmul).ck fops flimb c) (stt [] 0 0 0 0 0 0) a (stt [] nP nG nL w u n))
    (hf : wrapOk a = true) : Stands D (wholeWrap ops Q.limb c {}).2 ∧ Tree.Rec.small c = true := by
  have e : @wholeWrap Q ⟨fAdd⟩ ⟨fMul⟩ fops flimb c = wholeWrap ops Q.limb c := by
    rw [fAdd_fun, fMul_fun, fops_eq, flimb_fun]
  obtain ⟨v, t⟩ := of_run hok (@sim_Tree_wholeWrap Q ⟨fAdd⟩ ⟨fMul⟩ (D.chkK nmul).ck fops flimb c) h
  rw [e] at v t
  exact ⟨t, by simpa only [Tree.Rec.small, v, wrapOk] using hf⟩

theorem tie_of {ly : Tie.Lay} {ty : ℕ} {file : List UInt8} {L : Tie.Terms} {s : Sh Q} (t : Stands D s) (hl : D.ly = ly)
    (hr : Tie.read file = some L) (ha : D.agrees (Tree.Rec.pick L ty) = true) :
    Tree.Rec.tie ly ty file D.cert s = true := by
  simp only [Tree.Rec.tie, hr]
  exact hl ▸ t _ ha

/-- If the data pass the kernel's tests and each file agrees with them, the tests on the lists of the tree pass. -/
theorem tree_tested_of {file : ℕ → List UInt8} {D : ℕ → Dat} (hS : S.TestedTree)
    (hm : ∀ c ∈ sizes, Stands (D (300 + c.lc)) (wholeJoin ops c {}).2 ∧
      (Stands (D (400 + c.lc)) (wholeWrap ops Q.limb c {}).2 ∧ Tree.Rec.small c = true) ∧
      AgreesMiddle S (D (300 + c.lc)) (D (400 + c.lc)) c (file (300 + c.lc)))
    (ho : ∀ o ∈ outers, Stands (D o.1) (wholeOuter ops o.2.1 o.2.2.1 {}).2 ∧ AgreesOuter (D o.1) o.2.2.2 (file o.1)) :
    Tree.Files.Tested ⟨fun c => file (300 + c.lc), fun c k => (D (300 + 100 * k + c.lc)).cert, file,
      fun b => (D b).cert⟩ := by
  refine ⟨fun c hc => ?_, fun o h => ?_⟩
  · obtain ⟨j, ⟨w, s⟩, lj, lw, L, hr, aj, aw, ha⟩ := hm c hc
    obtain ⟨t, ht, e, k⟩ := tree_tables hS hc ha
    exact ⟨tie_of j lj hr aj, tie_of w lw hr aw, s, t, ht, e, L, hr, k⟩
  · obtain ⟨t, hl, L, hr, ha⟩ := ho o h
    exact tie_of t hl hr ha

end Aggregate.Iop.Fidelity.Kernel
