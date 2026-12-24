import Gyre.Async.Quantum.Proof.Hashed.LocalAct
import Gyre.Async.Quantum.Proof.Hashed.LocalAdapt
import Gyre.Async.Quantum.Proof.Hashed.Steps
open Gyre.Async.Base Gyre.Async.Coupling Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Loc
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling.Luck Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (c : Ctx Fq (V L) ℕ) (h : In (V L) → Ans L)
  (U : In (V L) → Prop) (x : Proc ℕ (V L))

def J (s : Sd L) : Prop := ∃ j sh, Fact.joined s j sh ∈ x.mem
abbrev position (s : Sd L) : ℕ := Rename.Mv.position x.party s
def Need : Fact ℕ (V L) → Prop
  | .ok (.committee r) => c.committeeOk r = true
  | .joined s j _ => position x s = j ∧ j ∈ s.members ∧ c.committeeOk s.committee = true ∧ Coupling.Luck.Ranges p s
  | .held e => ∀ s k, e.dec = some (s, k) → J x s
  | .first s _ _ => J x s
  | .made s l (.deal Hd key item) => J x s ∧ ∀ y ∈ rootPts p h s (c.mkRoot s (position x s) Hd.prev Hd.N l key item), U y
  | .dealt s keys Hd => J x s ∧ (∀ y ∈ ptsD h s (position x s) Hd, U y) ∧ ∀ z, x.joinedAt s = some z →
      ∀ y ∈ sumPts p h s (totals c (c.weighs s (position x s) Hd) s (position x s) Hd.prev Hd.N keys z.2), U y
  | .good s i Hd key item => J x s ∧ (∀ y ∈ ptsD h s i Hd, U y) ∧ (position x s ≠ i →
      rootOf Hd (position x s) = rootOn (digs p h h) s Hd.b i (position x s) (c.mkRoot s i Hd.prev Hd.N (position x s) key item) ∧
        ∀ y ∈ rootPts p h s (c.mkRoot s i Hd.prev Hd.N (position x s) key item), U y)
  | .tookSums dg => U (.kings dg)
  | .got s j (.check st pf) | .tookCheck s st j pf => ∀ y ∈ ptsK h s st j pf, U y
  | .proofHeld s st run j pf => run = 1 → ∀ y ∈ ptsK h s st j pf, U y
  | .took s st j k _ pf xs => ∃ salt, U (.vec (s, st, j, k) (xs, salt)) ∧
      pf.hashes[k - 1]? = some ([], (digs p h h).vec s st j k (xs, salt))
  | _ => True
abbrev InM (s : Sd L) (ds : List (Stmts ℕ (V L))) (st : Step) (j : ℕ) (pf : Proof ℕ (V L)) : Prop := ∀ y ∈ ptsM h s ds st j pf, U y
structure Inv : Prop where
  logs : ∀ w s, Entry.opn s ∈ x.logs w → openOk .none s = true
  need : ∀ y ∈ x.mem, Need p c h U x y
  mul : ∀ y ∈ x.mem, Luck.Mul.Needs (InM h U) x y
variable {p c h U x} {c' : Ctx Fq (V L) ℕ} {h' : In (V L) → Ans L} {U' : In (V L) → Prop} {x' : Proc ℕ (V L)}
theorem moved {f : (In (V L) → Ans L) → List (In (V L))} (a : Adapt f h fun _ => True) (hh : ∀ y, U y → h' y = h y)
    (hU : ∀ y, U y → U' y) (k : ∀ y ∈ f h, U y) : ∀ y ∈ f h', U' y := by
  rw [a.eq trivial fun y hy => hh y (k y hy)]
  exact fun y hy => hU y (k y hy)
theorem Need.move {y} (k : Need p c h U x y) (e : Alike c c') (hh : ∀ y, U y → h' y = h y) (hU : ∀ y, U y → U' y)
    (hp : x'.party = x.party) (hm : x.mem ⊆ x'.mem) (hj : ∀ s, J x s → x'.joinedAt s = x.joinedAt s)
    (hw : ∀ s i Hd, On h (ptsD h s i Hd) h' → c'.weighs s i Hd = c.weighs s i Hd) : Need p c' h' U' x' y := by
  have j {s} : J x s → J x' s := fun ⟨j, sh, k⟩ => ⟨j, sh, hm k⟩
  cases y with
  | ok t => cases t <;> first | trivial | exact (congrFun e.committeeOk _).trans k
  | joined s i sh => simpa only [Need, position, hp, e.committeeOk] using k
  | held y => exact fun s n z => j (k s n z)
  | first => exact j k
  | made s l y =>
    cases y <;> try trivial
    simp only [Need, position, hp, e.mkRoot]
    exact ⟨j k.1, moved (root_adapt _ _) hh hU k.2⟩
  | dealt s keys Hd =>
    simp only [Need, position, hp, hj s k.1, hw _ _ _ fun y hy => hh y (k.2.1 y hy), e.totals]
    exact ⟨j k.1, moved (ptsD_adapt _ _ _) hh hU k.2.1, fun z hz => moved (sum_adapt _ _) hh hU (k.2.2 z hz)⟩
  | good s i Hd key item =>
    simp only [Need, position, hp, e.mkRoot]
    exact ⟨j k.1, moved (ptsD_adapt _ _ _) hh hU k.2.1, fun n => ⟨(k.2.2 n).1.trans
      (root_on mkRoot_ne fun y hy => hh y ((k.2.2 n).2 y hy)).symm, moved (root_adapt _ _) hh hU (k.2.2 n).2⟩⟩
  | tookSums => exact hU _ k
  | got s l y =>
    cases y <;> try trivial
    exact moved (ptsK_adapt _ _ _ _) hh hU k
  | tookCheck => exact moved (ptsK_adapt _ _ _ _) hh hU k
  | proofHeld => exact fun n => moved (ptsK_adapt _ _ _ _) hh hU (k n)
  | took => exact k.imp fun _ k => ⟨hU _ k.1, by rw [vec_on (hh _ k.1)]; exact k.2⟩
  | _ => trivial
theorem Inv.move (k : Inv p c h U x) (e : Alike c c') (hh : ∀ y, U y → h' y = h y) (hU : ∀ y, U y → U' y)
    (hw : ∀ s i Hd, On h (ptsD h s i Hd) h' → c'.weighs s i Hd = c.weighs s i Hd) : Inv p c' h' U' x :=
  ⟨k.logs, fun y hy => (k.need y hy).move e hh hU rfl (List.Subset.refl _) (fun _ _ => rfl) hw, fun y hy => by
  have := k.mul y hy
  cases y <;> try exact this
  · exact fun n => (this n).imp fun _ k => ⟨k.1, moved (ptsM_adapt _ _ _ _ _) hh hU k.2⟩
  · exact moved (ptsM_adapt _ _ _ _ _) hh hU this⟩
theorem Alike.refl : Alike c c := ⟨_, _, _, _, _, _, _, _, (c.mulMasked, c.mulForms), rfl⟩
namespace Inv
variable (k : Inv p c h U x)
include k
theorem ranges {s} (j : J x s) : Coupling.Luck.Ranges p s ∧ s.n ≤ 128 := by
  obtain ⟨_, _, j⟩ := j
  exact ⟨(k.need _ j).2.2.2, (Basic.committeeOk_spec (k.need _ j).2.2.1).2.1.2⟩
theorem live {s y} (e : c.live x s = some y) : J x s ∧ position x s = y.1 ∧ y.1 ∈ s.members :=
  have j := (Basic.live_some e).2
  ⟨⟨_, _, j⟩, (k.need _ j).1, (k.need _ j).2.1⟩
theorem positionOf {s} (j : J x s) : Base.positionOf x s = position x s := by
  unfold Base.positionOf
  cases e : x.joinedAt s with
  | some y => exact (k.need _ (Basic.joinedAt_some e)).1.symm
  | none =>
    obtain ⟨_, _, j⟩ := j
    simpa using List.findSome?_eq_none_iff.1 e _ j
theorem counted {s b i H} (e : countedHere .none x s b i = some H) : J x s := by
  obtain ⟨D, e, -⟩ := Option.bind_eq_some_iff.1 e
  exact k.need _ (Opening.gateDeal_held e) s _ rfl
theorem tested {b} : ∀ z ∈ Hashed.tested c x b, J x z.1 := fun z hz => by
  unfold Hashed.tested at hz
  split at hz
  · obtain ⟨H, e, hz⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hz)
    obtain ⟨y, -, hz⟩ := Option.bind_eq_some_iff.1 hz
    split at hz
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hz
      exact k.need _ (Dealing.firstHd_mem e).1
    · cases hz
  · next s b i hs =>
    rcases e : c.live x s with _ | y <;> rcases e' : countedHere .none x s b i with _ | H <;> simp [e, e'] at hz
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hz)
    exact (k.live e).1
  · next s b i l hs =>
    rcases e' : countedHere .none x s b i with _ | H
    · simp [e'] at hz
    simp only [e', Option.map_some, Option.getD_some] at hz
    obtain ⟨_, -, hz⟩ := List.mem_filterMap.1 hz
    obtain ⟨y, -, hz⟩ := Option.bind_eq_some_iff.1 hz
    split at hz <;> cases hz
    exact k.counted e'
  · cases hz
theorem stubs {b} : ∀ z ∈ Hashed.stubs x b, J x z.1 := fun z hz => by
  unfold Hashed.stubs at hz
  split at hz
  · next s b i l =>
    rcases e' : countedHere .none x s b i with _ | H
    · simp [e'] at hz
    rcases e : complaintOf .none x s b i H l with _ | zs
    · simp [e, e'] at hz
    simp only [e, e', Option.bind_some, Option.map_some, Option.getD_some] at hz
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz
    exact k.counted e'
  · cases hz
theorem summed {b} : ∀ z ∈ Hashed.summed c x b, J x z.1 := fun z hz => by
  rcases List.mem_append.1 hz with hz | hz
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact (List.mem_append.1 hw).elim (k.tested w) (k.stubs w)
  · split at hz
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hz)
      exact (k.live hy).1
    · cases hz
end Inv
theorem met_of {σ : State ℕ (V L)} (k : ∀ x ∈ σ.procs, Inv p c h U x) : Met p c h U σ where
  size s := fun ⟨_, _, x, hx, j⟩ => ((k x hx).need _ j).2.2.1
  made x hx s l Hd key item hy := by
    have := (k x hx).need _ hy
    rw [(k x hx).positionOf this.1]
    exact this.2
  dealt x hx s keys Hd z hy hz := by
    have := (k x hx).need _ hy
    rw [← ((k x hx).need _ (Basic.joinedAt_some hz)).1]
    exact ⟨this.2.1, this.2.2 z hz⟩
  good x hx s i Hd key item hy := by
    have := (k x hx).need _ hy
    rw [(k x hx).positionOf this.1]
    exact this.2
  sums dg := fun ⟨x, hx, hy⟩ => (k x hx).need _ hy
  check s st j pf := fun
    | .inl ⟨x, hx, hy⟩ => (k x hx).need _ hy
    | .inr ⟨x, hx, hy⟩ => (k x hx).need _ hy
  echoed x hx s st j pf pub hy e := by
    obtain ⟨pub', e', r⟩ := (k x hx).mul _ (hy.elim id ((k x hx).mul _)) (by decide)
    cases e.symm.trans e'
    exact r
  took s st j i ds pf xs := fun ⟨x, hx, hy⟩ => ⟨(k x hx).mul _ hy, (k x hx).need _ hy⟩
end Gyre.Async.Hashed.Loc
