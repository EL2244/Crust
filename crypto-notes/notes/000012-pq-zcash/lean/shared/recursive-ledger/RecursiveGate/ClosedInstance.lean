import RecursiveGate.NamedFamilyJoin
import GenericNodeText.NodeEnd
import RecursiveGate.RootCheck
/-! The closed instance of the join's premise: a test on real objects and tables. mem = a test for the calls Cl of the log; ix is advice; st j = the last state of run j. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep GenericNodeText RootCheck
open CompiledCircuits (realC Cf Env)
/-- id, rank, root, bytes (accumulator, proof), table -/
structure Obj where
  (id rank : ℕ)
  root : List K
  e : List UInt8
  w : Asg
variable (h : Orc) (c : Cf) (mem : Cu → Bool) (R : Rg) (V : ℕ → ℕ → Vr) (X : Fx) (U : Tv) (cap : ℕ → ℕ) (nar : ℕ → Asg → Asg) (a : ℕ → S → GenericNodeText.AdC)
/-- the calls of a message, and of the blocks that are on -/
def msgC (x : List K) : List Cu := let y := top c (uD (w4 x 0)) ((x.drop 4).take 2048); y.1 :: y.2
def blkC (n : ℕ) (w : Asg) : List Cu := (range n).filterMap fun j => let y := RowChecker.blk w j
  if (y 167).getLsbD 56 then some (y 166, y 167 &&& 0xff000000ff, Leaf.d4 y 176, Leaf.d4 y 168, Leaf.d4 y 172) else none
/-- the slots of a table, evaluated -/
def slots (i : ℕ) (w : Asg) : List (List (List K)) := let y := txt U R X i; let A := a i y.2; let r : Env := ⟨fun j => CompiledCircuits.ev w (A.var j), realC, fun _ _ => []⟩
  y.1.2.map fun x => [vk r x.m, vk r x.h.l, vk r x.y.st.l, vk r x.y.v1.l, vk r x.y.v2.l]
namespace Obj
variable (o : Obj)
def m : List K := .ofNat 64 o.id :: .ofNat 64 o.rank :: (R.key.l ++ o.root ++ acc (R.nb o.id) (R.ib o.id) o.e)
def d : Leaf.Dg := (h X.ka (o.m R) 0).1
def ρ : Env := vρ h (V o.id o.rank) R.C (uD R.key) (R.nb o.id) (R.ib o.id) o.id o.rank (o.d h R X) o.e
def nm : Nm := RootCheck.nm h (V o.id o.rank) (o.ρ h R V X) (o.m R) (cD (o.d h R X))
/-- what a slot must show; the messages of the check -/
def pre : List (List K) × List (List K) := let r := o.ρ h R V X; let y := V o.id o.rank; let f := y.y.1.1
  ([o.m R, (o.d h R X).l, vk r f.st.l, vk r f.v1.l, vk r f.v2.l], (X.ka.l ++ o.m R) :: asks y r)
end Obj
variable (n : ℕ) (ob : ℕ → Obj) (ix : K → ℕ) (st : ℕ → List K)
def at2 (s : List (List K)) : ℕ := ix ((s.getD 2 []).headD 0)
def oneI (P : ℕ → List (List K) × List (List K)) (j : ℕ) : Bool := let o := ob j; let w := nar o.id o.w
  (o.root.length = 4 ∧ (o.m R).length ≤ 2048) && Vf h R V o.id o.rank (o.d h R X) o.e && (P j).2.all (fun x => (msgC c x).all mem) && (at2 ix (P j).1 = j ∧ (P j).1.getD 2 [] = st j) && (blkC (cap o.id) w).all mem &&
  (slots R X U a o.id w).all fun s => let k := at2 ix s; (j < k ∧ k < n) ∧ s = (P k).1
def instOk : Bool := let P := LedgerRules.BackendDecider.par (fun j => (ob j).pre h R V X) (.range n); (LedgerRules.BackendDecider.par (oneI h c mem R V X U cap nar a n ob ix st (P.getD · ([], []))) (.range n)).all id
/-- the extractor's answer: the table of the object with this last state -/
def tabX (y : Nm) : Asg := (ob (at2 ix (R.sl y))).w
variable {h c mem R V X U cap nar a n ob ix st} {Cl : Cu → Prop} (hm : ∀ u, mem u = true → Cl u)
include hm
theorem has_of (hc : ∀ k m, top c k m = top realC k m) {x} (t : (msgC c x).all mem = true) : Has (xof realC) (WB realC Cl) x := ⟨rfl, fun u v => hm u (all_eq_true.1 t u (by rw [msgC, hc]; exact v))⟩
omit hm in
theorem slots_eq {i w C g} (q : GenericNodeText.NodeOk (env U R X i (a i) realC w) C R i (GenericNodeText.nd U R X i) g (txt U R X i).1.2) (k : w4 (hd U R X i (a i) realC w) 2 = R.key) : (kd U R X i (a i) realC w C).map R.sl = slots R X U a i w := by
  rw [kd, map_map]; refine map_congr_left fun x u => ?_
  obtain ⟨j, u⟩ := getElem?_of_mem u; obtain ⟨_, -, y⟩ := f2get q.2.2.2.2.1.flip j x u
  exact congrArg (fun s => [_, _, s, _, _]) (y.2 (by rw [← k, hd, w4, TowerProofs.Rows.D.of, hdr_v 0 (by omega), hdr_v 0 (by omega), hdr_v 0 (by omega), hdr_v 0 (by omega)]; rfl)).2.1
/-- INSTANCE: with Named for each object and what other logs hold, every object is accepted and good all the way down -/
theorem inst {T : Rd} (r : R.Reads T) (tn : T.nar = nar) (tm : ∀ i w e, T.Ms i w e → WB realC (· ∈ blkC (cap i) w) e) (tk : ∀ i ∈ R.ids, ∀ w, T.Rows i w → w4 (T.hd i w) 2 = R.key → (T.kd i w).map R.sl = slots R X U a i w)
    (hh : h = xof realC) (hc : ∀ k m, top c k m = top realC k m) (l : ¬ sig.Col (WB realC Cl)) (np : ∀ e, WB realC Cl e → dg e ≠ R.key) (i : instOk h c mem R V X U cap nar a n ob ix st = true)
    (v : ∀ j < n, let x := ob j; let y := x.nm h R V X; (Fine R x.id ∧ (V x.id x.rank).Ok R x.id) ∧ (y.id = x.id → (R.st y).l = st j → R.Acc (WB realC Cl) y → R.Named (WB realC Cl) y x.w) ∧ T.Ex x.id (nar x.id x.w)) :
    ∀ j < n, let x := ob j; let y := x.nm h R V X; y.id = x.id ∧ R.Acc (WB realC Cl) y ∧ R.Named (WB realC Cl) y x.w ∧ R.Gd T (WB realC Cl) (tabX R ob ix) x.id (nar x.id x.w) ∧ ∀ u ∈ (x.pre h R V X).2, Has h (WB realC Cl) u := by
  subst tn
  have g : ∀ j < n, (LedgerRules.BackendDecider.par (fun j => (ob j).pre h R V X) (.range n)).getD j ([], []) = (ob j).pre h R V X := fun j u => by simp [LedgerRules.BackendDecider.par, Task.spawn, u]
  unfold instOk at i; generalize LedgerRules.BackendDecider.par (fun j => (ob j).pre h R V X) (.range n) = P at i g
  replace i : ∀ j < n, oneI h c mem R V X U cap T.nar a n ob ix st (P.getD · ([], [])) j = true := by
    simpa only [LedgerRules.BackendDecider.par, Array.all_eq_true_iff_forall_mem, Array.forall_mem_map, Array.mem_range, Task.spawn, id] using i
  simp only [oneI, Bool.and_eq_true, decide_eq_true_eq] at i
  have b : ∀ j < n, ∀ x ∈ ((ob j).pre h R V X).2, Has h (WB realC Cl) x := fun j u x m => hh ▸ has_of hm hc (all_eq_true.1 (i j u).1.1.1.2 x (g j u ▸ m))
  have A : ∀ j < n, let y := (ob j).nm h R V X; (y.id = (ob j).id ∧ R.Acc (WB realC Cl) y ∧ R.Tru y ∧ ∃ a, R.lay.Run (WB realC Cl) y.id a y.G (R.st y)) ∧ R.sl y = (P.getD j ([], [])).1 := fun j u => by
    obtain ⟨b1, b2⟩ := (i j u).1.1.1.1; have b := b j u; rw [g j u]
    obtain ⟨p1, p2, p3, p4⟩ := vf_ok (v j u).1.1 (v j u).1.2 b1.1 b2 (fun x m => b x (.tail _ m)) (has_pa b1.2 (b _ (.head _)))
    exact ⟨⟨p1, p2, p3, _, p4.1.1⟩, congrArg (fun s => [_, _, s, _, _]) p4.1.2.2⟩
  have W : ∀ j < n, tabX R ob ix ((ob j).nm h R V X) = (ob j).w := fun j u => by rw [tabX, (A j u).2, (i j u).1.1.2.1]
  have N := fun j u => (v j u).2.1 (A j u).1.1 ((congrArg (·.getD 2 []) (A j u).2).trans (i j u).1.1.2.2) (A j u).1.2.1
  refine fun j u => ⟨(A j u).1.1, (A j u).1.2.1, N j u, ?_, b j u⟩
  have := Rg.gd_all l np r (X := tabX R ob ix) (ν := fun j => (ob j).nm h R V X) (fun j u => ?_) n j u (by omega)
  · rwa [W j u, (A j u).1.1] at this
  obtain ⟨⟨p1, p2, p3, p4⟩, -⟩ := A j u; have m := p2.1
  dsimp only; refine ⟨⟨p2, p3, W j u ▸ N j u, p4⟩, ?_⟩; rw [W j u]; rw [p1] at m ⊢
  refine ⟨⟨fun e b => (tm _ _ e b).imp_right fun b y s => hm y (all_eq_true.1 (i j u).1.2 y (b y s)), (v j u).2.2⟩, fun q k y s => ?_⟩
  have := of_decide_eq_true (all_eq_true.1 (i j u).2 _ (tk _ m _ q k ▸ mem_map_of_mem s))
  exact ⟨_, this.1, this.2.trans (A _ this.1.2).2.symm⟩
#print axioms inst
end RecursiveGate
