import Aggregate.Kernel.Proof.Bytes
import Aggregate.Kernel.Proof.TablesPass
import Aggregate.Trees.Statement.Recorder
/-! # The files of the tree's lists are read and agree with the data

A middle list holds the join in table 0, the wrap in table 1 and the inner proof's tables 8 to 13. An outer list has two
tables, and the circuit stands in table 0. -/

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie Aggregate.Iop.Fidelity.Stack Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Circ.Slot.Each
open Aggregate.Tree.Rec (Size sizes)

/-- Reads a term of table 1 as the step `f` reads a term of table 0. -/
noncomputable def asZero (f : Step) : Step := fun i p l =>
  @List.rec ℕ (fun _ => Option (St × List ℕ)) none (fun ty r _ =>
    @Bool.rec (fun _ => Option (St × List ℕ)) none (f i p (nat_lit 0 :: r)) (Nat.beq ty (nat_lit 1))) l

/-- The test on the numbers before and between the parts of an outer list. -/
noncomputable def Src.headOuter (S : Src) (A : Aux) (ly : Lay) (M : ℕ) : Bool :=
  numsK S.head = some ([ly.MU, ly.M, 1] ++ A.dims.flatMap (fun d => [d.1, d.2.1, d.2.2]) ++ [A.V - 1]) &&
  numsK S.nt = some [A.T] && numsK S.nm = some [M] && A.dims.length = 2 && 1 ≤ A.V && A.val 0 = 1 && ly.lty = 1 &&
  A.dims.all (fun d => 6 ≤ d.1 && d.1 ≤ ly.MU && d.2.2 ≤ d.2.1 && d.2.1 ≤ ly.M) && A.dims[0]? = some (ly.mu, ly.mi + 5, 5)

variable {A : Aux} {s : Side} {sd : ℕ → Side} {L : Terms} {S : Src} {ly : Lay} {k ln M c₁ c₂ : ℕ} {s₀ s₁ : List Chunk}

theorem asZero_run (h : Run (asZero (termStep A s 0)) s₁ (c₁, 0) (c₂, s.n)) : ∃ xs : List Term,
    Reads (bytesOf s₁) (xs.flatMap encM) ∧ c₂ = c₁ + xs.length ∧ (∀ t ∈ xs, t.ty = 1 ∧ TermOk A 0 { t with ty := 0 }) ∧
      At s 0 (xs.flatMap (expand A 0)) s.n := by
  have sound : Sound (asZero (termStep A s 0)) encM fun a t b =>
      b.1 = a.1 + 1 ∧ (t.ty = 1 ∧ TermOk A 0 { t with ty := 0 }) ∧ At s a.2 (expand A 0 t) b.2 := by
    intro i p l st l' h
    rcases l with _ | ⟨ty, l⟩
    · cases h
    obtain ⟨e, q⟩ := pick_some h
    obtain rfl : ty = 1 := Nat.eq_of_beq_eq_true e
    obtain ⟨t, e, a, b, c⟩ := term_sound _ _ _ _ _ q
    obtain ⟨ty, tp, r0, sr, c0, sc, len, coef⟩ := t
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact ⟨⟨1, tp, r0, sr, c0, sc, len, coef⟩, rfl, a, ⟨rfl, b⟩, c⟩
  obtain ⟨xs, r, ch⟩ := h.sound sound
  refine ⟨xs, r, ?_⟩
  generalize ea : (c₁, 0) = a at ch
  generalize eb : (c₂, s.n) = b at ch
  suffices b.1 = a.1 + xs.length ∧ (∀ t ∈ xs, t.ty = 1 ∧ TermOk A 0 { t with ty := 0 }) ∧
    At s a.2 (xs.flatMap (expand A 0)) b.2 by subst ea eb; exact this
  clear ea eb r h
  induction ch with
  | nil => exact ⟨rfl, nofun, .nil⟩
  | cons p _ ih =>
    exact ⟨by rw [ih.1, p.1, List.length_cons]; omega, List.forall_mem_cons.2 ⟨p.2.1, ih.2.1⟩, p.2.2.append ih.2.2⟩

theorem agrees_pick {xs : List Term} (g : Gives A L) (hl : s.D.ly = ly) (st : L.stack = (ly.MU, ly.M, ly.lty))
    (h0 : 0 < L.dims.size) (hd : L.dims.getD k (0, 0, 0) = (ly.mu, ly.mi + 5, 5))
    (hx : (L.terms.filter fun t => t.ty = k) = xs) (ok : ∀ t ∈ xs, TermOk A 0 { t with ty := 0 })
    (a : At s 0 (xs.flatMap (expand A 0)) s.n) (ho : s.ok = true) : s.D.agrees (Tree.Rec.pick L k) = true := by
  have g' : Gives A (Tree.Rec.pick L k) := ⟨g.val, g.tpl⟩
  have e : (Tree.Rec.pick L k).terms = xs.map fun t => { t with ty := 0 } := by rw [← hx]; rfl
  simp only [Dat.agrees, Bool.and_eq_true, decide_eq_true_eq, hl]
  refine ⟨⟨st, by rw [← hd]; simp [Tree.Rec.pick, h0]⟩, ?_⟩
  rw [g'.fullOf (by rw [e]; exact List.forall_mem_map.2 ok), e,
    List.filter_eq_self.2 (List.forall_mem_map.2 fun _ _ => rfl), List.flatMap_map]
  obtain ⟨p, q⟩ := a
  rw [Nat.zero_add] at p
  refine sorted_of_perm (List.Perm.trans (.of_eq ?_) (s.perm ho))
  rw [List.range_eq_range', p]
  exact q

theorem filter_ty {xs : List Term} {j : ℕ} (h : ∀ t ∈ xs, t.ty = j) :
    (xs.filter fun t => t.ty = k) = if j = k then xs else [] := by
  split_ifs with e
  · exact List.filter_eq_self.2 fun t ht => decide_eq_true ((h t ht).trans e)
  · exact List.filter_eq_nil_iff.2 fun t ht => by rw [h t ht]; simpa using e

theorem read_middle {r} (l₀ : (sd 0).D.ly = ly) (l₁ : (sd 1).D.ly = ly) (hd : S.headOk A ly ln M = true)
    (d1 : A.dims[1]? = A.dims[0]?) (hv : Run (valStep A) S.vals (1, 0) (A.V, 0)) (ht : Run (tplStep A) S.tpls (0, 0) (A.T, 0))
    (hs : S.segs = s₀ :: s₁ :: r) (h₀ : Run (termStep A (sd 0) 0) s₀ (0, 0) (c₁, (sd 0).n))
    (h₁ : Run (asZero (termStep A (sd 1) 0)) s₁ (c₁, 0) (c₂, (sd 1).n)) (h₂ : Segs A sd 2 c₂ r M)
    (ho : ∀ k ∈ [0, 1, 8, 9, 10, 11, 12, 13], (sd k).ok = true) : ∃ L, Tie.read S.bytes = some L ∧
      (sd 0).D.agrees (Tree.Rec.pick L 0) = true ∧ (sd 1).D.agrees (Tree.Rec.pick L 1) = true ∧
      stackAgrees ([8, 9, 10, 11, 12, 13].map fun k => (sd k).D) ly ln L = true := by
  simp only [Src.headOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, dl⟩, v1⟩, v0⟩, lty⟩, dm⟩, d0⟩, y0⟩, mu⟩, y1⟩ := hd
  obtain ⟨xs, r0, ch⟩ := h₀.sound term_sound
  obtain ⟨e0, ok0, a0⟩ := chain_terms ch
  obtain ⟨ys, r1, e1, ok1, a1⟩ := asZero_run h₁
  obtain ⟨zs, r2, e2, -, ok2, fl⟩ := h₂.sound
  dsimp only at e0 a0
  have D0 : A.dims.getD 0 (0, 0, 0) = (ly.mu, ly.mi + 5, 5) := by rw [List.getD_eq_getElem?_getD, d0]; rfl
  have D1 : A.dims.getD 1 (0, 0, 0) = (ly.mu, ly.mi + 5, 5) := by rw [List.getD_eq_getElem?_getD, d1, d0]; rfl
  have ok : ∀ t ∈ xs ++ (ys ++ zs), t.ty < 2 ^ 4 ∧ TermOk A t.ty t := by
    refine List.forall_mem_append.2 ⟨fun t h => ?_, List.forall_mem_append.2 ⟨fun t h => ?_, fun t h => (ok2 t h).2⟩⟩
    · rw [(ok0 t h).1]; exact ⟨by norm_num, ok0 t h⟩
    · obtain ⟨e, -, a, b, c, d, f, -⟩ := ok1 t h
      rw [D0, ← D1] at b d f
      rw [e]
      exact ⟨by norm_num, e, a, b, c, d, f, by omega, by omega, by omega, by omega⟩
  obtain ⟨vs, ps, rd, g⟩ := read_core (ts := xs ++ (ys ++ zs)) n1 n2
    (by rw [n3, List.length_append, List.length_append]; congr 2; omega) (by norm_num) dl v1 v0 dm hv ht
    (by rw [hs, List.flatten_cons, List.flatten_cons, bytesOf, List.flatMap_append, List.flatMap_append,
      List.flatMap_append, List.flatMap_append]; exact r0.append (r1.append r2)) ok
  have fx := fun k => filter_ty (k := k) fun t h => (ok0 t h).1
  have fy := fun k => filter_ty (k := k) fun t h => (ok1 t h).1
  have fz : ∀ k < 2, (zs.filter fun t => t.ty = k) = [] := fun k hk =>
    List.filter_eq_nil_iff.2 fun t h => by have := (ok2 t h).1; simp only [decide_eq_true_eq]; omega
  refine ⟨_, rd, agrees_pick g l₀ (by rw [lty]) (by simp [dl]) (by simpa using D0) ?_ (fun t h => ?_) a0 (ho 0 (by simp)),
    agrees_pick g l₁ (by rw [lty]) (by simp [dl]) (by simpa using D1) ?_ (fun t h => (ok1 t h).2) a1 (ho 1 (by simp)),
    g.stack (fun t h => (ok t h).2) rfl y0 mu y1 fun k hk => ?_⟩
  · simp only [List.filter_append, fx, fy, fz 0 (by norm_num)]; simp
  · exact ⟨rfl, (ok0 t h).2⟩
  · simp only [List.filter_append, fx, fy, fz 1 (by norm_num)]; simp
  · have : 8 ≤ k ∧ k < 16 := by simp at hk; omega
    simp only [List.filter_append, fx, fy, if_neg (show ¬ 0 = k by omega), if_neg (show ¬ 1 = k by omega), List.nil_append]
    rw [fl k (by omega) this.2]
    exact Side.perm _ (ho k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk)))

theorem read_outer (l₀ : (sd 0).D.ly = ly) (hd : S.headOuter A ly M = true)
    (hv : Run (valStep A) S.vals (1, 0) (A.V, 0)) (ht : Run (tplStep A) S.tpls (0, 0) (A.T, 0)) (hs : S.segs = [s₀, s₁])
    (h₀ : Run (termStep A (sd 0) 0) s₀ (0, 0) (c₁, (sd 0).n)) (h₁ : Run (termStep A (sd 1) 1) s₁ (c₁, 0) (M, (sd 1).n))
    (ho : (sd 0).ok = true) : ∃ L, Tie.read S.bytes = some L ∧ (sd 0).D.agrees (Tree.Rec.pick L 0) = true := by
  simp only [Src.headOuter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, dl⟩, v1⟩, v0⟩, lty⟩, dm⟩, d0⟩ := hd
  obtain ⟨xs, r0, ch⟩ := h₀.sound term_sound
  obtain ⟨e0, ok0, a0⟩ := chain_terms ch
  obtain ⟨ys, r1, ch⟩ := h₁.sound term_sound
  obtain ⟨e1, ok1, -⟩ := chain_terms ch
  dsimp only at e0 a0 e1
  have D0 : A.dims.getD 0 (0, 0, 0) = (ly.mu, ly.mi + 5, 5) := by rw [List.getD_eq_getElem?_getD, d0]; rfl
  obtain ⟨vs, ps, rd, g⟩ := read_core (ts := xs ++ ys) n1 n2 (by rw [n3, List.length_append]; congr 2; omega)
    (by norm_num) dl v1 v0 dm hv ht
    (by rw [hs, List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil, bytesOf, List.flatMap_append,
      List.flatMap_append]; exact r0.append r1)
    (List.forall_mem_append.2 ⟨fun t h => by rw [(ok0 t h).1]; exact ⟨by norm_num, ok0 t h⟩,
      fun t h => by rw [(ok1 t h).1]; exact ⟨by norm_num, ok1 t h⟩⟩)
  refine ⟨_, rd, agrees_pick g l₀ (by rw [lty]) (by simp [dl]) (by simpa using D0) ?_ (fun t h => ⟨rfl, (ok0 t h).2⟩) a0 ho⟩
  simp only [List.filter_append, filter_ty fun t h => (ok0 t h).1, filter_ty fun t h => (ok1 t h).1]; simp

/-- The data have the layout of the size class, and the file is read as a list that agrees with the data of the join at
table 0, with those of the wrap at table 1 and with those of the inner proof's tables. -/
def AgreesMiddle (S : StackData) (J W : Dat) (c : Size) (file : List UInt8) : Prop :=
  J.ly = c.lay ∧ W.ly = c.lay ∧ ∃ L, Tie.read file = some L ∧ J.agrees (Tree.Rec.pick L 0) = true ∧
    W.agrees (Tree.Rec.pick L 1) = true ∧ stackAgrees (S.codes c.ln) c.lay c.ln L = true

/-- The data have the layout, and the file is read as a list that agrees with them at table 0. -/
def AgreesOuter (D : Dat) (ly : Lay) (file : List UInt8) : Prop :=
  D.ly = ly ∧ ∃ L, Tie.read file = some L ∧ D.agrees (Tree.Rec.pick L 0) = true

/-- The kernel's tests on the data for tables 8 to 13, at the two sizes of inner proof that trees use. -/
def StackData.TestedTree (S : StackData) : Prop :=
  Same eachCirc S.ex 8192 ∧ S.Meets S.s8 (plan8 S.ex) ∧ S.Meets S.s9 (plan9 S.ex) ∧ S.Meets S.s13 plan13 ∧
    S.Class Tables.tabs8 8 ∧ S.Class Tables.tabs10 10

theorem tree_tables {S : StackData} {c : Size} (h : S.TestedTree) (hc : c ∈ sizes)
    (ha : stackAgrees (S.codes c.ln) c.lay c.ln L = true) :
    ∃ t ∈ Inner.pinnedClasses, t.1.n = c.ln ∧ listOk (wants t.2) c.lay c.ln 19 L = true := by
  obtain ⟨same, h8, h9, h13, k8, k10⟩ := h
  have z : 19 ≤ c.lay.MU ∧ 18 ≤ c.lay.M := ⟨show 19 ≤ 20 by norm_num, show 18 ≤ 19 by norm_num⟩
  simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨(_, Tables.tabs8), List.mem_cons_self, rfl, StackData.codes_ok same h8 h9 h13 k8 ha z⟩
  all_goals exact ⟨(_, Tables.tabs10), List.mem_cons_of_mem _ List.mem_cons_self, rfl,
    StackData.codes_ok same h8 h9 h13 k10 ha z⟩

end Aggregate.Iop.Fidelity.Kernel
