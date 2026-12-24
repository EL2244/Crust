import LedgerRules.MergingNodePort
import LedgerRules.TrueUnits
import TowerProofs.BatchMergeSound
import TowerProofs.RealCipherCalls
import TowerProofs.TowerNodeRank
/-! Bridge: the glue that the proof tower's rows give on true BLAKE3 calls (words Q x Q) is the glue of the design's merging back end on the model's tagged hash. -/
namespace LedgerRules.Chain
variable {W V : Type} {z : W} {H : W → W → W → Prop} {Up : W → W → Prop} {H' : V → V → V → Prop} {Up' : V → V → Prop} (f : W → V)
  (h : ∀ a b y, H a b y → H' (f a) (f b) (f y)) (u : ∀ a b, Up a b → Up' (f a) (f b))
include h
theorem Ch.map {l c} (k : Ch z H l c) : Ch (f z) H' (l.map f) (f c) := by
  induction k with | nil => exact .nil | cons _ a i => exact .cons i (h _ _ _ a)
theorem In.map {c x} (k : In H c x) : In H' (f c) (f x) := by
  induction k with | top a => exact .top (h _ _ _ a) | low a _ i => exact .low (h _ _ _ a) i
include u
theorem Base.map {e e'} (i : ∀ y : W × W, e y → e' (f y.1, f y.2)) {N} : Base z H Up e N → Base (f z) H' Up' e' (f N)
  | ⟨c, ⟨l, o, n, a, b, k⟩, ev⟩ => ⟨c.map (Prod.map f f), ⟨_, _, _, a.map f h, h _ _ _ b, List.forall_mem_map.2 fun w m =>
      let ⟨_, _, _, _, j, x, y, q⟩ := k w m; ⟨_, _, _, _, List.mem_map_of_mem j, h _ _ _ x, h _ _ _ y, q.imp (congrArg f) (u _ _)⟩⟩,
    List.forall_mem_map.2 fun y m => i y (ev y m)⟩
theorem Tr.map {a a'} (i : ∀ N, a N → a' (f N)) : ∀ r N, Tr z H Up a r N → Tr (f z) H' Up' a' r (f N)
  | 0, N, k => i N k
  | r + 1, _, ⟨_, _, ⟨_, _, _, _, _, _, _, k1, k2, k3, k4, k5, k6, k⟩, p, q⟩ => ⟨_, _, ⟨_, _, _, _, _, _, _, k1.map f h, h _ _ _ k2, h _ _ _ k3, h _ _ _ k4,
      k5.imp (congrArg f) (u _ _), k6.imp (congrArg f) (u _ _), List.forall_mem_map.2 fun x m => (k x m).imp (·.map f h) (·.map f h)⟩, Tr.map i r _ p, Tr.map i r _ q⟩
end LedgerRules.Chain
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum
open TowerProofs.SlotProgramsModel hiding Par Prog nat chain dg
def wq (y : Q × Q) : W4 := decW (SlotProgramsModel.dg y.1 y.2)
def wD (d : Rows.D) : W4 := decW (BlakeCipher.cvD d)
/-- the model's calls that a list of compressions can stand for -/
def kc (G : List (Rows.In × Rows.Out)) : List (Call W4) := G.flatMap fun g => (DomainTagNumber.it, [wD g.1.m0, wD g.1.m1]) :: (DomainTagNumber.sp, [wD g.1.m0, wD g.1.m1]) ::
  (G.filter fun k => k.1.cv = BlakeCipher.low g.2).map fun k => (DomainTagNumber.an, [wD g.1.m0, wD g.1.m1, wD k.1.m0, wD k.1.m1])
theorem call_eq {lf : K} {h a b y : Q × Q} {o} (r : Nt.RealB (SlotProgramsModel.mkIn 0 lf [h.1, h.2, a.1, a.2, b.1, b.2], o))
    (e : dq (out4 (SlotProgramsModel.mkIn 0 lf [h.1, h.2, a.1, a.2, b.1, b.2]) o) = d2 y.1 y.2) :
    BlakeCipher.low o = d2 y.1 y.2 ∧ SlotProgramsModel.dg y.1 y.2 = (realC 0 lf (SlotProgramsModel.dg h.1 h.2) (SlotProgramsModel.dg a.1 a.2) (SlotProgramsModel.dg b.1 b.2)).1 := by
  have l : BlakeCipher.low o = d2 y.1 y.2 := (dq_out (SlotProgramsModel.mkIn 0 lf [h.1, h.2, a.1, a.2, b.1, b.2]) o).symm.trans e
  have := BlakeCipher.real_E (t := 0) (lf := lf) (k := SlotProgramsModel.dg h.1 h.2) (p := SlotProgramsModel.dg a.1 a.2) (q := SlotProgramsModel.dg b.1 b.2) ⟨rfl, rfl⟩ (Equiv.apply_symm_apply _ _)
  have q := congrArg (fun y => BlakeCipher.cvD y.lo) ((Equiv.symm_apply_eq _).1 (this.trans (show o = _ from r).symm))
  exact ⟨l, (congrArg BlakeCipher.cvD l).symm.trans q.symm⟩
variable {I : Inst} {P : Par} {G : List (Rows.In × Rows.Out)} {u : UK}
variable (I P u) in
/-- the programs' constants are the model's -/
def FitU : Prop := (SlotProgramsModel.dg u.hI.1 u.hI.2 = I.cv DomainTagNumber.it ∧ SlotProgramsModel.dg u.hS.1 u.hS.2 = I.cv DomainTagNumber.sp ∧ SlotProgramsModel.dg u.hA.1 u.hA.2 = I.cv DomainTagNumber.an) ∧
  (std I.cv DomainTagNumber.it ∧ std I.cv DomainTagNumber.sp ∧ std I.cv DomainTagNumber.an) ∧ u.spd = P.lgE + 2
variable (r : ∀ g ∈ G, Nt.RealB g)
include r
theorem hsh {t h a b y} (c : SlotProgramsModel.dg h.1 h.2 = I.cv t) (s : std I.cv t) (k : Hsh (· ∈ G) h a b y) :
    I.o.H t [wq a, wq b] = wq y ∧ (DomainTagNumber.it, [wq a, wq b]) ∈ kc G ∧ (DomainTagNumber.sp, [wq a, wq b]) ∈ kc G :=
  have ⟨_, m, e⟩ := k
  ⟨(I.real.H t [_, _] rfl s).trans (congrArg decW (c ▸ (call_eq (r _ m) e).2.symm)), List.mem_flatMap.2 ⟨_, m, .head _⟩, List.mem_flatMap.2 ⟨_, m, .tail _ (.head _)⟩⟩
theorem clm (f : FitU I P u) : ∀ l a s, Clm (· ∈ G) u.hS l a s → let p := l.map (Prod.map id wq)
    (val I.o).climb DomainTagNumber.sp (wq a) p = wq s ∧ climbCalls I.o DomainTagNumber.sp (wq a) p ⊆ kc G
  | [], _, _, k => ⟨congrArg wq k, List.nil_subset _⟩
  | (b, x) :: l, a, s, ⟨y, k, n⟩ => by
    have i := clm f l y s n
    cases b <;> obtain ⟨e, -, m⟩ := hsh r f.1.2.1 f.2.1.2.1 k <;> rw [← e] at i <;> exact ⟨i.1, List.cons_subset.2 ⟨m, i.2⟩⟩
theorem upc (hP : P.Ok) (f : FitU I P u) (a b) : UpB (· ∈ G) u a b → UpC I.o P (kc G) (wq a) (wq b)
  | ⟨l, ⟨lt, m, ⟨o, m0, e0⟩, o', m1, e1⟩, n, c⟩ => by
    obtain ⟨c1, c2⟩ := clm r f _ _ _ c; obtain ⟨x0, y0⟩ := call_eq (r _ m0) e0; obtain ⟨-, y1⟩ := call_eq (r _ m1) e1
    have hi : BitVec.extractLsb' 64 64 l.e = 0 := (show ∀ e : BitVec 128, e.toNat < 2 ^ 64 → BitVec.extractLsb' 64 64 e = 0 from fun e lt => by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt lt]; rfl) _ lt
    have ne : (val I.o).n ⟨BitVec.extractLsb' 0 64 l.e⟩ = wq (l.e, 0) := by
      refine Eq.trans ?_ (I.real.num _); simp only [nat, SlotProgramsModel.dg, d2, BlakeCipher.cvD, hi]; rfl
    refine ⟨⟨wq a, ⟨BitVec.extractLsb' 0 64 l.e⟩, wq l.rt, wq l.hr, wq l.sp, l.path.map (Prod.map id wq)⟩,
      unlift_cons.2 ⟨by simp [n, f.2.2], (lift_ok hP).2 ⟨?_, c1⟩, rfl⟩, ?_⟩
    · rw [ancOf_eq hP, ne]
      refine ((I.real.H DomainTagNumber.an [_, _, _, _] rfl f.2.1.2.2).trans (congrArg decW ?_)).symm
      rw [y1, y0, f.1.2.2]; rfl
    · simp only [liftC, List.flatMap_singleton, LedgerRules.ChainCircuits.ancC, ne]
      exact List.cons_subset.2 ⟨List.mem_flatMap.2 ⟨_, m0, .tail _ (.tail _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨m1, decide_eq_true x0.symm⟩, rfl⟩))⟩, c2⟩
/-- the tree of glue, read in the model -/
theorem tree (hP : P.Ok) (f : FitU I P u) {e e'} (i : ∀ y : (Q × Q) × Q × Q, e y → e' (wq y.1, wq y.2)) {n N}
    (k : LedgerRules.Chain.Tr (0, 0) (Hsh (· ∈ G) u.hI) (UpB (· ∈ G) u) (LedgerRules.Chain.Base (0, 0) (Hsh (· ∈ G) u.hI) (UpB (· ∈ G) u) e) n N) :
    LedgerRules.Chain.Tr (zero I.o) (HC I.o (kc G)) (UpC I.o P (kc G)) (LedgerRules.Chain.Base (zero I.o) (HC I.o (kc G)) (UpC I.o P (kc G)) e') n (wq N) := by
  have z : zero I.o = wq (0, 0) := I.real.num ⟨0, 0, 0, 0⟩
  have h : ∀ a b y, Hsh (· ∈ G) u.hI a b y → HC I.o (kc G) (wq a) (wq b) (wq y) := fun _ _ _ k => have x := hsh r f.1.1 f.2.1.1 k; ⟨x.2.1, x.1⟩
  rw [z]; exact LedgerRules.Chain.Tr.map wq h (upc r hP f) (fun _ => LedgerRules.Chain.Base.map wq h (upc r hP f) i) _ _ k
omit r
variable {Hs : Hist} {Au : Auth} {Gs : Stm} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Hs.S W4)} (hP : P.Ok) (N : Slot I.o P Hs)
  {U : Type} {un : U → Un W4} {sg : U → List (Nat → K)} {aC Sg} {W : List U} {E : U → Leaf.Dg → Prop}
variable (I) in
/-- y is listed by runs whose check calls are in C and whose statements have evidence A -/
def Listed (C : List (Call W4)) (A : W4 → Prop) (y : Leaf.Dg) : Prop := ∃ a : Runs W4, decW y ∈ a.items I.o ∧ a.calls I.o ⊆ C ∧ ∀ n ∈ a.stm I.o, A n
/-- The floor of the merging profile, no oracle -/
theorem floorM (hs : Gives I P Au Gs sg aC Sg) (ok : ∀ w ∈ W, ∀ y, E w (encW y) → UOk I P Hs Au Gs true y (un w) (sg w)) {C n}
    (h : Led I P Hs Ln ch s true (Listed I C (LedgerRules.Chain.Tr (zero I.o) (HC I.o C) (UpC I.o P C) (LedgerRules.Chain.Base (zero I.o) (HC I.o C) (UpC I.o P C)
      fun y => (∃ w ∈ W, E w (encW y.1)) ∧ ∃ w ∈ W, E w (encW y.2)) n))) : ∃ Ws ⊆ W, Wits Au Gs ch true hP N un sg aC Sg C Ws :=
  wits hP N hs h.1 ok fun M D S _ c sb a b l m d => un_cover (L := { two := true }) c d fun q u y v =>
    have ⟨_, x, z, k⟩ := h.2 y (List.mem_flatMap.2 ⟨l, m, List.mem_flatMap.2 ⟨q, u, v⟩⟩)
    have i : ∀ a b y, HC I.o C a b y → HC I.o D a b y := fun _ _ _ z => ⟨sb z.1, z.2⟩
    have j : ∀ a b, UpC I.o P C a b → UpC I.o P D a b := fun _ _ ⟨l, x, z⟩ => ⟨l, x, List.Subset.trans z sb⟩
    have g : ∀ y, (∃ w ∈ W, E w (encW y)) → Owns Au M.sc S D y := fun y z => have ⟨w, x, z⟩ := b y z; ⟨_, z, (a w x).1⟩
    Runs.has c.nc (List.Subset.trans z sb) (fun n m => LedgerRules.Chain.Tr.mono i j (fun _ => LedgerRules.Chain.Base.mono i j fun _ z => ⟨g _ z.1, g _ z.2⟩) _ _ (k n m)) y x
#print axioms tree
#print axioms floorM
end CompiledCircuits
