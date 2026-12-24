import LedgerRules.SafeLink
import LedgerRules.FactHomomorphism
import LedgerRules.WireForms
/-! Game-free end statements. Ledger: what every witnessed chain has. bare, leaves_end, lanes_end: from a table of
    witnesses, from extracted leaves, from two lanes (bytes, mints, lane, schedule); each up to the finder on the clear calls and two units. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop}
  {D : List (Call W)} {lv : List (List W)} {vs : List (View W)} {Z : List (WB W)}

variable (o P) in
structure Ledger (Z : List (WB W)) : Prop where
  balance : ∀ z ∈ Z, ((((z.sps o P).map (·.p.v.toNat)).sum : Nat) : Int) =
    (((z.mks o P).map (·.v.toNat)).sum : Nat) + (toInt z.b.vbal + z.b.fee.toNat)
  born : ∀ z ∈ Z, ∀ a ∈ z.sps o P, ∃ y ∈ Z, y.t < z.t ∧ ∃ n ∈ y.mks o P, n.cm o = a.cm o P ∧ n.v = a.p.v
  oneSpend : ((Z.flatMap (·.sps o P)).map (·.cm o P)).Nodup
  oneKey : ((Z.flatMap (·.sps o P)).map (·.mkk o P)).Nodup
  oneBirth : ((Z.flatMap (·.mks o P)).map (·.cm o)).Nodup
  onePsi : ((Z.flatMap (·.mks o P)).map (·.psi)).Nodup
  oneTx : (Z.map (·.b.m o P)).Nodup
  /-- value that left + value of the unspent notes = 0 -/
  supply : (Z.map fun z => toInt z.b.vbal + z.b.fee.toNat).sum + ((((Z.flatMap (·.mks o P)).filter fun n =>
    n.cm o ∉ (Z.flatMap (·.sps o P)).map (·.cm o P)).map (·.v.toNat)).sum : Nat) = 0

theorem BOk.bal' {z} (c : Cx o P D) (h : BOk Au N Sg D z) : ((((z.sps o P).map (·.p.v.toNat)).sum : Nat) : Int) =
    (((z.mks o P).map (·.v.toNat)).sum : Nat) + (toInt z.b.vbal + z.b.fee.toNat) := by
  have := h.bal c
  simp only [WB.mks, map_append, map_map, sum_append, map_cons, map_nil, sum_cons, sum_nil, Function.comp_def, WB.omk]; omega
theorem sum_bal (f : WB W → List (AP W)) (g : WB W → List (Mk W)) (Z : List (WB W)) (bal : ∀ z ∈ Z, ((((f z).map (·.p.v.toNat)).sum : Nat) : Int) =
    (((g z).map (·.v.toNat)).sum : Nat) + (toInt z.b.vbal + z.b.fee.toNat)) : ((((Z.flatMap f).map (·.p.v.toNat)).sum : Nat) : Int) =
    (((Z.flatMap g).map (·.v.toNat)).sum : Nat) + (Z.map fun z => toInt z.b.vbal + z.b.fee.toNat).sum := by
  induction Z with
  | nil => rfl
  | cons z Z ih =>
    have := ih fun y m => bal y (.tail _ m); have := bal z (.head _)
    simp only [flatMap_cons, map_append, sum_append, map_cons, sum_cons] at *; omega
theorem COk.ledger (c : Cx o P D) (H : COk Au N Sg D lv vs Z) : Ledger o P Z := by
  have L := H.laws c
  obtain ⟨u1, u2, u3⟩ := L.unique
  have pm : ∀ {β} (f : WB W → List β) (g : β → W), ((Z.reverse.flatMap f).map g).Nodup → ((Z.flatMap f).map g).Nodup :=
    fun f g => (((reverse_perm Z).flatMap_right f).map g).nodup_iff.1
  have bal : ∀ z ∈ Z, ((((z.sps o P).map (·.p.v.toNat)).sum : Nat) : Int) =
      (((z.mks o P).map (·.v.toNat)).sum : Nat) + (toInt z.b.vbal + z.b.fee.toNat) := fun z m => (H.body z m).1.bal' c
  have born : ∀ z ∈ Z, ∀ a ∈ z.sps o P, ∃ y ∈ Z, y.t < z.t ∧ ∃ n ∈ y.mks o P, n.cm o = a.cm o P ∧ n.v = a.p.v := fun z m a ma =>
    let ⟨y, my, l, n, mn, e, _, v, _⟩ := H.birth c (H.body z m).1 (H.body z m).2 ma; ⟨y, my, l, n, mn, e, v⟩
  refine ⟨bal, born, pm _ _ u1, ?_, pm _ _ u2, pm _ _ (by have := (H.fam c).psiN c; rwa [map_nil, append_nil] at this),
    pairwise_map.2 ((pairwise_reverse.1 u3).imp_of_mem fun a b r e => ?_), ?_⟩
  · refine pairwise_map.2 ((pairwise_map.1 (pm _ _ u1)).imp_of_mem fun a b r e => r ?_)
    obtain ⟨y, my, a⟩ := mem_flatMap.1 a; obtain ⟨z, mz, b⟩ := mem_flatMap.1 b
    have := H.same_note c (H.body y my).1 (H.body y my).2 (H.body z mz).1 (H.body z mz).2 a b (.inr e)
    exact (note_cm (mem_filter.1 a).2).symm.trans (this ▸ note_cm (mem_filter.1 b).2)
  · obtain ⟨x, p, q⟩ := (H.body _ a).1.m_share c (H.body _ b).1 e; exact r x q p
  · have s := sum_split (g := sig o P) _ _ (pm _ _ u2) (pm _ _ u1) fun a m =>
      let ⟨z, mz, m⟩ := mem_flatMap.1 m; let ⟨y, my, _, n, mn, e, v⟩ := born z mz a m
      ⟨n, mem_flatMap.2 ⟨y, my, mn⟩, e, congrArg UInt64.toNat v⟩
    have t := sum_bal (·.sps o P) (·.mks o P) Z bal
    have s : ((Z.flatMap (·.mks o P)).map (·.v.toNat)).sum = ((Z.flatMap (·.sps o P)).map (·.p.v.toNat)).sum +
      (((Z.flatMap (·.mks o P)).filter fun n => n.cm o ∉ (Z.flatMap (·.sps o P)).map (·.cm o P)).map (·.v.toNat)).sum := s
    omega

/-- the bodies of a chain, oldest first -/
def bodies (ch : List (Blk W)) : List (Body W) := ch.reverse.flatMap (·.flatten.map (·.1))
def OneUse (ch : List (Blk W)) : Prop := (bodies ch).Pairwise fun y z => y.coin ≠ 0 → y.coin ≠ z.coin
theorem mkZ_b (ls : List (WBlk W)) : (mkZ o P ls).map (·.b) = bodies (ls.map (·.1)) := by
  induction ls with
  | nil => rfl
  | cons l r ih => rw [mkZ, map_append, ih, blkZ, map_map]; simp only [bodies, map_cons, reverse_cons, flatMap_append, flatMap_singleton]; rfl
variable (o P Hs Au Sg) in
/-- a true fact with its witness; an S witness names a pair that Sg passes -/
def True1 (y : Fact W × Wit W) : Prop :=
  (R o P Hs Au y.1 y.2).isSome ∧ ∀ x s, y.1 = .s x → y.2 = .s s → Sg (s.au, s.msg (val o) P x)
variable (Au N Sg D) in
/-- the chain's bodies have witnesses: the premise of every theorem on chains and on authority -/
def WitChain (ch : List (Blk W)) : Prop :=
  Cx o P D ∧ ∃ Z, Z.map (·.b) = bodies ch ∧ COk Au N Sg D (leaves o P ch) (views o P ch) Z ∧ Ledger o P Z

theorem wit_of_tab (c : Cx o P D) {ch s} {X : List (Fact W × Wit W)} (h : Chain o P Hs ch s) (u : OneUse ch)
    (cD : chainC N.sc ch ⊆ D) (t : ∀ y ∈ X, True1 o P Hs Au Sg y ∧ witC N.sc y ⊆ D)
    (cv : ∀ b ∈ ch, ∀ y ∈ b.flatten, ∀ f ∈ y.1.facts o P y.2.2, f ∈ X.map (·.1)) : WitChain Au N Sg D ch := by
  let lk : Look W := fun f => (X.find? (·.1 == f)).map (·.2)
  have e : (ch.map fun b => ((b, lk, 0) : WBlk W)).map (·.1) = ch := by simp [Function.comp_def]
  have H := link (Au := Au) (Sg := Sg) (N := N) c (e.symm ▸ h) (e.symm ▸ cD) (fun l m y my f mf => by
      obtain ⟨b, mb, rfl⟩ := mem_map.1 m
      obtain ⟨x, mx, ex⟩ := mem_map.1 (cv b mb y my f mf)
      cases q : X.find? (·.1 == f) with
      | none => simpa [ex] using find?_eq_none.1 q x mx
      | some v =>
        have : v.1 = f := by simpa using find?_some q
        subst this
        obtain ⟨⟨a, b⟩, d⟩ := t v (mem_of_find?_eq_some q)
        exact ⟨v.2, by simp only [lk, q]; rfl, a, d, b⟩)
    (by rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), mkZ_b, e]; exact u)
  rw [e] at H
  exact ⟨c, _, by rw [mkZ_b, e], H, H.ledger c⟩

/-- Bare ledger. B: any further clear calls (devices, keys, notes). Units: witnesses. -/
theorem bare (hP : P.Ok) (num : NumInj o) (B : List (Call W)) {ch s} {X : List (Fact W × Wit W)} (h : Chain o P Hs ch s)
    (u : OneUse ch) (t : ∀ y ∈ X, True1 o P Hs Au Sg y)
    (cv : ∀ b ∈ ch, ∀ y ∈ b.flatten, ∀ f ∈ y.1.facts o P y.2.2, f ∈ X.map (·.1)) :
    OrBad o.H (zero o) (chainC N.sc ch ++ B) X (witC N.sc) (WitChain Au N Sg ((chainC N.sc ch ++ B) ++ X.flatMap (witC N.sc)) ch) :=
  orBad fun nc => wit_of_tab ⟨nc, num, hP⟩ h u (by simp) (fun y m => ⟨t y m, fun _ q => mem_append_right _ (mem_flatMap.2 ⟨y, m, q⟩)⟩) cv

/-- An extracted unit: a leaf input, lifted to anchor a. -/
structure Lf (W : Type) where
  i : LeafIn W U Bool
  ls : List (LWit W U Bool)
  a : W
variable (o P) in
def Lf.tab (e : Lf W) : List (Fact W × Wit W) := [(.v { e.i.x with anc := e.a }, .v e.ls (leafV (val o) e.i.au e.i.w)),
  (.s ⟨e.i.x.A, e.i.k, e.i.m, e.i.x.Ap⟩, .s (leafS (val o) P e.i.x e.i.w e.i.au e.i.lo e.i.hi e.i.auth))]
variable (o) in
def itemC (x : VPub W U Bool) (k : U) (m : W) : List (Call W) :=
  [(DomainTagNumber.D, m :: x.words (val o) k), (DomainTagNumber.it, [o.H DomainTagNumber.D (m :: x.words (val o) k), x.anc])]
variable (o) in
def Lf.item (e : Lf W) : W := ChainCircuits.item (val o) { e.i.x with anc := e.a } e.i.k e.i.m
def Lf.calls (N : SC o P Hs) (e : Lf W) : List (Call W) := itemC o { e.i.x with anc := e.a } e.i.k e.i.m ++ (e.tab o P).flatMap (witC N)
variable (o P) in
def itemsC (ch : List (Blk W)) : List (Call W) := ch.flatMap (·.flatten.flatMap fun y =>
  (range y.1.As.length).flatMap fun k => itemC o (y.1.vpub o P y.2.2 k) (.ofNat k) (y.1.m o P))

/-- an item fixes both facts of its cell -/
theorem leaf_cover (c : Cx o P D) {e : Lf W} {b : Body W} {a k f} (c1 : itemC o { e.i.x with anc := e.a } e.i.k e.i.m ⊆ D)
    (c2 : itemC o (b.vpub o P a k) (.ofNat k) (b.m o P) ⊆ D) (q : e.item o = item (val o) (b.vpub o P a k) (.ofNat k) (b.m o P))
    (mf : f ∈ (if P.off .coverV then [] else [Fact.v (b.vpub o P a k)]) ++ if P.off .coverS then [] else [.s (b.spub o P k)]) :
    f ∈ (e.tab o P).map (·.1) := by
  simp only [itemC, cons_subset] at c1 c2
  rcases item_bind c.num (by have := c.ok.C.2; simp [Body.vpub]; omega) q.symm with ⟨e1, e2, e3⟩ | g | g
  · simp only [c.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at mf
    rcases mf with rfl | rfl
    · exact mem_map.2 ⟨_, .head _, by rw [e1]⟩
    · exact mem_map.2 ⟨_, .tail _ (.head _), by rw [Hd.spub, e2, e3, show b.As.getD k (zero o) = e.i.x.A from (congrArg VPub.A e1 :),
        show b.prev o k = e.i.x.Ap from (congrArg VPub.Ap e1 :)]⟩
  · exact (g.1 (c.nc.args c2.1 c1.1 g.2).2).elim
  · exact (g.1 (c.nc.args c2.2.1 c1.2.1 g.2).2).elim
/-- From leaves. Every item of every stamp is the item of an extracted unit whose two facts are true. -/
theorem leaves_end (hP : P.Ok) (num : NumInj o) (B : List (Call W)) {ch s} {X : List (Lf W)} (h : Chain o P Hs ch s)
    (u : OneUse ch) (t : ∀ e ∈ X, ∀ y ∈ e.tab o P, True1 o P Hs Au Sg y)
    (cv : ∀ b ∈ ch, ∀ p ∈ b, ∀ y ∈ p.items o P, y ∈ X.map (·.item o)) :
    OrBad o.H (zero o) (chainC N.sc ch ++ itemsC o P ch ++ B) X (Lf.calls N.sc)
      (WitChain Au N Sg ((chainC N.sc ch ++ itemsC o P ch ++ B) ++ X.flatMap (Lf.calls N.sc)) ch) :=
  orBad fun nc => by
    refine wit_of_tab (X := X.flatMap (·.tab o P)) ⟨nc, num, hP⟩ h u (by simp) (fun y m => ?_) fun b mb y my f mf => ?_
    · obtain ⟨e, me, m⟩ := mem_flatMap.1 m
      exact ⟨t e me y m, fun _ q => mem_append_right _ (mem_flatMap.2 ⟨e, me, mem_append_right _ (mem_flatMap.2 ⟨y, m, q⟩)⟩)⟩
    · obtain ⟨k, mk, mf⟩ := mem_flatMap.1 mf
      obtain ⟨p, mp, mq⟩ := mem_flatten.1 my
      obtain ⟨e, me, q⟩ := mem_map.1 (cv b mb p mp _ (mem_flatMap.2 ⟨y, mq, mem_map_of_mem mk⟩))
      have c1 : itemC o { e.i.x with anc := e.a } e.i.k e.i.m ⊆ chainC N.sc ch ++ itemsC o P ch ++ B ++ X.flatMap (Lf.calls N.sc) :=
        fun _ q => mem_append_right _ (mem_flatMap.2 ⟨e, me, mem_append_left _ q⟩)
      have c2 : itemC o (y.1.vpub o P y.2.2 k) (.ofNat k) (y.1.m o P) ⊆ chainC N.sc ch ++ itemsC o P ch ++ B ++ X.flatMap (Lf.calls N.sc) :=
        fun _ q => mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, mb, mem_flatMap.2 ⟨y, my, mem_flatMap.2 ⟨k, mk, q⟩⟩⟩)))
      obtain ⟨v, mv, rfl⟩ := mem_map.1 (leaf_cover ⟨nc, num, hP⟩ c1 c2 q mf)
      exact mem_map_of_mem (mem_flatMap.2 ⟨e, me, mv⟩)

variable (o) in
def factC : Fact W → List (Call W)
  | .v x => [(DomainTagNumber.DV, x.words (val o) 0), (DomainTagNumber.it, [o.H DomainTagNumber.DV (x.words (val o) 0), x.anc])]
  | .s x => [(DomainTagNumber.DS, [x.A, x.m, (val o).n x.k, x.Ap])]
  | .d .. => []
variable (o P) in
def factsC (ch : List (Blk W)) : List (Call W) := ch.flatMap (·.flatMap fun p => (p.facts o P).flatMap (factC o))
def laneC (N : SC o P Hs) (y : Fact W × Wit W) : List (Call W) := factC o y.1 ++ witC N y
theorem lane_cover (c : Cx o P D) {g f : Fact W} {b : Body W} {a} (c1 : factC o g ⊆ D) (c2 : factC o f ⊆ D)
    (q : g.item o = f.item o) (nd : ∀ i l, g ≠ .d i l) (mf : f ∈ b.facts o P a) : g = f := by
    obtain ⟨k, _, mf⟩ := mem_flatMap.1 mf
    simp only [c.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at mf
    rcases mf with rfl | rfl <;> cases g <;> simp only [factC, cons_subset] at c1 c2
    · rcases itemV_bind c.num (by have := c.ok.C.2; simp [Body.vpub]; omega) q.symm with e | g | g
      · rw [e]
      · exact (g.1 (c.nc.args c2.1 c1.1 g.2).2).elim
      · exact (g.1 (c.nc.args c2.2.1 c1.2.1 g.2).2).elim
    · cases (c.nc.args c1.1 c2.2.1 q).1
    · exact (nd _ _ rfl).elim
    · cases (c.nc.args c1.2.1 c2.1 q).1
    · rcases itemS_bind c.num q with e | g
      · rw [e]
      · exact (g.1 (c.nc.args c1.1 c2.1 g.2).2).elim
    · exact (nd _ _ rfl).elim
/-- From two lanes. Every item of every stamp is the item of an extracted true fact (V with its lifts, or S). -/
theorem lanes_end (hP : P.Ok) (num : NumInj o) (B : List (Call W)) {ch s} {X : List (Fact W × Wit W)} (h : Chain o P Hs ch s)
    (u : OneUse ch) (t : ∀ y ∈ X, True1 o P Hs Au Sg y ∧ ∀ i l, y.1 ≠ .d i l)
    (cv : ∀ b ∈ ch, ∀ p ∈ b, ∀ y ∈ (p.facts o P).map (Fact.item o), y ∈ X.map (·.1.item o)) :
    OrBad o.H (zero o) (chainC N.sc ch ++ factsC o P ch ++ B) X (laneC N.sc)
      (WitChain Au N Sg ((chainC N.sc ch ++ factsC o P ch ++ B) ++ X.flatMap (laneC N.sc)) ch) :=
  orBad fun nc => by
    refine wit_of_tab ⟨nc, num, hP⟩ h u (by simp) (fun y m => ⟨(t y m).1, fun _ q =>
      mem_append_right _ (mem_flatMap.2 ⟨y, m, mem_append_right _ q⟩)⟩) fun b mb y my f mf => ?_
    obtain ⟨p, mp, mq⟩ := mem_flatten.1 my
    have mf' : f ∈ Pack.facts o P p := mem_flatMap.2 ⟨y, mq, mf⟩
    obtain ⟨⟨g, w⟩, me, q⟩ := mem_map.1 (cv b mb p mp _ (mem_map_of_mem mf'))
    have c1 : factC o g ⊆ chainC N.sc ch ++ factsC o P ch ++ B ++ X.flatMap (laneC N.sc) :=
      fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, me, mem_append_left _ q⟩)
    have c2 : factC o f ⊆ chainC N.sc ch ++ factsC o P ch ++ B ++ X.flatMap (laneC N.sc) := fun _ q => mem_append_left _
      (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, mb, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨f, mf', q⟩⟩⟩)))
    exact mem_map.2 ⟨_, me, lane_cover ⟨nc, num, hP⟩ c1 c2 q (t _ me).2 mf⟩
end LedgerRules.Safe
