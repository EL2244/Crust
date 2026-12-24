import LedgerRules.ProfileRefine
import LedgerRules.SafeBytes
/-! From bytes, each cell with evidence in the hash-signer profile or in profile W: the whole node, any schedule. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Sw : W × W → Prop} {D D2 : List (Call W)}
/-- an extracted unit: one of the hash-signer profile (or a V lane), a leaf with V and L, or an L lane -/
inductive UnM (W : Type) | h (e : Un W) | leaf (e : Lf W) (l : Lw W) | lane (x : SPub W U) (l : Lw W)
variable (o) in
def Lf.vf (e : Lf W) : Fact W × Wit W := (.v { e.i.x with anc := e.a }, .v e.ls (leafV (val o) e.i.au e.i.w))
def Lf.sp (e : Lf W) : SPub W U := ⟨e.i.x.A, e.i.k, e.i.m, e.i.x.Ap⟩
def UnM.calls (N : SC o P Hs) : UnM W → List (Call W)
  | .h e => e.calls N
  | .leaf e l => itemC o { e.i.x with anc := e.a } e.i.k e.i.m ++ (witC N (e.vf o) ++ callsL o P e.sp l)
  | .lane x l => callsL o P x l
def UnM.slotC (N : SC o P Hs) : UnM W → List (Call W) | .h e => e.slotC N | .leaf e _ => Safe.slotC N (e.vf o) | .lane .. => []
variable (o P Hs Sw) in
/-- unit e answers item y; at a head the rows pass Sw on (au, item of S) -/
def UnM.Ok (Au : Auth) (two : Bool) (y : W) : UnM W → Prop
  | .h e => e.Ok o P Hs Sw Au two y
  | .leaf e l => two = false ∧ e.item o = y ∧ True1 o P Hs Au Sw (e.vf o) ∧ okL o P e.sp l = true ∧ (l.hd = true → Sw (l.au, itemS (val o) e.sp))
  | .lane x l => two = true ∧ itemS (val o) x = y ∧ okL o P x l = true ∧ (l.hd = true → Sw (l.au, itemS (val o) x))
abbrev InSlot (N : SC o P Hs) (D D2 : List (Call W)) (y : Fact W × Wit W) : Prop := witC N.core y ⊆ D ∧ slotC N y ⊆ D2
theorem unM_cover {Au} {N : SC o P Hs} {L : Lim} {b : Blk W} (c : Cx o P D) (s : (if L.two then factsC o P [b] else itemsC o P [b]) ⊆ D)
    (k : ∀ p ∈ b, ∀ y ∈ p.stmt o P L, ∃ e : UnM W, e.Ok o P Hs Sw Au L.two y ∧ e.calls N.core ⊆ D ∧ e.slotC N ⊆ D2) :
    ∀ y ∈ b.flatten, ∀ f ∈ y.1.facts o P y.2.2, Ev o P Hs Au (InSlot N D D2) Sw D f := fun y my f mf => by
  obtain ⟨p, mp, mq⟩ := mem_flatten.1 my
  cases t : L.two <;> simp only [Pack.stmt, t, Bool.false_eq_true, ite_true, ite_false, factsC, itemsC, flatMap_singleton] at s k
  · obtain ⟨i, mi, mf⟩ := mem_flatMap.1 mf
    have cv := fun {e : Lf W} c1 q => leaf_cover (e := e) c c1 (fun _ a => s (mem_flatMap.2 ⟨y, my, mem_flatMap.2 ⟨i, mi, a⟩⟩)) q mf
    obtain ⟨(e | e) | ⟨e, l⟩ | _, ⟨⟨⟩, q, g⟩, d, d2⟩ := k p mp _ (mem_flatMap.2 ⟨y, mq, mem_map_of_mem mi⟩)
    · obtain ⟨v, mv, rfl⟩ := mem_map.1 (cv (append_subset.1 d).1 q)
      exact .inl ⟨v.2, g v mv, fun _ a => (append_subset.1 d).2 (mem_flatMap.2 ⟨v, mv, a⟩), fun _ a => d2 (mem_flatMap.2 ⟨v, mv, a⟩)⟩
    · simp only [UnM.calls, append_subset] at d
      rcases cv d.1 q with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      · exact .inl ⟨_, g.1, d.2.1, d2⟩
      · exact .inr ⟨_, l, rfl, g.2.1, g.2.2, d.2.2⟩
  · have mf' : f ∈ Pack.facts o P p := mem_flatMap.2 ⟨y, mq, mf⟩
    have cv := fun {g : Fact W} c1 q n => lane_cover (g := g) c c1 (fun _ a => s (mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨f, mf', a⟩⟩)) q n mf
    obtain ⟨(e | e) | _ | ⟨x, l⟩, ⟨⟨⟩, q, g⟩, d, d2⟩ := k p mp _ (mem_map_of_mem mf')
    · cases cv (append_subset.1 d).1 q g.2
      exact .inl ⟨e.2, g.1, (append_subset.1 d).2, d2⟩
    · exact .inr ⟨x, l, (cv (g := .s x) (append_subset.1 (append_subset.1 d).1).2 q nofun).symm, g.1, g.2, d⟩
theorem callsL_tg (x w) : Tg (callsL o P x w) := by unfold callsL oaC rkC factC; tg
theorem UnM.tg {N : SC o P Hs} (h : N.Tg) (e : UnM W) : Tg (e.calls N) := by
  cases e
  · exact Un.tg h _
  · exact Tg_app.2 ⟨itemC_tg _ _ _, Tg_app.2 ⟨witC_tg h _, callsL_tg _ _⟩⟩
  · exact callsL_tg _ _
/-- the schedule, read with the box -/
@[reducible] def Fam.boxed (F : Fam o P Hs) : Fam o P Hs := { F with Au := fun _ => box }
theorem NodeO.short {F : Fam o P Hs} {Ln ch s} (h : NodeO o P Hs F.sch Ln ch s) : ∀ l ∈ ch, ∀ y ∈ l.1.flatten, y.1.short = true := by
  induction h with
  | nil => nofun
  | @cons _ _ _ b ms _ h a ih =>
    obtain ⟨_, _, g⟩ := bind_ok.1 a; obtain ⟨_, _, g⟩ := bind_ok.1 g; obtain ⟨_, g, _⟩ := bind_ok.1 g
    exact forall_mem_cons.2 ⟨fun y m => (h.split.1.body F.sch_ok (b := mb o (b, ms)) g y m).short, ih⟩
theorem Via.up {F : Fam o P Hs} {t x} (c : Cx o P D) (h : Via o (F.at' t) Sw D x) : Via o P Sw D x :=
  let ⟨m, r, u, v, y, n, a, b⟩ := h; ⟨m, r, u, v, y, n, a, fun q ⟨⟨u, k, d⟩, g⟩ => b q ⟨⟨u, k, (cx c t).dev c d⟩, g⟩⟩
theorem Fam.at {F : Fam o P Hs} {z} (c : Cx o P D) (h : F.B (Via o P Sw D) D z) : F.B (ViaAt o P Sw D z.b.toHd) D z :=
  { h with s := fun k l => let ⟨a, b, g⟩ := h.s k l; ⟨a, b, (Via.of (k := k) c (mC_sub h.hd) h.short b).1 g⟩ }
variable (Sw D D2) in
/-- every fact of the chain has evidence in one of the profiles -/
def CoverM (F : Fam o P Hs) (ch : List (Blk W × List (Mt W))) : Prop := ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2,
  Ev o (F.at' r.length) (upH Hs (F.h r.length)) (F.Au r.length) (InSlot (F.N r.length).sc D D2) Sw D f
theorem CoverM.box {F : Fam o P Hs} {Ln ch s} (c : Cx o P D) (h : NodeO o P Hs F.sch Ln ch s) (cD : clear1 F ch ⊆ D) (cv : CoverM Sw D D2 F ch) :
    Cover2 F.boxed (Via o P Sw D) ch D D2 := fun l r e y my f mf =>
  have m : l ∈ ch := e.subset (.head _)
  have ⟨w, a, b⟩ := refine_M (cx c _) (fun _ _ => and_iff_left (nil_subset _)) (mC_sub fun _ q => cD (mem_append_left _ (mem_append_right _
    (mem_flatMap.2 ⟨y.1, mem_flatMap.2 ⟨l.1, mem_reverse.2 (mem_map_of_mem m), mem_map_of_mem my⟩, q⟩)))) (h.short l m y my) (cv l r e y my) f mf
  ⟨w, ⟨a.1, fun x s p q => (a.2 x s p q).up c⟩, b⟩
/-- The node, both profiles, two lists. -/
theorem node_endM {F : Fam o P Hs} {Ln ch s} {Ux : Type} (hP : P.Ok) (num : NumInj o) (B : List (Call W)) {X : List Ux} (cl cl2 : Ux → List (Call W))
    (h : NodeO o P Hs F.sch Ln ch s) :
    let D := clear1 F ch ++ B ++ X.flatMap cl; let D2 := clear2 F ch ++ X.flatMap cl2
    (NC o.H (zero o) D → Fresh ch ∧ CoverM Sw D D2 F ch) →
    OrBad o.H (zero o) (clear2 F ch) X cl2 (OrBad o.H (zero o) (clear1 F ch ++ B) X cl (WitClean F.boxed (Via o P Sw D) ch D D2)) := fun k =>
  node_end_two_lists (F := F.boxed) hP num B cl cl2 h fun nc => (k nc).imp_right (·.box ⟨nc, num, hP⟩ h fun _ a => mem_append_left _ (mem_append_left _ a))
variable {o : Ops W4} {F : Fam o P Hs} {Sw : W4 × W4 → Prop} {Ln : Lane W4} {L : Nat → Lim} {Check xs} {ch : List (Blk W4 × List (Mt W4))} {s}
variable (F Sw L) in
/-- item y at height t has a unit whose calls are listed -/
def HasM (D D2 : List (Call W4)) (t : Nat) (y : W4) : Prop := ∃ e : UnM W4, e.Ok o (F.at' t) (upH Hs (F.h t)) Sw (F.Au t) (L t).two y ∧
  e.calls (F.N t).sc.core ⊆ D ∧ e.slotC (F.N t).sc ⊆ D2
theorem AcceptedO.coverM {D D2} (h : AcceptedO o P Hs F.sch L Ln Check xs ch s) (c : Cx o P D) (c2 : stmtC (o := o) F.at' L ch ⊆ D)
    (k : Knows o F.at' L Check xs ch (HasM F Sw L D D2)) : CoverM Sw D D2 F ch :=
  fun l r e => unM_cover (cx c _) (fun _ a => c2 (stmtC_sub e (mem_append_left _ a))) ((h.node k).2 l r e)
variable {net chid} {β : Type} {G : β → W4} {enc dom} (hP : P.Ok) (ro : Reads o net chid G enc dom) {B : List (Call W4)} (hB : Tg B) {Ux : Type}
  {X : List Ux} {cl cl2 : Ux → List (Call W4)} (tg : ∀ x ∈ X, Tg (cl x)) (d1 : ∀ a ∈ clear2 F ch, dom a) (d2 : ∀ x ∈ X, ∀ a ∈ cl2 x, dom a)
include hP ro hB tg d1 d2
theorem node_breakM (h : NodeO o P Hs F.sch Ln ch s) :
    let D := clear1 F ch ++ B ++ X.flatMap cl; let D2 := clear2 F ch ++ X.flatMap cl2
    (NC o.H (zero o) D → Fresh ch ∧ CoverM Sw D D2 F ch) → OrBreak G enc o.H (zero o) (clear2 F ch) X cl2
      (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ B) X cl (WitClean F.boxed (Via o P Sw D) ch D D2)) := fun k =>
  node_break (F := F.boxed) hP ro hB tg d1 d2 h fun nc => (k nc).imp_right (·.box ⟨nc, ro.num, hP⟩ h fun _ a => mem_append_left _ (mem_append_left _ a))
/-- End, on bytes, both profiles. -/
theorem bytes_breakM (h : AcceptedO o P Hs F.sch L Ln Check xs ch s) :
    let B' := stmtC (o := o) F.at' L ch ++ B; let D := clear1 F ch ++ B' ++ X.flatMap cl; let D2 := clear2 F ch ++ X.flatMap cl2
    (NC o.H (zero o) D → Fresh ch ∧ Knows o F.at' L Check xs ch (HasM F Sw L D D2)) → OrBreak G enc o.H (zero o) (clear2 F ch) X cl2
      (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ B') X cl (WitClean F.boxed (Via o P Sw D) ch D D2)) := fun k =>
  node_breakM hP ro (Tg_app.2 ⟨stmtC_tg _ _ _, hB⟩) tg d1 d2 h.toNode fun nc => ⟨(k nc).1, h.coverM ⟨nc, ro.num, hP⟩
    (fun _ a => mem_append_left _ (mem_append_right _ (mem_append_left _ a))) (k nc).2⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.node_endM
#print axioms LedgerRules.Safe.bytes_breakM
