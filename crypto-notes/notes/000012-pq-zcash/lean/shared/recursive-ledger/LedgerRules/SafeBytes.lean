import LedgerRules.SafeSplit
/-! On bytes: what the finder returns from the lists of the recursive design is a BLAKE3 collision on distinct byte strings, or a preimage of 0. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
/-- tags of the recursive design's hash: its own, those of virtual actions and those of authority -/
def ledgerTag (t : Nat) : Prop := t < 64 ∨ 128 ≤ t ∧ t < 256
instance : DecidablePred ledgerTag := fun t => inferInstanceAs (Decidable (t < 64 ∨ 128 ≤ t ∧ t < 256))
def Tg (l : List (Call W)) : Prop := ∀ a ∈ l, ledgerTag a.1
@[simp] theorem Tg_nil : Tg ([] : List (Call W)) := nofun
@[simp] theorem Tg_cons {a : Call W} {l} : Tg (a :: l) ↔ ledgerTag a.1 ∧ Tg l := forall_mem_cons
@[simp] theorem Tg_app {l m : List (Call W)} : Tg (l ++ m) ↔ Tg l ∧ Tg m := forall_mem_append
theorem Tg_flat {α} {l : List α} {f : α → List (Call W)} (h : ∀ a, Tg (f a)) : Tg (l.flatMap f) :=
  fun x m => let ⟨a, _, q⟩ := mem_flatMap.1 m; h a x q
theorem Tg_map {α} {l : List α} {t} {f : α → List W} (h : ledgerTag t := by decide) : Tg (l.map fun a => (t, f a)) := forall_mem_map.2 fun _ _ => h
theorem Tg_pair {t xs} {l : List (Call W)} (h : Tg l) (k : ledgerTag t := by decide) : Tg ((t, xs) :: l) := Tg_cons.2 ⟨k, h⟩
theorem Tg_ite {c} [Decidable c] {l m : List (Call W)} (a : Tg l) (b : Tg m) : Tg (if c then l else m) := by split <;> assumption
/-- the slots name the design's tags in the recursive design's lists -/
structure SC.Tg (N : SC o P Hs) : Prop where
  nf : ∀ k j, Safe.Tg (N.nfC k j)
  a : ∀ h r, Safe.Tg (N.aC h r)
  g : ∀ h e r, Safe.Tg (N.gC h e r)
  chk : ∀ a b c d, Safe.Tg (N.chkC a b c d)
macro "tg" : tactic => `(tactic| repeat' first
  | exact Tg_nil | exact Tg_map | refine Tg_pair ?_ | refine Tg_app.2 ⟨?_, ?_⟩ | refine Tg_flat fun _ => ?_ | refine Tg_ite ?_ ?_)
variable {N : SC o P Hs} (h : N.Tg)
theorem hdC_tg (b : Hd W) : Tg (hdC o b) := by unfold hdC mC; tg
theorem factC_tg (f : Fact W) : Tg (factC o f) := by cases f <;> (unfold factC; tg)
theorem itemC_tg (x k m) : Tg (itemC o x k m) := by unfold itemC; tg
theorem stmtC_tg (Q L) (ch : List (Blk W × List (Mt W))) : Tg (stmtC (o := o) Q L ch) := by
  induction ch with
  | nil => exact Tg_nil
  | cons l r ih => exact Tg_app.2 ⟨Tg_ite (Tg_flat fun _ => Tg_flat fun _ => Tg_flat factC_tg) (Tg_flat fun _ => Tg_flat fun _ => Tg_flat fun _ => itemC_tg _ _ _), ih⟩
theorem ancsC_tg (as) : Tg (ancsC o P as) := by unfold ancsC ChainCircuits.ancC; tg
theorem treesC_tg (lv) : Tg (treesC o P lv) := by unfold treesC; tg
theorem clear_tg {sch sc} (f : ∀ t vs, Tg (sc t vs)) (ch) : Tg (clear (o := o) (P := P) (Hs := Hs) sch sc ch) := by
  refine Tg_app.2 ⟨Tg_app.2 ⟨Tg_app.2 ⟨Tg_app.2 ⟨ancsC_tg _, treesC_tg _⟩, fun a m => Tg_flat (f · _) a (mem_eraseDups.1 m)⟩, Tg_flat fun _ => hdC_tg _⟩, ?_⟩
  unfold cmC; tg
include h
theorem witC_tg (y) : Tg (witC N y) := by
  unfold witC; split
  · refine Tg_app.2 ⟨by unfold liftC ChainCircuits.ancC; tg, Tg_app.2 ⟨Tg_app.2 ⟨by unfold linkC ancC feeC cmC; tg, Tg_flat fun _ => ?_⟩, h.chk _ _ _ _⟩⟩
    exact Tg_app.2 ⟨Tg_app.2 ⟨Tg_app.2 ⟨Tg_app.2 ⟨by unfold posC cmC; tg, h.nf _ _⟩, h.nf _ _⟩, Tg_map⟩, Tg_ite (Tg_app.2 ⟨h.a _ _, h.g _ _ _⟩) Tg_nil⟩
  · unfold callsS; tg
  · tg
theorem Un.tg (e : Un W) : Tg (e.calls N) := by
  cases e
  · exact Tg_app.2 ⟨itemC_tg _ _ _, Tg_flat (witC_tg h)⟩
  · exact Tg_app.2 ⟨factC_tg _, witC_tg h _⟩
omit h
/-- the words hashed by BLAKE3, with their bytes -/
def b3in (net : UInt64) (chid : W4) (a : Call W4) : List W4 := tagBlock net chid 0 a.1 ++ a.2
theorem b3in_bytes {net chid a b} (x : ledgerTag a.1) (y : ledgerTag b.1) (e : (b3in net chid a).flatMap w4.enc = (b3in net chid b).flatMap w4.enc) : a = b :=
  have := input_inj (by unfold ledgerTag at x; omega) (by unfold ledgerTag at y; omega) e; Prod.ext this.2.2.2.1 this.2.2.2.2
theorem OrBad.b3 {o : Ops W4} {net chid z U B us f Q} (ho : ∀ t xs, ledgerTag t → o.H t xs = hashT net chid t xs)
    (h : OrBad (U := U) o.H z B us f Q) (hB : Tg B) (hf : ∀ u ∈ us, Tg (f u)) : OrBreak ByteBridge.hash (b3in net chid) o.H z B us f Q :=
  h.enc (ledgerTag ·.1) (fun a d => ho a.1 a.2 d) (fun _ _ x y e => b3in_bytes x y (congrArg _ e)) hB hf
/-- how o reads on bytes: the design's tags by BLAKE3; on dom, G after an injective encoding -/
structure Reads (o : Ops W4) (net : UInt64) (chid : W4) {β : Type} (G : β → W4) (enc : Call W4 → β) (dom : Call W4 → Prop) : Prop where
  num : NumInj o
  b3 : ∀ t xs, ledgerTag t → o.H t xs = hashT net chid t xs
  g : ∀ a, dom a → o.H a.1 a.2 = G (enc a)
  inj : ∀ a b, dom a → dom b → enc a = enc b → a = b
variable {o : Ops W4} {F : Fam o P Hs} {Sg : W4 × W4 → Prop} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s net chid} {β : Type}
  {G : β → W4} {enc dom} (hP : P.Ok) (ro : Reads o net chid G enc dom) {B : List (Call W4)} (hB : Tg B) {Ux : Type} {X : List Ux}
  {cl cl2 : Ux → List (Call W4)} (tg : ∀ x ∈ X, Tg (cl x)) (d1 : ∀ a ∈ clear2 F ch, dom a) (d2 : ∀ x ∈ X, ∀ a ∈ cl2 x, dom a)
include hP ro hB tg d1 d2
/-- End, at the node: the ledger, or a break of BLAKE3 or of G on distinct inputs. -/
theorem node_break (h : NodeO o P Hs F.sch Ln ch s) :
    let D := clear1 F ch ++ B ++ X.flatMap cl; let D2 := clear2 F ch ++ X.flatMap cl2
    (NC o.H (zero o) D → Fresh ch ∧ Cover2 F Sg ch D D2) → OrBreak G enc o.H (zero o) (clear2 F ch) X cl2
      (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ B) X cl (WitClean F Sg ch D D2)) := fun k =>
  ((node_end_two_lists hP ro.num B cl cl2 h k).imp fun r => r.b3 ro.b3 (Tg_app.2 ⟨clear_tg (fun _ _ => Tg_nil) _, hB⟩) tg).enc dom ro.g ro.inj d1 d2
/-- End, on bytes. -/
theorem bytes_break {L Check xs} (h : AcceptedO o P Hs F.sch L Ln Check xs ch s) :
    let B' := stmtC (o := o) F.at' L ch ++ B; let D := clear1 F ch ++ B' ++ X.flatMap cl; let D2 := clear2 F ch ++ X.flatMap cl2
    (NC o.H (zero o) D → Fresh ch ∧ Knows o F.at' L Check xs ch (Has F Sg L D D2)) → OrBreak G enc o.H (zero o) (clear2 F ch) X cl2
      (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (clear1 F ch ++ B') X cl (WitClean F Sg ch D D2)) := fun k =>
  node_break hP ro (Tg_app.2 ⟨stmtC_tg _ _ _, hB⟩) tg d1 d2 h.toNode fun nc => ⟨(k nc).1, h.cover ⟨nc, ro.num, hP⟩
    (fun _ a => mem_append_left _ (mem_append_right _ (mem_append_left _ a))) (k nc).2⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.node_break
#print axioms LedgerRules.Safe.bytes_break
