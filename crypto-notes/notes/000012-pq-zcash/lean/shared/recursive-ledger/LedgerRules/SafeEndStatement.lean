import LedgerRules.ClosedInstance
import LedgerRules.WordEvents
/-! One statement: accepted bytes, extracted units, honest holdings => no event on words, or a break on distinct inputs. -/
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} (a : Nat) (F : Fam o P Hs)
/-- honest notes with keys and policy; device runs ((height of the rules, signing key), au, request) -/
structure Hon (W : Type) where
  notes : List (HN W × Quo W)
  runs : List ((Nat × W) × W × SReq W)
def Hon.Ok (h : Hon W) : Prop := (∀ x ∈ h.notes, x.1.2.pk = x.1.1.pk o P ∧ x.2.au o a = x.1.1.au) ∧
  ∀ r ∈ h.runs, ∃ Au chk sd out, ChainCircuits.sign o (F.at' r.1.1) Au chk sd r.2.2 = some out ∧ Au.au o sd = r.2.1
def Hon.calls (J : Nat) (h : Hon W) : List (Call W) :=
  h.notes.flatMap (fun x => x.1.calls (F.N 0).sc J ++ polQ o a 1 x.2) ++ h.runs.flatMap fun r => devC (F.N r.1.1).sc r.2.1 r.2.2
variable (o) in
/-- max(1, t) member keys of an honest policy have a signature on the message -/
def Hon.Sg (h : Hon W) (Ver : W × W → Prop) (y : W × W) : Prop := ∀ x ∈ h.notes, x.2.au o a = y.1 → Met x.2 fun k => Ver (k, y.2)
variable (o P Hs) in
/-- No event on words; and under each shown nullifier max(1, t) places have a signature on one message of the txid, each from a run by that key that
    agrees and lists the note, or from no run by that key (lost or forged). -/
def Hon.Safe (h : Hon W) (Ver : W × W → Prop) (J : Nat) (ch : List (Blk W × List (Mt W))) : Prop :=
  Words o P Hs (h.Sg o a Ver) J ch (h.notes.map (·.1)) (h.runs.map (·.2)) ∧
  ∀ x ∈ h.notes, x.1.2.cm o ∈ leafs o ch → ∀ b ∈ bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true → ∃ m : U × U,
    Met x.2 fun k => Ver (k, msgOf (val o) P (b.m o P) m.1 m.2) ∧
    ((∃ r ∈ h.runs, r.1.2 = k ∧ r.2.1 = x.1.1.au ∧ Agree o P b r.2.2 ∧ x.1.2 ∈ r.2.2.acts true) ∨
      ∀ r ∈ h.runs, r.1.2 = k → r.2.2.tau = none → r.2.2.msg o P ≠ msgOf (val o) P (b.m o P) m.1 m.2)
variable {a F}
theorem Words.imp {Sg Sg' J ch Hn Lg} (w : Words o P Hs Sg J ch Hn Lg) (g : ∀ x ∈ Hn, ∀ m, Sg (x.1.au, m) → Sg' (x.1.au, m)) :
    Words o P Hs Sg' J ch Hn Lg :=
  { w with theft := fun x m l b mb u mu e => let ⟨lo, hi, s, r⟩ := w.theft x m l b mb u mu e; ⟨lo, hi, g x m _ s, r⟩ }
theorem Hon.words {h : Hon W} {Ver D D2 J ch} (ok : h.Ok a F) (k : h.calls a F J ⊆ D) (hJ : P.x ch.length < J)
    (w : WitClean F (SgQ o a 1 Ver D) ch D D2) : Words o P Hs (h.Sg o a Ver) J ch (h.notes.map (·.1)) (h.runs.map (·.2)) := by
  have c : Cx o P D := w.elim fun _ w => w.1
  have n := fun x m => append_subset.1 fun _ q => k (mem_append_left _ (mem_flatMap.2 ⟨x, m, q⟩))
  refine (w.words (forall_mem_map.2 fun x m => ⟨(ok.1 x m).1, (n x m).1⟩) (forall_mem_map.2 fun r m => ?_) hJ).imp
    fun _ _ _ s x m => s _ (n x m).2
  obtain ⟨_, _, _, _, s, e⟩ := ok.2 r m
  have := c.ran (N := F.N r.1.1) (cx c r.1.1) s fun _ q => k (mem_append_right _ (mem_flatMap.2 ⟨r, m, e ▸ q⟩))
  rwa [e] at this
theorem Hon.safe {h : Hon W} {Ver J ch} (ok : h.Ok a F) (w : Words o P Hs (h.Sg o a Ver) J ch (h.notes.map (·.1)) (h.runs.map (·.2))) :
    h.Safe o P Hs a Ver J ch := ⟨w, fun x m l b mb g mg e =>
  let ⟨lo, hi, s, u⟩ := w.theft _ (mem_map_of_mem m) l b mb g mg e
  ⟨(lo, hi), (s x m (ok.1 x m).2).imp fun _ v => ⟨v, Classical.or_iff_not_imp_left.2 fun n r mr q t e => n ⟨r, mr, q, u _ (mem_map_of_mem mr) t e⟩⟩⟩⟩
/-- no value crosses between ranges: what a run lets go is the public outflow and the fee, or nothing -/
theorem Hon.Ok.net {h : Hon W} (ok : h.Ok a F) : ∀ r ∈ h.runs, r.2.2.conds = [] ∧
    r.2.2.net o P ≤ if r.2.2.fee.isSome then toInt r.2.2.hd.vbal else 0 := fun r m => by
  obtain ⟨_, _, _, _, s, _⟩ := ok.2 r m
  have t := (Option.ite_none_right_eq_some.1 s).1
  simp only [SReq.cks, (F.ok _).on, all_cons, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
  obtain ⟨_, _, _, t1, _, _, _, _, t2, t3, _⟩ := t
  refine ⟨by simpa [eq_nil_iff_forall_not_mem, -Bool.forall_bool] using t3, ?_⟩
  split
  · next e => exact t2.resolve_left (by simpa [Option.isSome_iff_ne_none] using e)
  · next e => exact t1.1.resolve_left e
theorem devC_tg {N : SC o P Hs} (t : ∀ h r, Tg (N.aC h r)) (au q) : Tg (devC N au q) := by
  have : ∀ h a, Tg (actC N h a) := fun h a => by
    unfold actC; split; exact t _ _
    exact Tg_cons.2 ⟨by show ledgerTag (ite _ _ _); split <;> decide, by unfold noteC cmC; tg⟩
  unfold devC mC cellC condC rkC linkC noteC cmC feeC; tg; exact this _ _
theorem Hon.tg (t : ∀ t, (F.N t).sc.core.Tg) (J) (h : Hon W) : Tg (h.calls a F J) :=
  Tg_app.2 ⟨Tg_flat fun _ => Tg_app.2 ⟨Tg_app.2 ⟨by unfold openC keyC cmC; tg, Tg_flat fun _ => (t 0).nf _ _⟩, by unfold polQ; tg⟩,
    Tg_flat fun r => devC_tg (t r.1.1).a _ _⟩
variable (F) in
/-- fact f of height t is a fact of a unit, or lies above one by lift rows among the units -/
def Backed (X : List (Ub W)) (t : Nat) (f : Fact W) : Prop := ∃ e y, .inl (t, e) ∈ X ∧ y ∈ e.tab o (F.at' t) ∧
  (y.1 = f ∨ ∃ x b ls, f = .v x ∧ y.1 = .v { x with anc := b } ∧ unlift o P x.anc ls = some b ∧ ∀ l ∈ ls, .inr l ∈ X)
variable (o) in
/-- item y of height t is the item of a unit -/
def Ans (X : List (Ub W)) (L : Nat → Lim) (t : Nat) (y : W) : Prop := ∃ e, .inl (t, e) ∈ X ∧ match e with
  | .inl e => (L t).two = false ∧ e.item o = y
  | .inr x => (L t).two = true ∧ x.1.item o = y ∧ ∀ i l, x.1 ≠ .d i l
theorem unlift_join {Q b d} {ls r : List (LWit W U Bool)} (h : unlift o P b ls = some d) : unlift o (upP P Q) b (ls ++ r) = unlift o (upP P Q) d r := by
  induction ls generalizing b with
  | nil => cases h; rfl
  | cons l ls ih => obtain ⟨x, y, z⟩ := unlift_cons.1 h; exact (ite_eq_left (Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 x, y⟩)).trans (ih z)
theorem tab_sub {N : SC o P Hs} {e : Un W} {y} (m : y ∈ e.tab o P) : witC N.core y ⊆ e.calls N.core ∧ slotC N y ⊆ e.slotC N := by
  cases e
  · exact ⟨fun _ q => mem_append_right _ (mem_flatMap.2 ⟨y, m, q⟩), fun _ q => mem_flatMap.2 ⟨y, m, q⟩⟩
  · cases mem_singleton.1 m; exact ⟨subset_append_right .., Subset.refl _⟩
theorem Backed.cover {X Sg t f C C2} (g : ∀ e y, .inl (t, e) ∈ X → y ∈ e.tab o (F.at' t) → True1 o (F.at' t) (upH Hs (F.h t)) (F.Au t) Sg y)
    (h : Backed F X t f) : ∃ w, True1 o (F.at' t) (upH Hs (F.h t)) (F.Au t) Sg (f, w) ∧
      witC (F.N t).sc.core (f, w) ⊆ C ++ X.flatMap (cl1 a F) ∧ slotC (F.N t).sc (f, w) ⊆ C2 ++ X.flatMap (cl2 F) := by
  obtain ⟨e, ⟨y, w⟩, m, my, h⟩ := h
  have s1 : witC (F.N t).sc.core (y, w) ⊆ C ++ X.flatMap (cl1 a F) :=
    fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, mem_append_left _ ((tab_sub my).1 q)⟩)
  have s2 : slotC (F.N t).sc (y, w) ⊆ C2 ++ X.flatMap (cl2 F) := fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, (tab_sub my).2 q⟩)
  have g := g e _ m my
  obtain rfl | ⟨x, b, ls, rfl, rfl, u, l⟩ := h
  · exact ⟨w, g, s1, s2⟩
  · cases w with
    | v r w =>
      refine ⟨.v (ls ++ r) w, ⟨by have := g.1; simp only [R, unlift_join u] at this ⊢; exact this, nofun⟩, ?_, s2⟩
      simp only [witC, liftC, flatMap_append, append_subset] at s1 ⊢
      exact ⟨⟨fun _ q => let ⟨i, p, q⟩ := mem_flatMap.1 q; mem_append_right _ (mem_flatMap.2 ⟨_, l i p, mem_flatMap.2 ⟨i, .head _, q⟩⟩), s1.1⟩, s1.2⟩
    | _ => cases g.1
theorem OrBreak.imp {U β G enc H z B us f Q Q'} (h : OrBreak (W := W) (U := U) (β := β) G enc H z B us f Q) (g : Q → Q') :
    OrBreak G enc H z B us f Q' := Or.imp_left g h
end
variable {net chid pk Kp P a} {v : Nat → Dial} (k : DialOk P v) {Ver : W4 × W4 → Prop} {X : List (Ub W4)} (tr : AllTrue (famQ net chid pk Kp a k) Ver X)
  {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Win W4 × Ch W4)} {B : List (Call W4)} (hB : Tg B)
  {hon : Hon W4} (ho : hon.Ok a (famQ net chid pk Kp a k))
include tr hB ho
/-- at the node; B: the calls behind items, and the lane's -/
theorem wordsQuad (h : NodeO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch Ln ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls a F J)
    let D := C ++ X.flatMap (cl1 a F); let D2 := clear2 F ch ++ X.flatMap (cl2 F)
    (NC o.H (zero o) D → Fresh ch ∧ Cover2 F (SgQ o a 1 Ver D) ch D D2) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
      (hon.Safe o P ((v 0).h P) a Ver J ch)) := fun g =>
  (nodeQuad k tr (Tg_app.2 ⟨hB, Hon.tg (scQuad k) _ _⟩) h g).imp (·.imp fun w => Hon.safe ho (Hon.words ho
    (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))) (by omega) w))
/-- on bytes -/
theorem endQuad {L Check xs} (h : AcceptedO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2
    let C := clear1 F ch ++ (stmtC (o := o) F.at' L ch ++ B ++ hon.calls a F J)
    let D := C ++ X.flatMap (cl1 a F); let D2 := clear2 F ch ++ X.flatMap (cl2 F)
    (NC o.H (zero o) D → Fresh ch ∧ Knows o F.at' L Check xs ch (Has F (SgQ o a 1 Ver D) L D D2)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
      (hon.Safe o P ((v 0).h P) a Ver J ch)) := fun g =>
  wordsQuad k tr (Tg_app.2 ⟨stmtC_tg _ _ _, hB⟩) ho h.toNode fun nc => ⟨(g nc).1, h.cover ⟨nc, opsQuad_num _ _ _ _, k.base.1⟩
    (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_left _ q)))) (g nc).2⟩
/-- The end, at the node: the back end owes Backed, the lane Fresh, both off collisions only. -/
theorem whole_node (h : NodeO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch Ln ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls a F J)
    (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Fresh ch ∧
      ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2, Backed F X r.length f) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
      (hon.Safe o P ((v 0).h P) a Ver J ch)) := fun g =>
  wordsQuad k tr hB ho h fun nc => ⟨(g nc).1, fun l r e y my f mf => ((g nc).2 l r e y my f mf).cover fun _ y m => trueCalls k tr nc m y⟩
/-- The end, on bytes. -/
theorem whole_bytes {L Check xs} (h : AcceptedO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch L Ln Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2
    let C := clear1 F ch ++ (stmtC (o := o) F.at' L ch ++ B ++ hon.calls a F J)
    (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Fresh ch ∧ Knows o F.at' L Check xs ch (Ans o X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
      (hon.Safe o P ((v 0).h P) a Ver J ch)) := fun g =>
  endQuad k tr hB ho h fun nc => ⟨(g nc).1, (g nc).2.imp fun _ _ ⟨e, m, i⟩ => hasQuad k tr nc m (by cases e <;> exact i)⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.whole_node
#print axioms LedgerRules.Safe.whole_bytes
#print axioms LedgerRules.Safe.endQuad
