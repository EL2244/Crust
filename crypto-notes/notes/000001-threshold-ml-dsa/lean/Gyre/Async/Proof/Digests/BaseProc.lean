import Gyre.Async.Proof.Digests.BaseMaps
import Gyre.Async.Proof.Digests.Move
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace Gyre.Async.Rename
open Function Gyre.Async.Rename.Mv
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
namespace Mv
variable {m : Mv K A P}
theorem neg_leaf (lf : Leaf P A) : m.neg.leaf (m.leaf lf) = lf := by
  by_cases h : m.At lf.sid lf.i lf.l ∧ (lf.h = 0 ∨ lf.h ∈ lf.sid.positions)
  · have e1 : m.leaf lf = { lf with part := lf.part + m.lag lf.sid lf.h • m.d lf.sid lf.b lf.i lf.l } := if_pos h
    have e2 : ∀ a : A, m.neg.leaf { lf with part := a } =
        { lf with part := a + m.lag lf.sid lf.h • (-m.d lf.sid lf.b lf.i lf.l) } := fun _ => if_pos h
    rw [e1, e2]
    cases lf
    simp [smul_neg, add_assoc]
  · have e1 : m.leaf lf = lf := if_neg h
    rw [e1]
    exact if_neg h
theorem neg_leaf_fun : m.neg.leaf ∘ m.leaf = id := funext neg_leaf
theorem leaf_injective : Injective m.leaf := LeftInverse.injective neg_leaf
theorem neg_key (s : Sid P A) (b i l : ℕ) (k : List A) : m.neg.key s b i l (m.key s b i l k) = k := by
  by_cases h : m.At s i l
  · have e1 : m.key s b i l k = k.mapIdx fun x a => a + m.lag s x • m.d s b i l := if_pos h
    have e2 : ∀ k' : List A, m.neg.key s b i l k' = k'.mapIdx fun x a => a + m.lag s x • (-m.d s b i l) := fun _ => if_pos h
    rw [e1, e2]
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp [smul_neg, add_assoc]
  · have e1 : m.key s b i l k = k := if_neg h
    rw [e1]
    exact if_neg h
theorem neg_k0 (s : Sid P A) (b i l : ℕ) (k : A) : m.neg.k0 s b i l (m.k0 s b i l k) = k := by
  by_cases h : m.At s i l
  · have e1 : m.k0 s b i l k = k + m.lag s 0 • m.d s b i l := if_pos h
    have e2 : ∀ k' : A, m.neg.k0 s b i l k' = k' + m.lag s 0 • (-m.d s b i l) := fun _ => if_pos h
    rw [e1, e2, smul_neg, add_neg_cancel_right]
  · have e1 : m.k0 s b i l k = k := if_neg h
    rw [e1]
    exact if_neg h
theorem neg_keys (s : Sid P A) (b i : ℕ) (ks : List (List A)) : m.neg.keys s b i (m.keys s b i ks) = ks := by
  apply List.ext_getElem (by simp [keys])
  intro n h1 h2
  simp [keys, neg_key]
theorem neg_whole (ex : Bool) (lf : Leaf P A) : m.neg.whole ex (m.whole ex lf) = lf := by
  cases ex
  · rfl
  · exact neg_leaf lf
theorem neg_whole_fun (ex : Bool) : m.neg.whole ex ∘ m.whole ex = id := funext (neg_whole ex)
end Mv
section Comp
variable (g g' : Leaf P A → Leaf P A)
theorem onHd_comp (H : Header P A) : onHd g (onHd g' H) = onHd (g ∘ g') H := by simp [onHd, List.map_map]
theorem onHd_id (H : Header P A) : onHd id H = H := by simp [onHd]
theorem onSay_comp (y : Say P A) : onSay g (onSay g' y) = onSay (g ∘ g') y := by simp [onSay, onHd_comp]
theorem onSay_id (y : Say P A) : onSay id y = y := by simp [onSay, onHd_id]
theorem onStmt_comp (y : Stmt P A) : onStmt g (onStmt g' y) = onStmt (g ∘ g') y := by
  cases y; simp only [onStmt, List.map_map, Stmt.mk.injEq, true_and]
  exact List.map_congr_left fun o _ => by cases o <;> simp [onSay_comp]
theorem onStmt_id (y : Stmt P A) : onStmt id y = y := by
  cases y; simp only [onStmt, Stmt.mk.injEq, true_and]
  exact (List.map_congr_left fun o _ => by cases o <;> simp [onSay_id]).trans (List.map_id _)
theorem onSts_comp (D : Stmts P A) : onSts g (onSts g' D) = onSts (g ∘ g') D := by simp [onSts, onStmt_comp]
theorem onSts_id (D : Stmts P A) : onSts id D = D := by simp [onSts, onStmt_id]
theorem onDigest_comp (d : Digest P A) : onDigest g (onDigest g' d) = onDigest (g ∘ g') d := by simp [onDigest, onSts_comp]
theorem onDigest_id (d : Digest P A) : onDigest id d = d := by simp [onDigest, onSts_id]
theorem onProof_comp (d : Proof P A) : onProof g (onProof g' d) = onProof (g ∘ g') d := by
  cases d with | mk dg hs ts ms => cases dg <;> simp [onProof, onDigest_comp]
theorem onProof_id (d : Proof P A) : onProof id d = d := by
  cases d with | mk dg hs ts ms => cases dg <;> simp [onProof, onDigest_id]
theorem onEntry_comp (e : Entry P A) : onEntry g (onEntry g' e) = onEntry (g ∘ g') e := by cases e <;> simp [onEntry, onSts_comp]
theorem onEntry_id (e : Entry P A) : onEntry id e = e := by cases e <;> simp [onEntry, onSts_id]
theorem onSigned_comp (e : Signed P A) : onSigned g (onSigned g' e) = onSigned (g ∘ g') e := by
  cases e <;> simp [onSigned, onStmt_comp]
theorem onSigned_id (e : Signed P A) : onSigned id e = e := by cases e <;> simp [onSigned, onStmt_id]
theorem onPay_comp (y : Pay P A) : onPay g (onPay g' y) = onPay (g ∘ g') y := by
  cases y <;> simp [onPay, onHd_comp, onStmt_comp, onSts_comp, onEntry_comp, onDigest_comp, onProof_comp]
theorem onPay_id (y : Pay P A) : onPay id y = y := by
  cases y <;> simp [onPay, onHd_id, onStmt_id, onSts_id, onEntry_id, onDigest_id, onProof_id]
end Comp
namespace Mv
variable {m : Mv K A P}
theorem neg_honest : (m.neg).c = m.c := rfl
theorem neg_sts_fun : onSts m.neg.leaf ∘ onSts m.leaf = (id : Stmts P A → Stmts P A) := funext fun D => by
  simp only [Function.comp_apply, onSts_comp, neg_leaf_fun, onSts_id, id]
theorem neg_pay (ex : Bool) (s : Sid P A) (a b : ℕ) (y : Pay P A) : m.neg.pay ex s a b (m.pay ex s a b y) = y := by
  cases y <;> simp only [pay, onHd_comp, onStmt_comp, onSts_comp, onEntry_comp, onDigest_comp, onProof_comp, neg_leaf_fun,
    onHd_id, onStmt_id, onSts_id, onEntry_id, onDigest_id, onProof_id, onPay_comp, onPay_id, onPay, onHd_b, neg_key,
    neg_k0, List.map_map, neg_whole_fun, neg_whole, List.map_id] <;> (try rfl)
theorem neg_pub (y : Pub P A) : m.neg.pub (m.pub y) = y := by
  cases y; simp [pub, neg_sts_fun]
theorem neg_fact (q : P) (y : Fact P A) : m.neg.fact q (m.fact q y) = y := by
  cases y <;> simp only [fact, onHd_comp, onStmt_comp, onSts_comp, onEntry_comp, onDigest_comp, onProof_comp,
    onSigned_comp, neg_leaf_fun, onHd_id, onStmt_id, onSts_id, onEntry_id, onDigest_id, onProof_id, onSigned_id, onHd_b,
    neg_key, neg_k0, neg_keys, neg_pay, neg_pub, List.map_map, List.map_id, neg_honest, neg_sts_fun] <;> (try rfl)
theorem fact_injective (q : P) : Injective (m.fact q) := LeftInverse.injective (neg_fact q)
theorem pay_name (ex : Bool) (s : Sid P A) (a b : ℕ) (y : Pay P A) : (m.pay ex s a b y).name = y.name := by
  cases y with
  | echo e => cases e <;> rfl
  | _ => rfl
variable (x : Proc P A)
theorem findSome_proc {β : Type} (f f' : Fact P A → Option β) (t : β → β)
    (h : ∀ y, f' (m.fact x.party y) = (f y).map t) :
    (m.proc x).mem.findSome? f' = (x.mem.findSome? f).map t := by
  simp only [proc, List.findSome?_map, List.map_findSome?, comp_def, h]
theorem findSome_same {β : Type} (f : Fact P A → Option β) (h : ∀ y, f (m.fact x.party y) = f y) :
    (m.proc x).mem.findSome? f = x.mem.findSome? f := by
  simp only [proc, List.findSome?_map, comp_def, h]
theorem any_proc (f f' : Fact P A → Bool) (h : ∀ y, f' (m.fact x.party y) = f y) : (m.proc x).mem.any f' = x.mem.any f := by
  simp only [proc, List.any_map, comp_def, h]
end Mv
variable {m : Mv K A P} (x : Proc P A)
theorem lg_proc (s : Sid P A) : (m.proc x).lg s = (x.lg s).map (onEntry m.leaf) := rfl
theorem has_fact (y : Fact P A) : (m.proc x).has (m.fact x.party y) = x.has y := by
  simp only [Proc.has, proc, List.mem_map_of_injective (fact_injective x.party)]
theorem frames_proc (s : Sid P A) (h : ℕ) :
    (m.proc x).frames s h = (x.frames s h).map (m.pay (m.c.honest s h) s h (position x.party s)) := by
  simp only [Proc.frames, proc, List.filterMap_map, List.map_filterMap]
  congr 1
  funext y
  cases y with
  | got s' h' p =>
    simp only [comp_def, fact]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rfl
    · rfl
  | _ => rfl
theorem frame_proc (s : Sid P A) (h : ℕ) (nm : Name) :
    (m.proc x).frame s h nm = (x.frame s h nm).map (m.pay (m.c.honest s h) s h (position x.party s)) := by
  simp only [Proc.frame, frames_proc, List.find?_map, comp_def, pay_name]
theorem firstHd_proc (s : Sid P A) (b i : ℕ) : (m.proc x).firstHd s b i = (x.firstHd s b i).map (onHd m.leaf) :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [fact, apply_ite (Option.map _)] <;> (try split_ifs) <;> (try simp_all) <;> exact if_neg (by tauto)
theorem goodOn_proc (s : Sid P A) (i : ℕ) (H : Header P A) : (m.proc x).goodOn s i (onHd m.leaf H) =
    (x.goodOn s i H).map fun g => (m.key s H.b i (position x.party s) g.1, g.2) :=
  findSome_proc x _ _ _ fun y => by
    cases y <;> simp only [fact, Option.map_none, (onHd_injective leaf_injective).eq_iff]
    split_ifs with e
    · obtain ⟨rfl, rfl, rfl⟩ := e
      rfl
    · rfl
theorem keyedOn_proc (s : Sid P A) (i : ℕ) (H : Header P A) : (m.proc x).keyedOn s i (onHd m.leaf H) =
    (x.keyedOn s i H).map (m.k0 s H.b i (position x.party s)) :=
  findSome_proc x _ _ _ fun y => by
    cases y <;> simp only [fact, Option.map_none, (onHd_injective leaf_injective).eq_iff]
    split_ifs with e
    · obtain ⟨rfl, rfl, rfl⟩ := e
      rfl
    · rfl
theorem ptsOn_proc (s : Sid P A) (i : ℕ) (H : Header P A) : (m.proc x).ptsOn s i (onHd m.leaf H) = x.ptsOn s i H := by
  rw [← Option.map_id' (x := x.ptsOn s i H)]
  exact findSome_proc x _ _ _ fun y => by cases y <;> simp [fact, (onHd_injective leaf_injective).eq_iff]
theorem dealtAt_proc (s : Sid P A) (b : ℕ) : (m.proc x).dealtAt s b =
    (x.dealtAt s b).map fun z => (m.keys s b (position x.party s) z.1, onHd m.leaf z.2) :=
  findSome_proc x _ _ _ fun y => by
    cases y <;> simp only [fact, Option.map_none, onHd_b]
    split_ifs with e <;> (try simp_all) <;> exact if_neg (by tauto)
theorem dealtHd_proc (s : Sid P A) (b : ℕ) : (m.proc x).dealtHd s b = (x.dealtHd s b).map (onHd m.leaf) := by
  simp only [Proc.dealtHd, dealtAt_proc, Option.map_map]
  rfl
theorem dealtKeys_proc (s : Sid P A) (b : ℕ) :
    (m.proc x).dealtKeys s b = (x.dealtKeys s b).map (m.keys s b (position x.party s)) := by
  simp only [Proc.dealtKeys, dealtAt_proc, Option.map_map]
  rfl
theorem lastSaid_proc (s : Sid P A) (b : ℕ) : (m.proc x).lastSaid s b = (x.lastSaid s b).map (onStmt m.leaf) :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [fact, apply_ite (Option.map _)] <;> (try split_ifs) <;> (try simp_all) <;> exact if_neg (by tauto)
theorem heldDec_proc (s : Sid P A) (k : Dec) : (m.proc x).heldDec s k = (x.heldDec s k).map (onEntry m.leaf) :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [fact, apply_ite (Option.map _), dec_onEntry] <;> (try split_ifs) <;> (try simp_all) <;> exact if_neg (by tauto)
theorem openedAt_proc (s : Sid P A) (st : Step) : (m.proc x).openedAt s st = x.openedAt s st :=
  findSome_same x _ fun y => by cases y <;> rfl
theorem usedStep_proc (s : Sid P A) (st : Step) (run : ℕ) : (m.proc x).usedStep s st run = x.usedStep s st run :=
  any_proc x _ _ fun y => by cases y <;> rfl
theorem heldDigest_proc (s : Sid P A) (st : Step) :
    (m.proc x).heldDigest s st = (x.heldDigest s st).map (onDigest m.leaf) :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [fact, apply_ite (Option.map _)] <;> (try split_ifs) <;> (try simp_all) <;> exact if_neg (by tauto)
theorem echoedDigest_proc (s : Sid P A) (st : Step) :
    (m.proc x).echoedDigest s st = (x.echoedDigest s st).map (onDigest m.leaf) :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [fact, apply_ite (Option.map _)] <;> (try split_ifs) <;> (try simp_all) <;> exact if_neg (by tauto)
theorem heldProof_proc (s : Sid P A) (st : Step) (run j : ℕ) :
    (m.proc x).heldProof s st run j = (x.heldProof s st run j).map (onProof m.leaf) :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [fact, apply_ite (Option.map _)] <;> (try split_ifs) <;> (try simp_all) <;> exact if_neg (by tauto)
theorem endsAt_proc (s : Sid P A) (st : Step) (run j : ℕ) : (m.proc x).endsAt s st run j = x.endsAt s st run j :=
  findSome_same x _ fun y => by cases y <;> rfl
theorem givenBy_proc (q : P) (s : Sid P A) : (m.proc x).givenBy q s = x.givenBy q s :=
  findSome_same x _ fun y => by cases y <;> rfl
theorem decodedAt_proc (s : Sid P A) : (m.proc x).decodedAt s = x.decodedAt s :=
  findSome_same x _ fun y => by cases y <;> rfl
theorem has_ok (y : Task P A) : (m.proc x).has (.ok y) = x.has (.ok y) := has_fact x (.ok y)
theorem approvesTask_proc (s : Sid P A) : (m.proc x).approvesTask s = x.approvesTask s := by
  simp only [Proc.approvesTask, has_ok]
theorem startedOn_proc (s : Sid P A) (st : Step) (run : ℕ) :
    (m.proc x).startedOn s st run = (x.startedOn s st run).map m.pub :=
  findSome_proc x _ _ _ fun y => by cases y <;> simp [fact, apply_ite (Option.map _)] <;> (try split_ifs) <;> (try simp_all) <;> exact if_neg (by tauto)
theorem provedIn_proc (s : Sid P A) (st : Step) (run : ℕ) : (m.proc x).provedIn s st run = x.provedIn s st run :=
  any_proc x _ _ fun y => by cases y <;> rfl
theorem vecOf_proc (s : Sid P A) (h : ℕ) (nm : Name) : (m.proc x).vecOf s h nm = x.vecOf s h nm := by
  simp only [Proc.vecOf, frame_proc, Option.bind_map]
  congr 1
  funext y
  cases y <;> rfl
theorem firstProof_proc (s : Sid P A) (st : Step) (run j : ℕ) :
    (m.proc x).firstProof s st run j = (x.firstProof s st run j).map (onProof m.leaf) := by
  simp only [Proc.firstProof, frame_proc, Option.bind_map, Option.map_bind]
  congr 1
  funext y
  cases y <;> rfl
theorem echoesPart_proc (s : Sid P A) (st : Step) (run j h : ℕ) (pf : Proof P A) :
    (m.proc x).echoesPart s st run j h (onProof m.leaf pf) = x.echoesPart s st run j h pf := by
  simp only [Proc.echoesPart, frame_proc, Option.any_map]
  congr 1
  funext y
  cases y <;> rfl
theorem madeTo_proc (s : Sid P A) (j l : ℕ) (nm : Name) : (m.proc x).madeTo s j l nm = x.madeTo s j l nm := by
  simp only [Proc.madeTo, frame_proc, Option.isSome_map]
  congr 1
  exact any_proc x _ _ fun y => by cases y <;> simp [fact, pay_name]
theorem dropWhile_map_of {α β : Type} (f : α → β) (p : β → Bool) (p' : α → Bool) (h : ∀ a, p (f a) = p' a) (l : List α) :
    (l.map f).dropWhile p = (l.dropWhile p').map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.dropWhile_cons, h]
    split <;> simp_all
theorem bans_map (l : List (Fact P A)) (q : P) (y : Proc P A) :
    ({ y with mem := l.map (m.fact x.party) } : Proc P A).bans q = ({ y with mem := l } : Proc P A).bans q := by
  simp only [Proc.bans, List.any_map]
  congr 1
  funext z
  cases z <;> rfl
theorem saysGood_proc (s : Sid P A) (i : ℕ) (H : Header P A) :
    (m.proc x).saysGood s i (onHd m.leaf H) = x.saysGood s i H := by
  simp only [Proc.saysGood, goodOn_proc, Option.isSome_map]
  congr 2
  rw [show (m.proc x).mem = x.mem.map (m.fact x.party) from rfl, dropWhile_map_of (m.fact x.party) _
    (fun y => match y with | .good s' i' H' .. => !decide (s' = s ∧ i' = i ∧ H' = H) | _ => true)
    (fun y => by cases y <;> simp [fact, (onHd_injective leaf_injective).eq_iff])]
  congr 1
  funext q
  exact bans_map x _ q _
variable {c' : Ctx K A P}
theorem current_proc (_R : Rel m c') (s : Sid P A) : c'.current (m.proc x) s = m.c.current x s := by
  simp only [Ctx.current, lg_proc, isOpen_map leaf_injective]
theorem joinedAt_proc' (s : Sid P A) : (m.proc x).joinedAt s = x.joinedAt s :=
  findSome_same x _ fun y => by cases y <;> rfl
theorem live_proc (R : Rel m c') (s : Sid P A) : c'.live (m.proc x) s = m.c.live x s := by
  simp only [Ctx.live, current_proc x R, joinedAt_proc']
end Gyre.Async.Rename
