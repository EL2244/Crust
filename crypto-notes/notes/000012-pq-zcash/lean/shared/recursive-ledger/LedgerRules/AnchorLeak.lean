import LedgerRules.AnchorRounding
import LedgerRules.ReductionClassTest
/-! Anchors that are a function of what L0 shows add nothing to L0. -/
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.AllowedLeakage LedgerRules.Priv
variable {α β : Type} (f : Doc Unit → Nat)
mutual
/-- the numbers of a document outside sets; of a set, the greatest f of its members -/
def sp : Doc α → Doc Unit | .w _ => .w () | .n k => .n k | .nil => .nil | .cons a b => .cons (sp a) (sp b) | .set d => .n (top d)
def top : Doc α → Nat | .cons a b => max (f (sp a)) (top b) | _ => 0
end
variable {f}
theorem top_eq : ∀ d : Doc α, top f d = ((elems d).map fun a => f (sp f a)).foldr max 0
  | .cons a b => by rw [top, top_eq b]; rfl
  | .w _ | .n _ | .nil | .set _ => by simp [top, elems]
theorem top_perm {l m : List Nat} (p : l.Perm m) : l.foldr max 0 = m.foldr max 0 := by
  induction p with
  | nil => rfl | cons _ _ i => simp only [List.foldr_cons, i] | swap => simp only [List.foldr_cons]; omega | trans _ _ i j => exact i.trans j
theorem DM.sp {R : α → β → Prop} {d d'} (h : DM R d d') : sp f d = sp f d' ∧ top f d = top f d' := by
  induction h with
  | cons _ _ p q => simp only [TallyMatch.sp, top, p.1, q.1, q.2, and_self]
  | set a _ c p =>
    have := p.2; rw [top_eq, top_eq, elems_list, elems_list] at this
    simp only [TallyMatch.sp, top, and_true]; rw [top_eq, top_eq, top_perm (a.map _), this, top_perm (c.map _)]
  | _ => simp only [TallyMatch.sp, top, and_self]
/-- equal but for numbers outside sets -/
inductive NE : Doc α → Doc α → Prop
  | n (j k) : NE (.n j) (.n k) | rf (d) : NE d d | cons {a a' b b'} : NE a a' → NE b b' → NE (.cons a b) (.cons a' b')
theorem NE.symm {a b : Doc α} (h : NE a b) : NE b a := by induction h with | n => exact .n .. | rf => exact .rf _ | cons _ _ p q => exact .cons p q
theorem NE.inv {d a b : Doc α} (h : NE d (.cons a b)) : ∃ x y, d = .cons x y ∧ NE x a ∧ NE y b := by
  cases h with | rf => exact ⟨_, _, rfl, .rf _, .rf _⟩ | cons p q => exact ⟨_, _, rfl, p, q⟩
theorem NE.trans {a b : Doc α} (h : NE a b) : ∀ {c}, NE b c → NE a c := by
  induction h with
  | n => intro c k; cases k <;> exact .n ..
  | rf => exact id
  | cons _ _ p q => intro c k; obtain ⟨_, _, rfl, x, y⟩ := k.symm.inv; exact .cons (p x.symm) (q y.symm)
theorem NE.words {a b : Doc α} (h : NE a b) : a.words = b.words := by induction h <;> simp only [Doc.words, *]
theorem NE.rename {g} {a b : D} (h : NE a b) : ∀ k, NE (rename g a k).1 (rename g b k).1 ∧ (rename g a k).2 = (rename g b k).2 := by
  induction h with
  | n => exact fun _ => ⟨.n .., rfl⟩ | rf => exact fun _ => ⟨.rf _, rfl⟩
  | cons _ _ p q => intro k; simp only [AllowedLeakage.rename, (p k).2]; exact ⟨.cons (p k).1 (q _).1, (q _).2⟩
theorem DM.fix {R : α → β → Prop} {d d'} (h : DM R d d') : ∀ {a b}, NE a d → NE b d' → TallyMatch.sp f a = TallyMatch.sp f b → DM R a b := by
  induction h with
  | cons _ _ p q => intro a b x y e; obtain ⟨_, _, rfl, x, x'⟩ := x.inv; obtain ⟨_, _, rfl, y, y'⟩ := y.inv
                    simp only [TallyMatch.sp, Doc.cons.injEq] at e; exact .cons (p x y e.1) (q x' y' e.2)
  | n => intro a b x y e; cases x <;> cases y <;> simp only [TallyMatch.sp, Doc.n.injEq] at e <;> exact dm_n.2 (by first | exact e | rfl)
  | w r => intro a b x y _; cases x; cases y; exact .w r
  | nil => intro a b x y _; cases x; cases y; exact .nil
  | set p r q => intro a b x y _; cases x; cases y; exact .set p r q
/-- anchors struck -/
def er : LEv → LEv
  | .send t s => .send t { s with anchor := 0 } | .block a b c ss => .block a b c (ss.map ({ · with anchor := 0 }))
  | .job t g _ => .job t g 0 | .both x y => .both (er x) (er y) | x => x
variable {C : List LedgerRules.Role}
theorem ne_list {γ} {g k : γ → Doc α} (h : ∀ x, NE (g x) (k x)) : ∀ l : List γ, NE (.list (l.map g)) (.list (l.map k)) | [] => .rf _ | x :: l => .cons (h x) (ne_list h l)
theorem ne_stamp {on b} (s : Stamp) : NE (stamp on b { s with anchor := 0 }) (stamp on b s) := by
  unfold stamp; dsimp only; (repeat' split) <;> exact .cons (.rf _) (.cons (.n ..) (.rf _))
theorem ne_ev : ∀ x, NE (ev onCoreOrd C (er x)) (ev onCoreOrd C x) ∧ seen C (er x) = seen C x := by
  intro x; induction x with
  | both _ _ i j => exact ⟨.cons i.1 j.1, i.2⟩
  | send => exact ⟨.cons (.rf _) (.cons (.rf _) (.cons (ne_stamp _) (.rf _))), rfl⟩
  | block => exact ⟨.cons (.rf _) (.cons (.rf _) (.cons (by erw [List.map_map]; exact ne_list ne_stamp _) (.rf _))), rfl⟩
  | job => exact ⟨.cons (.rf _) (.cons (.rf _) (.cons (.rf _) (.cons (.n ..) (.rf _)))), rfl⟩
  | _ => exact ⟨.rf _, rfl⟩
theorem flat_er {γ} {g : LEv → List γ} (h : ∀ x, (∀ a b, x ≠ .both a b) → g (er x) = g x) : ∀ x, (flat (er x)).flatMap g = (flat x).flatMap g := by
  intro x; induction x with
  | both _ _ i j => simp only [er, flat, List.flatMap_append, i, j]
  | _ => exact congrArg (· ++ []) (h _ nofun)
theorem ne_all (T : List LEv) : NE (all onCoreOrd C (T.map er)) (all onCoreOrd C T) := by
  have fm : ∀ x, forms (er x) = forms x := fun x => by cases x <;> simp [er, forms, List.flatMap_map]
  have fl : ∀ {γ} {g : LEv → List γ}, (∀ x, (∀ a b, x ≠ .both a b) → g (er x) = g x) → ∀ T : List LEv, ((T.map er).flatMap flat).flatMap g = (T.flatMap flat).flatMap g := fun h T => by
    simp only [List.flatMap_assoc, List.flatMap_map, flat_er h]
  have pl : ∀ x, (∀ a b, x ≠ .both a b) → plans (er x) = plans x := fun x n => by cases x <;> first | rfl | exact congrArg (List.map _) (fm _)
  have e : ∀ (T : List LEv) l m, All2 NE l m → All2 NE ((T.map er).foldl (stepE onCoreOrd C) l) (T.foldl (stepE onCoreOrd C) m) := fun T => by
    induction T with
    | nil => exact fun _ _ => id
    | cons x _ i =>
      refine fun l m h => i _ _ (MoveVerdicts.app h (.cons ?_ .nil))
      have w : l.flatMap Doc.words = m.flatMap Doc.words := by induction h with | nil => rfl | cons a _ j => rw [List.flatMap_cons, List.flatMap_cons, a.words, j]
      rw [(ne_ev x).2, w]; split; exact .rf _
      cases x with
      | both a => cases a <;> first | exact (ne_ev _).1 | exact .cons (ne_ev _).1 (.rf _)
      | oracle => exact .rf _
      | _ => exact (ne_ev _).1
  have b : NE (body onCoreOrd C (T.map er)) (body onCoreOrd C T) := by
    have := e T [] [] .nil; unfold body es; generalize List.foldl _ _ _ = l at this; generalize List.foldl _ _ _ = m at this
    induction this with | nil => exact .rf _ | cons a _ j => exact .cons a j
  refine .cons b ?_
  rw [kno, kno, vis, vis, b.words, notes, notes, fees, fees, paks, paks, fl pl, fl fun x n => ?_, List.filter_map, fl fun x n => ?_,
    show seen C ∘ er = seen C from funext fun x => (ne_ev x).2]; exact .rf _
  · cases x <;> rfl
  · unfold notesOf; rw [fm, pl x n]; cases x <;> rfl
def strip (t : AllowedLeakage.Tab) : AllowedLeakage.Tab := { t with out := t.out.map er, hit := false, wrote := [] }
theorem told_er {t u : AllowedLeakage.Tab} (h : t.out.map er = u.out.map er) : t.clsOut = u.clsOut := by
  have k : ∀ f : LEv → Bool, (∀ x, f (er x) = f x) → t.told f = u.told f := fun f e => by
    have : ∀ l : List LEv, (l.flatMap flat).any (fun x => x.to != [] && f x) = (((l.map er).flatMap flat).flatMap fun x => [x.to != [] && f x]).any id := fun l => by
      rw [List.flatMap_assoc, List.flatMap_map, funext (flat_er fun x n => by rw [e]; cases x <;> first | rfl | exact absurd rfl (n _ _)), ← List.flatMap_assoc]; simp
    rw [Tab.told, Tab.told, this, this, h]
  exact funext fun n => k _ fun x => by cases x <;> rfl
theorem strip_step {t u : AllowedLeakage.Tab} (h : strip t = strip u) (e) : strip (lowerEv onAnchor t e) = strip (lowerEv onCoreOrd u e) := by
  have tp := told_er (congrArg Tab.out h)
  obtain ⟨d, pl, pk, as, ns, gt, ib, cr, bd, wr, ht, no, o⟩ := t; obtain ⟨_, _, _, _, _, _, _, _, _, wr', ht', _, o'⟩ := u
  simp only [strip, Tab.mk.injEq, true_and] at h; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ho⟩ := h
  have t1 : Tab.old ⟨d, pl, pk, as, ns, gt, ib, cr, bd, wr, ht, no, o⟩ = Tab.old ⟨d, pl, pk, as, ns, gt, ib, cr, bd, wr', ht', no, o'⟩ := by unfold Tab.old; rw [tp]; rfl
  have t2 : Tab.ext ⟨d, pl, pk, as, ns, gt, ib, cr, bd, wr, ht, no, o⟩ = Tab.ext ⟨d, pl, pk, as, ns, gt, ib, cr, bd, wr', ht', no, o'⟩ := by unfold Tab.ext; rw [tp, t1]; rfl
  have an : ∀ (a b : AllowedLeakage.Tab) k, ({ a.anc onAnchor k with anchor := 0 } : Stamp) = { b.anc onCoreOrd k with anchor := 0 } := fun a b k => by unfold Tab.anc; split <;> rfl
  have hl : o.length = o'.length := by simpa using congrArg List.length ho
  have k : ∀ {a b : AllowedLeakage.Tab}, { a with out := [], hit := false, wrote := [] } = { b with out := [], hit := false, wrote := [] } → a.out.tail = o → b.out.tail = o' →
      a.out.head?.map er = b.out.head?.map er → strip a = strip b := fun {a b} p q r s => by
    have : a.out.map er = b.out.map er := by
      rw [← q, ← r] at ho; generalize a.out = x at ho s; generalize b.out = y at ho s
      cases x <;> cases y <;> first | rfl | (cases s; done) | exact List.cons_eq_cons.2 ⟨Option.some.inj s, ho⟩
    rw [strip, strip, this]; exact congrArg (fun z : AllowedLeakage.Tab => { z with out := b.out.map er }) p
  have k2 : ∀ {a b : AllowedLeakage.Tab} {x y} (n), er x = er y → x.to = y.to → (a.emit? onAnchor x n).out.head?.map er = (b.emit? onCoreOrd y n).out.head?.map er :=
    fun n p r => congrArg some (by cases n; exact p; exact congrArg LEv.no r)
  cases e with
  | plan | offer => simp only [lowerEv, hl]; exact k rfl rfl rfl rfl
  | reveal x => cases x <;> exact k rfl rfl rfl rfl
  | absorb _ _ _ hon => cases hon <;> exact k rfl rfl rfl rfl
  | job => refine k rfl rfl rfl ?_; simp only [lowerEv]; exact k2 _ rfl rfl
  | send => refine k rfl rfl rfl ?_; simp only [lowerEv]; exact k2 _ (congrArg (LEv.both · _) (congrArg (LEv.send _) (an ..))) rfl
  | deliver => simp only [lowerEv, t2]; exact k rfl rfl rfl rfl
  | block _ _ _ _ _ hon ok =>
    simp only [lowerEv, t1, t2]
    cases hon <;> cases ok <;> refine k rfl rfl rfl ?_ <;> first | rfl | skip
    all_goals (simp only [ite_true]; refine k2 _ ?_ rfl; simp only [er, List.map_map, Function.comp_def]; exact congrArg (LEv.both · _) (congrArg (LEv.block _ _ _) (List.map_congr_left fun _ _ => an ..)))
  | credit =>
    simp only [lowerEv]; generalize hn : why _ = n; erw [hn]
    show strip (Tab.emit (Tab.mark (ite (?c = true) _ _) _ _) _) = strip (Tab.emit (Tab.mark (ite (?c = true) _ _) _ _) _)
    by_cases c : ?c = true
    · rw [if_pos c, if_pos c]; exact k rfl rfl rfl rfl
    · rw [if_neg c, if_neg c]; exact k rfl rfl rfl rfl
  | _ => exact k rfl rfl rfl rfl
theorem ne_leak (d x) : NE (leakNm onAnchor C x d) (leakNm onCoreOrd C x d) := by
  have s : ∀ (l : List Ev) t u, strip t = strip u → strip (l.foldl (lowerEv onAnchor) t) = strip (l.foldl (lowerEv onCoreOrd) u) := fun l => by
    induction l with | nil => exact fun _ _ => id | cons e _ i => exact fun _ _ h => i _ _ (strip_step h e)
  have n : ∀ (l : List Ev) (t : AllowedLeakage.Tab), (∀ x ∈ t.out, nk x) → ∀ x ∈ (l.foldl (lowerEv onCoreOrd) t).out, nk x := fun l => by
    induction l with | nil => exact fun _ => id | cons e _ i => exact fun t p => i _ (nk_step p e)
  have ne : ∀ x, nk (er x) ↔ nk x := fun x => by induction x with | both _ _ i j => exact and_congr i j | _ => rfl
  have o : (x.foldl (lowerEv onAnchor) { d }).out.map er = (x.foldl (lowerEv onCoreOrd) { d }).out.map er := congrArg Tab.out (s x _ _ rfl)
  have z : ∀ on, (lower on x d).map er = ((((x.foldl (lowerEv on) { d }).out.map er).reverse).zip x).map fun y => .both y.1 (.own (kind y.2)) := fun on => by
    rw [lower, ← List.map_reverse, List.zip_map_left, List.map_map, List.map_map]; rfl
  have e : (lower onAnchor x d).map er = (lower onCoreOrd x d).map er := by rw [z, z, o]
  have a := (ne_all (C := .chain :: C) _).symm.trans (e ▸ ne_all (lower onCoreOrd x d))
  rw [leakNm, leakNm, AllowedLeakage.leakN_eq, leakN_eq _ _ std_0, leakN_eq _ _ std_0, a.words]; exact (a.rename 0).1
  refine List.forall_mem_map.2 fun y m => ⟨(ne _).1 ?_, trivial⟩
  obtain ⟨u, v, w⟩ := List.mem_map.1 (o ▸ List.mem_map_of_mem (List.mem_reverse.1 (List.of_mem_zip m).1) :)
  exact w ▸ (ne u).2 (n x { d } (fun _ q => nomatch q) u v)
/-- the blocks of all anchors shown to C are the function F of the numbers that L0 shows -/
def ruled (f : Doc Unit → Nat) (F : Doc Unit → Doc Unit) (d : Decl) (C : List LedgerRules.Role) (x : List Ev) : Bool := sp f (leakNm onAnchor C x d) == F (sp f (leakNm onCoreOrd C x d))
theorem dm_ruled {F d x y Q} (a : ruled f F d C x = true) (b : ruled f F d C y = true) (h : DM Q (leakNm onCoreOrd C x d) (leakNm onCoreOrd C y d)) :
    DM Q (leakNm onAnchor C x d) (leakNm onAnchor C y d) :=
  h.fix (ne_leak d x) (ne_leak d y) (by rw [beq_iff_eq.1 a, beq_iff_eq.1 b, h.sp.1])
theorem hk_of_DA {g dc st x y} (D : DOk g) (a : corS g dc st x = true) (b : corS g dc st y = true) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit) (n : plainS g dc st x = true) (n' : plainS g dc st y = true) {Q} (B : Bij Q)
    (h : DM Q (leakNm onA C (st x) dc) (leakNm onA C (st y) dc)) : HK g C x y := by
  simp only [plainS, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at n n'
  have z : ∀ {x}, (∀ z ∈ zs (CoreLeakView.run g x), pubE z.1 = false ∨ (askOf z.2).isNone = true) →
      (zs (CoreLeakView.run g x)).map (fun z => askOf (exS (.chain :: C) z)) = List.replicate x.length none := fun {x} n => by
    refine List.eq_replicate_iff.2 ⟨?_, fun _ m => ?_⟩
    · have := run_h g x.reverse; have := run_len g x.reverse; simp_all [zs]
    · obtain ⟨z, u, rfl⟩ := List.mem_map.1 m; have := n z u; unfold exS; split
      · simpa [seen_pub ‹_›] using this
      · rfl
  exact hk_of_0 D (cor_ex a _).1 (cor_ex b _).1 hb B h (.inr fun u m v => ((List.mem_append.1 m).elim (n.2 u) (n'.2 u)).resolve_left (by simp [seen_pub v]))
    (cor_ex a _).2 (cor_ex b _).2 (by rw [z n.1, z n'.1, show x.length = y.length by simpa using congrArg List.length hb])
theorem hk_ruled {g F dc x y} (D : DOk g) (a : corBase g dc x = true) (b : corBase g dc y = true) (hb : x.map DeliverySim.PostAnswers.hbit = y.map DeliverySim.PostAnswers.hbit)
    (n : plain0 g dc x = true) (n' : plain0 g dc y = true) (r : ruled f F dc C x = true) (r' : ruled f F dc C y = true)
    (h : LeakEq (leakBaseD dc C x) (leakBaseD dc C y)) : HK g C x y :=
  let ⟨_, B, h⟩ := dm_number h; hk_of_DA D a b hb n n' B (dm_ruled r r' h)
/-! The rule of the recursive design; b = till - T, till of the stamp's first form; xi: the index of an anchor by height. A stamp in a block: the block at height
    phi = G floor(h / G) below its parent of height h, or, if the index has turned since b, the last height on the H-grid with b's index.
    A stamp sent: on the highest branch so far (the first of equals) the block at height b, or, if the anchor that L0 shows is above b, the next on the G-grid. -/
def val : Doc Unit → Nat | .n k => k.toNat | _ => 0
def at' (d : Doc Unit) (p : List Nat) : Doc Unit := p.foldl (fun d i => (elems d).getD i .nil) d
def setAnc (a : Nat) : Doc Unit → Doc Unit | .cons t (.cons _ r) => .cons t (.cons (.n a) r) | d => d
variable (G H T : Nat) (xi : Nat → Nat)
def ruleE (ps : List (List Nat)) : Doc Unit → List (List Nat) × Doc Unit   -- ps: paths from the first block, by block number
  | .cons (.cons (.cons (.n 41) (.cons p (.cons ss r))) m) k => let q := ps.getD (val p) []; let phi := (q.length - 1) / G * G
    let h s := let b := val (at' s [3, 3, 1]) - T; if xi phi = xi b then phi else ((List.range phi).filter fun j => j % H = 0 && xi j = xi b).foldl max 0
    (ps ++ [q ++ [ps.length]], .cons (.cons (.cons (.n 41) (.cons p (.cons (.list ((elems ss).map fun s => setAnc (q.getD (h s) 0) s)) r))) m) k)
  | .cons (.cons (.cons (.n 40) (.cons c (.cons s r))) m) k => let q := ps.foldl (fun a b => if a.length < b.length then b else a) []
    let b := val (at' s [3, 3, 1]) - T; let u := (ps.getD (val (at' s [1])) []).length - 1
    (ps, .cons (.cons (.cons (.n 40) (.cons c (.cons (setAnc (q.getD (if u ≤ b then b else (u + G - 1) / G * G) 0) s) r))) m) k)
  | d => (ps, d)
def rule : Doc Unit → Doc Unit
  | .cons es k => .cons (.list ((elems es).foldl (fun (a : _ × List _) e => let y := ruleE G H T xi a.1 e; (y.1, a.2 ++ [y.2])) ([[0]], [])).2) k
  | d => d
end LedgerRules.Priv.TallyMatch
