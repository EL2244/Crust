import LedgerRules.CorrespondenceStep
/-! Which runs pass corBase: packs, blocks, the other moves. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {g : CoreLeakView.Dial} {op : Bool} {t : AllowedLeakage.Tab} {s : CoreLeakView.S} (h : InvRun t s)
include h
theorem nx_agg {v x tip o' args ok} (d : dE g op t s (.agg v x tip o' args ok) = true) (l : SLe s (CoreLeakView.lowerEv g s (.agg v x tip o' args ok))) :
    Nx g op t s 8 (lowerEv onA t (.agg v x tip o' args ok)) (CoreLeakView.lowerEv g s (.agg v x tip o' args ok)) := by
  have K := h.k.2.2
  have pu : (args.map fun v => (t.pack v).1).all (·.own.isEmpty) = true := by simp [(K _).2.1]
  simp only [dE] at d; rw [Bool.or_eq_true] at d; simp only [Bool.and_eq_true, decide_eq_true_eq] at d; obtain ⟨a, b⟩ | ⟨⟨a, b⟩, o⟩ := d
  · simp only [lowerEv, CoreLeakView.lowerEv, CoreLeakView.put, Tab.mark, Tab.emit, List.head?_cons, Option.map_some, Option.some.injEq, beq_eq_false_iff_ne, ne_eq] at a b
    refine nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl (h.p.frame rfl rfl rfl (Nat.le_succ _)) (h.k.add l rfl rfl rfl rfl ⟨iff_of_false a b, ?_, ?_, fun n => absurd n a⟩)
      h.b (rl_plain (fun _ _ => rfl) nofun rfl (by simp [flat])) <;> clear a b l <;>
      rcases o' with d | _ | _ <;> rcases args with _ | ⟨u, _ | ⟨w, _ | ⟨y, r⟩⟩⟩ <;> first | rfl | simp [(K _).2.1, (K _).2.2.1]
  obtain ⟨d, u, rfl, rfl⟩ | ⟨u, r, rfl, rfl⟩ | ⟨u, w, rfl, rfl⟩ : (∃ d u, o' = .lift d ∧ args = [u]) ∨ (∃ u r, o' = .merge ∧ args = u :: r) ∨ ∃ u w, o' = .cut ∧ args = [u, w] := by
    rcases o' with d | _ | _ <;> rcases args with _ | ⟨u, _ | ⟨w, _ | ⟨y, r⟩⟩⟩ <;>
      first | exact .inl ⟨_, _, rfl, rfl⟩ | exact .inr (.inl ⟨_, _, rfl, rfl⟩) | exact .inr (.inr ⟨_, _, rfl, rfl⟩) | skip
    all_goals simp only [lowerEv, Tab.mark, Tab.emit, List.head?_cons, Option.map_some, Option.some.injEq, pu, if_true] at a; exact ((DeliverySim.why_zero.1 a).1 _ (.head _)).elim (fun h => Bool.noConfusion h) nofun
  all_goals
    simp only [List.map_cons, List.map_nil] at pu
    simp only [lowerEv, CoreLeakView.lowerEv, CoreLeakView.put, Tab.mark, Tab.emit, List.head?_cons, Option.map_some, Option.some.injEq, beq_iff_eq, List.map_cons, List.map_nil, pu, if_true] at a b l ⊢
    have z := DeliverySim.why_zero.1 a; simp only [List.forall_mem_cons] at z; rw [a, b]; rw [b] at l
    refine nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl (h.p.frame rfl rfl rfl (Nat.le_succ _)) (h.k.add l rfl rfl rfl rfl ?_) h.b (rl_plain (fun _ _ => rfl) nofun rfl (by simp [flat]))
  · obtain ⟨_, k2, k3, k⟩ := K u; obtain ⟨_, _, ⟨_, ne⟩, _, k8⟩ := k z.2.1
    simp only [KE, ents_eq h.k z.2.1, List.map_map, Function.comp_def, ← path_eq h.n, List.getD_eq_getElem?_getD, k2, k3, List.flatten_cons, List.flatten_nil, List.append_nil, true_and]
    refine fun _ => ⟨⟨by cases e : (t.pack u).1.forms; exact absurd e ne; rfl, ne⟩, ?_, k8⟩
    rw [path_eq h.n]; cases e : (s.t.node tip).path[d]? with
    | none => exact h.n.2.2.1
    | some a => unfold Tab.node at e; cases n : s.t.nodes[tip]? <;> rw [n] at e; cases e; exact h.n.2.1 _ (List.mem_of_getElem? n) a (List.mem_of_getElem? e)
  · obtain ⟨_, k2, k3, k⟩ := K u; obtain ⟨_, _, ⟨_, ne⟩, k7, k8⟩ := k z.2.1
    have fm : ∀ l : List Nat, (∀ v ∈ l, (t.pack v).2 = 0) → ((l.map (CoreLeakView.ents s)).flatten.map (·.1) = ((l.map fun v => (t.pack v).1).flatMap (·.forms)).map c0) ∧
        (l.map fun v => (t.pack v).1).flatMap (·.own) = [] ∧ (l.map fun v => (s.t.pack v).1.own).flatten = [] ∧ ∀ f ∈ (l.map fun v => (t.pack v).1).flatMap (·.forms), Fo0 s f := fun l n => by
      induction l with
      | nil => simp
      | cons a l ih => replace ih := ih fun v m => n v (.tail _ m)
                       simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.map_append, ih, ents_eq h.k (n a (.head _)), List.map_map, (K a).2.1, (K a).2.2.1, List.forall_mem_append]
                       exact ⟨rfl, rfl, rfl, ((K a).2.2.2 (n a (.head _))).2.2.2.2, ih.2.2.2⟩
    have f := fm (u :: r) (List.forall_mem_cons.2 ⟨z.2.1, fun v m => z.2.2 _ (List.mem_map_of_mem m)⟩)
    simp only [List.map_cons] at f o
    generalize el : List.flatten (CoreLeakView.ents s u :: _) = L at f o ⊢
    have hd : L.head?.map (·.2) = some (CoreLeakView.cls s (t.pack u).1.anchor) := by
      rw [← el, ents_eq h.k z.2.1]; cases e : (t.pack u).1.forms; exact absurd e ne; rfl
    have al : ∀ y ∈ L, y.2 = CoreLeakView.cls s (t.pack u).1.anchor := fun y m => by
      have := List.all_eq_true.1 o y m; cases L; cases m; simp at this hd; omega
    simp only [KE, List.find?_cons, k2, List.isEmpty_nil, Option.getD_some]
    refine ⟨trivial, f.2.1, f.2.2.1, fun _ => ⟨f.1, ?_, ⟨by cases L; cases hd; simpa using hd, by simp [ne]⟩, k7, f.2.2.2⟩⟩
    rw [List.map_congr_left al, List.map_const', List.map_const', ← List.length_map (f := c0), ← f.1, List.length_map]
  · obtain ⟨_, k2, k3, k⟩ := K u; obtain ⟨_, _, ⟨_, ne⟩, k7, k8⟩ := k z.2.1
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at o
    have e : (CoreLeakView.ents s u).filter (fun y => ![CoreLeakView.ents s w].flatten.any (CoreLeakView.same y.1 ·.1)) = ((t.pack u).1.forms.take 1 ++ (t.pack u).1.forms.tail.filter fun f =>
        !(t.pack w).1.forms.any (sameForm f)).map fun f => (c0 f, CoreLeakView.cls s (t.pack u).1.anchor) := by
      rw [ents_eq h.k z.2.1, ents_eq h.k z.2.2.1, List.filter_map, List.filter_congr (q := fun f => !(t.pack w).1.forms.any (sameForm f)) fun f m => by
        simp only [Function.comp, List.flatten_cons, List.flatten_nil, List.append_nil, List.any_map]; congr 1; rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        exact exists_congr fun y => and_congr_right fun n => show (sameForm f y && decide (f.e = y.e)) = true ↔ _ by simp [(o y n).2 f m]]
      cases q : (t.pack u).1.forms; rfl; rw [List.filter_cons_of_pos (by simpa [q] using fun y n => (o y n).1)]; rfl
    simp only [KE, e, List.map_map, Function.comp_def, k2, k3, (K w).2.1, (K w).2.2.1, true_and]
    refine ⟨rfl, rfl, fun _ => ⟨by cases q : (t.pack u).1.forms; exact absurd q ne; simp, k7, fun f m => k8 f ?_⟩⟩
    exact (List.mem_append.1 m).elim List.mem_of_mem_take fun m => List.mem_of_mem_tail (List.mem_filter.1 m).1
theorem owed_eq (l : List Form) : CoreLeakView.owed s (l.map c0) = t.owed l := by unfold CoreLeakView.owed Tab.owed; rw [made_c0, h.b.2.1]
theorem nx_block {b par e packs fs hon ok} (d : dE g op t s (.block b par e packs fs hon ok) = true) (l : SLe s (CoreLeakView.lowerEv g s (.block b par e packs fs hon ok))) :
    Nx g op t s 11 (lowerEv onA t (.block b par e packs fs hon ok)) (CoreLeakView.lowerEv g s (.block b par e packs fs hon ok)) := by
  have K := h.k.2.2
  have pu : (packs.map fun v => (t.pack v).1).all (·.own.isEmpty) = true := by simp [(K _).2.1]
  have pk : (packs.map fun v => (s.t.pack v).1).all (·.own.isEmpty) = true := by simp [(K _).2.2.1]
  have an : (packs.map fun v => (t.pack v).1).map (t.anc onA) = packs.map fun v => (t.pack v).1 := by rw [List.map_map]; exact List.map_congr_left fun v _ => anc_A h.k v
  simp only [dE, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at d; obtain ⟨⟨⟨⟨⟨a, c⟩, rfl⟩, rfl⟩, rfl⟩, nd⟩ | ⟨⟨⟨a, c⟩, rfl⟩, rfl⟩ := d
  rotate_left
  · simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?, if_true, Bool.not_false] at a c l ⊢
    generalize (if (true && _) = true then why [] (CoreLeakView.minable g s par _ :: _) else why _ _) = no at c l ⊢
    have n : no ≠ 0 := by rintro rfl; simp [CoreLeakView.put] at c
    simp only [Tab.mark, Tab.emit, List.head?_cons, Option.map_some, Option.some.injEq, ne_eq] at a ⊢; simp only [a, n, if_false] at l ⊢
    fr h l
  have z0 : ∀ v ∈ packs, (s.t.pack v).1.forms = (t.pack v).1.forms.map c0 := fun v m => by
    simp only [lowerEv, emit_A, pu, Bool.and_self, if_true, Tab.mark, Tab.emit, List.head?_cons, Option.map_some, Option.some.injEq] at a
    exact ((K v).2.2.2 ((DeliverySim.why_zero.1 a).2 _ (.tail _ (List.mem_map_of_mem (f := fun v => (t.pack v).2) m)))).1
  have fk : (packs.map fun v => (s.t.pack v).1).flatMap (·.forms) = ((packs.map fun v => (t.pack v).1).flatMap (·.forms)).map c0 := by
    simp only [List.flatMap_map, List.map_flatMap]; exact congrArg List.flatten (List.map_congr_left z0)
  have fn : (packs.map fun v => (s.t.pack v).1).map (·.forms.flatMap fun f => AllowedLeakage.Nm.fresh f.e :: tags f) = (packs.map fun v => (t.pack v).1).map (·.forms.flatMap nmF) := by
    simp only [List.map_map]; exact List.map_congr_left fun v m => by simp only [Function.comp, z0 v m, List.flatMap_map]; rfl
  simp only [lowerEv, CoreLeakView.lowerEv, fn] at a c l ⊢
  simp only [emit_A, CoreLeakView.put?, pu, pk, fk, an, List.map_id, Bool.and_self, if_true, Bool.not_true, Bool.false_eq_true, if_false, List.filter_map,
    show (fun x : Form => decide (x.p.me % 2 = 0)) ∘ c0 = fun x : Form => decide (x.p.me % 2 = 0) from rfl, made_c0, owed_eq h] at a c l ⊢
  generalize why [] (CoreLeakView.minable g s par _ :: _) = no at c l ⊢
  obtain rfl : no = 0 := by split at c <;> simpa [CoreLeakView.put] using c
  simp only [Tab.mark, Tab.emit, List.head?_cons, Option.map_some, Option.some.injEq] at a ⊢
  have z := (DeliverySim.why_zero.1 a).2; simp only [List.forall_mem_cons, List.forall_mem_map] at z
  simp only [a, if_true] at l ⊢
  obtain ⟨n1, n2, n3, n4⟩ := h.n
  refine ⟨_, _, _, [_], rfl, rfl, rfl, rfl, h.p.frame rfl rfl rfl (Nat.le_succ _), h.k.frame l rfl rfl rfl rfl, ⟨?_, fun n m i u => ?_, by simp [CoreLeakView.put, Tab.emit], ?_⟩,
    ⟨congrArg (· ++ _) h.b.1, h.b.2⟩, fun cl ag => ?_, fun _ _ => rfl, fun f m => ?_, by simp [du, flat, Tab.owed]⟩
  · simp only [CoreLeakView.put, Tab.emit, List.map_append, n1, List.map_cons, List.map_nil, path_eq h.n]
  · simp only [CoreLeakView.put, Tab.emit, List.length_append, List.mem_append, List.mem_singleton, List.length_singleton] at m ⊢
    rcases m with m | rfl
    · have := n2 n m i u; omega
    · rcases List.mem_cons.1 u with rfl | u
      · omega
      · unfold Tab.node at u; cases q : s.t.nodes[par]? <;> rw [q] at u; cases u; have := n2 _ (List.mem_of_getElem? q) i u; omega
  · have up : ((s.t.nodes.map fun n => (n.cls, n.sig.1, n.sig.2.2)).getD par default).1 = (s.t.node par).cls := by
      simp only [Tab.node, List.getD_eq_getElem?_getD, List.getElem?_map]; cases s.t.nodes[par]? <;> rfl
    simp only [CoreLeakView.put, Tab.emit, List.map_append, List.reverse_cons, List.foldl_append, ← n4, List.foldl_cons, List.foldl_nil, cstep, bss, flat, List.cons_append, List.head?_cons, up,
      ← List.map_tail, List.find?_map, List.filter_map, List.length_map, Option.map_map, List.map_map, Function.comp_def, List.flatMap_map, List.map_cons, List.map_nil] <;> rfl
  · rw [show cv g cl _ _ = LEv.both (.block 0 par e (List.map (cvS g cl _) _)) (.both (.held []) (t.owed _)) from rfl, List.map_map,
      List.map_congr_left (f := cvS g cl _ ∘ _) fun v m => (shown_eq h.k ag (z.2 v m) ?_).symm]
    · exact eqB_rfl _
    · simp only [du, rlOf, rels, Tab.owed, List.append_nil, List.map_map]; exact congrArg (fun o => Option.getD o (t.pack v).1.rel) (look (f' := fun v => (s.t.pack v).1.rel) nd v m)
  · simp only [du, bF, bss, flat, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.head?_cons, Option.map_some, Option.getD_some, List.flatMap_map, List.mem_flatMap] at m
    obtain ⟨v, u, m⟩ := m; exact ((K v).2.2.2 (z.2 v u)).2.2.2.2 f m
theorem nx_ask {i a tip n pl to ok} (d : dE g op t s (.ask i a tip n pl to ok) = true) (l : SLe s (CoreLeakView.lowerEv g s (.ask i a tip n pl to ok))) :
    Nx g op t s 9 (lowerEv onA t (.ask i a tip n pl to ok)) (CoreLeakView.lowerEv g s (.ask i a tip n pl to ok)) := by
  simp only [dE, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at d; obtain ⟨⟨⟨a, b⟩, m⟩, bi⟩ | ⟨a, b⟩ := d
  rotate_left
  · simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?, Tab.mark, Tab.emit, List.head?_cons, Option.map_some, Option.some.injEq, ne_eq] at a b l ⊢
    split at b <;> rename_i n
    · simp only [CoreLeakView.put, List.head?_cons, Option.some.injEq] at b; rw [b] at n; cases n
    · by_cases m : pl.mode = 0 <;> simp only [a, n, m, if_true, if_false] at l ⊢ <;> fr h l
  have zf : ∀ (R : List Nat) (l : List AllowedLeakage.Src) k, ((l.zipIdx k).flatMap fun y => R.map (·, y.1)) = l.flatMap fun v => R.map (·, v) := fun R l => by
    induction l <;> simp_all
  simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?, m, bi, ref_eq h, List.flatMap_map, zf, Tab.mark, Tab.emit, List.head?_cons, Option.map_some, Option.some.injEq, Bool.false_eq_true, if_false,
    Nat.reduceEqDiff, decide_false] at a b l ⊢
  split at b <;> rename_i n <;> simp only [a, n, if_true, if_false] at l ⊢
  · fr h l
  · simp only [CoreLeakView.put, List.head?_cons, Option.some.injEq] at b; rw [b] at n; exact absurd rfl n
theorem nx_all (ow : g.own = false) {e} (d : dE g op t s e = true) (l : SLe s (CoreLeakView.lowerEv g s e)) : Nx g op t s (kind e) (lowerEv onA t e) (CoreLeakView.lowerEv g s e) := by
  cases e with
  | plan => exact nx_plan h ow d l | join => exact nx_join h d l | prove => exact nx_prove h d l | agg => exact nx_agg h d l | block => exact nx_block h d l
  | part | pressX | offer | deliver => cases d
  | nop => fr h l
  | press r to ok =>
    have o : op = false → to = [] := fun o => by simpa [dE, o] using d
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.p.2.2 r
    simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?, p1, p3, p4] at l ⊢
    split at l <;> simp only [*, if_true, if_false] <;> exact nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl (h.p.set rfl rfl rfl (Nat.le_succ _) rfl
      ⟨rfl, by simp only [p2], rfl, rfl, by rw [p3] at p5; cases c : (s.t.plan r).closed <;> simp_all, by simpa only [p2, p3, p4] using p6⟩)
      (h.k.frame l (List.append_nil _).symm rfl rfl rfl) h.b (rl_op (fun _ _ _ => rfl) (fun e => by rw [o e]; rfl) rfl (by simp [flat]))
  | job r tip fee a to =>
    simp only [dE, Bool.and_eq_true, decide_eq_true_eq] at d; obtain ⟨⟨o, d⟩, lt⟩ := d
    replace o : op = false → to = [] := fun e => by simpa [e] using o
    obtain ⟨p1, _, p3, p4, _⟩ := h.p.2.2 r
    simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?, p1, p3, p4, d, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, if_false] at l ⊢
    split at l <;> simp only [*, if_true, if_false]
    · exact nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl (h.p.frame rfl rfl rfl (Nat.le_succ _)) (h.k.frame l (List.append_nil _).symm rfl rfl rfl) h.b
        (rl_op (fun _ _ k => congrArg _ (k a lt)) (fun e => by rw [o e]; rfl) rfl (by simp [flat]))
    · exact nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl (h.p.frame rfl rfl rfl (Nat.le_succ _)) (h.k.frame l (List.append_nil _).symm rfl rfl rfl) h.b
        (rl_op (fun _ _ _ => rfl) (fun e => by rw [o e]; rfl) rfl (by simp [flat]))
  | send v to =>
    have K := h.k.2.2 v
    simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?, ← K.1, anc_A h.k] at l ⊢
    split at l <;> rename_i n <;> simp only [n, if_true, if_false]
    · rw [(K.2.2.2 n).1, owed_eq h] at l ⊢
      exact nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl (h.p.frame rfl rfl rfl (Nat.le_succ _)) (h.k.frame l (List.append_nil _).symm rfl rfl rfl) h.b
        ⟨fun cl a => by rw [show cv g cl _ _ = LEv.both (.send to (cvS g cl _ _)) (t.owed _) from rfl, ← shown_eq h.k a n (by simp [rlOf, rels, Tab.owed, CoreLeakView.shownPack])]; exact eqB_rfl _,
          fun _ _ => rfl, nofun, by simp [flat, Tab.owed]⟩
    · fr h l
  | ask => exact nx_ask h d l
  | absorb _ _ _ hon =>
    obtain rfl : hon = true := d
    exact nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl (h.p.frame rfl rfl rfl (Nat.le_succ _)) (h.k.add l rfl rfl rfl rfl ⟨.rfl, rfl, rfl, nofun⟩) h.b
      (rl_plain (fun _ _ => rfl) nofun rfl (by simp [flat]))
  | credit a n tip ok => cases n <;> (try cases d) <;> simp only [lowerEv, CoreLeakView.lowerEv] at l ⊢ <;> split at l <;> simp only [*, if_true, if_false, Bool.false_eq_true] <;> split <;> fr h l
  | reveal x =>
    cases x with
    | disk | nseed => cases d
    | host => exact nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl (h.p.frame rfl rfl rfl (Nat.le_succ _)) (h.k.frame l (List.append_nil _).symm rfl rfl rfl) h.b
                (rl_op (fun _ _ _ => rfl) (fun e => by subst e; cases d) rfl (by simp [flat]))
    | plan r =>
      obtain ⟨p1, _, p3, p4, ⟨_, p5, p6⟩, _⟩ := h.p.2.2 r
      simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?, p1, p3, p4, p5, p6, List.map_nil, ite_self, List.foldl_nil] at l ⊢
      split at l <;> simp only [*, if_true, if_false] <;> exact nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl (h.p.frame rfl rfl rfl (Nat.le_succ _))
        (h.k.frame l (List.append_nil _).symm rfl rfl rfl) h.b (rl_op (fun _ _ _ => rfl) (fun e => by subst e; cases d) rfl (by simp [flat]))
    | pk | pak => fr h l
    | seed p =>
      simp only [lowerEv, CoreLeakView.lowerEv, show onA .sent = false from rfl, Bool.false_and, show ∀ l : List PlanR, l.filter (fun _ => false) = [] by simp, List.map_nil, List.foldl_nil, h.b.1] at l ⊢
      exact nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl (h.p.frame rfl rfl rfl (Nat.le_succ _)) (h.k.frame l (List.append_nil _).symm rfl rfl rfl)
        ⟨rfl, congrArg (p :: ·) h.b.2.1, h.b.2.2⟩ (rl_plain (fun _ _ => rfl) (fun _ => rfl) rfl (by simp [flat]))
    | note i =>
      have : ∀ up : List Nat, ((CoreLeakView.ref s i).2 = true → ∀ u ∈ up, u = 0) → (why [((CoreLeakView.ref s i).2, 1)] up = 0 ↔ why [((CoreLeakView.ref s i).2, 1)] = 0) := fun up k => by
        rw [DeliverySim.why_zero, DeliverySim.why_zero]; simpa using k
      simp only [lowerEv, CoreLeakView.lowerEv, emit_A, CoreLeakView.put?, ref_eq h] at l ⊢
      split at l <;> rename_i n
      · rw [if_pos n, if_pos ((this _ (by cases i <;> simp [CoreLeakView.ref, (h.p.2.2 _).2.2.2.1] <;> exact fun a _ => a)).2 n)]; fr h l
      · rw [if_neg n, if_neg fun k => n ((this _ (by cases i <;> simp [CoreLeakView.ref, (h.p.2.2 _).2.2.2.1] <;> exact fun a _ => a)).1 k)]; fr h l
end LedgerRules.Priv.TallyMatch
