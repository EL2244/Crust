import DevicePrivacy.LedgerRules.StepReadBack
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! One step, read back: inputs are known; how blocks and names grow. Any core. -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open List
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {u v : World c}
theorem steps_known {K held} : ∀ {st : Steps c} {tab tb}, runSteps E u (some K) held tab st = some tb → (docSteps st).Cl (E.knows K · = true)
  | [], _, _, _ => cl_nil
  | .own f x :: r, _, _, h => by
    rw [runSteps] at h
    replace h := bind_some h; obtain ⟨_, a, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    have a := Bool.and_eq_true_iff.1 (guard_some.1 a)
    exact cl_cons.2 ⟨cl_tup.2 (by simp only [forall_mem_cons]; exact ⟨can_iff.1 a.2, can_iff.1 a.1, nofun⟩), steps_known h⟩
  | .via op ps :: r, _, _, h => by
    rw [runSteps] at h
    replace h := bind_some h; obtain ⟨_, a, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨f, x⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    have a := Bool.and_eq_true_iff.1 (guard_some.1 a)
    exact cl_cons.2 ⟨cl_tup.2 (forall_mem_cons.2 ⟨can_iff.1 a.1, forall_mem_map.2 fun f m => can_iff.1 (all_eq_true.1 a.2 f m)⟩), steps_known h⟩
theorem input_known {m} (h : step E u m = some v) : m.input.Cl (E.knows u.K · = true) := by
  cases m with
  | plan p d tip q tape =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
    replace h := bind_some h; obtain ⟨chg, hc, -⟩ := h
    refine cl_list.2 fun d m0 => ?_
    obtain ⟨y, m, e⟩ := mem_filterMap.1 m0
    cases y <;> cases e
    refine cl_w.2 ?_
    rcases mem_append.1 m with m | m
    · obtain ⟨x, m, e⟩ := mem_map.1 m
      obtain ⟨i, m⟩ := mem_iff_getElem?.1 m
      obtain ⟨_, _, f⟩ := mapM_all ho (x, i) (mem_zipIdx_iff_getElem?.2 m)
      obtain ⟨_, f, _⟩ := Option.map_eq_some_iff.1 f
      rw [e] at f; exact (ite_some f).1
    · rw [← mem_singleton.1 m] at hc; exact (ite_some hc).1
  | join =>
    replace h := bind_some h; obtain ⟨_, g, -⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true] at g
    exact cl_map.2 fun a m => can_iff.1 (all_eq_true.1 g.1.2 a m)
  | pressX =>
    replace h := bind_some h; obtain ⟨_, g, -⟩ := h
    exact cl_tup.2 (by simp only [forall_mem_cons]; exact ⟨cl_n, can_iff.1 (Bool.and_eq_true_iff.1 (guard_some.1 g)).1, nofun⟩)
  | answer =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨p, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨tb, e, -⟩ := h
    obtain ⟨_, e, -⟩ := Option.bind_eq_some_iff.1 e
    exact cl_tup.2 (by
      simp only [forall_mem_cons]; exact ⟨cl_n, steps_known e, cl_map.2 fun f m => can_iff.1 (all_eq_true.1 (guard_some.1 g) f m), nofun⟩)
  | forge =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨_, e, -⟩ := h
    exact cl_tup.2 (by simp only [forall_mem_cons]; exact ⟨cl_n, can_iff.1 (guard_some.1 g), steps_known e, nofun⟩)
  | offer =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨cl, e, -⟩ := h
    obtain ⟨_, e, -⟩ := Option.bind_eq_some_iff.1 e
    exact cl_tup.2 (by simp only [forall_mem_cons]; exact ⟨can_iff.1 (Bool.and_eq_true_iff.1 (guard_some.1 g)).1, steps_known e, nofun⟩)
  | deliver =>
    replace h := bind_some h; obtain ⟨_, g, -⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true] at g
    exact cl_tup.2 (by simp only [forall_mem_cons]; exact ⟨cl_n, can_iff.1 g.1.1, nofun⟩)
  | _ => exact cl_nil

def Nmd (Q : Name c → Prop) (u w : World c) : Prop := ∃ xs, w = u.nameS xs ∧ ∀ x ∈ xs, Q x
theorem Nmd.add {Q w ys} (h : Nmd Q u w) (g : ∀ x ∈ ys, Q x) : Nmd Q u (w.nameS ys) := by
  obtain ⟨xs, rfl, a⟩ := h
  exact ⟨xs ++ ys, by simp only [World.nameS, foldl_append], all_app a g⟩
theorem Nmd.fold {α Q w} {f : World c → α → World c} {l : List α} (h : Nmd Q u w) (g : ∀ w, ∀ x ∈ l, Nmd Q u w → Nmd Q u (f w x)) :
    Nmd Q u (l.foldl f w) := fold_inv l w g h
variable (E u v) in
structure NmOk (x : Name c) : Prop where
  ref : ∀ ρ, x.ref = some ρ → ∃ n, noteAt v ρ = some n ∧ c.nid n = x.nid
  src : x.src = none → (∃ n, (can E u.K (c.docNote n) = true ∨ ∃ h, n ∈ madeBy u h) ∧ c.nid n = x.nid) ∨
    ∃ n ∈ v.nodes, ∃ y ∈ n.exec, x.nid ∈ y.mv.ins.map c.nid ∨ x.nid ∈ (y.mv.outs ++ y.mv.chg).map (·.1)
variable (E u v) in
structure Grow (m : Move c) : Prop where
  K : ∃ d, v.view = d :: u.view ∧ ∀ x, x ∈ v.K ↔ x ∈ d.words ∨ x ∈ u.K := by exact ⟨_, rfl, fun _ => mem_emit⟩
  nodes : v.nodes = u.nodes ∨ ∃ tip n b st xs cl ep vs fs hon, u.nodes[tip]? = some n ∧
    v.nodes = u.nodes ++ [⟨u.nodes.length :: n.path, b :: n.chain, st, xs, cl⟩] ∧
    v.ev = .block u.nodes.length tip ep vs fs hon true :: u.ev ∧ ∀ x ∈ (c.docBlk b).words, x ∈ v.K := by exact .inl rfl
  names : ∃ xs, v.names = (u.nameS xs).names ∧ (∀ x ∈ xs, NmOk E u v x) ∧
    (∀ p d tip q tape, m = .plan p d tip q tape → (∀ x ∈ xs, x.src.isSome = true) ∧
      ∀ i n, noteAt v (.out u.plans.length i) = some n → ∃ x ∈ xs, x.nid = c.nid n ∧ x.note.isSome = true ∧ x.ref.isSome = true) ∧
    ∀ a n tip, m = .deliver a n tip → ∃ ys, xs = ys ++ [⟨c.nid n, some n, none, some (.got u.got.length)⟩] ∧ v.ev = .deliver a (nm E v n) tip :: u.ev := by
      exact ⟨[], rfl, nofun, nofun, nofun⟩
theorem chg_named (ss) : Nmd (fun x => x.src.isSome = true ∧ ∀ ρ, x.ref = some ρ → ∃ r f n, ρ = .chg r f ∧ noteAt u ρ = some n ∧ c.nid n = x.nid) u (u.nameChg ss) :=
  Nmd.fold ⟨[], rfl, nofun⟩ fun w x _ h => h.fold fun w r _ h => h.add (forall_mem_map.2 fun n m => ⟨rfl, fun ρ e => by
    cases e; obtain ⟨_, rfl, _⟩ := h; exact ⟨_, _, n, rfl, (Option.filter_eq_some_iff.1 (Option.mem_toList.1 m)).1, rfl⟩⟩)
theorem grow_block {tip b tab held packs hon m} (a : ∀ p d tip q tape, m ≠ .plan p d tip q tape) (a' : ∀ a n tip, m ≠ .deliver a n tip) :
    Grow E u (addBlock E u tip b tab held packs hon) m := by
  unfold addBlock
  split
  · exact { names := ⟨[], rfl, nofun, fun _ _ _ _ _ e => absurd e (a _ _ _ _ _), fun _ _ _ e => absurd e (a' _ _ _)⟩ }
  rename_i n tb ss x
  replace x := (ite_some x).2
  extract_lets id xs mail w1 w2 fm w3 w4
  generalize hv : World.emit w4 _ _ = v
  have h1 : Nmd (fun x => x.src.isSome = true ∧ ∀ ρ, x.ref = some ρ → ∃ n, noteAt u ρ = some n ∧ c.nid n = x.nid) u w1 :=
    (chg_named _).imp fun _ h => ⟨h.1, fun x m => (h.2 x m).imp_right fun k ρ e => let ⟨_, _, n, _, z⟩ := k ρ e; ⟨n, z⟩⟩
  obtain ⟨ys, e, h1⟩ := h1
  clear_value w1
  subst e
  have nv : n ∈ v.nodes := hv ▸ mem_append_right _ (.head _)
  have h2 : Nmd (NmOk E u v) u w2 := Nmd.add (Nmd.add ⟨ys, rfl, fun x m => ⟨hv ▸ (h1 x m).2, fun e => by have := (h1 x m).1; rw [e] at this; cases this⟩⟩
    (forall_mem_map.2 fun k m => ⟨nofun, fun _ => (mem_append.1 m).elim (fun m => let ⟨y, q, m⟩ := mem_flatMap.1 m
      .inr ⟨n, nv, y, (mem_filter.1 q).1, .inl (mem_map_of_mem m)⟩) fun m => by
        obtain ⟨y, q, rfl⟩ := mem_map.1 m
        obtain ⟨_, _, q⟩ := mem_flatMap.1 q
        obtain ⟨k, hm, q⟩ := mem_filterMap.1 q
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 q
        exact .inl ⟨k, .inr ⟨_, hm⟩, rfl⟩⟩))
    fun k m => by
      obtain ⟨y, q, m1⟩ := mem_flatMap.1 m
      obtain ⟨s, m2, rfl⟩ := mem_map.1 m1
      exact ⟨nofun, fun _ => .inr ⟨n, nv, y, (mem_filter.1 q).1, .inr (mem_map_of_mem m2)⟩⟩
  obtain ⟨zs, e, h2⟩ := h2
  replace x := bind_some x; obtain ⟨n0, a0, x⟩ := x
  replace x := bind_some x; obtain ⟨⟨st, fs, ss'⟩, ap, x⟩ := x
  replace x := bind_some x; obtain ⟨_, re, x⟩ := x
  replace x := bind_some x; obtain ⟨_, -, x⟩ := x
  cases x
  subst hv
  exact { nodes := .inr ⟨tip, n0, b, _, _, _, _, _, _, _, a0, rfl, rfl, fun x m => mem_emit.2 (.inl (by simp [Doc.list, Doc.words, m]))⟩
          names := ⟨zs, (congrArg World.names e :), h2, fun _ _ _ _ _ e => absurd e (a _ _ _ _ _), fun _ _ _ e => absurd e (a' _ _ _)⟩ }
theorem out_named {r} {os : List (Option c.Note)} (o : ∀ (i : Nat) n, os[i]? = some (some n) → noteAt v (.out r i) = some n) {w} :
    Nmd (fun x => NmOk E u v x ∧ x.src.isSome = true) w (os.zipIdx.foldl (fun w x => w.name x.1.toList (some r) (some (.out r x.2))) w) :=
  Nmd.fold ⟨[], rfl, nofun⟩ fun _ x mx h => h.add (forall_mem_map.2 fun n m => ⟨⟨fun ρ e => by
    cases e; exact ⟨n, o _ _ (Option.mem_toList.1 m ▸ mem_zipIdx_iff_getElem?.1 mx), rfl⟩, nofun⟩, rfl⟩)
theorem fold_nameS {α} (f : α → List (Name c)) : ∀ (l : List α) (w : World c), l.foldl (fun w x => w.nameS (f x)) w = w.nameS (l.flatMap f)
  | [], _ => rfl | x :: l, w => by rw [foldl_cons, fold_nameS f l]; simp only [World.nameS, flatMap_cons, foldl_append]
theorem grow_plan {p d tip q tape} (h : step E u (.plan p d tip q tape) = some v) : Grow E u v (.plan p d tip q tape) := by
  have no : ∀ {l : List (Option (PlanRec c))} {f : PlanRec c → Option c.Note} {n}, ((l ++ [none])[l.length]?).join.bind f ≠ some n := by simp
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, g, h⟩ := h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, hc, h⟩ := h
  dsimp only at h
  split at h
  · cases h; exact { names := ⟨[], rfl, nofun, fun _ _ _ _ _ _ => ⟨nofun, fun _ _ e => absurd e no⟩, nofun⟩ }
  split at h
  · cases h; exact { names := ⟨[], rfl, nofun, fun _ _ _ _ _ _ => ⟨nofun, fun _ _ e => absurd e no⟩, nofun⟩ }
  rename_i pl pt dk hp
  generalize List.eraseDups (u.hkeys ++ _) = hks at h
  generalize hw : List.foldl _ _ (List.zipIdx _) = w1 at h
  have at_ : ∀ i, noteAt v (.out u.plans.length i) = ((align (c.made pl 0).1 outs)[i]?).join := fun i => by
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { u with names := ns, hkeys := hks } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
    cases h; simp [noteAt, World.plan?, World.emit]
  obtain ⟨xs, rfl, k, k2⟩ : ∃ xs, w1 = World.nameS { u with hkeys := hks } xs ∧ (∀ x ∈ xs, NmOk E u v x ∧ x.src.isSome = true) ∧
      ∀ (i : Nat) n, (align (c.made pl 0).1 outs)[i]? = some (some n) → ∃ x ∈ xs, x.nid = c.nid n ∧ x.note.isSome = true ∧ x.ref.isSome = true :=
    ⟨_, hw.symm.trans (fold_nameS _ _ _), fun x m => by
      obtain ⟨y, my, m⟩ := mem_flatMap.1 m; obtain ⟨n, mn, rfl⟩ := mem_map.1 m
      exact ⟨⟨fun ρ e => by cases e; exact ⟨n, by rw [at_, mem_zipIdx_iff_getElem?.1 my, Option.mem_toList.1 mn]; rfl, rfl⟩, nofun⟩, rfl⟩,
      fun i n e => ⟨_, mem_flatMap.2 ⟨(some n, i), mem_zipIdx_iff_getElem?.2 e, .head _⟩, rfl, rfl, rfl⟩⟩
  cases h
  refine { names := ⟨xs ++ (c.made pl 0).1.map fun n => ⟨c.nid n, some n, some u.plans.length, none⟩, by simp only [World.nameS, foldl_append]; rfl,
    all_app (fun x m => (k x m).1) (forall_mem_map.2 fun _ _ => ⟨nofun, nofun⟩), fun _ _ _ _ _ _ =>
      ⟨all_app (fun x m => (k x m).2) (forall_mem_map.2 fun _ _ => rfl), fun i n e => ?_⟩, nofun⟩ }
  rw [at_] at e
  exact let ⟨x, m, z⟩ := k2 i n (Option.join_eq_some_iff.1 e); ⟨x, mem_append_left _ m, z⟩
theorem step_grow {G m} (i : Inv E u G) (one : ∀ pl f n, n ∈ (c.made pl f).2 → (c.made pl f).2.head? = some n) (h : step E u m = some v) : Grow E u v m := by
  cases m with
  | plan => exact grow_plan h
  | nop => cases h; exact {}
  | part => cases (ite_none h).2; exact {}
  | reveal x =>
    replace h := (ite_none h).2
    cases x <;> cases h <;> first | exact {} | (split <;> exact {})
  | join r hon hos =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g
    extract_lets od al y w1 no w2 at h
    clear_value no y
    cases y with
    | none => cases h; exact { names := ⟨_, rfl, forall_mem_map.2 fun n m => ⟨fun ρ e => by cases e; exact ⟨n, Option.mem_toList.1 m, rfl⟩, nofun⟩, nofun, nofun⟩ }
    | some y =>
      have e : w1 = y.outs.zipIdx.foldl (fun w x => w.name x.1.toList (some r) (some (.out r x.2))) u := by simp [w1]
      clear_value w1
      have at_ : ∀ i, noteAt v (.out r i) = (y.outs[i]?).join := fun i => by
        obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { u with names := ns } := e ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
        cases h; simp [w2, World.name, World.nameS, noteAt, World.plan?, World.emit, g.1.1.1]
      obtain ⟨xs, rfl, k⟩ : Nmd _ u w1 := e ▸ out_named (E := E) (u := u) (v := v) fun i n e => by rw [at_, e]; rfl
      cases h
      exact { names := ⟨xs ++ _, foldl_append.symm, all_app (fun x m => (k x m).1)
        (forall_mem_map.2 fun n m => ⟨fun ρ e => by cases e; exact ⟨n, Option.mem_toList.1 m, rfl⟩, nofun⟩), nofun, nofun⟩ }
  | press r to =>
    cases (ite_none h).2
    split
    · exact {}
    dsimp only
    split <;> exact {}
  | pressX p s =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    split at h <;> cases h <;> exact {}
  | prove r d tip fee =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨an, -, h⟩ := h
    replace h := bind_some h; obtain ⟨na, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    dsimp only at h
    generalize e : (Option.filter _ _ >>= _ : Option (World c × PackRec c)) = res at h
    cases h
    cases res with
    | none => exact {}
    | some y =>
      replace e := bind_some e; obtain ⟨x, hx, e⟩ := e
      replace e := bind_some e; obtain ⟨hs, hh, e⟩ := e
      replace e := bind_some e; obtain ⟨⟨k', st, dk'⟩, pr, e⟩ := e
      replace e := bind_some e; obtain ⟨tb, rs, e⟩ := e
      replace e := bind_some e; obtain ⟨cl, re, e⟩ := e
      cases e
      obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 hx
      obtain ⟨id, b⟩ := Option.isSome_iff_exists.1 b
      refine { names := ⟨_, rfl, forall_mem_map.2 fun n m => ⟨fun ρ e => ?_, nofun⟩, nofun, nofun⟩ }
      cases e
      refine ⟨n, (?_ : (u.plan? r).bind _ = _), rfl⟩
      rw [a, Option.bind_some, if_pos (i.closed a (i.id_of a b)), one _ _ _ m]
  | job r tip fee depth to =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h
    cases sees E to <;> exact {}
  | send i to =>
    cases ite_none' h
    split
    · exact {}
    · cases sees E to <;> exact {}
  | agg | serve =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h; exact {}
  | ask =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h; exact {}
  | answer =>
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨⟨p, q⟩, -, h⟩ := h
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨tb, e, h⟩ := h
    cases h; exact {}
  | mine =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    split at h <;> cases h
    · exact {}
    · exact grow_block nofun nofun
  | forge =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨_, -, h⟩ := h
    cases h; exact grow_block nofun nofun
  | offer =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    replace h := bind_some h; obtain ⟨cl, e, h⟩ := h
    cases h; exact {}
  | deliver a n tip =>
    replace h := bind_some h; obtain ⟨_, g, h⟩ := h
    have g := guard_some.1 g
    simp only [Bool.and_eq_true] at g
    obtain ⟨ys, e0, k⟩ := chg_named (u := u) [sv n]
    rw [e0] at h; cases h
    refine { names := ⟨ys ++ _, foldl_append.symm, all_app (fun x m => ⟨fun ρ e => by obtain ⟨_, _, n, rfl, z⟩ := (k x m).2 ρ e; exact ⟨n, z⟩,
      fun e => by have := (k x m).1; rw [e] at this; cases this⟩) (forall_mem_singleton.2 ⟨fun ρ e => ?_, fun _ => .inl ⟨n, .inl g.1.1, rfl⟩⟩), nofun, fun _ _ _ e => by cases e; exact ⟨_, rfl, rfl⟩⟩ }
    cases e; exact ⟨n, getElem?_concat_length, rfl⟩
  | credit a i d tip =>
    replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
    cases h
    have p : ∀ (b : Bool) l p d t e x m, Grow E u ((World.save (if b then { u with credits := l } else u) p d t).emit e x) (.credit a i m tip) :=
      fun b _ _ _ _ _ _ _ => by cases b <;> exact {}
    exact p ..
end DevicePrivacy.LedgerRules.Criterion
