import Lang.Wf
/-! The static check of a program follows from one check of each procedure. -/
namespace MlDsa.Lang

theorem reflTable : ReflBEq Table := ⟨fun {a} => by cases a; show instBEqTable.beq _ _ = true; simp [instBEqTable.beq]⟩
attribute [local instance] reflTable
theorem reflExpr : ReflBEq Expr := ⟨fun {a} => by
  show instBEqExpr.beq a a = true
  induction a <;> simp [instBEqExpr.beq, *]⟩
attribute [local instance] reflExpr
theorem reflSlice : ReflBEq Slice := ⟨fun {a} => by cases a; show instBEqSlice.beq _ _ = true; simp [instBEqSlice.beq]⟩
theorem reflVar : ReflBEq Var := ⟨fun {a} => by cases a; show instBEqVar.beq _ _ = true; simp [instBEqVar.beq]⟩
theorem reflArr : ReflBEq Arr := ⟨fun {a} => by cases a; show instBEqArr.beq _ _ = true; simp [instBEqArr.beq]⟩
attribute [local instance] reflSlice reflVar reflArr
theorem reflHead : ReflBEq Head := ⟨fun {a} => by cases a; show instBEqHead.beq _ _ = true; simp [instBEqHead.beq]⟩
attribute [local instance] reflHead
theorem reflStmt : ReflBEq Stmt := ⟨fun {a} => by
  show instBEqStmt.beq a a = true
  induction a <;> simp [instBEqStmt.beq, *] <;> rfl⟩
attribute [local instance] reflStmt
theorem reflProc : ReflBEq Proc := ⟨fun {a} => by cases a; show instBEqProc.beq _ _ = true; simp [instBEqProc.beq]⟩
attribute [local instance] reflProc

/-- The procedures that a statement calls itself. -/
def Stmt.direct : Stmt → List Proc
  | .seq a b | .ite _ a b => a.direct ++ b.direct
  | .for _ _ _ b => b.direct
  | .call g body res .. => [⟨g, body, res⟩]
  | _ => []
/-- Stmt.wf, without the check of called procedures. -/
def Stmt.wfHere (h : Head) (top : Bool) (ix sc : List Nat) : Stmt → Chk (List Nat)
  | .seq a b => do b.wfHere h top ix (← a.wfHere h top ix sc)
  | .ite c a b => do c.wf h sc; let _ ← a.wfHere h top ix sc; let _ ← b.wfHere h top ix sc; pure sc
  | .for i lo hi body => do
    lo.wf h sc; hi.wf h sc
    need (i < h.vars.length && !sc.contains i && (h.var i).w == .u64) h
      (toString "bad loop index " ++ toString (h.var i).name)
    let _ ← body.wfHere h top (i :: ix) (i :: sc); pure sc
  | .call g _ res x args arrs => do
    need (args.length == g.nargs && arrs.length == g.params.length) h
      (toString "number of arguments of " ++ toString g.name)
    for (e, v) in args.zip g.vars do e.wf h sc; narrower h e v.w
    for (y, p) in arrs.zip g.params do
      y.wf h sc p.w p.out
      need (!p.out || (arrs.filter (·.a == y.a)).length == 1) h
        (toString g.name ++ toString " writes " ++ toString (h.arr y.a).name ++ toString ", which is passed twice")
    match x with
    | some x => assign h ix sc x (res.width g)
    | none => pure sc
  | s => s.wf h top ix sc
/-- A number for a name. -/
def key (s : String) : Nat := s.toByteArray.data.toList.foldl (fun a c => a * 256 + c.toNat) 0
theorem nodup_of_key {l : List String} (h : (l.map key).Nodup) : l.Nodup :=
  List.Pairwise.of_map key (fun _ _ h e => h (congrArg key e)) h
theorem eraseDups_nodup {l : List String} (h : l.Nodup) : l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 h
    rw [List.eraseDups_cons, List.filter_eq_self.2 fun b hb => by simpa using fun e : b = a => n1 (e ▸ hb), ih n2]
def Head.names (h : Head) : List String := h.vars.map (·.name) ++ (h.params ++ h.locals).map (·.name)
/-- Head.wf, with names compared as numbers. -/
def Head.fine (h : Head) : Bool := decide (h.names.map key).Nodup && h.nargs ≤ h.vars.length && (h.name :: h.names).all goodName &&
  h.locals.all (·.size.any (· < 2 ^ 32))
theorem Head.wf_ok {h : Head} (f : h.fine = true) : h.wf = .ok () := by
  simp only [Head.fine, Bool.and_eq_true, decide_eq_true_eq, Head.names] at f
  simp only [Head.wf, eraseDups_nodup (nodup_of_key (of_decide_eq_true f.1.1.1)), f.1.1.2, f.1.2, f.2, beq_self_eq_true, decide_true, Bool.and_self]
  rfl
/-- The check of a procedure, on its own text. -/
def Proc.fine (p : Proc) : Bool :=
  p.head.fine && (do p.res.wf p.head (← p.body.wfHere p.head false [] (List.range p.head.nargs)) : Chk Unit).isOk

variable {L : List Proc}
theorem wf_here (h1 : ∀ p ∈ L, p.fine = true) (h2 : ∀ p ∈ L, ∀ q ∈ p.body.direct, q ∈ L) (s : Stmt)
    (hs : ∀ q ∈ s.direct, q ∈ L) (h : Head) (top : Bool) (ix sc : List Nat) : s.wf h top ix sc = s.wfHere h top ix sc := by
  induction s generalizing h top ix sc with
  | seq a b iha ihb =>
    simp only [Stmt.direct, List.mem_append] at hs
    simp only [Stmt.wf, Stmt.wfHere, iha fun q hq => hs q (.inl hq), ihb fun q hq => hs q (.inr hq)]
  | ite c a b iha ihb =>
    simp only [Stmt.direct, List.mem_append] at hs
    simp only [Stmt.wf, Stmt.wfHere, iha fun q hq => hs q (.inl hq), ihb fun q hq => hs q (.inr hq)]
  | «for» i lo hi b ih => simp only [Stmt.wf, Stmt.wfHere, ih hs]
  | call g body res x args arrs ih =>
    have m := hs _ (List.mem_singleton.2 rfl)
    have f := h1 _ m
    simp only [Proc.fine, ← ih (h2 _ m), Bool.and_eq_true] at f
    simp only [Stmt.wf, Stmt.wfHere, Head.wf_ok f.1]
    have f := f.2
    revert f
    cases body.wf g false [] (List.range g.nargs) with
    | error _ => nofun
    | ok sc' =>
      simp only [bind, Except.bind]
      cases res.wf g sc' with
      | error _ => nofun
      | ok _ => intro; rfl
  | _ => rfl

/-- l has no repeats and lies in L. -/
def Part {α : Type} (l L : List α) : Prop := l.Nodup ∧ ∀ x ∈ l, x ∈ L
theorem Part.add {α : Type} [BEq α] [ReflBEq α] {l L : List α} (h : Part l L) {x : α} (hx : x ∈ L) : Part (add l x) L := by
  unfold Lang.add
  split
  · exact h
  · next c =>
    refine ⟨List.nodup_append.2 ⟨h.1, by simp, fun a ha b hb e => c ?_⟩, fun y hy => ?_⟩
    · rw [← List.mem_singleton.1 hb, ← e]; exact List.elem_eq_true_of_mem ha
    · rcases List.mem_append.1 hy with hy | hy
      · exact h.2 y hy
      · rw [List.mem_singleton.1 hy]; exact hx
theorem Part.fold {α β : Type} {L : List α} {f : List α → β → List α} (u : List β) (hf : ∀ b ∈ u, ∀ l, Part l L → Part (f l b) L)
    {l : List α} (h : Part l L) : Part (u.foldl f l) L := by
  induction u generalizing l with
  | nil => exact h
  | cons b u ih => exact ih (fun c hc => hf c (List.mem_cons_of_mem _ hc)) (hf b List.mem_cons_self l h)
theorem Part.nil {α : Type} (L : List α) : Part [] L := ⟨List.nodup_nil, nofun⟩
theorem procs_part (h2 : ∀ p ∈ L, ∀ q ∈ p.body.direct, q ∈ L) (s : Stmt) (hs : ∀ q ∈ s.direct, q ∈ L) (l : List Proc)
    (h : Part l L) : Part (s.procs l) L := by
  induction s generalizing l with
  | seq a b iha ihb =>
    simp only [Stmt.direct, List.mem_append] at hs
    exact ihb (fun q hq => hs q (.inr hq)) _ (iha (fun q hq => hs q (.inl hq)) _ h)
  | ite c a b iha ihb =>
    simp only [Stmt.direct, List.mem_append] at hs
    exact ihb (fun q hq => hs q (.inr hq)) _ (iha (fun q hq => hs q (.inl hq)) _ h)
  | «for» i lo hi b ih => exact ih hs l h
  | call g body res x args arrs ih =>
    have m := hs _ (List.mem_singleton.2 rfl)
    exact (ih (h2 _ m) l h).add m
  | _ => exact h

/-- a lies in A, and has no repeats if A has none. -/
def Sub (a A : List String) : Prop := (A.Nodup → a.Nodup) ∧ ∀ x ∈ a, x ∈ A
theorem Sub.append {a A b B : List String} (h : Sub a A) (k : Sub b B) : Sub (a ++ b) (A ++ B) :=
  ⟨fun n => have n := List.nodup_append.1 n
    List.nodup_append.2 ⟨h.1 n.1, k.1 n.2.1, fun x hx y hy => n.2.2 x (h.2 x hx) y (k.2 y hy)⟩,
   fun x hx => List.mem_append.2 ((List.mem_append.1 hx).imp (h.2 x) (k.2 x))⟩
theorem inj_on {α : Type} {f : α → String} {L : List α} (n : (L.map f).Nodup) : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := by
  induction L with
  | nil => nofun
  | cons a L ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
    intro x hx y hy e
    rcases List.mem_cons.1 hx with ex | hx' <;> rcases List.mem_cons.1 hy with ey | hy'
    · rw [ex, ey]
    · exact absurd (List.mem_map.2 ⟨y, hy', by rw [← e, ex]⟩) n1
    · exact absurd (List.mem_map.2 ⟨x, hx', by rw [e, ey]⟩) n1
    · exact ih n2 x hx' y hy' e
theorem Part.sub {α : Type} {l L : List α} (h : Part l L) (f : α → String) : Sub (l.map f) (L.map f) :=
  ⟨fun n => List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun ha hb ne e => ne (inj_on n _ (h.2 _ ha) _ (h.2 _ hb) e)) h.1),
   fun x hx => have ⟨y, hy, e⟩ := List.mem_map.1 hx; List.mem_map.2 ⟨y, h.2 y hy, e⟩⟩
theorem loop_ok {α : Type} (l : List α) (f : α → PUnit → Chk (ForInStep PUnit)) (h : ∀ a ∈ l, f a ⟨⟩ = .ok (.yield ⟨⟩)) :
    forIn l PUnit.unit f = .ok ⟨⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.forIn_cons, h a List.mem_cons_self]; exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- The names of all procedures below a statement. -/
def Stmt.called : Stmt → List String
  | .seq a b | .ite _ a b => a.called ++ b.called
  | .for _ _ _ b => b.called
  | .call g body .. => g.name :: body.called
  | _ => []
theorem procs_called (s : Stmt) (l : List Proc) : ∀ q ∈ s.procs l, q ∈ l ∨ q.head.name ∈ s.called := by
  induction s generalizing l with
  | seq a b iha ihb | ite c a b iha ihb =>
    intro q hq
    simp only [Stmt.called, List.mem_append]
    rcases ihb _ q hq with h | h
    · exact (iha _ q h).imp_right .inl
    · exact .inr (.inr h)
  | «for» i lo hi b ih => exact ih l
  | call g body res x args arrs ih =>
    intro q hq
    have k := fun h => (ih l q h).imp_right (List.mem_cons_of_mem g.name)
    simp only [Stmt.procs, add] at hq
    split at hq
    · exact k hq
    · rcases List.mem_append.1 hq with h | h
      · exact k h
      · rw [List.mem_singleton.1 h]; exact .inr List.mem_cons_self
  | _ => exact fun q h => .inl h
def Proc.tables (p : Proc) : List Table := (p.res :: p.body.exprs).flatMap (·.tables)
def Proc.shape (p : Proc) : Bool := p.head.nargs == 0 && p.head.params.all (·.w == .u8) &&
  p.head.params.map (·.out) == [false, false, false, false] && p.res == .lit 0
def Proc.top (p : Proc) : Bool := p.head.fine && p.shape && (p.body.wfHere p.head true [] []).isOk

theorem check_ok {E : List Proc} {T : List Table} (h1 : ∀ p ∈ L, p.fine = true) (h2 : ∀ p ∈ L ++ E, ∀ q ∈ p.body.direct, q ∈ L)
    (h3 : ∀ p ∈ E, p.top = true) (h4 : ∀ p ∈ L ++ E, ∀ t ∈ p.tables, t ∈ T)
    (h5 : (T.map (·.name) ++ (L ++ E).map (·.head.name)).Nodup)
    (h6 : ∀ p ∈ L ++ E, ∀ n ∈ p.head.names, n ∉ T.map (·.name) ++ (L ++ E).map (·.head.name) ∨
      n ∉ p.tables.map (·.name) ++ p.body.called) : (Program.check E).isOk = true := by
  have hL := fun p hp => h2 p (List.mem_append_left E hp)
  have hE := fun p hp => h2 p (List.mem_append_right L hp)
  have a : Part (E.foldl (fun l p => p.body.procs l) []) L := (Part.nil L).fold E fun p hp l => procs_part hL _ (hE p hp) l
  unfold Program.check
  simp only [List.foldl_nil, List.forIn_nil]
  generalize E.foldl (fun l p => p.body.procs l) [] = R at a
  have sub : ∀ p ∈ R ++ E, p ∈ L ++ E := fun p hp => List.mem_append.2 ((List.mem_append.1 hp).imp (a.2 p) id)
  have b : Part (((R ++ E).flatMap fun p => (p.res :: p.body.exprs).flatMap (·.tables)).foldl add []) T :=
    (Part.nil T).fold _ fun t ht l hl => hl.add (have ⟨p, hp, ht⟩ := List.mem_flatMap.1 ht; h4 p (sub p hp) t ht)
  have c := (b.sub (·.name)).append ((a.sub (·.head.name)).append (⟨id, fun _ => id⟩ : Sub (E.map (·.head.name)) _))
  rw [← List.map_append, ← List.map_append] at c
  simp only [eraseDups_nodup (c.1 h5), bne_self_eq_false, Bool.false_eq_true, if_false]
  rw [loop_ok E, loop_ok (R ++ E)]
  · rfl
  · intro p hp
    rw [loop_ok]
    · rfl
    intro n hn
    have : (p.tables.map (·.name) ++ (p.body.procs []).map (·.head.name)).contains n = false := by
      rw [← Bool.not_eq_true, List.contains_iff_mem]
      intro m
      rcases h6 p (sub p hp) n hn with k | k <;> refine k (List.mem_append.2 ((List.mem_append.1 m).imp (fun m => ?_) fun m => ?_))
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 m
        exact List.mem_map_of_mem (h4 p (sub p hp) t ht)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 m
        exact List.mem_map_of_mem (List.mem_append_left _ ((procs_part hL _ (h2 p (sub p hp)) [] (Part.nil L)).2 q hq))
      · exact m
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 m
        exact (procs_called _ _ q hq).resolve_left nofun
    unfold Proc.tables at this
    rw [this]; rfl
  · intro p hp
    have t := h3 p hp
    simp only [Proc.top, Bool.and_eq_true, ← wf_here h1 hL _ (hE p hp)] at t
    obtain ⟨⟨t1, t2⟩, t3⟩ := t
    unfold Proc.shape at t2
    rw [t2, Head.wf_ok t1]
    revert t3
    cases p.body.wf p.head true [] [] with
    | error _ => nofun
    | ok _ => intros; rfl

/-- Every third entry of a list. -/
def share {α : Type} (l : List α) (k : Nat) : List α := (l.zipIdx.filter (·.2 % 3 == k)).map (·.1)
theorem all_shares {α : Type} {l : List α} {f : α → Bool} (h : ∀ k < 3, (share l k).all f = true) : ∀ x ∈ l, f x = true := by
  intro x hx
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
  exact List.all_eq_true.1 (h (i % 3) (Nat.mod_lt _ (by decide))) x
    (List.mem_map.2 ⟨(x, i), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 hi, beq_self_eq_true _⟩, rfl⟩)
/-- What a lookup finds is in the list. -/
theorem found {α : Type} {k : α → Nat} {K : List (Nat × α)} {l : List α} (h : l.map (fun q => K.lookup (k q)) = l.map some) :
    ∀ q ∈ l, q ∈ K.map (·.2) := fun q hq => by
  obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 (List.map_inj_left.1 h q hq)
  rw [e]; simp
end MlDsa.Lang
