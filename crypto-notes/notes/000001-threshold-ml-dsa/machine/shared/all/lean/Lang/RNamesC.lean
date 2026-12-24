import Lang.RNamesB
import Lang.RNamesLit
/-! The theorem on names, from facts that the kernel evaluates. -/
namespace Threshold.Lang.Rust

theorem not_mem_key {l : List String} {n : String} (h : (l.map key).contains (key n) = false) : n ∉ l := fun m => by
  rw [List.contains_iff_mem.2 (List.mem_map_of_mem m)] at h; cases h
def nameK (n : String) : String := bif (lit.map key).contains (key n) then (bif lit.contains n then n ++ "_" else n) else n
theorem name_eq : name = nameK := funext fun n => by
  unfold name nameK; rw [reserved_eq]
  cases k : (lit.map key).contains (key n)
  · rw [if_neg fun c => not_mem_key k (List.contains_iff_mem.1 c)]; rfl
  · cases lit.contains n <;> rfl
def tableK (T : Table) : String := nameK T.name.toUpper
theorem table_eq : tableName = tableK := funext fun T => by unfold tableName tableK; rw [name_eq]
def freeK (n : String) : Bool :=
  n.toList.all word && n.toList.head?.any (·.isAlpha) && !(taken.map key).contains (key n) &&
  match n.toList.reverse with
  | '_' :: c :: l => !c.isDigit && (c :: l).take 5 != ['y', 'd', 'o', 'b', '_']
  | _ => true
theorem free_of {n : String} (h : freeK n = true) : free n = true ∧ n.toList.all word = true ∧ n ∉ taken := by
  simp only [freeK, Bool.and_eq_true, Bool.not_eq_true'] at h
  have t := not_mem_key h.1.2
  refine ⟨?_, h.1.1.1, t⟩
  simp only [free, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, Bool.eq_false_iff.2 fun c => t (List.contains_iff_mem.1 c)⟩, h.2⟩
def good (p : Proc) : Bool :=
  let ns := p.head.names.map nameK
  let nv := p.head.vars.length
  let na := (p.head.params ++ p.head.locals).length
  decide (ns.map key).Nodup && ns.all freeK && inS nv na p.body && inE nv na p.res &&
    ns.all fun n => !((p.tables.map tableK ++ p.body.direct.map (nameK ·.head.name)).map key).contains (key n)
theorem helpers_nodup : ((helpers.map (·.name)).map key).Nodup := by decide +kernel

def own (h : Head) : Ids := h.vars.zipIdx.map (fun (v, x) => (name v.name, .var x)) ++ (h.params ++ h.locals).zipIdx.map fun (a, j) => (name a.name, .arr j)
theorem own_names (h : Head) : (own h).map (·.1) = h.names.map name := by
  have z : ∀ {α : Type} (l : List α) (f : α → String) (k : Nat → Key), (l.zipIdx.map fun (v, x) => (f v, k x)).map (·.1) = l.map f :=
    fun l f k => by rw [List.map_map]; conv => rhs; rw [← List.zipIdx_map_fst 0 l, List.map_map]
                    rfl
  rw [own, List.map_append, z _ (fun v : Var => name v.name), z _ (fun v : Arr => name v.name), Head.names]
  simp only [List.map_append, List.map_map]; rfl
theorem var_own {h : Head} {x : Nat} (hx : x < h.vars.length) : (name (h.var x).name, Key.var x) ∈ own h :=
  List.mem_append_left _ (List.mem_map.2 ⟨(h.var x, x), List.mem_zipIdx_iff_getElem?.2 (by simp [Head.var, hx]), rfl⟩)
theorem arr_at {h : Head} {a : Nat} (ha : a < (h.params ++ h.locals).length) :
    (name (h.arr a).name, Key.arr a) ∈ (h.params ++ h.locals).zipIdx.map fun (a, j) => (name a.name, Key.arr j) :=
  List.mem_map.2 ⟨(h.arr a, a), List.mem_zipIdx_iff_getElem?.2 (by
    rw [Head.arr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]; rfl), rfl⟩
theorem declared_ok {h : Head} {T : List Table} {C : List Proc} : All h T C (declared h) := fun u hu => by
  rcases List.mem_append.1 hu with m | m <;> obtain ⟨⟨v, x⟩, m', rfl⟩ := List.mem_map.1 m <;> have m := List.mem_zipIdx_iff_getElem?.1 m'
  · have m : h.vars[x]? = some v := by rw [List.getElem?_take] at m; split at m; exact m; cases m
    have e : h.var x = v := by rw [Head.var, List.getD_eq_getElem?_getD, m]; rfl
    exact e ▸ .var (List.getElem?_eq_some_iff.1 m).1
  · have e : h.arr x = v := by rw [Head.arr, List.getD_eq_getElem?_getD, m]; rfl
    exact e ▸ .arr (List.getElem?_eq_some_iff.1 m).1

theorem named {P : Program} {p : Proc} (top : Bool) (g : good p = true) (hC : ∀ q ∈ p.body.direct, q ∈ P.procs)
    (hT : ∀ t ∈ p.tables, t ∈ P.tables) (nd : ((items P).map (·.1)).Nodup) : Named P p top := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', ← name_eq, ← table_eq, ← own_names] at g
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := g
  have fr : ∀ u ∈ own p.head, _ := fun u hu => free_of (g2 u.1 (List.mem_map_of_mem hu))
  have ok : All p.head p.tables p.body.direct (declared p.head ++ (bodyOf p top).ids ++ (result p.head p.res).toList.flatMap (·.2.ids)) := by
    refine all_append.2 ⟨all_append.2 ⟨declared_ok, toS_ids (fun a ha => (fr _ (List.mem_append_right _ (arr_at ha))).2.1) _ _ _ _ g3
      (fun t ht => ?_) fun _ h => h⟩, ?_⟩
    · rw [Proc.tables, List.flatMap_cons]; exact List.mem_append_right _ ht
    · unfold result; split
      · exact All.nil
      · simp only [Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact toR_ids _ _ _ g4 fun t ht => by rw [Proc.tables, List.flatMap_cons]; exact List.mem_append_left _ ht
  have kind : ∀ u, Ok p.head p.tables p.body.direct u → u ∈ own p.head ∨ (u ∈ items P ∧ ∀ v ∈ own p.head, v.1 ≠ u.1) := fun u o => by
    have far : ∀ n ∈ p.tables.map tableName ++ p.body.direct.map (name ·.head.name), ∀ v ∈ own p.head, v.1 ≠ n :=
      fun n hn v hv e => not_mem_key (g5 _ (List.mem_map_of_mem hv)) (e ▸ hn)
    cases o with
    | var hx => exact .inl (var_own hx)
    | arr ha => exact .inl (List.mem_append_right _ (arr_at ha))
    | tab ht => exact .inr ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (hT _ ht))),
        far _ (List.mem_append_left _ (List.mem_map_of_mem ht))⟩
    | fn hq => exact .inr ⟨List.mem_append_right _ (List.mem_map_of_mem (hC _ hq)), far _ (List.mem_append_right _ (List.mem_map_of_mem hq))⟩
    | help hf => exact .inr ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf)),
        fun v hv e => (fr v hv).2.2 (e ▸ List.mem_append_right _ (List.mem_map_of_mem hf))⟩
  intro u hu
  refine ⟨fun v hv e => ?_, ?_⟩
  · rcases kind u (ok u hu) with a | a <;> rcases kind v (ok v hv) with b | b
    · rw [inj_on (nodup_of_key g1) u a v b e]
    · exact absurd e (b.2 u a)
    · exact absurd e.symm (a.2 v b)
    · rw [inj_on nd u a.1 v b.1 e]
  · have k := kind u (ok u hu)
    cases ok u hu with
    | var hx => exact ⟨(fr _ (var_own hx)).1, fun v hv e => by cases ok v hv <;> cases e; rfl⟩
    | arr ha => exact ⟨(fr _ (List.mem_append_right _ (arr_at ha))).1, List.mem_append_right _ (arr_at ha),
        fun v hv e => by cases ok v hv <;> cases e; rfl⟩
    | tab ht => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (hT _ ht)))
    | fn hq => exact List.mem_append_right _ (List.mem_map_of_mem (hC _ hq))
    | help hf => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf))

def globalsK (L E : List Proc) (T : List Table) : List String := T.map tableK ++ (L.map (nameK ·.head.name) ++ E.map (nameK ·.head.name))
theorem names_ok {L E : List Proc} {T : List Table} {P : Program} (h : Program.check E = .ok P)
    (h2 : ∀ p ∈ L ++ E, ∀ q ∈ p.body.direct, q ∈ L) (h4 : ∀ p ∈ L ++ E, ∀ t ∈ p.tables, t ∈ T)
    (g : ∀ p ∈ L ++ E, good p = true) (n : ((globalsK L E T).map key).Nodup) (f : (globalsK L E T).all freeK = true) : NamesMatch P := by
  have n := nodup_of_key n
  rw [globalsK, ← name_eq, ← table_eq] at n f
  have nL : (L.map (·.head.name)).Nodup := by
    have := (List.nodup_append.1 (List.nodup_append.1 n).2.1).1
    rw [show L.map (name ·.head.name) = (L.map (·.head.name)).map name by rw [List.map_map]; rfl] at this
    exact List.Pairwise.of_map name (fun _ _ h e => h (congrArg name e)) this
  obtain ⟨e, a, b, c⟩ := check_parts h h2 h4 nL
  have s := (b.sub tableName).append ((a.sub (name ·.head.name)).append (⟨id, fun _ => id⟩ : Sub (E.map (name ·.head.name)) _))
  have fr := fun x hx => free_of (List.all_eq_true.1 f x (s.2 x hx))
  have nd : ((items P).map (·.1) ++ P.entries.map (name ·.head.name)).Nodup := by
    rw [e, items, List.map_append, List.map_append, List.map_map, List.map_map, List.map_map, List.append_assoc, List.append_assoc]
    exact List.nodup_append.2 ⟨nodup_of_key helpers_nodup, s.1 n, fun x hx y hy e => (fr y hy).2.2 (e ▸ List.mem_append_right _ hx)⟩
  have sub : ∀ p ∈ P.procs ++ E, p ∈ L ++ E := fun p hp => List.mem_append.2 ((List.mem_append.1 hp).imp (a.2 p) id)
  have one := fun p hp top => named (P := P) (p := p) top (g p (sub p hp)) (c p hp).1 (c p hp).2 (List.nodup_append.1 nd).1
  refine ⟨fun p hp => one p (List.mem_append_left _ hp) _, fun p hp => one p (List.mem_append_right _ (e ▸ hp)) _, nd, fun x hx => (fr x ?_).1⟩
  rwa [e, List.map_append] at hx
end Threshold.Lang.Rust
