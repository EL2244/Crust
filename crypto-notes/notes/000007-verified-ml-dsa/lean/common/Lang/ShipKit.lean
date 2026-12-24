import Lang.PrintOnce
/-! The static check of a list E of entries, cut into facts that the kernel evaluates quickly. -/
namespace MlDsa.Lang.Kit
variable (E : List Proc)

/-- One procedure for each name. -/
def gather (l : List (Nat × Proc)) : Stmt → List (Nat × Proc)
  | .seq a b | .ite _ a b => gather (gather l a) b
  | .for _ _ _ b => gather l b
  | .call g body res .. => if (l.lookup (key g.name)).isSome then l else (key g.name, ⟨g, body, res⟩) :: gather l body
  | _ => l
def known : List (Nat × Proc) := E.foldl (fun l p => gather l p.body) []
def procs : List Proc := (known E).map (·.2)
def sites : List Proc := (procs E ++ E).flatMap (·.body.direct)
def uses : List Table := (procs E ++ E).flatMap (·.tables)
/-- One table for each name. -/
def tabs : List (Nat × Table) := (uses E).foldl (fun l t => if (l.lookup (key t.name)).isSome then l else (key t.name, t) :: l) []
def globals : List String := ((tabs E).map (·.2)).map (·.name) ++ (procs E ++ E).map (·.head.name)
def apart (p : Proc) : Bool := p.head.names.all fun n =>
  !((globals E).map key).contains (key n) || !((p.tables.map (·.name) ++ p.body.called).map key).contains (key n)

theorem not_mem {l : List String} {n : String} (h : (!(l.map key).contains (key n)) = true) : n ∉ l := fun m => by
  rw [List.contains_iff_mem.2 (List.mem_map_of_mem m)] at h; cases h

theorem ok (f0 : (share (procs E) 0).all (·.fine) = true) (f1 : (share (procs E) 1).all (·.fine) = true)
    (f2 : (share (procs E) 2).all (·.fine) = true)
    (hs : (sites E).map (fun q => (known E).lookup (key q.head.name)) = (sites E).map some)
    (hu : (uses E).map (fun t => (tabs E).lookup (key t.name)) = (uses E).map some)
    (ht : E.all (·.top) = true) (hn : ((globals E).map key).Nodup) (ha : (procs E ++ E).all (apart E) = true) :
    (Program.check E).isOk = true :=
  check_ok (all_shares fun k hk => match k, hk with | 0, _ => f0 | 1, _ => f1 | 2, _ => f2)
    (fun p hp q hq => found hs q (List.mem_flatMap.2 ⟨p, hp, hq⟩)) (List.all_eq_true.1 ht)
    (fun p hp t h => found hu t (List.mem_flatMap.2 ⟨p, hp, h⟩)) (nodup_of_key hn)
    fun p hp n h => (Bool.or_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 ha p hp) n h)).imp not_mem not_mem

end MlDsa.Lang.Kit
