import LedgerRules.SortRoundedAnchors
import LedgerRules.EntryPerCellMemo
/-! The sorting form's privacy on asks padded to whole cells. A void enters the games as a 0-value output to an honest account s
    that never credits, spends or pays (its pk may be revealed); the memo as 3 + w c atoms. The leak reads c alone for n and memo length. -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion
section
variable (P : Par) (s : Acct) (w : Nat)
/-- cells of the lean ask: inputs, and outputs that are no void, less the change -/
def cOf (i : List (Acct × NRef)) (o : List (Option Acct × Nat × Nat)) : Nat := Vs.cells P i.length ((o.filter (·.1 != some s)).length - 1)
def cell (x : List Ev) : Bool := x.all fun
  | .plan _ p _ i o _ _ chg _ len .. => i.length + o.length == P.C * cOf P s i o && len == 3 + w * cOf P s i o &&
      o.all (fun y => y.1 != some s || y.2.1 == 0) && p != s.1 && chg != some s
  | .credit a .. | .deliver a .. | .ask _ a .. => a.1 != s.1
  | .reveal (.pak a) | .reveal (.host a) => a.1 != s.1 | .reveal (.seed p) | .reveal (.disk p _) => p != s.1 | _ => true
variable (C : List Role) (x : List Ev)
def packC (r fee an : Nat) : List (Acct × NRef) × List (Option Acct × Nat × Nat) × Int × Nat × Option Acct × Nat × Ext × List Nat → Doc Nat
  | (i, o, pub, cap, chg, _, e, pm) => let c := cOf P s i o
    .list [.w (3 * r), .n (P.C * c : Nat), .n pub, .n fee, .n (3 + w * c : Nat), .n e.coin, .n e.till, .n an, .list ((o.zipIdx.filter (·.1.1.isNone)).map fun y =>
      .list [shHk x r y.2, .n y.1.2.1, .n (pm.idxOf (i.length + y.2))]), if chg.isNone then .list [shHk x r o.length, .n cap] else .nil]
def shPackC (v : Nat) : Doc Nat := (x.findSome? fun
  | .prove v' r fee _ an .. => if v == v' then (shPlan x r).map (packC P s w x r fee an) else none | _ => none).getD (.w (3 * v + 2))
def shEntC : Ev → Doc Nat
  | .send v u => if u.any C.contains then .cons (.n 1) (.cons (shRoles C u) (shPackC P s w x v)) else .nil
  | .block _ par _ vs fs hon _ => .cons (.n 2) (.cons (.bag (fs.filterMap fun f => f.plan.map fun r => .w (3 * r)))
      (if hon then .cons (.n par) (.list (vs.map (shPackC P s w x))) else .nil))
  | .agg v _ tip op args _ => .cons (.n 9) (.list [.w (3 * v + 2), match op with | .merge => .n 0 | .cut => .n 1 | .lift d => .list [.n tip, .n d],
      .list (args.map (shPackC P s w x))])
  | e => shEnt C x e
/-- shapeM with C c for the action count and 3 + w c for the memo length -/
def shapeC : Leak := fun C x => .list (x.map (shEntC P s w (.chain :: C) x))
variable {P s w x}
theorem pack_eq (h : cell P s w x = true) : shPackC P s w x = shPack x := by
  have k : ∀ r f a, (shPlan x r).map (packC P s w x r f a) = (shPlan x r).map (packD x r f a) := fun r f a => by
    cases e : shPlan x r with
    | none => rfl
    | some y =>
      obtain ⟨u, m, t⟩ := List.exists_of_findSome?_eq_some e
      have := List.all_eq_true.1 h u m
      cases u with
      | plan =>
        dsimp only at t; split at t
        · cases t; simp only [Bool.and_eq_true, beq_iff_eq] at this
          simp only [Option.map_some, packC, packD, ← this.1.1.1.1, ← this.1.1.1.2, Int.natCast_add]
        · cases t
      | _ => cases t
  funext v; simp only [shPackC, shPack, k]; rfl
theorem shape_cell (h : cell P s w x = true) : shapeC P s w C x = shapeM C x := by
  refine congrArg Doc.list (List.map_congr_left fun e _ => ?_)
  cases e <;> first | rfl | (simp only [shEntC, shEnt, pack_eq h] <;> rfl)
end
section
variable {D : Design} {mde : Mode} {B : List Ev → Bool} {L L' : Leak}
theorem law_congr {a C} (e : ∀ x, B x = true → L' C x = L C x) (h : LawAt D mde B L a C) : LawAt D mde B L' a C := by
  have g : ∀ p : Play D a C, p.good mde B = true → L' C p.x = L C p.x := fun p k => e _ (Bool.and_eq_true_iff.1 k).2
  have fr : ∀ p q : Play D a C, q.good mde B = true → LedgerRules.Fr mde B L' p q = LedgerRules.Fr mde B L p q := fun p q k => funext fun _ => propext
    (exists_congr fun r => and_congr_right fun _ => and_congr_right fun t => by rw [g q k, g r t])
  refine ⟨fun p q u v l => ?_, fun p q u v l t => ?_⟩ <;> rw [g p u, g q v] at l
  · exact (h.1 p q u v l).imp_left fun f t => let ⟨r, a, b, c, d⟩ := f t; ⟨r, a, b, by rwa [g p u, g r b], d⟩
  · rw [fr p p u, fr p q v]; exact h.2 p q u v l t
theorem all_congr (e : ∀ C x, B x = true → L' C x = L C x) (h : All D mde B L) : All D mde B L' :=
  ⟨⟨fun a C => (law_congr (e C) ⟨h.1.1 a C, h.1.2 a C⟩).1, fun a C => (law_congr (e C) ⟨h.1.1 a C, h.1.2 a C⟩).2⟩,
    fun a C p q u v l => h.2 a C p q u v (by rwa [← e C _ (Bool.and_eq_true_iff.1 u).2, ← e C _ (Bool.and_eq_true_iff.1 v).2])⟩
end
variable {P : Par} {two : Bool} (d : Dials P two) (R : Nat) (ow : P.own = false) (s : Acct) (w : Nat)
include d ow
/-- the four notions at shape = c -/
theorem four_cell (a C) :
    let Law (B : List Ev → Bool) := LawAt (designS P two R) .fresh (fun x => cell P s w x && B x && rigid C x.reverse) (shapeC P s w) a C
    Law (wide hostileEv) ∧ Law (wide fun _ => false) ∧
    Law (wide fun | .reveal (.note (.chg ..)) => false | .reveal (.note _) => true | e => hostileEv e) ∧
    Law (fun x => pastLists x && wide (fun | .ask _ _ _ _ _ _ ok => ok | .absorb .. => true | e => hostileEv e) x) ∧ Law (wide allowAll) := by
  intro Law
  have an := @Bool.and_eq_true_iff
  have f : ∀ {B : List Ev → Bool}, _ → Law B := law_congr fun _ h => shape_cell C (an.1 (an.1 h).1).1
  have h := four d R ow (cell P s w) a C
  exact ⟨f h.1, f h.2.1, f h.2.2.1, f h.2.2.2.1, f h.2.2.2.2⟩
/-- honest runs with unseen merges, whole runs: unseen_all at shape = c -/
theorem unseen_cell [Lives P two R] : All (designS P two R) .fresh (fun x => cell P s w x && allPre (wide allowAll) x && inPool (dialOf P two R) x) (shapeC P s w) :=
  have an := @Bool.and_eq_true_iff
  all_congr (fun C _ h => shape_cell C (an.1 (an.1 h).1).1) (unseen_all d R false ow (cell P s w)).1
/-- the node -/
theorem node_cell (em a C) : let B x := cell P s w x && wide allowAll x && rigid C x.reverse
    LawAt (designV P two R em) .fresh (cook em B) (shapeC P s w) a C ∧ LawAt (designN P two R em none) .fresh (chain C (cook em B)) (shapeC P s w) a C := by
  intro B
  have f : ∀ x, cook em B x = true → cell P s w x = true := fun x h => by simp only [cook, B, Bool.and_eq_true] at h; tauto
  exact (four_rej d R em ow (cell P s w) a C).imp (law_congr fun x h => shape_cell C (f x h)) (law_congr fun x h => shape_cell C (f x (Bool.and_eq_true_iff.1 h).1))
omit d ow
/-- Build's request is in the class's form: i inputs, change, k payees, voids to C c -/
theorem req_len {W} [DecidableEq W] {o : Ops W} {V : Vs W} {au vr x r ck j ys q} (c : 0 < P.C) (h : V.req o P au vr x r = some (ck, j, ys, q)) :
    q.ins = r.ins ∧ q.ins.length + q.outs.length = P.C * Vs.cells P r.ins.length r.«to».length ∧
    ∀ y ∈ q.outs.drop (r.«to».length + 1), y.1 = zero o ∧ y.2.1 = 0 := by
  simp only [Vs.req, PS.req, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, ⟨_, _, rfl⟩, _, _, _, rfl⟩ := h
  have : r.ins.length + r.«to».length + 1 ≤ P.C * Vs.cells P r.ins.length r.«to».length := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_max_right ..))
    have := Nat.div_add_mod (r.ins.length + r.«to».length + 1 + P.C - 1) P.C
    have := Nat.mod_lt (r.ins.length + r.«to».length + 1 + P.C - 1) c
    unfold Par.cells; omega
  refine ⟨rfl, by simp; omega, ?_⟩
  dsimp only; rw [List.drop_left' (by simp)]; exact List.forall_mem_map.2 fun _ _ => ⟨rfl, rfl⟩
end LedgerRules.Sort
#print axioms LedgerRules.Sort.four_cell
#print axioms LedgerRules.Sort.unseen_cell
#print axioms LedgerRules.Sort.req_len
#print axioms LedgerRules.Sort.node_cell
