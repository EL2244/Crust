import Sponge.LowSwap
import Sponge.LowPerm
/-! The hash functions and their callees, over the table. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir Classical
variable {D : Data} {S : Source} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {π : Sponge.St → Sponge.St} {k : Nat}

theorem hasher_name (d : Dom) (k : Nat) : (hasher d k).head.name ≠ "keccak_f" := fun e => by
  have := congrArg (·.toList.head?) e
  cases d <;> simp [hasher, domName, String.toList_append] at this
theorem proper_in (hS : S.Ok) (hK : S.H.lookup kf = some Kp.keccak_f) (c : Stmt) (h : ∀ q ∈ c.direct, S.H.lookup (key q.head.name) = some q) : c.Proper := by
  induction c with
  | seq a b iha ihb => exact ⟨iha fun q m => h q (List.mem_append_left _ m), ihb fun q m => h q (List.mem_append_right _ m)⟩
  | ite c a b iha ihb => exact ⟨iha fun q m => h q (List.mem_append_left _ m), ihb fun q m => h q (List.mem_append_right _ m)⟩
  | «for» i lo hi b ih => exact ih h
  | call g b res x args arrs ih =>
    have e := h _ List.mem_cons_self
    refine ⟨fun n => ?_, ih (hS.inner _ (lookup_mem e)).2⟩
    have l := hK
    rw [kf, ← n] at l
    exact Option.some.inj (e.symm.trans l)
  | _ => trivial
theorem proper_of (hS : S.Ok) (hK : S.H.lookup kf = some Kp.keccak_f) {x : Nat × Proc} (hx : x ∈ S.H) : x.2.body.Proper := proper_in hS hK _ (hS.inner x hx).2
theorem inline_proc {p : Proc} (h : p.body.Proper) (hn : p.head.name ≠ "keccak_f") :
    inline (p.on π).head (p.on π).body = inline p.head p.body := by
  rw [Proc.on, on_other hn]; simp only [inline, loops_with table_loops h]
theorem inline_kf : inline (Kp.keccak_f.on π).head (Kp.keccak_f.on π).body = false := by
  rw [kf_on]; simp only [inline, table_loops, Bool.not_true, Bool.and_false]
theorem fnOf_kf : fnOf (D.cfgOn π) (Kp.keccak_f.on π) = some (permFn π) := by rw [fnOf, vec_kf]; rfl
theorem hfnOn_other (hS : S.Ok) (hK : S.H.lookup kf = some Kp.keccak_f) {f : Nat} (hf : f ≠ kf) : D.hfnOn S π f = D.hfn S f := by
  unfold Data.hfnOn Data.hfn Data.proc
  rw [lookup_map (fun p : Proc => p.on π)]
  cases e : S.H.lookup f with
  | none => rfl
  | some p =>
    have m := lookup_mem e
    have n : p.head.name ≠ "keccak_f" := fun n => hf (by rw [kf, ← n]; exact hS.keys _ (List.mem_append_right _ m))
    have pr := proper_of hS hK m
    simp only [Option.map_some, Option.bind_some, inline_proc pr n, fnOf_on pr n]
theorem hfnOn_kf (hK : S.H.lookup kf = some Kp.keccak_f) : D.hfnOn S π kf = some (permFn π) := by
  unfold Data.hfnOn Data.proc
  rw [lookup_map (fun p : Proc => p.on π), hK]
  simp only [Option.map_some, Option.bind_some, inline_kf, fnOf_kf, Bool.false_eq_true, if_false]

theorem fold_calls (l : List Sponge.St) : (l.foldr (fun x => Code.seq (permAt π x)) .skip).calls = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldr_cons, Code.calls, ih]; rfl
theorem perm_ranked (tbl : Nat → Option Info) (i : Info) : ranked tbl i (permFn π) = true := by
  simp only [ranked, permFn, Code.calls, fold_calls, List.append_nil, List.all_nil, Bool.and_true]
  exact decide_eq_true (Nat.zero_le _)
theorem hit_tables (x : Sponge.St) : (hit x).tables = [] := by
  unfold hit
  induction List.range 25 with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons, Expr.tables, ih]; rfl
theorem pick_tables (i : Nat) (l : List Sponge.St) : (pick π i l).tables = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [pick, Expr.tables, ih, hit_tables]; rfl
/-- A statement without calls, tables, hash functions and calls of the caller. -/
def Bare (c : Stmt) : Prop := c.direct = [] ∧ c.hashes = [] ∧ c.speaks = false ∧ ∀ e ∈ c.exprs, e.tables = []
theorem Bare.seq {a b : Stmt} (h : Bare a) (h' : Bare b) : Bare (.seq a b) :=
  ⟨by rw [Stmt.direct, h.1, h'.1]; rfl, by rw [Stmt.hashes, h.2.1, h'.2.1]; rfl, by rw [Stmt.speaks, h.2.2.1, h'.2.2.1]; rfl,
    fun e he => (List.mem_append.1 he).elim (h.2.2.2 e) (h'.2.2.2 e)⟩
theorem Bare.fold {f : Nat → Stmt} (h : ∀ j, Bare (f j)) (l : List Nat) : Bare (l.foldr (fun j => .seq (f j)) .skip) := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl, nofun⟩
  | cons j l ih => exact (h j).seq ih
theorem table_bare : Bare (table π) := by
  refine Bare.seq ⟨rfl, rfl, rfl, by simp [Stmt.exprs, Expr.tables]⟩ (Bare.seq (.fold (fun j => ?_) _) (.fold (fun j => ?_) _))
  · exact ⟨rfl, rfl, rfl, by simp [Stmt.exprs, Expr.tables]⟩
  · exact ⟨rfl, rfl, rfl, by simp [Stmt.exprs, Expr.tables, pick_tables]⟩

noncomputable def hglobeOn (D : Data) (S : Source) (π : Sponge.St → Sponge.St) (c : Call) (O : Oracle) (io : Nat) (m0 : Array Nat) : Globe :=
  ⟨D.cfgOn π, ⟨O, c.P.code, io, fun _ => true, D.hcalleeOn S π⟩, D.tbl, S.H.map (·.2.on π), c.rights.read, m0, c.P.work, c.P.work + c.work⟩
variable {c : Call} {s0 : State} {ins : List Bytes}
theorem hglobeOn_ok (hS : S.Ok) (h : D.Ok vec S) (hK : S.H.lookup kf = some Kp.keccak_f) (hT : ∃ i, D.tbl kf = some i) (hR : c.Ready s0 ins) (hI : c.I = D.image) (O : Oracle) {io : Nat}
    (hio : io < 2 ^ 64) : (hglobeOn D S π c O io s0.mem).Ok := by
  have old := hglobe_ok hS h hR hI O hio
  refine ⟨fun p q g e => ?_, fun p hp => ?_, old.size, old.read⟩
  · have e : (if p = Kp.keccak_f.on π then some (permFn π, permFlow) else none) = some (q, g) := e
    split at e <;> cases e
    rename_i n
    exact .inr (n ▸ perm_mapOk)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    obtain ⟨o1, o2⟩ := old.procs x.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
    refine ⟨?_, o2⟩
    by_cases n : x.2.head.name = "keccak_f"
    · have b := table_bare (π := π)
      rw [show (x.2.on π).body = table π from if_pos n]
      exact ⟨by rw [b.1]; nofun, by rw [b.2.1]; nofun, fun e he => by rw [b.2.2.2 e he]; nofun, by rw [b.2.2.1]; nofun⟩
    · rw [show (x.2.on π).body = x.2.body.on π from if_neg n]
      refine ⟨fun q' hq' => ?_, by rw [hashes_on, (hS.inner x hx).1]; nofun, by rw [exprs_on]; exact o1.tabs,
        by rw [speaks_on, (hS.quiet x hx).1]; nofun⟩
      rw [direct_on] at hq'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
      have e := (hS.inner x hx).2 q hq
      refine ⟨List.mem_map.2 ⟨_, lookup_mem e, rfl⟩, fun il => ?_⟩
      by_cases n' : key q.head.name = kf
      · obtain rfl : q = Kp.keccak_f := Option.some.inj (e.symm.trans (n' ▸ hK))
        obtain ⟨i, hi⟩ := hT
        refine ⟨_, i, fnOf_kf, ?_, hi, perm_ranked _ _⟩
        show (D.hfnOn S π kf).map _ = _
        rw [hfnOn_kf hK]; rfl
      · have n2 : q.head.name ≠ "keccak_f" := fun z => n' (by rw [z]; rfl)
        have pr := proper_of hS hK (lookup_mem e)
        rw [inline_proc pr n2] at il
        obtain ⟨f, i, a1, a2, a3, a4⟩ := (o1.calls q hq).2 il
        refine ⟨f, i, (fnOf_on pr n2).trans a1, ?_, a3, a4⟩
        show (D.hfnOn S π (key q.head.name)).map _ = _
        rw [hfnOn_other hS hK n']; exact a2
end Small
