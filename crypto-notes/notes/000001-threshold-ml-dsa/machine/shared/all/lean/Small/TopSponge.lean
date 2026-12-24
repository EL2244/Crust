import Small.TopLink
import Small.LowTop
import Small.TopHeap
import Small.TopShift
/-! The code of a hash function in the intermediate form. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

def Data.hcallee (D : Data) (S : Source) (f : Nat) : Option Callee := (D.hfn S f).map .proc
def hglobe (D : Data) (S : Source) (c : Call) (O : Oracle) (io : Nat) (m0 : Array Nat) : Globe :=
  ⟨D.cfg fun _ => none, ⟨O, c.P.code, io, fun _ => true, D.hcallee S⟩, D.tbl, S.H.map (·.2), c.rights.read, m0, c.P.work, c.P.work + c.work⟩
variable {D : Data} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {S : Source} {c : Call} {s0 : State} {ins : List Bytes}
theorem lookup_mem {α : Type} {l : List (Nat × α)} {f : Nat} {x : α} (h : l.lookup f = some x) : (f, x) ∈ l := by
  obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 h
  simp [e]
theorem hfn_ok (h : D.Ok vec S) {f : Nat} {q : Fn} (e : D.hfn S f = some q) :
    ∃ g i, D.frag f q = some g ∧ D.tbl f = some i ∧ ranked D.tbl i q = true ∧ Checked D.T D.image D.tbl i q g := by
  obtain ⟨p, e', -⟩ := Option.bind_eq_some_iff.1 e
  have k := h.hfns _ (lookup_mem e')
  simp only [Data.hfnOk, e, Option.isSome_iff_exists] at k
  obtain ⟨g, k⟩ := k
  obtain ⟨i, k1, k2, k3⟩ := checked_of k
  exact ⟨g, i, k, k1, k2, k3⟩
theorem hglobe_ok (hS : S.Ok) (h : D.Ok vec S) (hR : c.Ready s0 ins) (hI : c.I = D.image) (O : Oracle) {io : Nat} (hio : io < 2 ^ 64) :
    (hglobe D S c O io s0.mem).Ok := by
  have lay := hR.lay
  have tab : ∀ x ∈ S.H, ∀ T ∈ x.2.tables, (hglobe D S c O io s0.mem).tab T := fun x hx T hT =>
    tabAt_of hR (hI ▸ table_of (h.tabs x (List.mem_append_right _ hx) T hT))
  refine ⟨fun _ _ _ e => (nomatch e), fun p hp => ?_, ⟨lay.size, lay.write (inside_work (Nat.le_refl _) (Nat.le_refl _)), hio⟩, fun q hq => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    refine ⟨⟨fun q hq => ?_, fun y hy => ?_, fun e he T hT => tab x hx T (List.mem_flatMap.2 ⟨e, List.mem_cons_of_mem _ he, hT⟩),
      fun k => ?_⟩, fun T hT => tab x hx T (List.mem_flatMap.2 ⟨_, List.mem_cons_self, hT⟩)⟩
    · have e := (hS.inner x hx).2 q hq
      refine ⟨List.mem_map.2 ⟨_, lookup_mem e, rfl⟩, fun n => ?_⟩
      have e' : D.hfn S (key q.head.name) = fnOf (D.cfg fun _ => none) q := by simp [Data.hfn, Data.proc, e, n]
      cases e'' : fnOf (D.cfg fun _ => none) q with
      | none =>
        have k := h.hfns _ (lookup_mem e)
        simp [Data.hfnOk, e', e'', e, n] at k
      | some f =>
        obtain ⟨_, i, -, k1, k2, -⟩ := hfn_ok h (e'.trans e'')
        exact ⟨f, i, e'', by simp [hglobe, Data.hcallee, e', e''], k1, k2⟩
    · rw [(hS.inner x hx).1] at hy; cases hy
    · rw [(hS.quiet x hx).1] at k; cases k
  · refine ⟨(hR.ranges.2.2 q (by simp [show q ∈ c.rights.read from hq])).1, ?_⟩
    show apart q (c.P.work, c.P.work + c.work - c.P.work)
    rw [Nat.add_sub_cancel_left]
    exact apart_symm (hR.ranges.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self) q hq)
theorem hasher_wf (hS : S.Ok) {f : Nat} {d : Dom} {k : Nat} (e : S.H.lookup f = some (hasher d k)) :
    ∃ sc, (hasher d k).body.wf (hasher d k).head false [] [] = .ok sc := by
  have cl : ∀ p ∈ S.H.map (·.2), ∀ q ∈ p.body.direct, q ∈ S.H.map (·.2) := fun p hp q hq => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact List.mem_map.2 ⟨_, lookup_mem ((hS.inner x hx).2 q hq), rfl⟩
  have fi : ∀ p ∈ S.H.map (·.2), p.fine = true := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp; exact (hS.quiet x hx).2
  have m : hasher d k ∈ S.H.map (·.2) := List.mem_map.2 ⟨_, lookup_mem e, rfl⟩
  have := fi _ m
  rw [Proc.fine, Bool.and_eq_true, ← wf_here fi cl _ (cl _ m)] at this
  cases e : (hasher d k).body.wf (hasher d k).head false [] [] with
  | ok sc => exact ⟨sc, rfl⟩
  | error _ =>
    have := this.2
    rw [show List.range (hasher d k).head.nargs = [] from rfl, e] at this
    cases this

theorem mapM_bytes {s : Ir.St} {a n : Nat → Nat} : ∀ {l : List Nat} {ps : List Bytes}, l.mapM (fun j => bytesOf s (a j) (n j)) = some ps →
    ps = l.map (fun j => bytes s.mem (a j) (n j)) ∧ ∀ j ∈ l, inside (s.read ++ s.write) (a j) (n j) = true
  | [], _, e => by cases e; exact ⟨rfl, nofun⟩
  | j :: l, _, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨b, e1, bs, e2, e3⟩ := e
    cases e3
    obtain ⟨rfl, k⟩ := mapM_bytes e2
    unfold bytesOf at e1
    split at e1 <;> cases e1
    exact ⟨rfl, List.forall_mem_cons.2 ⟨‹_›, k⟩⟩
theorem passed_open : ∀ (z : List (Nat × Nat)) (ps : List Arr), (∀ p ∈ ps, p.size = none) → z.length = ps.length →
    passed z ps = z.flatMap fun r => [r.1, r.2]
  | [], [], _, _ => rfl
  | r :: z, p :: ps, h, e => by
    rw [passed, h p List.mem_cons_self, passed_open z ps (fun q hq => h q (List.mem_cons_of_mem _ hq)) (by simpa using e)]; rfl
theorem pairs (x : Nat → Nat) (n : Nat) : (List.range n).flatMap (fun j => [x (2 * j), x (2 * j + 1)]) = (List.range (2 * n)).map x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ]; simp
theorem args_eq {vs : List Nat} {n : Nat} (h : vs.length = n + 1) : vs.getD 0 0 :: (List.range n).map (fun j => vs.getD (j + 1) 0) = vs := by
  match vs, h with
  | v :: vs, h =>
    refine congrArg (v :: ·) (List.ext_getElem (by simpa using h.symm) fun i h1 h2 => ?_)
    simp [List.getD_eq_getElem?_getD, h2]
theorem hasher_arr' (d : Dom) (k j : Nat) (hj : j < k + 1) :
    ((hasher d k).head.arr j).w = .u8 ∧ ((hasher d k).head.arr j).out = (j == k) := by
  by_cases e : j = k
  · subst e; simp [Head.arr, hasher]
  · have : j < k := by omega
    simp [Head.arr, hasher, List.getElem?_append_left, this, e]

end Small
