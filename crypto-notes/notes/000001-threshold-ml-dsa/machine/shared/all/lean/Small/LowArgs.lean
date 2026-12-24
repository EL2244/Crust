import Small.LowFn
/-! The arguments of a call. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe}

theorem Passes.get {x d n} {s : Ir.St} : ∀ {cs rs as}, Passes x d n s cs rs as → rs.length = as.length ∧ cs.length = rs.length ∧
    ∀ (j : Nat) r, rs[j]? = some r → ∃ c a, cs[j]? = some c ∧ as[j]? = some a ∧ Leads c n d.fp s (spot x d r).1 r.len ∧
      (x.acc r.a).isSome ∧ (x.h.arr r.a).w = a.w ∧ (a.out → x.h.writable r.a)
  | [], [], [], _ => ⟨rfl, rfl, nofun⟩
  | c :: _, _ :: _, a :: _, h => ⟨congrArg (· + 1) h.2.get.1, congrArg (· + 1) h.2.get.2.1, fun j r e => match j, e with
    | 0, e => by cases e; exact ⟨c, a, rfl, rfl, h.1⟩
    | j + 1, e => h.2.get.2.2 j r e⟩
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim
theorem Regs.get {v : Lang.St} : ∀ {ys rs t}, Regs v ys rs t →
    ∀ (j : Nat) r, rs[j]? = some r → ∃ y, ys[j]? = some y ∧ r.a = y.a ∧ r.off + r.len ≤ (v.arr r.a).size
  | [], _, _, ⟨rfl, _⟩ => nofun
  | y :: _, _, _, ⟨_, _, _, _, ⟨_, _, _, _, a, b, _⟩, k, rfl, _⟩ => fun j r e => match j, e with
    | 0, e => by cases e; exact ⟨y, rfl, a, a ▸ b⟩
    | j + 1, e => k.get j r e
theorem arr_param {g : Head} {j : Nat} {a : Arr} (h : g.params[j]? = some a) : g.arr j = a ∧ g.writable j = a.out := by
  have l := (List.getElem?_eq_some_iff.1 h).1
  have e : g.arr j = a := by simp [Head.arr, List.getD_eq_getElem?_getD, List.getElem?_append_left l, h]
  exact ⟨e, by simp [Head.writable, e, Nat.not_le.2 l]⟩
theorem spot_getD {x d} {rs : List Region} {j : Nat} {r} (h : rs[j]? = some r) : ((rs.map (spot x d)).map (·.1)).getD j 0 = (spot x d r).1 := by
  simp [List.getD_eq_getElem?_getD, h]
/-- The arguments that a call passes. -/
theorem args_of_passes {x n d bl ρ m} {s s' : Ir.St} {g : Head} {args : List Expr} {vs arrs cs rs n' t} (h : Rel G x n d bl ρ m s)
    (hn : args.length = g.nargs ∧ g.nargs ≤ g.vars.length ∧ once arrs g.params = true) (hv : vs.length = args.length)
    (hw : ∀ j < vs.length, vs.getD j 0 < (g.vars.getD j ⟨"", .u64, .sec⟩).w.lim) (hr : Regs (ρ.view m) arrs rs t)
    (hp : Passes x d n' s' cs rs g.params) (hf : g.fits vs.length (rs.map (·.len)) = true) :
    Args g bl vs (rs.map ρ.ptr) ((rs.map (spot x d)).map (·.1)) m := by
  obtain ⟨l1, -, pg⟩ := hp.get
  refine ⟨⟨hv.trans hn.1, hn.2.1, by simpa using l1, by simp⟩, hw, fun j r e0 => ?_, by rw [List.map_map]; exact hf,
    Apart.enter (vs := vs) h.alias ⟨l1, fun r hr' => ?_, fun j p r e1 e2 o => ?_⟩⟩
  · rw [List.getElem?_map] at e0
    obtain ⟨r0, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨c, a, -, e2, -, ac, w, o⟩ := pg j r0 e
    obtain ⟨_, -, -, inb⟩ := hr.get j r0 e
    rw [(arr_param e2).1, spot_getD e, ← w]
    exact (h.slice ac inb).weaken o
  · obtain ⟨j, e⟩ := List.getElem?_of_mem hr'
    obtain ⟨_, -, -, inb⟩ := hr.get j r e
    exact inb
  · obtain ⟨c, a, -, e3, -, -, -, wr⟩ := pg j r e2
    obtain rfl : p = a := Option.some.inj (e1.symm.trans e3)
    obtain ⟨y, ey, ya, -⟩ := hr.get j r e2
    refine ⟨wr o, fun i r' e' ne => ?_⟩
    obtain ⟨y', ey', ya', -⟩ := hr.get i r' e'
    have := List.all_eq_true.1 hn.2.2 (y, p) (List.mem_of_getElem? (i := j) (by simp [List.getElem?_zip_eq_some, ey, e1]))
    rw [ya, ya']
    exact once_of_filter (by simpa [o] using this) ey ey' ne

end Small
