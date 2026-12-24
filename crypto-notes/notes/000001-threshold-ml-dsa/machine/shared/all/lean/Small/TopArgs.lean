import Small.LowFace
/-! The number of arguments of the body of an entry. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

theorem paramAcc_length (ps : List Arr) : ∀ (v : Nat) (l : List (Nat × Nat)), ps.length ≤ l.length →
    ((ps.zip l).flatMap fun (p, a, n) => if p.size.isSome then [a] else [a, n]).length = (paramAcc ps v).2.1.length := by
  induction ps with
  | nil => exact fun _ _ _ => rfl
  | cons p ps ih =>
    intro v l hl
    match l, hl with
    | x :: l, hl =>
      have hl : ps.length ≤ l.length := by simpa using hl
      rw [List.zip_cons_cons, List.flatMap_cons, List.length_append, paramAcc]
      cases e : p.size with
      | none => simp only [e, ih (v + 2) l hl, Option.isSome_none, Bool.false_eq_true, if_false, List.length_cons, List.length_nil]; omega
      | some k => simp only [e, ih (v + 1) l hl, Option.isSome_some, if_true, List.length_cons, List.length_nil]; omega
theorem lens_six {p : Proc} {c : Call} {s0 ins} {O : Oracle} (hR : c.Ready s0 ins) (hs : p.shape = true)
    (hn : Ev.fault ∉ trace O p ins) : c.lens.length = 6 := by
  simp only [Proc.shape, Bool.and_eq_true, beq_iff_eq] at hs
  have six : p.head.params.length = 6 := by simpa using congrArg List.length hs.1.2
  cases e : p.head.fits 0 (ins.map (·.length))
  · rw [trace_of_not_fits _ _ _ e] at hn; exact absurd List.mem_cons_self hn
  · simp only [Head.fits, Bool.and_eq_true, beq_iff_eq] at e
    rw [hR.lens.1, e.1.2, six]
theorem params_length {C : Cfg} {p : Proc} {c : Call} {y n ps} {q : Fn} {s0 ins} (hh : c.head = p.head)
    (hy : frameOf C true p.head p.body = some (y, n, ps)) (hq : q.ps = ps) (hR : c.Ready s0 ins) (hs : p.shape = true)
    (h6 : c.lens.length = 6) : (c.P.io :: c.args.drop 2).length = q.ps.length := by
  simp only [Proc.shape, Bool.and_eq_true, beq_iff_eq] at hs
  have six : p.head.params.length = 6 := by simpa using congrArg List.length hs.1.2
  have d := hR.lens.2.1
  simp only [frameOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at hy
  obtain ⟨_, -, e⟩ := hy
  cases e
  have k := paramAcc_length p.head.params (1 + p.head.vars.length) (c.P.arr.zip c.lens) (by rw [List.length_zip]; omega)
  rw [hq, List.length_append, List.length_range, hs.1.1.1, ← k, ← hh]
  show _ + 1 = 1 + 0 + _
  rw [Nat.add_comm]; rfl

end Small
