import Spec.Stack
import Witness.Caller

/-!
# What the stack claims give a caller

At all addresses, a call that is safe in the form of a `_SAFE` claim, with the regions that it writes
outside the code, has the stack pointer at the low end of the frame between any two accesses or
branches.
-/

namespace FrodoAsm.Witness.StackClaims

open Caller Isa.Core
open Isa (W stepM runM)

/-- Some step accesses memory or branches. -/
def Busy (es : List Event) : Prop := ∃ e ∈ es, e.size ≠ 0 ∨ e.leaks ≠ []

/-- The call from `s` returns to `ra`. At each step before it comes to `last` the stack pointer is
`top` or `low`, and it is `low` if the run is busy up to and with the step and again from it on. At
`last` it is `top`. -/
def Held (p : Cpu) (last ra top low : W) (s : State) : Prop :=
  ∀ u, ∃ n t es, runM p.fetch watched n u s = some (t, es) ∧ t.rip = ra ∧
    ∀ j, j ≤ n → (∀ e ∈ es.take j, e.rip ≠ last) →
      ∃ r, runM p.fetch watched j u s = some (r, es.take j) ∧ (r.rip = last → r.reg p.sp = top) ∧
        (r.rip ≠ last → j < n → (r.reg p.sp = top ∨ r.reg p.sp = low) ∧
          ∀ m, j + m ≤ n → (∀ e ∈ (es.drop j).take m, e.rip ≠ last) →
            Busy (es.take (j + 1)) → Busy ((es.drop j).take m) → r.reg p.sp = low)

theorem split {f o n u s t es} (h : runM f o n u s = some (t, es)) {j : Nat} (hj : j ≤ n) :
    ∃ r, runM f o j u s = some (r, es.take j) ∧
      runM f o (n - j) (fun i => u (i + j)) r = some (t, es.drop j) := by
  induction j generalizing n u s es with
  | zero => exact ⟨s, rfl, h⟩
  | succ j ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold runM at h
    split at h
    · cases h
    next a =>
      split at h
      · cases h
      next b =>
        cases h
        obtain ⟨r, c, d⟩ := ih b (by omega)
        exact ⟨r, by simp only [runM, a, c, List.take_succ_cons], by
          rw [Nat.add_sub_add_right]; exact d⟩

theorem not_quiet {es : List Event} (h : Busy es) : ¬quiet es := fun q =>
  let ⟨e, he, h⟩ := h
  h.elim (· (q e he).1) (· (q e he).2)

variable {c : Convention} {p : Cpu} {ret mc : List (BitVec 8)} {args : List W} {k : Nat}
  {pc sp ra : W} {rr ws : List Region} {s : State}

theorem before_last_of {es fs : List Event} {last : W} {code : Region} (h : inbounds es rr ws)
    (hw : ∀ r ∈ ws, no_overlap code r) (sub : fs ⊆ es) (hl : ∀ e ∈ fs, e.rip ≠ last) :
    before_last code last fs := fun e he => ⟨hl e he, fun st i hi j hj a => by
  obtain ⟨r, hr, hc⟩ := h e (sub he) (by dsimp only at hj; omega)
  obtain ⟨l, hl, b⟩ := hc j hj
  exact hw r (by simpa [st] using hr) i hi l hl (a.trans b)⟩

theorem held (hc : Serves c p) (h : frame_held c ret mc k) (call : Call p mc args pc sp ra s)
    (safe : Returns p ws sp ra (fun _ es => inbounds es rr ws) s)
    (hw : ∀ r ∈ ws, no_overlap (pc, mc.length) r) :
    Held p (pc + N (mc.length - ret.length)) ra sp (sp - N k) s := by
  intro u
  obtain ⟨n, t, es, run, rip, -, -, -, hb⟩ := safe u
  refine ⟨n, t, es, run, rip, fun j hj hl => ?_⟩
  obtain ⟨r, a, b⟩ := split run hj
  obtain ⟨code, place, rfl, rfl, -, -⟩ := call
  have := h.2 s _ rfl ((bytes_eq ..).trans code) (hc.align ▸ place.1) j u r _ (hc.fetch ▸ a)
    (before_last_of hb hw (List.take_subset ..) hl)
  rw [hc.sp, hc.fetch] at this
  refine ⟨r, a, this.1, fun hr hn => ?_⟩
  obtain ⟨r', one, -⟩ := split b (j := 1) (by omega)
  unfold runM at one
  split at one
  · cases one
  next t' e step =>
    have he : es.take (j + 1) = es.take j ++ [e] := by
      rw [List.take_add, ← (Prod.mk.inj (Option.some.inj one)).2]
    have := this.2 _ _ _ hr step
    refine ⟨this.elim .inr fun x => .inl x.1, fun m hm hl' x y => this.elim id fun z => ?_⟩
    obtain ⟨_, rest, -⟩ := split b (j := m) (by omega)
    exact z.2.elim (absurd · (not_quiet (he ▸ x))) fun q => absurd (q _ _ _ _ rest (before_last_of hb hw
      (fun _ a => List.drop_subset _ _ (List.take_subset _ _ a)) hl')) (not_quiet y)

theorem of_stack_held_x86 {E} (h : X86.stack_held mc k) (c : Call x86 mc args pc sp ra s)
    (safe : call_safe X86.convention mc pc sp ra args rr ws E)
    (hw : ∀ r ∈ ws, no_overlap (pc, mc.length) r) :
    [0xc3] <:+ mc ∧ Held x86 (pc + N (mc.length - 1)) ra sp (sp - N k) s :=
  ⟨h.1, held x86_served h c ((returns_of_safe x86_served safe c).imp within_self fun _ _ q => q.2) hw⟩

theorem of_stack_held_arm {E} (h : Arm.stack_held mc k) (c : Call arm mc args pc sp ra s)
    (safe : call_safe Arm.convention mc pc sp ra args rr ws E)
    (hw : ∀ r ∈ ws, no_overlap (pc, mc.length) r) :
    [0xc0, 0x03, 0x5f, 0xd6] <:+ mc ∧ Held arm (pc + N (mc.length - 4)) ra sp (sp - N k) s :=
  ⟨h.1, held arm_served h c ((returns_of_safe arm_served safe c).imp within_self fun _ _ q => q.2) hw⟩

end FrodoAsm.Witness.StackClaims
