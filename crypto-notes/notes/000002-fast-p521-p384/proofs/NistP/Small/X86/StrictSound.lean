import NistP.Small.Check.Stub
import NistP.Small.Over
import Mathlib.Data.Nat.ModEq
import Isa.AbiJobsSound
import NistP.Machine.Strict.OrderSound
/-! # The stubs under Strict and Ordered -/
namespace NistP.Small.Stub
open Isa Isa.Core Isa.X86 Isa.Sym

/-- Nothing is said of the results: SecretOver states them. -/
def Kept (env : Env) (p : Program) (field : String) (i : Nat) (r : Run) : Prop :=
  PublicStrict env p (name field i) (args r) (stack r) (fun _ _ _ => True) ∧ PublicOrdered env p (name field i) (args r) (stack r) (fun _ _ _ => True) true

/-- p with more code -/
def more (p : Program) (code : List Instr) (labels : List (String × ℕ)) : Program := ⟨p.code ++ code, p.data, p.labels ++ labels⟩

theorem more_loaded {env p code labels} (h : Loaded env (more p code labels)) : Loaded env p := fun i ins e =>
  h i ins (by rw [more, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e])

theorem more_valid {env p code labels c f P} : Valid env p c f P → Valid env (more p code labels) c f P := fun ⟨T, h⟩ => ⟨T, fun β x s u L a b =>
  let ⟨n, s', r, q, e⟩ := h β x s u ⟨L.1, L.2, L.3, L.4⟩ ⟨a.1, a.2, a.3⟩ b
  ⟨n, s', r, ⟨q.1, q.2, q.3, q.4⟩, e⟩⟩

theorem ok_sound {env p code labels d field i r} {G : Calls} (hl : Loaded env (more p code labels)) (hp : ∀ i x, G.pre i x) (hu : ∀ u ∈ d.uses, u.Valid env p G)
    (s : joins (more p code labels) d (sig (more p code labels) field i r) = true)
    (h : orders (more p code labels) (name field i) (sig (more p code labels) field i r) = true) : Kept env (more p code labels) field i r := by
  simp only [orders, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨o, l⟩, f⟩ := h
  replace o : Strict.checkOrder Isa.Core.Instr.isLfence (more p code labels) (sig (more p code labels) field i r) 64 100000000 true := by
    simp only [Strict.checkOrder, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne]
    exact ⟨⟨⟨by decide, o.1.2⟩, o.1.1.2⟩, fun k hk => if e : k ∈ [8, 24, 40, 56] then .inr (List.all_eq_true.1 o.2 k e) else .inl (by have := o.1.1.1; simp only [List.mem_cons] at e; omega)⟩
  have S : SysV env (more p code labels) (sig (more p code labels) field i r) fun _ _ _ => True := by
    unfold joins at s
    obtain ⟨x, s⟩ := foundOk_elim s
    match x, s with
    | .ok j, s =>
      simp only [sysOk, Option.any_eq_true, Bool.and_eq_true] at s
      obtain ⟨x, e1, y, e2, ⟨k1, k2⟩, k⟩ := s
      have u (u) (h : u ∈ uses (more p code labels) d) := more_valid (code := code) (labels := labels) (hu u (List.mem_reverse.1 (List.mem_filter.1 h).1))
      refine Abi.sysV_of_cases 16 rfl (by decide) fun r a b => ?_
      rw [show r = 8 by omega]
      exact Abi.sysVAt_of_check (n := 0) (check_sound hl e1 u) (check_sound hl e2 u) k fun _ => ⟨calls_pre hp k1 _, fun _ _ => ⟨calls_pre hp k2 _, fun _ _ => trivial⟩⟩
  exact ⟨⟨_, l, Strict.strict_of_check hl S (Strict.check_of_checkOrder o), f⟩, _, l, Strict.ordered_of_check hl S o, f⟩

end NistP.Small.Stub
