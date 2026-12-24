import Sponge.FullLow
import Sponge.FullFace
import Sponge.Hash
import Sponge.FullShaIr
/-! The hash functions with the code of kem_sha among them. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {D : Data} {S : Source} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {k : Nat}

def Source.plus (S : Source) : Source := ⟨[], [], S.H ++ [(ks, KCode.kem_sha)]⟩
theorem plus_old {f p} (h : S.H.lookup f = some p) : S.plus.H.lookup f = some p := by simp only [Source.plus, List.lookup_append, h, Option.some_or]
theorem plus_new (h : S.H.lookup ks = none) : S.plus.H.lookup ks = some KCode.kem_sha := by
  simp only [Source.plus, List.lookup_append, h, Option.none_or, List.lookup_cons, beq_self_eq_true]
theorem found {α : Type} {l : List (Nat × α)} {x : Nat × α} (h : x ∈ l) : ∃ p, l.lookup x.1 = some p := by
  cases e : l.lookup x.1 with
  | some p => exact ⟨p, rfl⟩
  | none => have := List.lookup_eq_none_iff.1 e x h; simp at this
theorem sha_direct : KCode.kem_sha.body.direct = (hasher .shake256 2).body.direct := by kernel_rfl
theorem real_name : KCode.kem_sha.head.name ≠ "keccak_f" := by decide
theorem plus_ok (hS : S.Ok) (h : D.Ok vec S) (hF : D.FullOk vec S) : S.plus.Ok := by
  obtain ⟨a, ha⟩ := hF.two .shake256 (by simp)
  have hh := lookup_mem (h.hashers _ (lookup_mem ha))
  refine ⟨fun x hx => ?_, nofun, nofun, fun x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.1 (show x ∈ S.H ++ [(ks, KCode.kem_sha)] from hx) with m | m
    · exact hS.keys x (List.mem_append_right _ m)
    · rw [List.mem_singleton.1 m]; rfl
  · rcases List.mem_append.1 hx with m | m
    · exact ⟨(hS.inner x m).1, fun q hq => plus_old ((hS.inner x m).2 q hq)⟩
    · rw [List.mem_singleton.1 m]; exact ⟨rfl, fun q hq => plus_old ((hS.inner _ hh).2 q (sha_direct ▸ hq))⟩
  · rcases List.mem_append.1 hx with m | m
    · exact hS.quiet x m
    · rw [List.mem_singleton.1 m]; exact ⟨rfl, by decide +kernel⟩
theorem hfn_old {f p} (h : S.H.lookup f = some p) : D.hfn S.plus f = D.hfn S f := by simp only [Data.hfn, Data.proc, plus_old h, h]
theorem plus_data (h : D.Ok vec S) (hF : D.FullOk vec S) : D.Ok vec S.plus := by
  have mem := lookup_mem hF.look.1
  refine ⟨h.two, nofun, fun x hx => ?_, h.stubs, ?_, nofun, fun x hx => plus_old (h.hashers x hx), fun x hx => ?_, nofun⟩
  · rcases List.mem_append.1 hx with m | m
    · obtain ⟨p, e⟩ := found m
      have := h.hfns x m
      simp only [Data.hfnOk, hfn_old e, plus_old e, e] at this ⊢
      exact this
    · rw [List.mem_singleton.1 m]
      have il : inline KCode.kem_sha.head KCode.kem_sha.body = false := rfl
      have e : D.hfn S.plus ks = D.fn vec S ks := by
        simp only [Data.hfn, Data.fn, Data.proc, plus_new hF.look.2.2, hF.look.1, hF.look.2.1, Option.bind_some, il, Bool.false_eq_true, if_false]
        exact hF.plain.2.2.symm
      have := (h.fns _ (List.mem_append_right _ mem)).1
      simp only [Data.fnOk, Data.hfnOk, e, hF.look.1, plus_new hF.look.2.2] at this ⊢
      split at this
      · exact (Bool.and_eq_true_iff.1 this).1
      · exact (Bool.and_eq_true_iff.1 this).2
  · refine List.all_eq_true.2 fun x hx => ?_
    have := List.all_eq_true.1 h.hooks x hx
    obtain ⟨f, y⟩ := x
    simpa only [hfn_old (h.hashers _ hx)] using this
  · rcases List.mem_append.1 (show x ∈ S.H ++ [(ks, KCode.kem_sha)] from hx) with m | m
    · exact h.tabs x (List.mem_append_right _ m)
    · rw [List.mem_singleton.1 m]; exact h.tabs _ (List.mem_append_left _ (List.mem_append_right _ mem))
theorem plus_perm (hK : D.PermOk S.core k) : D.PermOk S.plus k := ⟨plus_old hK.look, hK.place, hK.fns, hK.parts⟩
theorem calls_onto (c : Code) : ∀ k, (c.onto k).calls = c.calls ++ k.calls := by
  induction c with
  | seq a b iha ihb => intro k; rw [Code.onto, iha, ihb, Code.calls, List.append_assoc]
  | ite c a b x y ihx ihy => intro k; simp only [Code.onto, Code.calls, ihx, ihy, List.append_nil]
  | _ => intro k; rfl
end Small
