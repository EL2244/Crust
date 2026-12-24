import Rust.NunatakStateless.Funs.Code
import Rust.Std.Spec
import Rust.Std.Bytes
/-! # The codes of inputs, and the test of equality -/
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless

@[step] theorem code_number_spec (out : alloc.vec.Vec U8) (x : U32) (h : out.val.length + 4 ≤ Usize.max) :
    code.number out x ⦃ r => bytes r.val = bytes out.val ++ le 4 x.val ⦄ := by
  unfold code.number
  step as ⟨a, ea⟩
  step as ⟨s, es⟩
  have e : s.val = a.val := by rw [es]; simp
  step with extend_spec out s (by rw [e]; simpa using h) as ⟨r, er⟩
  rw [er, bytes_append, e, ← u32_to_le, ea]; simp [core.num.U32.to_le_bytes]
@[step] theorem code_fixed_spec (out : alloc.vec.Vec U8) (d : Slice U8) (h : out.val.length + d.val.length ≤ Usize.max) :
    code.fixed out d ⦃ r => bytes r.val = bytes out.val ++ bytes d.val ⦄ := by
  unfold code.fixed
  step with extend_spec out d h as ⟨r, er⟩
  rw [er, bytes_append]
@[step] theorem code_string_spec (out : alloc.vec.Vec U8) (d : Slice U8)
    (h : out.val.length + 8 + d.val.length ≤ Usize.max) :
    code.string out d ⦃ r => bytes r.val = bytes out.val ++ le 8 d.val.length ++ bytes d.val ⦄ := by
  unfold code.string
  step as ⟨i, ei⟩
  have e0 : i.val = d.val.length := by
    rw [ei, UScalar.cast_val_eq, Slice.len_val]
    refine Nat.mod_eq_of_lt ?_
    have := d.property
    have := Usize.bounds_eq
    show _ < 2 ^ 64
    scalar_tac
  step as ⟨a, ea⟩
  step as ⟨s, es⟩
  have e : s.val = a.val := by rw [es]; simp
  have la : a.val.length = 8 := by simp
  step with extend_spec out s (by rw [e]; omega) as ⟨r, er⟩
  step with extend_spec r d (by rw [er, List.length_append, e]; omega) as ⟨r', er'⟩
  rw [er', er, bytes_append, bytes_append, e, ← e0, ← u64_to_le, ea]; simp [core.num.U64.to_le_bytes]

@[step] theorem code_same_spec (a b : Slice U8) : code.same a b ⦃ r => r = true ↔ bytes a.val = bytes b.val ⦄ := by
  unfold code.same
  rw [bytes_inj]
  by_cases l : a.val.length = b.val.length
  · have : ¬ (a.len != b.len) = true := by simp [UScalar.eq_equiv, l]
    rw [if_neg this]
    unfold code.same_loop
    have key := index_loop (fun x : Span × U8 => code.same_loop.body a b x.1 x.2)
      (fun i d => d.val = 0 ↔ ∀ j < i, a.val[j]! = b.val[j]!) (fun d => d.val = 0 ↔ ∀ j < a.val.length, a.val[j]! = b.val[j]!)
      0#usize a.len 0#u8 (by simp) (by simp) ?_ ?_
    · step with key as ⟨d, hd⟩
      step as ⟨i, hi⟩
      rw [hi, decide_eq_true_iff, UScalar.eq_equiv, show (0#u8).val = 0 from rfl, hd]
      refine ⟨fun h' => List.ext_getElem l fun j h1 h2 => ?_, fun h' j _ => by rw [h']⟩
      have := h' j h1
      rwa [getElem!_pos a.val j h1, getElem!_pos b.val j h2] at this
    · intro i it it' d hi en hd
      have hi : i.val < a.val.length := by simpa using hi
      simp only [code.same_loop.body, en, bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      rw [hw, UScalar.val_or, Nat.or_eq_zero_iff, hd, hz, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right,
        ← UScalar.eq_equiv, hx, hy, getElem!_pos a.val i.val (by omega), getElem!_pos b.val i.val (by omega)]
    · intro it it' d en hd
      simp only [code.same_loop.body, en, bind_tc_ok]
      exact ⟨_, rfl, by simpa using hd⟩
  · have : (a.len != b.len) = true := by simp [l]
    rw [if_pos this]
    exact (spec_ok _).2 ⟨fun h => (by cases h), fun h => absurd (congrArg List.length h) l⟩

end Refine.Stateless
