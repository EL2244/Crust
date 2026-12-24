import Refine.Rime87.Statement.Outside
import Rust.Std.Spec
/-! # For each choice of functions and streams, an instance of the outside calls that computes them -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime
open Common hiding fixed
variable (φ : Fns) {ρ : Row} {κ : Caps ρ.n} (O : Oracles φ κ)

def buffer (b : Bytes) : Result (Slice U8) := do let v ← vec b; ok v.deref
theorem buffer_spec (b : Bytes) (h : b.length ≤ Usize.max) : buffer b ⦃ r => bytes r.val = b ⦄ :=
  spec_bind (vec_spec b h) fun _ hv => (spec_ok _).2 (by rw [deref_val, hv])
theorem short_spec {n : ℕ} (x : B n) (h : n ≤ 2 ^ 16) : vec x.bytes ⦃ r => bytes r.val = x.bytes ⦄ :=
  vec_spec _ (by have := usize_big; rw [B.bytes, List.length_ofFn]; omega)
attribute [local irreducible] vec B.bytes
abbrev outside : rime.Ext where
  hash_shake256 y out := buffer (first (O.shake256 (bytes y.val)) out.length)
  hash_shake128 y out := buffer (first (O.shake128 (bytes y.val)) out.length)
  hash_f k purpose start count label := ok ⟨.from ((List.range count.val).map fun m =>
    arr 136#usize (φ.F (key k) purpose.val (start.val + m) (dig label))) (by simp; scalar_tac)⟩
  ext_identity k := vec (if φ.made (key k) then (φ.pub (key k)).bytes else [])
  ext_sign k ctx msg rnd := (φ.sign (key k) (bytes ctx.val) (bytes msg.val) (key rnd)).elim (ok none) fun s => do
    let v ← vec s.bytes; ok (some v)
  ext_verify vk ctx msg sig := ok (decide (vk.length = 2592 ∧ sig.length = 4627 ∧
    φ.verify (fixed 2592 vk.val) (bytes ctx.val) (bytes msg.val) (fixed 4627 sig.val) = true))
  ext_verify_stock set pk ctx msg sig := ok (decide (Fips204.verify (Refine.Mldsa.par set) (xof O) Refine.Mldsa.used (bytes pk.val)
    (bytes msg.val) (bytes sig.val) (bytes ctx.val) = some (some true)))
  ext_kem_public d := vec (φ.ek (dig d)).bytes
  ext_kem_valid ek := ok (φ.valid (fixed 1568 ek.val))
  ext_encaps ek m := do let v ← vec (φ.enc (fixed 1568 ek.val) (key m)).1.bytes; ok (v, arr 32#usize (φ.enc (fixed 1568 ek.val) (key m)).2)
  ext_decaps d ct := ok (arr 32#usize (φ.dec (dig d) (fixed 1568 ct.val)))
  shaped_math_key_check _ _ := ok false
  shaped_constants _ _ := fail .panic
  shaped_math_short_table _ := fail .panic
theorem outside_computes : Computes (X := outside φ O) φ O := by
  have len (o n) : (first o n).length = n := by rw [first, B.bytes, List.length_ofFn]
  refine @Computes.mk (outside φ O) _ _ _ _ (fun y out => buffer_spec _ (by rw [len]; exact out.property))
    (fun y out => buffer_spec _ (by rw [len]; exact out.property)) (fun k p s c l _ _ => (spec_ok _).2 ?_) (fun k => vec_spec _ ?_)
    (fun k c m r _ => ?_) (fun vk c m s => (spec_ok _).2 decide_eq_true_iff)
    (fun _ _ _ _ _ => (spec_ok _).2 decide_eq_true_iff) (fun d => short_spec (φ.ek (dig d)) (by norm_num))
    (fun ek _ => (spec_ok _).2 rfl) (fun ek m _ _ => spec_bind (short_spec (φ.enc (fixed 1568 ek.val) (key m)).1 (by norm_num)) fun v hv => (spec_ok _).2
      ⟨hv, fixed_arr 32#usize _⟩) fun d ct _ => (spec_ok _).2 (fixed_arr 32#usize _)
  · simp only [vec_mk_val, Slice.from_val, List.map_map]
    exact List.map_congr_left fun m _ => fixed_arr 136#usize _
  · have := usize_big
    split
    · rw [B.bytes, List.length_ofFn]; omega
    · exact Nat.zero_le _
  · show Option.elim _ _ _ ⦃ _ ⦄
    cases φ.sign (key k) (bytes c.val) (bytes m.val) (key r) with
    | none => exact (spec_ok _).2 rfl
    | some s => exact spec_bind (short_spec s (by norm_num)) fun v hv => (spec_ok _).2 (congrArg some hv)
end Rime.Mldsa87.MaskedForm.Tie.Witness
