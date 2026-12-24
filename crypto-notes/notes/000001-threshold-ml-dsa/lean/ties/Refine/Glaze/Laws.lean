import Refine.Glaze.Statement.Joined
import Refine.GlazeProof.Proof.Prover.Prove
/-! # The prover of glaze-proof meets the premises that the ties take of it -/
noncomputable section
namespace Refine.Glaze.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_proof Classical Safe
open Common (Bytes)

/-- The outside calls of glaze, with the translated bodies of block_commit, leaf and prove (Rust.GlazeProver). -/
@[reducible] def bodies [G : gauss.Ext] : glaze.Ext :=
  { G with proof_block_commit := proof.block_commit_body, proof_leaf := proof.leaf_body, proof_prove := proof.prove_body }

section
variable {A B α β : Type} (f : A → Result (core.result.Result α proof.Fail)) (Ok : A → Prop) (abs : A → B) (rd : α → β)
/-- What the call f gives on arguments that meet Ok and read as b. -/
def valueAt (b : B) : Option (Option β) :=
  if h : ∃ a, Ok a ∧ abs a = b then
    match (f h.choose).match with
    | .ok (.Ok v) => some (some (rd v))
    | .ok (.Err _) => some none
    | _ => none
  else none
variable {f Ok abs rd} {P : A → α → Prop} (safe : ∀ a, Ok a → f a ⦃ Good (P a) ⦄div)
include safe
theorem runs (inj : ∀ a a', Ok a → Ok a' → abs a = abs a' → a = a') {a} (h : Ok a) {R} (e : ∀ v, P a v → R v (rd v)) :
    Runs (f a) (valueAt f Ok abs rd (abs a)) (made R) := by
  have q : ∃ a', Ok a' ∧ abs a' = abs a := ⟨a, h, rfl⟩
  have s := safe a h
  rw [valueAt, dif_pos q, inj _ _ q.choose_spec.1 h q.choose_spec.2]
  generalize f a = x at s
  rcases s with ⟨g⟩ | _
  · rename_i r
    cases r <;> simp only [Result.match.ok] <;> refine Runs.ok ?_
    exacts [e _ g, trivial]
  · simp only [Result.match.div]; rfl
theorem given {b y} (m : y ∈ (valueAt f Ok abs rd b).join) : ∃ a v, abs a = b ∧ P a v ∧ rd v = y := by
  unfold valueAt at m
  split at m
  swap; · cases m
  rename_i q
  have s := safe _ q.choose_spec.1
  refine ⟨q.choose, ?_⟩
  generalize f q.choose = x at s m
  rcases s with ⟨g⟩ | _
  · rename_i r
    cases r <;> simp only [Result.match.ok] at m <;> cases m
    exact ⟨_, q.choose_spec.2, g, rfl⟩
  · simp only [Result.match.div] at m; cases m
end

theorem ints_inj {ty} {a b : List (IScalar ty)} (h : ints a = ints b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => by scalar_tac) h
theorem nats_inj {ty} {a b : List (UScalar ty)} (h : nats a = nats b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => by scalar_tac) h
theorem fps_inj {a b : List field.Fp} (ha : ∀ w ∈ a, Canon w) (hb : ∀ w ∈ b, Canon w) (h : a.map fp = b.map fp) : a = b :=
  ((Holds.of ha).inj (Holds.of hb)).2 h
theorem before_inj {x y} (hx : BeforeOk x) (hy : BeforeOk y) (h : before x = before y) : x = y := by
  cases x; cases y
  simp only [before, Before.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [relation.Pre.mk.injEq, Array.eq_iff]
  exact ⟨ints_inj h1, ints_inj h2, by scalar_tac, by scalar_tac, (fp_inj hx.1 hy.1).1 h5, fps_inj hx.2 hy.2 h6⟩
theorem input_inj {x y} (hx : InputOk x) (hy : InputOk y) (h : input x = input y) : x = y := by
  cases x; cases y
  have hx := hx.1; have hy := hy.1
  simp only [input, Input.mk.injEq, bytes_inj] at h
  simp only [List.forall_mem_append, List.forall_mem_cons] at hx hy
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  simp only [relation.Statement.mk.injEq, Array.eq_iff, Slice.eq_iff]
  exact ⟨h1, h2, by scalar_tac, ints_inj h4, ints_inj h5, nats_inj h6, nats_inj h7, nats_inj h8, fps_inj hx.1.1.1 hy.1.1.1 h9,
    (fp_inj hx.2.1 hy.2.1).1 h10, fps_inj hx.1.1.2 hy.1.1.2 h11, by scalar_tac, (fp_inj hx.2.2.1 hy.2.2.1).1 h13, by scalar_tac,
    h15, h16, fps_inj hx.1.2 hy.1.2 h17⟩

/-- **The translated prover meets Proves**, at all parameters. It gives a leaf only for a direction within four digits, and its proofs
have under 2^24 bytes. -/
theorem prover [gauss.Ext] (p : params.Params) : ∃ Z : Prover, @Proves bodies p Z ∧
    (∀ c seed x, ∀ y ∈ (Z.leaf c seed x).join, ∀ a ∈ x.a, |a| ≤ 3280) ∧
    ∀ st x r s s', ∀ y ∈ (Z.prove st x r s s').join, y.length < 2 ^ 24 := by
  let S := Std.Array U8 32#usize
  have s1 (a : Slice U8 × S × Std.Array I32 128#usize) (h : a.1.length = 36) :
      proof.block_commit_body p a.1 a.2.1 a.2.2 ⦃ Good fun _ => True ⦄div :=
    dspec_mono' (block_commit_safe p a.1 (by scalar_tac) _ _) fun r _ => by cases r <;> trivial
  have s2 (a : Slice U8 × S × relation.Pre) (h : a.1.length = 36 ∧ BeforeOk a.2.2) := leaf_safe p a.1 (by scalar_tac) a.2.1 a.2.2 h.2
  have s3 (a : relation.Statement × relation.Pre × U32 × S × S) (h : InputOk a.1 ∧ BeforeOk a.2.1) :=
    prove_safe p a.1 h.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
  let Z : Prover :=
    { blockCommit c s k := valueAt (fun a => proof.block_commit_body p a.1 a.2.1 a.2.2)
        (fun a : Slice U8 × S × Std.Array I32 128#usize => a.1.length = 36)
        (fun a => (bytes a.1.val, bytes a.2.1.val, ints a.2.2.val)) (bytes ·.val) (c, s, k)
      leaf c s x := valueAt (fun a => proof.leaf_body p a.1 a.2.1 a.2.2) (fun a : Slice U8 × S × relation.Pre => a.1.length = 36 ∧ BeforeOk a.2.2)
        (fun a => (bytes a.1.val, bytes a.2.1.val, before a.2.2)) (·.val.map fp) (c, s, x)
      prove st x r s s' := valueAt (fun a => proof.prove_body p a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
        (fun a : relation.Statement × relation.Pre × U32 × S × S => InputOk a.1 ∧ BeforeOk a.2.1)
        (fun a => (input a.1, before a.2.1, a.2.2.1.val, bytes a.2.2.2.1.val, bytes a.2.2.2.2.val)) (bytes ·.val) (st, x, r, s, s') }
  have short st x r s s' y (m : y ∈ (Z.prove st x r s s').join) : y.length < 2 ^ 24 := by
    obtain ⟨_, v, -, h, rfl⟩ := given s3 m
    simpa using h
  let _ := bodies
  refine ⟨Z, ⟨fun c s k h => ?_, fun c s x h h' => ?_, fun st x r s s' h h' => ?_, fun c s x y m => ?_, fun _ _ _ _ _ y m => ?_⟩,
    fun c s x y m a ma => ?_, short⟩
  · refine runs s1 ?_ (a := (c, s, k)) h fun _ _ => rfl
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ - - e
    simp only [S, Prod.mk.injEq, bytes_inj, Array.eq_iff, Slice.eq_iff] at e ⊢
    exact ⟨e.1, e.2.1, ints_inj e.2.2⟩
  · refine runs s2 ?_ (a := (c, s, x)) ⟨h, h'⟩ fun _ q => Holds.of q.1.2
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h h' e
    simp only [S, Prod.mk.injEq, bytes_inj, Array.eq_iff, Slice.eq_iff] at e ⊢
    exact ⟨e.1, e.2.1, before_inj h.2 h'.2 e.2.2⟩
  · refine runs s3 ?_ (a := (st, x, r, s, s')) ⟨h, h'⟩ fun _ _ => rfl
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h h' e
    simp only [S, Prod.mk.injEq, bytes_inj, Array.eq_iff] at e ⊢
    exact ⟨input_inj h.1 h'.1 e.1, before_inj h.2 h'.2 e.2.1, by scalar_tac, e.2.2.2⟩
  · obtain ⟨_, v, -, h, rfl⟩ := given s2 m
    simpa using h.1.1
  · exact (short _ _ _ _ _ y m).trans (by norm_num)
  · obtain ⟨⟨_, _, x'⟩, v, e, h, -⟩ := given s2 m
    obtain rfl : before x' = x := congrArg (·.2.2) e
    obtain ⟨w, q, rfl⟩ := List.mem_map.1 ma
    exact h.2 w q

end Refine.Glaze.Laws
