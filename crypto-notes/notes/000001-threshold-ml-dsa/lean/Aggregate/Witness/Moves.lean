import Aggregate.Flat.Statement
/-! # What the game on aggregates answers, logs and counts, and what the flat form asserts -/
set_option exponentiation.threshold 300
noncomputable section
namespace Aggregate.Witness.Moves
open Common Classical Form
variable {Γ : Scheme} {Place : Type} {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}

/-- An accepted aggregate forges for an honest user on a message that this user has not signed, whoever else is corrupt and whatever else was signed. -/
theorem forges (r : F.Run U) (pk u e) (a : r.accepted) (b : e ∈ F.asserts r.sub) (c : e.1 = pk u) (d : u ∉ r.view.corrupt) (f : (u, e.2) ∉ r.view.signed) :
    r.Forges pk u e := ⟨a, b, c, d, f⟩
/-- A request shows the signature and logs this pair alone, a corruption shows the key and logs this user alone, and a registration logs neither. -/
theorem answers {Q : Type} {R : Q → Type} (sk) (sign : Fin U → Bytes → Prog Q R (Option Γ.Sig)) (salt) (v : F.View U) (u m l) :
    host sk sign salt (.sign u m) v = (fun s => (s, { v with signed := (u, m) :: v.signed })) <$> sign u m ∧
    host sk sign salt (.corrupt u) v = pure (sk u, { v with corrupt := u :: v.corrupt }) ∧
    Leaves (fun y => y.2.signed = v.signed ∧ y.2.corrupt = v.corrupt) (host sk sign salt (.register l) v) := by
  refine ⟨by simp only [host, bind_pure_comp]; rfl, rfl, ?_⟩
  simp only [host]
  split
  · exact ⟨rfl, rfl⟩
  · induction salt l with
    | ret _ => exact ⟨rfl, rfl⟩
    | draw _ _ ih | ask _ _ ih => exact ih
/-- Requests to the users are no calls of the hash. -/
theorem requests_are_free (c : F.Call U) (o) : Hashes (F := F) (U := U) (fun _ _ _ => .ask (.inl c) fun _ => .ret o) 0 :=
  fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩
/-- The flat form admits each claim and asserts the pair of each signer. Lists of up to 1,024 well-formed keys fit, and the error at `2^64` calls is under `2^-77`. -/
theorem flat (b) (x : Flat.Claim) : (∀ T l, (Flat.form b).admitted T l x) ∧ (∀ i ∈ x.signers, (x.key i, x.message i) ∈ (Flat.form b).asserts x) ∧
    (x.keys.length ≤ 1024 → x.signers.Nonempty → x.signers ⊆ Finset.range x.keys.length →
      (∀ pk ∈ x.keys, pk.length = 1952 ∧ ∃ b, (Fips204.expandA Fips204.ml65 Fips204.real b (Fips204.pkDecode Fips204.ml65 pk).1).isSome) → x.Sized) ∧
    Flat.error (2 ^ 64) ≤ 1 / 2 ^ 77 :=
  ⟨fun _ _ => trivial, fun i h => List.mem_map.2 ⟨i, (Finset.mem_sort _).2 h, rfl⟩, fun a b c d => ⟨a, b, c, d⟩, by norm_num [Flat.error]⟩
end Aggregate.Witness.Moves
