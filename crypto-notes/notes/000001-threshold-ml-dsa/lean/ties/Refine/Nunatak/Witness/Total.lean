import Refine.Nunatak.Witness.Run
import Refine.Nunatak.Witness.Outside
import Refine.Nunatak.Proof.Total.All
/-! # A party of the crate reaches a batch in work -/
noncomputable section
namespace Refine.Nunatak.Witness
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Wire Classical

/-- Under any defined outside calls, a party is made from a key and begins a batch. -/
def Begins : Prop := Words64 → ∀ X, @Defined X → ∃ x plan n1, Reached ⟨X, fun _ => X⟩ x ∧ x.preparing = some (.Begun plan n1)
theorem below_lt {l : List U32} {n : ℕ} {x : Fin n → Fq} (h : Rust.Below q l x) {v} (m : v ∈ l) : v.val < q := by
  have u : v.val ∈ nats l := List.mem_map_of_mem m
  rw [show nats l = _ from h] at u
  obtain ⟨i, e⟩ := List.mem_ofFn.1 u
  exact e ▸ ZMod.val_lt (x i)
theorem begins_batch : Begins := fun W X D => by
  obtain ⟨rho, A⟩ := seed_ends
  let K : Keys := ⟨(rho, Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used (.ofFn rho))), 0, 0, pairOf⟩
  let plan : nunatak.engine.Plan := ⟨⟨0#usize, 1#usize, 2#usize⟩, 1#usize, .new _, .from [0#usize] (by scalar_tac)⟩
  have room := usize_room
  obtain ⟨a, x₁⟩ := exF .U32 (fun i : Fin (5 * 256) => ((0 : Vec 5 Fq) i).val) (by norm_num) fun _ => ltq _
  obtain ⟨b, x₂⟩ := exF .U32 (fun i : Fin (6 * 256) => ((0 : Vec 6 Fq) i).val) (by norm_num) fun _ => ltq _
  obtain ⟨t0, x₄⟩ := exF .U32 (fun i : Fin (6 * 256) => (modq (low (image K.a.2 K.s)) i).val) (by norm_num) fun _ => ltq _
  let pk : alloc.vec.Vec U8 := .from (unbytes (PK.of K.a (image K.a.2 K.s)).encode) (by simp [PK.length_encode]; omega)
  have x₃ : bytes pk.val = (PK.of K.a (image K.a.2 K.s)).encode := by rw [vf, bytes_unbytes]
  let pair : Std.Array (Std.Array U8 32#usize) 3#usize := .make 3#usize (.ofFn fun J : Party => arr 32#usize (fix _ (K.pair J)))
  have held (J : Party) (_ : J ≠ 1) : IsPair ((Array.make 3#usize [a, a, a]).val[J.val]!).val
      ((Array.make 3#usize [b, b, b]).val[J.val]!).val (K.piece J) ∧ bytes (pair.val[J.val]!).val = K.pair J := by
    have e : pair.val[J.val]! = arr 32#usize (fix _ (K.pair J)) := by fin_cases J <;> rfl
    refine ⟨by fin_cases J <;> exact ⟨x₁, x₂⟩, ?_⟩
    rw [e, bytes_arr]; exact ofFn_fix _ _ (pairKeys.2 J)
  obtain ⟨r, run, u, v⟩ := WP.spec_imp_exists ((begins oraclesOf K 1).new 1#usize pair _ _ pk t0 Code.noNotes _ rfl held x₃ x₄
    rfl rfl rfl rfl)
  obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (u.2 ⟨A, fun v hv => (List.mem_append.1 hv).elim
    (fun h => below_lt x₁ h) fun h => below_lt x₂ h⟩)
  obtain ⟨t, -, idle, seen⟩ := v x rfl
  have R : Reached ⟨X, fun _ => X⟩ x := .new ⟨K, 1, rfl, held, x₃, x₄, rfl⟩ run
  have S : Calling.Signs ⟨X, fun _ => X⟩ X := ⟨D, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨r, x'⟩, e, h⟩ := WP.spec_imp_exists (((totals W).2.2 _ x R (by simp [Room, seen]) X S).begin plan default 0#u64)
  have ok : PlanOk plan := ⟨⟨Equiv.refl _, 1, [], [0]⟩, ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, .nil⟩,
    by simp [Engine.Plan.Ok, Engine.Plan.nonces]⟩
  have me : plan.roles.first = x.number := UScalar.eq_of_val_eq t.1.number.symm
  replace h : Opening x plan default 0#u64 r x' := h
  unfold Opening at h
  rw [if_neg (by simp [InWork, idle]), if_neg (not_not.2 ok), if_neg (not_not.2 me)] at h
  obtain ⟨n1, _, -, -, -, rfl⟩ := h
  exact ⟨_, plan, n1, .begin S R e, rfl⟩

end Refine.Nunatak.Witness
