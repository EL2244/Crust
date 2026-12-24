import Refine.Nunatak.Proof.Check.All
import Refine.Nunatak.Proof.Check.Honest
/-! # An honest run of the proof through the crate's calls ends in accept -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Finset
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext takeAt block least before)

variable {F B : Type} {fi : nunatak.field.Field F B} {R : Reading F B}
open _root_.Nunatak.Engine.Check (Holds given₁ given₂)

/-- The three roles, and the streams of P with V₁ and with V₂, of V₁ and of V₂. -/
structure Run (F B : Type) where
  (P : nunatak.proof.Prover F B) (V₁ : nunatak.proof.First F B) (V₂ : nunatak.proof.Second F B) (a b c d : mldsa.keccak.Stream)
/-- One level of all three roles on one coin. -/
def round (fi : nunatak.field.Field F B) (c : nunatak.proof.Coin F) (x : Run F B) : Result (Option (Run F B)) := do
  let (r, P, a, b) ← nunatak.proof.Prover.level fi x.P c x.a x.b
  match r with
  | .Err _ => ok none
  | .Ok m => do
    let (r₁, V₁, s) ← nunatak.proof.First.level fi x.V₁ c x.c
    let (r₂, V₂, t) ← nunatak.proof.Second.level fi x.V₂ c m.deref x.d
    match r₁, r₂ with
    | .Ok _, .Ok _ => ok (some ⟨P, V₁, V₂, a, b, s, t⟩)
    | _, _ => ok none
def rounds (fi : nunatak.field.Field F B) (coin : ℕ → nunatak.proof.Coin F) (x : Run F B) : ℕ → Result (Option (Run F B))
  | 0 => ok (some x)
  | k + 1 => do
    let y ← rounds fi coin x k
    match y with
    | none => ok none
    | some y => round fi (coin k) y
/-- Five levels, both pairs, and the test. -/
def whole (fi : nunatak.field.Field F B) (coin : ℕ → nunatak.proof.Coin F) (ρ : F) (x : Run F B) :
    Result (core.result.Result Unit nunatak.Abort) := do
  let y ← rounds fi coin x 5
  match y with
  | none => ok (.Err .Order)
  | some y => do
    let p ← nunatak.proof.First.finish fi y.V₁ ρ
    let q ← nunatak.proof.Second.finish fi y.V₂ ρ
    match p, q with
    | .Ok p, .Ok q => nunatak.proof.accept fi p.1 q.1 p.2 q.2
    | _, _ => ok (.Err .Order)
/-- The three roles after k levels of an honest run. -/
def After (x : Run F B) (pr : List ℕ) (u v l₁ l₂ : List B) (C : Coins R) (f₁ f₂ : ℕ → Fin 256) (i j k : ℕ) : Prop :=
  ProverAt x.P pr u v C k ∧ SideAt x.V₁.side true pr u l₁ C (given₁ pr.sum (drawn R f₁ i)) k ∧
  (∃ m, SideAt x.V₂.side false pr v l₂ C (given₂ pr.sum m) k ∧
    ∀ n : Fin 5, n.val < k → ∀ p < count pr.sum n, m n p = levelVals R pr u v C (drawn R f₁ i) n p) ∧
  Gives x.a f₁ (place R f₁ i (used pr.sum k)) ∧ Gives x.b f₂ (place R f₂ j (if k = 5 then 1 else 0)) ∧
  Gives x.c f₁ (place R f₁ i (used pr.sum k)) ∧ Gives x.d f₂ (place R f₂ j (if k = 5 then 1 else 0))
/-- **An honest run passes.** -/
theorem honest (L : Laws fi R) {x : Run F B} {pr u v l₁ l₂ f₁ f₂ i j} {C : Coins R} (h : After x pr u v l₁ l₂ C f₁ f₂ i j 0)
    (true' : Holds pr (tab R u) (tab R v) (tab R l₁) (tab R l₂)) (p₁ : Plenty R f₁ i (used pr.sum 5)) (p₂ : Plenty R f₂ j 1)
    (u0 : C.u0 = drawn R f₁ i (offset pr.sum 4)) (v0 : C.v0 = drawn R f₂ j 0) (coin : ℕ → nunatak.proof.Coin F)
    (ok' : ∀ k < 5, Agrees R fi C pr.length k (coin k) ∧ ¬ WrongCoin R k (coin k)) (ρ : F) (w : R.wf ρ) (e : R.val ρ = C.pts 4)
    (free : ¬ IsNode R.nd (R.val ρ)) : whole fi coin ρ x ⦃ r => r = .Ok () ⦄ := by
  have H := checks fi R L
  have all (k : ℕ) (hk : k ≤ 5) : rounds fi coin x k ⦃ y => ∃ z, y = some z ∧ After z pr u v l₁ l₂ C f₁ f₂ i j k ⦄ := by
    induction k with
    | zero => exact .ret ⟨x, rfl, h⟩
    | succ k ih =>
      refine spec_bind (ih (by omega)) ?_
      rintro _ ⟨y, rfl, hP, h₁, ⟨m, h₂, hm⟩, ga, gb, gc, gd⟩
      obtain ⟨ag, good⟩ := ok' k (by omega)
      refine spec_bind (H.prover_level _ _ _ _ _ _ _ _ _ _ _ _ _ hP ag p₁ p₂ ga gb u0 v0) ?_
      rintro ⟨r, P, a, b⟩ hr
      rcases r with msg | e
      swap; exact absurd hr (by rintro (⟨x, -⟩ | ⟨-, x, -⟩); exacts [by omega, good x])
      obtain ⟨lt, -, hP', em, ga', gb'⟩ := hr
      refine spec_bind (H.first_level _ _ _ _ _ _ _ _ _ _ h₁ ag p₁ gc u0) ?_
      rintro ⟨r₁, V₁, s⟩ hr₁
      refine spec_bind (H.second_level _ _ _ _ _ _ _ _ msg.deref _ _ _ h₂ ag p₂ gd v0) ?_
      rintro ⟨r₂, V₂, t⟩ hr₂
      obtain ⟨read, back⟩ := read_message L pr.sum k (levelVals R pr u v C (drawn R f₁ i) ⟨k, lt⟩)
      rcases r₁ with _ | e
      swap; exact absurd hr₁.2.2 (by rintro (⟨x, -⟩ | ⟨-, x, -⟩); exacts [by omega, good x])
      rw [deref_val, em] at hr₂
      rcases r₂ with _ | e
      swap; exact absurd hr₂.2.2 (by rintro (⟨x, -⟩ | ⟨-, x, -⟩ | ⟨-, -, x, -⟩); exacts [by omega, x read, good x])
      obtain ⟨_, -, -, h₂', gd'⟩ := hr₂
      refine .ret ⟨_, rfl, hP', hr₁.2.2.1, ⟨_, h₂', fun n hn p hp => ?_⟩, ga', gb', hr₁.2.2.2, gd'⟩
      by_cases x : n = ⟨k, lt⟩
      · subst x; rw [Function.update_self]; exact back p hp
      · rw [Function.update_of_ne x]; exact hm n (by have := Fin.val_ne_of_ne x; simp at this; omega) p hp
  refine spec_bind (all 5 le_rfl) ?_
  rintro _ ⟨y, rfl, hP, h₁, ⟨m, h₂, hm⟩, -⟩
  refine spec_bind (H.first_finish _ _ _ _ _ _ _ _ ρ h₁ w e u0) fun p hp => ?_
  refine spec_bind (H.second_finish _ _ _ _ _ _ _ ρ h₂ w e) fun q hq => ?_
  rcases p with p | _
  swap; exact absurd hp (by simp [free])
  rcases q with q | _
  swap; exact absurd hq (by simp [free])
  obtain ⟨-, -, a₁, a₂, a⟩ := hp
  obtain ⟨-, -, b₁, b₂, b⟩ := hq
  refine spec_mono (H.accept _ _ _ _ a₁ b₁ a₂ b₂) fun r hr => hr.1.2 ?_
  rw [a, b]
  exact honest_test L hP.2.2.2.1.1 true' fun n => hm n n.isLt
theorem zero_gives : Gives ⟨Std.Array.repeat 25#usize 0#u64, 8#usize, 0#usize, 0#usize⟩ (fun _ => 0) 0 := by
  refine ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, Vector.replicate 25 0, 0, fun j => ?_, ?_, rfl⟩
  · have z : ∀ l, Fips204.Keccak.lane (Vector.replicate 25 0) l = 0 := fun l => by
      unfold Fips204.Keccak.lane; by_cases h : l < 25 <;> simp [h]
    rw [show Fips204.Keccak.keccakP (0#usize : Usize).val = id from funext fun A => Fips204.Keccak.keccakP_form (n := 0) (by decide) A, Function.iterate_id]
    simp only [Fips204.Keccak.readByte, id, z]; simp
  · refine Vector.ext fun i h => ?_
    simp only [Mldsa.st, Vector.getElem_ofFn, Vector.getElem_replicate]
    interval_cases i <;> rfl
/-- **The premises can be met.** Over GF(2^256), the relation 1 · 1 + 1 + 0 = 0 in each lane passes from the three calls new
to accept. The proof takes weights of zero, under which a false relation may pass too, so this shows a run and no soundness. -/
def Meets [nunatak.Ext] : Prop := ∃ (fi : nunatak.field.Field nunatak.field.Gf256 U8) (shape : nunatak.proof.Shape) (one zero : Slice U8)
    (x : Run nunatak.field.Gf256 U8) (coin : ℕ → nunatak.proof.Coin nunatak.field.Gf256) (ρ : nunatak.field.Gf256),
    Laws fi gfReading ∧ (one.val = List.replicate 16 1#u8 ∧ zero.val = List.replicate 16 0#u8 ∧ products shape = [1]) ∧
    nunatak.proof.Prover.new fi shape one one = ok (.Ok x.P) ∧
    nunatak.proof.First.new fi shape one one = ok (.Ok x.V₁) ∧ nunatak.proof.Second.new fi shape one zero = ok (.Ok x.V₂) ∧
    whole fi coin ρ x = ok (.Ok ())
def Met : Prop := ∀ X : nunatak.Ext, @Meets X
theorem met [nunatak.Ext] : Meets := by
  let g := nunatak.field.Gf256.Insts.NunatakFieldFieldU8
  let fi : nunatak.field.Field nunatak.field.Gf256 U8 := { g with weights := fun _ n => nunatak.proof.zeros g n }
  have L : Laws fi gfReading := { gf_laws.1 with }
  have H := checks fi gfReading L
  have big := usize_big
  obtain ⟨ps, hp⟩ : ∃ s : Slice U32, s.val = [1#u32] := ⟨.from [1#u32] (by simp; omega), by simp⟩
  obtain ⟨one, h1⟩ : ∃ s : Slice U8, s.val = List.replicate 16 1#u8 :=
    ⟨.from (List.replicate 16 1#u8) (by simp; omega), by simp⟩
  obtain ⟨zero, h0⟩ : ∃ s : Slice U8, s.val = List.replicate 16 0#u8 :=
    ⟨.from (List.replicate 16 0#u8) (by simp; omega), by simp⟩
  let shape : nunatak.proof.Shape := ⟨⟨ps⟩⟩
  let ρ : nunatak.field.Gf256 := Std.Array.make 4#usize [65536#u64, 0#u64, 0#u64, 0#u64]
  let C : Coins gfReading := ⟨fun _ => 0, fun _ => gf ρ, drawn gfReading (fun _ => 0) 0 (offset 1 4), drawn gfReading (fun _ => 0) 0 0⟩
  have pr : products shape = [1] := by simp [products, shape, nats, hp]
  have cap : Capped (products shape) := by rw [pr]; exact ⟨by norm_num, by norm_num⟩
  have free : ¬ IsNode gfOf (gf ρ) := by
    rintro ⟨k, hk, e⟩
    have := gfOf_inj (by omega) (Gf.num_lt ρ) e
    rw [num_make] at this
    simp at this; omega
  have sw (l : List U8) : SWf gfReading l := fun _ _ => trivial
  obtain ⟨r, eP, hP⟩ := spec_imp_exists (H.prover_new shape one one C cap (sw _) (sw _))
  obtain ⟨r₁, e₁, h₁⟩ := spec_imp_exists (H.first_new shape one one C (given₁ 1 (drawn gfReading (fun _ => 0) 0)) cap (sw _) (sw _))
  obtain ⟨r₂, e₂, h₂⟩ := spec_imp_exists (H.second_new shape one zero C (given₂ 1 fun _ _ => 0) cap (sw _) (sw _))
  rcases r with P | _
  swap; exact absurd hP.2 (by simp [pr, h1])
  rcases r₁ with V₁ | _
  swap; exact absurd h₁.2 (by simp [pr, h1])
  rcases r₂ with V₂ | _
  swap; exact absurd h₂.2 (by simp [pr, h1, h0])
  rw [pr] at hP h₁ h₂
  obtain ⟨r, e, rfl⟩ := spec_imp_exists (honest L (x := ⟨P, V₁, V₂, _, _, _, _⟩) (C := C) (pr := [1])
    ⟨hP.2.2, h₁.2, ⟨_, h₂.2, by omega⟩, zero_gives, zero_gives, zero_gives, zero_gives⟩
    (fun x hx j hj => by
      obtain rfl : j = 0 := by simpa using hj
      have a : tab gfReading one.val x = (1 : ZMod 2) := by rw [h1, tab_get (by simpa using hx), List.getElem_replicate]; rfl
      have b : tab gfReading zero.val x = (0 : ZMod 2) := by rw [h0, tab_get (by simpa using hx), List.getElem_replicate]; rfl
      simp only [Nunatak.Engine.Check.slot, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.take_zero,
        List.getD_cons_zero, List.getElem!_cons_zero, sum_range_one, add_zero, zero_add, mul_one, a, b]
      exact (by decide : (1 : ZMod 2) * 1 + 1 + 0 = 0))
    (fun _ => trivial) (fun _ => trivial) rfl rfl
    (fun k => if k = 0 then .Weights (Std.Array.repeat 32#usize 0#u8) else .Point ρ) (fun k hk => by
      by_cases z : k = 0
      · subst z
        exact ⟨fun _ n e => e ▸ zeros_spec gf_laws.1 n, fun x => x rfl⟩
      · rw [if_neg z]
        exact ⟨fun _ _ => ⟨trivial, rfl⟩, fun x => x.elim z free⟩) ρ trivial rfl free)
  exact ⟨fi, shape, one, zero, _, _, ρ, L, ⟨h1, h0, pr⟩, eP, e₁, e₂, e⟩

end Refine.Nunatak.Check
