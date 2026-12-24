import SeedEngine.Keyed.Proof.Counter
import SeedEngine.Keyed.Witness.Terms
/-! # Counter mode: the term in the square of the blocks is reached -/
noncomputable section
namespace SeedEngine.Keyed.Witness
open Common Finset Function Classical Setting Keyed.Proof
open scoped ENNReal

/-- One label with two blocks. -/
def twoBlocks {Blk : Type} {x x' : Blk} (h : x ≠ x') : Counter {_l : Unit // True} (fun _ => Fin 2 → Blk) Blk where
  len _ := 2
  ctr _ := ⟨![x, x'], fun i j e => by fin_cases i <;> fin_cases j <;> simp_all [h.symm]⟩
  join _ := .refl _

/-- **The bound for counter mode is reached at two blocks.** For each cipher, a solver that tests whether two blocks of a stream are equal
has the advantage minus one over the number of values of a block against the generator, and none against the cipher. -/
theorem counter_reached {O Blk κ : Type} {RO : O → Type} [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] (E : Env O RO)
    (enc : κ → Equiv.Perm Blk) {x x' : Blk} (h : x ≠ x') :
    let B : Prog (O ⊕ Unit) (Two RO fun _ => Fin 2 → Blk) Prop :=
      (fun y : Fin 2 → Blk => y 0 = y 1) <$> call (R := Two RO fun _ => Fin 2 → Blk) (.inr ())
    prg (fun _ => (twoBlocks h).gen enc ⟨(), trivial⟩) E B = -(1 / Fintype.card Blk) ∧ prp E enc (B.via (twoBlocks h).atLong) = 0 := by
  intro B
  have side (ν : Unit → PMF (Fin 2 → Blk)) : E.Pr (aside ν B) = (mean (ν ()) fun y => ind (y 0 = y 1)).toReal := by
    simp only [Env.Pr, aside, B, serve_map, serve_call, keeps, Functor.map_map, Env.law_map, Env.law_sample, ← mean_ind_true, mean_map]
  have perm {Z : Type} (μ : PMF Z) (f : Z → Equiv.Perm Blk) :
      E.Pr (do let z ← sample μ; (B.via (twoBlocks h).atLong).via (answering (f z))) = 0 := by
    have (z : Z) : (B.via (twoBlocks h).atLong).via (answering (f z)) = pure (f z x = f z x') := by
      simp only [B, via_map, via_call, Counter.atLong, dif_pos]; rfl
    simp only [Env.Pr, this, Env.law_sample_seq, Env.law_pure, ← mean_ind_true, mean_bind, mean_pure, (f _).injective.eq_iff, h,
      ind_false, mean_const, ENNReal.toReal_zero]
  refine ⟨?_, by rw [prp, perm, perm _ fun π => π, sub_zero]⟩
  rw [prg, side, side, expanded, mean_map, (mean_two (Y := fun _ : Fin 2 => Blk) (c := 0) (c' := 1) (by decide)
    fun a b => ind (a = b)).trans mean_same, (mean_ind_eq_zero _ fun k => (twoBlocks h).gen enc ⟨(), trivial⟩ k 0 =
      (twoBlocks h).gen enc ⟨(), trivial⟩ k 1).2 fun k _ e => h ((enc k).injective e)]
  simp

/-- Streams of seeds are three lists of `b` blocks, and other streams are the values themselves. -/
def blockKeying (G : Setting) (Blk : Type) [Fintype Blk] [Nonempty Blk] (b : ℕ) (rd : G.Program → (n : G.Dg) → (U : G.Sets) →
    (Fin b → Blk) × (Fin b → Blk) × (Fin b → Blk) → Use.Ans G (.seed n U)) : G.Keying where
  Key := Fin (2 ^ 256)
  Raw u := match u with
    | .seed .. => (Fin b → Blk) × (Fin b → Blk) × (Fin b → Blk)
    | u => Use.Ans G u
  raw u := match u with
    | .seed .. => inferInstance
    | .join .. | .pad .. | .verdict .. | .cover .. => Use.fin G _
  raw' u := match u with
    | .seed .. => inferInstance
    | .join .. | .pad .. | .verdict .. | .cover .. => Use.some G _
  read P u := match u with
    | .seed n U => rd P n U
    | .join .. | .pad .. | .verdict .. | .cover .. => id
  Other := Unit
  Out _ := Fin (2 ^ 256)

/-- **The premises of `CipherTerms` can be met** with three long parts for each seed and name, and keys of two halves of which the cipher
reads the first. -/
theorem cipher_met (G : Setting) (Blk κ : Type) [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] (enc : κ → Equiv.Perm Blk) (b : ℕ)
    (ctr : Fin b ↪ Blk) (rd) :
    let K := blockKeying G Blk b rd
    let π := threeParts G K _ _ _ fun _ _ => .refl _
    let long : π.B → Prop := fun x => K.Seeded x.1
    ∃ (Y₀ : π.B → Type) (_ : ∀ x, Fintype (Y₀ x)) (_ : ∀ x, Nonempty (Y₀ x)) (gen : (x : π.B) → Y₀ x → π.Z x)
      (C : Counter {l // long l} (fun l => π.Z l) Blk),
      (∀ l i, long (π.part l i) → K.Seeded l) ∧ (∀ l, K.Seeded l → π.count l ≤ 3) ∧ (∀ x, ¬ long x → expanded gen x = unif _) ∧
      (∀ l, C.len l = b) ∧ (∀ l : {l // long l}, Y₀ l = (κ × κ) ∧ expanded gen l = (unif κ).map (C.gen enc l)) ∧
      ∀ n U i, long (π.part (.inl (.seed n U)) i) := by
  intro K π long
  have e (l : {l // long l}) : π.Z l = (Fin b → Blk) := by
    obtain ⟨⟨l, i⟩, n, U, h⟩ := l
    cases h
    fin_cases i <;> rfl
  let C : Counter {l // long l} (fun l => π.Z l) Blk := ⟨fun _ => b, fun _ => ctr, fun l => Equiv.cast (e l).symm⟩
  let Y₀ (x : π.B) : Type := if long x then κ × κ else π.Z x
  have f (x) : Fintype (Y₀ x) := by
    by_cases h : long x
    · exact Fintype.ofEquiv (κ × κ) (Equiv.cast (if_pos h : Y₀ x = _).symm)
    · exact Fintype.ofEquiv (π.Z x) (Equiv.cast (if_neg h : Y₀ x = _).symm)
  have ne (x) : Nonempty (Y₀ x) := by
    by_cases h : long x
    · exact (Equiv.cast (if_pos h : Y₀ x = _)).nonempty
    · exact (Equiv.cast (if_neg h : Y₀ x = _)).nonempty
  let gen (x : π.B) (y : Y₀ x) : π.Z x :=
    if h : long x then C.gen enc ⟨x, h⟩ (Equiv.cast (if_pos h : Y₀ x = _) y).1 else Equiv.cast (if_neg h : Y₀ x = _) y
  have t := three_parts G K _ _ _ fun _ _ => Equiv.refl ((Fin b → Blk) × (Fin b → Blk) × (Fin b → Blk))
  refine ⟨Y₀, f, ne, gen, C, t.1, fun l _ => t.2.1 l, fun x h => ?_, fun _ => rfl, fun l => ⟨if_pos l.2, ?_⟩, fun n U i => ⟨n, U, rfl⟩⟩
  · have : gen x = Equiv.cast (if_neg h : Y₀ x = _) := funext fun y => dif_neg h
    rw [expanded, this]
    exact unif_map_equiv _
  · have : gen l = C.gen enc l ∘ Prod.fst ∘ Equiv.cast (if_pos l.2 : Y₀ l = _) := funext fun y => dif_pos l.2
    rw [expanded, this, ← PMF.map_comp, ← PMF.map_comp, unif_map_equiv]
    congr 1
    ext k
    rw [← mean_ind_eq, mean_map, mean_unif_prod]
    simp only [mean_const]
    exact mean_ind_eq _ _

end SeedEngine.Keyed.Witness
