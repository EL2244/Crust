import Refine.Glaze.Proof.Steer.Phase
import Fips204.Proof.Transform
/-! # Products with column 0 -/
noncomputable section
namespace Refine.Glaze.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering
open Common (Bytes Fq q modpm)
open Fips204 (R Rq mul1)
open Mldsa (par rq Red Poly)
open Ans (q_eq)
open Tab

/-- The key whose columns the tables hold: on a centred row, A_0 v0 stands in column 0. -/
def held (S : Steering.Key) : Steering.Key :=
  { S with col := fun s k => match S.file with
    | none => S.col s k
    | some F => if s = 0 then product (S.col 0 k) F.v0 else S.col s k }
/-- The list v holds the transforms of the n rows of col. -/
def FirstIs (v : List Poly) (n : ℕ) (col : ℕ → ℕ → ℤ) : Prop :=
  v.length = n ∧ ∀ r < n, Red v[r]! ∧ ∀ i, col r i = ((Fips204.intt (rq v[r]!))[i]!).val
def Files (c : Option (centred.File × Vec Poly)) (S : Steering.Key) : Prop := match S.file with
  | none => c = none
  | some F => ∃ f first, c = some (f, first) ∧ FileIs f F ∧ FirstIs first.val S.P.k (S.col 0)
/-- The table T serves the key S. -/
def Serves (T : steer.Table) (S : Steering.Key) : Prop := TableIs T (held S) ∧ Files T.centred S
theorem held_none {S : Steering.Key} (h : S.file = none) : held S = S := by
  obtain ⟨_, _, _, _, _, _, _⟩ := S
  cases h; rfl

theorem times_range (a y i) : 0 ≤ product a y i ∧ product a y i < q :=
  ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
def up (a : ℕ → ℤ) : Fin 256 → Fq := fun j => a j
theorem turn_up (a : ℕ → ℤ) (e i : Fin 256) : ((turn a e i : ℤ) : Fq) = if e ≤ i then up a (i - e) else -up a (i - e) := by
  have := e.2; have := i.2
  unfold turn up
  by_cases c : e ≤ i
  · rw [if_pos c, if_pos (show e.val ≤ i.val from c), Fin.sub_val_of_le c]
  · have c' : ¬ e.val ≤ i.val := c
    rw [if_neg c, if_neg c', Int.cast_neg, Fin.val_sub, Nat.mod_eq_of_lt (by omega), show 256 - e.val + i.val = i.val + 256 - e.val by omega]
theorem times_up (a y : ℕ → ℤ) : up (product a y) = mul1 (up a) (up y) := by
  funext i
  rw [up, product, ZMod.intCast_mod, mul1, ← Fin.sum_univ_eq_sum_range (fun j => y j * turn a j i), Int.cast_sum]
  exact sum_congr rfl fun e _ => by rw [Int.cast_mul, turn_up, mul_comm]; rfl
theorem mul1_comm (a b : Fin 256 → Fq) : mul1 a b = mul1 b a :=
  Fips204.Ntt.ntt_injective (by rw [Fips204.ntt_mul1, Fips204.ntt_mul1, mul_comm])
theorem mul1_assoc (a b c : Fin 256 → Fq) : mul1 a (mul1 b c) = mul1 (mul1 a b) c :=
  Fips204.Ntt.ntt_injective (by simp only [Fips204.ntt_mul1, mul_assoc])
theorem turn_mul (a : ℕ → ℤ) (e : Fin 256) : up (turn a e) = mul1 (up a) (Pi.single e 1) := by
  funext i
  rw [up, turn_up, mul1, sum_eq_single e (fun b _ hb => by simp [hb]) (by simp)]
  simp
/-- A_0 U_0 = A_0 y + s X^e A_0 v0 modulo q. -/
theorem times_shift (a y v : ℕ → ℤ) (s : ℤ) (e i : ℕ) (he : e < 256) (hi : i < 256) :
    product a (fun j => modpm (y j + s * turn v e j) q) i % q = (product a y i + s * turn (product a v) e i) % q := by
  refine (ZMod.intCast_eq_intCast_iff' _ _ q).1 ?_
  have u : up (fun j => modpm (y j + s * turn v e j) q) = up y + (s : Fq) • up (turn v e) := by
    funext j
    simp only [up, modpm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split
    · rw [ZMod.intCast_mod]; push_cast; rfl
    · rw [Int.cast_sub, ZMod.intCast_mod, Int.cast_natCast, ZMod.natCast_self]; push_cast; ring
  have l (b c : Fin 256 → Fq) : mul1 (up a) (b + (s : Fq) • c) = mul1 (up a) b + (s : Fq) • mul1 (up a) c := by
    funext k
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul1, mul1, mul1, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have := congrFun (times_up a fun j => modpm (y j + s * turn v e j) q) ⟨i, hi⟩
  rw [u, l, turn_mul v ⟨e, he⟩, mul1_assoc, ← times_up, ← times_up, ← turn_mul] at this
  push_cast
  exact this

theorem image_spec (first : Slice Poly) (n : ℕ) (col : ℕ → ℕ → ℤ) (h : FirstIs first.val n col) (y : Std.Array I32 256#usize)
    (f : ℕ → ℤ) (hy : ∀ p < 256, (y.val[p]!).val = f p) :
    steer.image first y ⦃ v => Has u32 v.val n fun k => product (col k) f ⦄ := by
  unfold steer.image steer.image_loop0
  refine spec_bind (fill_loop _ (fun i (v : U32) => (v.val : ℤ) = f i % q) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' z _ hi e _ _
    simp only [steer.image_loop0.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec y i hi as ⟨x, ex⟩
    have c : (IScalar.cast IScalarTy.I64 x).val = x.val := by scalar_tac
    step with Mldsa.reduce_signed_spec (IScalar.cast IScalarTy.I64 x) (by rw [c]; scalar_tac) as ⟨r, er⟩
    step as ⟨z', ez⟩
    exact ⟨r, by rw [er, c, ex, hy _ hi], by rw [ez]⟩
  · intro it it' z e; simp [steer.image_loop0.body, e]
  rintro hat ⟨g, -⟩
  have red : Red hat := fun i hi => by
    have := g i (Nat.zero_le _) hi
    have := Int.emod_lt_of_pos (f i) (show (0 : ℤ) < q by decide)
    omega
  have eh : (rq hat).get = up f := funext fun i => by
    show (rq hat)[i.val] = _
    rw [rq, Vector.getElem_ofFn, ← Int.cast_natCast, g i (Nat.zero_le _) i.2, ZMod.intCast_mod]; rfl
  step with Mldsa.ntt_spec hat red as ⟨t, t1, t2⟩
  unfold steer.image_loop1
  have big := first.property
  refine index_loop _ (fun k (v : Vec Poly) => Has u32 v.val k fun k => product (col k) f) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
  · rintro r it it' v hr e ⟨h1, h2⟩
    have hr : r.val < first.val.length := by simpa using hr
    obtain ⟨a1, a2⟩ := h.2 r.val (h.1 ▸ hr)
    simp only [steer.image_loop1.body, e, bind_tc_ok]
    step with slice_get first r hr as ⟨a, ea⟩
    rw [← ea] at a1 a2
    step with Mldsa.product_spec a t a1 t1 as ⟨p, p1, p2⟩
    step with Mldsa.intt_spec p p1 as ⟨u, u1, u2⟩
    step as ⟨v', ev⟩
    refine ⟨_, rfl, by rw [ev]; simp [h1], fun x hx i hi => ?_⟩
    rw [ev]
    by_cases c : x = r.val
    · rw [c, getElem!_pos (v.val ++ [u]) _ (by simp [h1]), List.getElem_append_right (by omega)]
      simp only [h1, Nat.sub_self, List.getElem_cons_zero]
      have ec : up (col r.val) = (Fips204.intt (rq a)).get := funext fun j => by
        rw [up, a2, Int.cast_natCast, ZMod.natCast_zmod_val, getElem!_pos (Fips204.intt (rq a)) j.val j.2]; rfl
      have := congrFun (times_up (col r.val) f) ⟨i, hi⟩
      rw [ec, ← eh, ← Fips204.ringProduct_get, ← Fips204.intt_multiply, Fips204.ntt_intt, ← t2, ← p2, ← u2] at this
      have r1 := times_range (col r.val) f i
      have e2 : ((product (col r.val) f i : ℤ) : Fq) = (((u.val[i]!).val : ℤ) : Fq) :=
        this.trans (by show (rq u)[i] = _; rw [rq, Vector.getElem_ofFn, Int.cast_natCast])
      have := (ZMod.intCast_eq_intCast_iff' _ _ q).1 e2
      rw [Int.emod_eq_of_lt r1.1 r1.2, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u1 i hi)] at this
      exact this.symm
    · rw [getElem!_pos (v.val ++ [u]) _ (by simp [h1]; omega), List.getElem_append_left (by omega), ← getElem!_pos v.val x (by omega)]
      exact h2 x (by omega) i hi
  · intro it it' v e g
    simp only [steer.image_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [h.1] using g⟩

end Refine.Glaze.Steer
