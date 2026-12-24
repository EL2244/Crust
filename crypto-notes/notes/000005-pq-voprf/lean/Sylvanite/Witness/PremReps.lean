import Sylvanite.Witness.RefineReps
import Sylvanite.Proof.Impl.ProtoNew
import Sylvanite.Spec.Claims.Suite
/-!
The premises of `NizkLink` on the key proof are met together: in each suite, every key, witness and mask of the
specification is represented by Rust values, and there are small witnesses other than zero.
-/
open Aeneas Aeneas.Std sylvanite_core Matrix

namespace Sylvanite.Witness.Reps
open Impl Params
variable {cx : params_ctx.Ctx} {P : Params} {C : Consts P}

theorem exists_rows (h : Ctx.WF cx C) {k : ℕ} (hk : k < 2 ^ 32) (v : Fin k → P.Rq) :
    ∃ l : alloc.vec.Vec (alloc.vec.Vec U64), Rows h l.val v := by
  have one (x : P.Rq) : ∃ a : alloc.vec.Vec U64, Vals h.rg a.val fun _ : Fin 1 => x := by
    obtain ⟨a, m⟩ := exists_matVals h.rg (m := 1) (n := 1) (by have := h.num.small.1; omega) fun _ _ => x
    exact ⟨a, m.len, m.red, fun i => by simpa using m.eq i 0⟩
  choose g hg using one
  obtain ⟨l, hl⟩ := exists_vec (List.ofFn fun i => g (v i)) (by simpa)
  exact ⟨l, by simp [hl], fun i _ => by simpa only [hl, List.getElem_ofFn] using hg (v i)⟩

theorem exists_stmt (h : Ctx.WF cx C) (K : P.FullKey) : ∃ st, PkStmt.Rep h st K := by
  obtain ⟨-, h2, h3, -, h5, -⟩ := h.num.small
  have b {x y : ℕ} (hx : x ≤ 16) (hy : y ≤ 32) : x * y < 2 ^ 32 := lt_of_le_of_lt (Nat.mul_le_mul hx hy) (by norm_num)
  have tm : (P.e + 1) * P.m ≤ 32 := (Nat.mul_le_mul (Nat.succ_le_succ h5) h3).trans (by norm_num)
  obtain ⟨a, ha⟩ := exists_rows h (b h2 (h2.trans (by norm_num))) fun u => K.A (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  obtain ⟨x, hx⟩ := exists_rows h (b h2 (h3.trans (by norm_num))) fun u => K.B (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  obtain ⟨u, hu⟩ := exists_rows h (b h2 tm) fun u => cols K.U (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  obtain ⟨w, hw⟩ := exists_rows h (b h3 tm) fun u => cols K.V (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  exact ⟨{ a, b := x, u, v := w, tinv := cx.tinv }, ha, hx, hu, hw, rfl⟩

theorem exists_mod {q : ℕ} [NeZero q] (hq : q < 2 ^ 64) (z : List ℤ) (hz : z.length < 2 ^ 32) :
    ∃ y : alloc.vec.Vec U64, ModList q y.val z := by
  have val (x : ℤ) : (⟨BitVec.ofNat _ (x : ZMod q).val⟩ : U64).val = (x : ZMod q).val :=
    Nat.mod_eq_of_lt ((ZMod.val_lt _).trans hq)
  obtain ⟨y, hy⟩ := exists_vec (z.map fun x : ℤ => (⟨BitVec.ofNat _ (x : ZMod q).val⟩ : U64)) (by simpa)
  refine ⟨y, fun i hi => ?_, ?_⟩
  · rw [getElem!_pos y.val i hi]
    simp only [hy, List.getElem_map, val]
    exact ZMod.val_lt _
  · rw [hy, List.map_map]
    refine (List.map_congr_left (g := Int.cast) fun x _ => by simp only [Function.comp, val, ZMod.natCast_zmod_val]).trans ?_
    simp [← List.map_eq_flatMap]

/-- Noise with all coefficients 2 is small. -/
theorem small : SmallWit (P := P) ⟨fun _ _ => Neg.ofCoeff fun _ => 2, fun _ _ => Neg.ofCoeff fun _ => 2,
    fun _ _ => Neg.ofCoeff fun _ => 2, 0⟩ := by
  constructor <;> simp [Neg.coeff_ofCoeff, Neg.l1]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- All premises of `pk_prove` but `SmallWit`, which include those of `verify_pk` and `key_matrix`. -/
theorem met {O} [Hashing O] (s : SuiteId) : ∃ cx, s.row.Loads cx ∧ ∃ h : Ctx.WF cx s.C,
    ∀ (pk : PubKey s.C.hashes) A (w : s.P.PkWit) (z : List ℤ), z.length = s.C.Jg →
      ∃ (st : nizk_pk.PkStmt) (xs : Slice _) (y : Slice U64) (h0 : Array U64 _), PkStmt.Rep h st ⟨pk.mat, A⟩ ∧ digestV h0 = s.C.h0Pk hashFn pk ∧
        Rows h xs.val (witList w).get ∧ ModList s.P.q y.val z := by
  obtain ⟨cx, e, -, h⟩ := WP.spec_imp_exists s.new
  refine ⟨cx, e, h, fun pk A w z hz => ?_⟩
  obtain ⟨st, hs⟩ := exists_stmt h ⟨pk.mat, A⟩
  obtain ⟨h0, hh⟩ := exists_digest (s.C.h0Pk hashFn pk)
  obtain ⟨xs, hx⟩ := exists_rows h (v := (witList w).get) (by
    simp [witList, List.length_flatMap]
    cases s <;> decide)
  obtain ⟨y, hy⟩ := exists_mod (q := s.P.q) (by cases s <;> decide) z (by rw [hz]; cases s <;> decide)
  exact ⟨st, xs.deref, y.deref, h0, hs, hh, by rwa [deref_val], by rwa [deref_val]⟩

end Sylvanite.Witness.Reps
