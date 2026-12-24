import Faest.Proof.BitsLin
import Selection.Spec.Search
import Selection.Proof.Eval
import Selection.Proof.Ratio.Count
import Selection.Proof.Ratio.Fresh
import Selection.Proof.Seeds.Mean
/-! From the failure of `sel` on one row to its failure on any row. -/
namespace Selection.Scheme
open Faest Faest.Enum Eval Ratio
open Faest.Prog hiding pure bind

theorem bernoulli {p : Rat} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : Nat) : (1 - p) ^ n * (1 + n * p) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : 0 ≤ (1 - p) ^ n := Rat.pow_nonneg (by grind)
    have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have h2 := Rat.mul_nonneg hx (Rat.mul_nonneg (Rat.mul_nonneg h0 h0) (show (0 : Rat) ≤ n + 1 by grind))
    rw [Rat.pow_succ, Rat.natCast_add]
    have : ((1 : Nat) : Rat) = 1 := rfl
    grind

theorem pow_mul' (a : Rat) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, pow_add', ih, Rat.pow_succ]

/-- `2 ^ 32` trials that each succeed with probability at least `2 ^ (-20)`. -/
theorem all_miss {p : Rat} (h0 : 1 / 2 ^ 20 ≤ p) (h1 : p ≤ 1) : (1 - p) ^ 2 ^ 32 ≤ 1 / 2 ^ 4096 := by
  have hc : ((2 ^ 20 : Nat) : Rat) = 1048576 := by decide +kernel
  have h4 : 0 ≤ 1048576 * p - 1 := by grind
  have hx : 0 ≤ (1 - p) ^ 2 ^ 20 := Rat.pow_nonneg (by grind)
  have h2 := bernoulli (show 0 ≤ p from Rat.le_trans (by decide +kernel) h0) h1 (2 ^ 20)
  rw [show 2 ^ 32 = 2 ^ 20 * 4096 by decide, pow_mul']
  rw [hc] at h2
  generalize (1 - p) ^ 2 ^ 20 = x at *
  have h5 : x ≤ 1 / 2 := by have := Rat.mul_nonneg hx h4; grind
  exact Rat.le_trans (pow_le_pow hx h5 _) (by decide +kernel)

/-- Distinct entries of a uniform table are independent. -/
theorem avg_entries {α : Type} [Enum α] [Nonempty α] {M : Nat} (d : α) (p : α → Prop) {l : List Nat} (hl : l.Nodup)
    (hM : ∀ a ∈ l, a < M) :
    avg (fun T : Vector α M => ind (∀ a ∈ l, p (T.getD a d))) = avg (fun x => ind (p x)) ^ l.length := by
  induction l with
  | nil => simp [ind_true]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    rw [avg_set (hM a (.head _)), List.length_cons, Rat.pow_succ, ← ih hl fun b hb => hM b (.tail _ hb),
      ← avg_mul_right]
    refine avg_congr fun T => ?_
    rw [← avg_mul_left]
    refine avg_congr fun x => ?_
    rw [← ind_and, List.forall_mem_cons, and_comm]
    refine ind_congr (and_congr (forall_congr' fun b => forall_congr' fun hb => ?_) ?_)
    · simp only [Vector.getD, Vector.toArray_set, Array.getD_eq_getD_getElem?,
        Array.getElem?_set_ne _ (show a ≠ b from fun e => ha (e ▸ hb))]
    · simp only [Vector.getD, Vector.toArray_set, Array.getD_eq_getD_getElem?, Array.getElem?_set_self, Option.getD_some]

theorem reg_entries {m l M n : Nat} (hM : ∀ x : BitVec l, x.toNat < M) {xs : Fin n → BitVec l} (hx : ∀ j k, xs j = xs k → j = k) :
    Reg fun T : Vector (BitVec m) M => Vector.ofFn fun j => T.getD (xs j).toNat 0 := by
  refine (Reg.ofFn.comp ((Reg.restrict (β := BitVec m) (pt := fun j => (⟨(xs j).toNat, hM _⟩ : Fin M)) fun j k e =>
    hx j k (BitVec.eq_of_toNat_eq (Fin.mk.inj e))).comp Reg.vecToFun)).congr fun T => ?_
  ext j hj : 1
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn, vec_getD_eq T _ (hM _), Fin.getElem_fin]

variable {S : Scheme}

theorem fails_eq (f : S.Others) (R : S.Row) :
    S.probOthers f (do pure (← S.sel R).isNone) = ind (ev f (S.sel R) = none) := by
  show ex _ _ _ = _
  rw [ex_bind, ex_det (S.sel_det _), ex_pure, ind_bool]
  exact ind_congr Option.isNone_iff_eq_none

/-- No counter reaches `2 ^ 32`, so this says that the search fails. -/
theorem all_iff_none {α : Type} {r : Option (BitVec 32 × α)} : r.all (2 ^ 32 ≤ ·.1.toNat) = r.isNone := by
  cases r with
  | none => rfl
  | some a => simpa using a.1.isLt

/-- Events that each have probability 1 hold together on every path. -/
theorem all_of_one {α ι : Type} {p : Prog Sig.empty α} {g : ι → α → Rat} (h1 : ∀ j a, g j a ≤ 1)
    (h : ∀ j, 1 ≤ p.expect (g j)) : Prog.All (fun a => ∀ j, 1 ≤ g j a) p := by
  induction p with
  | pure a => exact h
  | query q => exact nomatch q
  | unif n k ih =>
    refine fun i => ih i fun j => Rat.not_lt.1 fun hi => ?_
    have := avg_pos (g := fun i => 1 + -1 * (k i).expect (g j)) (fun i => by have := expect_le (k i) (h1 j); grind) i (by grind)
    have h := h j
    rw [avg_add, avg_const, avg_mul_left] at this
    rw [expect_unif] at h
    grind

theorem one_le_ex {O : Sig} {F : (q : O.Q) → O.R q} {α ι : Type} {p : Prog O α} {g : ι → α → Rat} {g' : α → Rat}
    (h : ∀ j, 1 ≤ Eval.ex F p (g j)) (h1 : ∀ j a, g j a ≤ 1) (h' : ∀ a, (∀ j, 1 ≤ g j a) → 1 ≤ g' a) : 1 ≤ Eval.ex F p g' :=
  le_expect_on (all_of_one h1 h) h'

theorem rarelyFails {law : Prog Sig.empty S.Others} {δ ε : Rat}
    (correct : ∀ F μ, S.probWith F (do
      let (pk, w) ← S.others S.gen
      let p ← S.others (S.pre pk w)
      let (_, ch) ← S.challenge p.1 p.2.1 μ
      pure (ch.isNone || (← S.check pk μ (← S.fin p μ)))) = 1)
    (row : ∀ R, law.expect (fun f => S.probOthers f do pure (← S.sel R).isNone) ≤ δ)
    (rows : (2 ^ (S.h * S.c) : Nat) * δ ≤ ε) : S.RarelyFails law ε := by
  simp only [fails_eq] at row
  let bad (f : S.Others) := lsum elems fun R => ind (ev f (S.sel R) = none)
  have hb : law.expect bad ≤ ε := by
    rw [expect_lsum]
    refine Rat.le_trans (lsum_le_length_mul fun R _ => row R) ?_
    rwa [show (elems : List S.Row).length = 2 ^ (S.h * S.c) from (card_vector _).trans (by rw [card_bitVec, Nat.pow_mul])]
  have one (f R) : ind (ev f (S.sel R) = none) ≤ bad f := le_lsum_of_mem (fun _ _ => ind_nonneg _) (complete R)
  refine ⟨fun R => Rat.le_trans (expect_mono _ fun f => fails_eq f _ ▸ one f _) hb, fun F μ hF => ?_⟩
  have each (f) : 1 + -1 * bad f ≤ S.probWith (F f) (S.signs (μ f)) := by
    by_cases h : ∃ R, ev f (S.sel R) = none
    · obtain ⟨R, h⟩ := h
      have h1 := one f R
      have h2 : 0 ≤ S.probWith (F f) (S.signs (μ f)) := expect_nonneg _ fun b => ind_bool b ▸ ind_nonneg _
      rw [ind_true h] at h1
      grind
    · have h1 : 0 ≤ bad f := lsum_nonneg fun _ _ => ind_nonneg _
      refine Rat.le_trans (show _ ≤ 1 by grind) ?_
      have le {α : Type} (p : Prog S.All α) {g : α → Rat} (h : ∀ a, g a ≤ 1) : Eval.ex (F f) p g ≤ 1 := expect_le _ h
      have c (m) : 1 ≤ Eval.ex _ _ _ := le_of_eq' (correct (F f) m).symm
      show _ ≤ Eval.ex _ _ _
      simp only [signs, challenge, ex_bind, ex_pure, ind_bool] at c ⊢
      have one (m k) (p : S.Presig) := le (S.inp p.1 p.2.1) fun ι => le (S.row ι m) fun R => le (S.others (S.sel R)) fun ch =>
        le (S.fin p m) fun σ => le (S.check k m σ) fun b => ind_le_one ((ch.isNone || b) = true)
      refine one_le_ex c (fun m k => le _ (one m k.1)) fun k hk => ?_
      refine one_le_ex hk (fun m => one m k.1) fun p hp => Rat.le_trans (hp (μ f k.1 p.1)) ?_
      refine Rat.le_trans (ex_mono _ fun ι => Rat.le_trans (ex_mono _ fun R => ?_) (le_of_eq' (ex_const ..)))
        (le_of_eq' (ex_const ..))
      rw [others, ex_lift (F := f) (F' := F f) (fun q => ask (S := S.All) (.other q)) fun q => congrArg Prog.pure (hF f q),
        ex_det (S.sel_det _)]
      cases e : ev f (S.sel R)
      · exact absurd ⟨R, e⟩ h
      · exact Rat.le_refl
  have := expect_mono law each
  rw [expect_add, expect_const, expect_mul_left] at this
  grind

theorem rarelyFailsMeans : RarelyFailsMeans := by
  refine fun S law ε h => ⟨fun R hR => Rat.le_trans (le_expect_on (Seeds.always_iff.1 hR) fun f hf => ?_) (h.1 R),
    fun F μ hF hr => ?_⟩
  · change Eval.ex _ _ _ = _ at hf
    rw [ex_bind, ex_det (S.sel_det _), ex_pure] at hf
    rw [fails_eq, ind_true]; · exact Rat.le_refl
    cases e : ev f (S.sel (R f))
    · rfl
    · rw [e] at hf; exact absurd (show (1 : Rat) = 0 from hf) (by decide)
  · have h1 := expect_le_on (c := 0) (Seeds.always_iff.1 hr) (f := fun f => S.probWith (F f) (S.signs (μ f))) fun f hf => by
      show Eval.ex _ _ _ ≤ _
      simp only [signs, ex_bind]
      refine Rat.le_trans (ex_mono _ fun k => Rat.le_trans (ex_mono _ fun p => Rat.le_trans (ex_mono _ fun σ =>
        le_of_eq' (hf _ _ σ)) (le_of_eq' (ex_const ..))) (le_of_eq' (ex_const ..))) (le_of_eq' (ex_const ..))
    have h2 := h.2 F μ hF
    grind

end Selection.Scheme
