import Gyre.Async.Proof.Keys.GoodFits
import Gyre.Async.Proof.Model.OutputList
import Gyre.Async.Proof.Signing.SignsCtlProb
import Gyre.Async.Witness.Keys.Ok
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Game.Wit
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
open Gyre.Async.Base
open Gyre.Async.Game (K48)
open Gyre.Async.Wit48
variable {L : Type} [Field L] [Algebra Fq L] {p : Setup L} {u : Public} {H : Bytes → Common.Out}
variable {c : Ctx Fq (V L) ℕ} {s : Sd L} {η : Shape} {x : Wire → V L} {vals : List (Step × List (V L))}

def on (p : Setup L) (x : Wire → V L) : Sv →ₗ[Fq] Fq := Sc.ev fun w i => p.sc (onFirst x w i)
theorem lift_ev (φ : Sv) : (p.lift φ).ev (onFirst x) = algebraMap Fq _ (on p x φ) := by
  have : (p.lift φ).ev (onFirst x) = algebraMap Fq (V L) (φ.1 fun w i => p.sc (onFirst x w i)) + algebraMap Fq _ φ.2 := rfl
  rw [this, ← map_add]
  rfl
theorem preVals_eq (hc : c.circ = p.circuit u H) (hk : s.hd.kind ≠ .sign) (k : ℕ) : c.preVals s η vals k x =
    (p.products s η vals k).map fun y => algebraMap Fq _ (on p x y.1 * on p x y.2.1 - on p x y.2.2) := by
  have hm : c.circ.mode s η k = .mul := by rw [hc]; exact (mode_eq p u H s η k).trans (if_neg hk)
  have hp : c.circ.prods s η vals k = (p.products s η vals k).map fun y => (p.lift y.1, p.lift y.2.1, p.lift y.2.2) := by
    rw [hc]; exact (prods_eq p u H s η vals k).trans (if_neg hk)
  simp only [Ctx.preVals, hm, if_true, hp, List.map_map, Function.comp_def, lift_ev, map_sub, map_mul]

/-- The session's own values are 1, but for the slots of a key generation, which hold a. -/
def Ones (a : ℕ → Fq) (p : Setup L) (s : Sd L) (η : Shape) (x : Wire → V L) : Prop := ∀ n < p.counts.own s 0,
  on p x (own η 0 n) = if s.hd.kind = .keygen ∧ n < 11280 ∧ n % 2 = 0 then a (n / 2) else 1
theorem getD_map {α : Type} {l : List α} {f : α → V L} {i : ℕ} {a : α} (h : l[i]? = some a) : (l.map f).getD i 0 = f a := by
  simp [List.getD_eq_getElem?_getD, h]
theorem sc_at (a : Fq) : p.sc ((algebraMap Fq (V L) a) 0) = a := sc_alg p.toSetup a
theorem scalars_getD (xs : List (V L)) (i : ℕ) : (p.scalars xs).getD i 0 = p.sc (xs.getD i 0 0) := by
  simp only [Setup.scalars, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> simp

variable (hc : c.circ = p.circuit u H) (hk : s.hd.kind ≠ .sign) {a : ℕ → Fq} (h1 : Ones a p s η x)
include hc hk h1
theorem square_one {q : ℕ} (hq : q < p.counts.nbits s) :
    (c.preVals s η [] 0 x).getD ((if s.hd.kind = .keygen then p.counts.slots else 0) + q) 0 = 1 := by
  rw [preVals_eq hc hk, getD_map (products_square p hq), h1 _ (by
    simp only [Plan.Sizes.own, Plan.Sizes.start1, if_neg hk]; omega), if_neg fun e => by
      have := head_count p e.1
      simp only [Plan.Sizes.count1, Plan.Sizes.start1] at this e
      omega]
  simp
theorem bits_pass (hv : valsAt vals (.pre 0) = padded s.f (c.preVals s η [] 0 x)) :
    Plan.bitsPass p.counts p.roots s vals = true := by
  have e : ((valsAt vals (.pre 0)).drop (if s.hd.kind = .keygen then p.counts.slots else 0)).take (p.counts.nbits s) =
      List.replicate (p.counts.nbits s) 1 := by
    refine List.ext_getElem? fun q => ?_
    by_cases hq : q < p.counts.nbits s
    · have := square_one hc hk h1 hq
      rw [← Output.padded_getD s.f, ← hv, List.getD_eq_getElem?_getD] at this
      rw [List.getElem?_take_of_lt hq, List.getElem?_drop, List.getElem?_replicate, if_pos hq]
      exact (Option.getD_eq_iff.1 this).elim id fun h => absurd h.2 zero_ne_one
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have k : p.counts.kept s vals = (List.replicate (p.counts.nbits s) 1).zipIdx := by
    rw [Plan.Sizes.kept, e]
    exact List.filter_eq_self.2 fun w hw => by simp [List.eq_of_mem_replicate (List.fst_mem_of_mem_zipIdx hw)]
  have r : root 1 * root 1 = 1 :=
    (epsilon_spec (p := fun s : Fq => s.val ≤ q / 2 ∧ s * s = 1) ⟨1, by decide, one_mul _⟩).2
  have sl : p.roots.slope 1 ^ 2 = p.roots.half ^ 2 := by
    have : p.roots.slope 1 = (2 * root (p.sc ((algebraMap Fq (V L) 1) 0)))⁻¹ := by rw [map_one]; rfl
    rw [this, sc_at, inv_pow, mul_pow, pow_two (root 1), r, mul_one, ← inv_pow]
    rfl
  simp only [Plan.bitsPass, k, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_zipIdx,
    List.length_replicate]
  exact ⟨Nat.le_add_right .., fun w hw => by rw [List.eq_of_mem_replicate (List.fst_mem_of_mem_zipIdx hw), sl]⟩
omit hc in
theorem slot_vals (hg : s.hd.kind = .keygen) (i : Fin 5640) :
    on p x (own η 0 (2 * i)) = a i ∧ on p x (own η 0 (2 * i + 1)) = 1 := by
  have := head_count p hg
  simp only [Plan.Sizes.count1] at this
  have lt (n : ℕ) (hn : n < 11280) : n < p.counts.own s 0 := by simp only [Plan.Sizes.own, if_neg hk]; omega
  exact ⟨(h1 _ (lt _ (by omega))).trans ((if_pos ⟨hg, by omega, by omega⟩).trans (congrArg a (by omega))),
    (h1 _ (lt _ (by omega))).trans (if_neg fun e => by omega)⟩
theorem slot_opened (hg : s.hd.kind = .keygen) {v0 : List (Step × List (V L))}
    (h0 : valsAt v0 (.pre 0) = padded s.f (c.preVals s η [] 0 x)) (i : Fin 5640) :
    (p.scalars (valsAt v0 (.pre 0))).getD i 0 = a i * a i - 1 := by
  rw [scalars_getD, h0, Output.padded_getD, preVals_eq hc hk,
    getD_map (a := (slotA η i, slotA η i, own η 0 (2 * i + 1))) (by
      rw [products_eq, if_neg (not_not.2 hg), if_pos rfl, List.getElem?_append_left (by rw [List.length_ofFn]; exact i.2),
        List.getElem?_ofFn, dif_pos i.2]), sc_at, slotA, (slot_vals hk h1 hg i).1, (slot_vals hk h1 hg i).2]
theorem slot_cube (hg : s.hd.kind = .keygen) {v0 : List (Step × List (V L))}
    (h0 : valsAt v0 (.pre 0) = padded s.f (c.preVals s η [] 0 x))
    (hv : valsAt vals (.pre 1) = padded s.f (c.preVals s η v0 1 x)) (i : Fin 5640) :
    (p.scalars (valsAt vals (.pre 1))).getD i 0 = a i * (a i * a i) := by
  rw [scalars_getD, hv, Output.padded_getD, preVals_eq hc hk, getD_map (a := (slotA η i, p.slotSq η v0 i, 0)) (by
    rw [products_eq, if_neg (not_not.2 hg), if_neg one_ne_zero, List.getElem?_ofFn, dif_pos i.2]), sc_at, slotA, Setup.slotSq,
    slot_opened hc hk h1 hg h0, map_add, map_smul, (slot_vals hk h1 hg i).1, (slot_vals hk h1 hg i).2,
    show on p x 1 = 1 from Sc.ev_one _]
  simp
theorem trits_some (ha : ∀ i, a i * (a i * a i) = 1) (hg : s.hd.kind = .keygen) {v0 : List (Step × List (V L))}
    (h0 : valsAt v0 (.pre 0) = padded s.f (c.preVals s η [] 0 x))
    (hv : valsAt vals (.pre 1) = padded s.f (c.preVals s η v0 1 x)) : (p.trits η vals).isSome = true := by
  obtain ⟨pl, e⟩ := Ctl.passing_all (m := 5632) (by norm_num) fun i : Fin 5640 =>
    show (p.scalars (valsAt vals (.pre 1))).getD i 0 ≠ 0 by rw [slot_cube hc hk h1 hg h0 hv, ha]; exact one_ne_zero
  rw [Setup.trits, keyOf, e]
  rfl
omit h1 in
theorem pre_ne' (k : ℕ) (h : k = 0 ∨ s.hd.kind = .keygen) : c.preVals s η vals k x ≠ [] := by
  rw [preVals_eq hc hk, Ne, List.map_eq_nil_iff]
  intro e
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · have := products_square p (s := s) (η := η) (vals := vals) (q := 0) (by
      simp [Plan.Sizes.nbits, Setup.counts, Plan.mldsa])
    rw [e] at this
    cases this
  · have hg := h.resolve_left (by omega)
    rw [products_eq, if_neg (not_not.2 hg), if_neg (by omega), List.ofFn_eq_nil_iff] at e
    cases e
omit h1 in
theorem runs_eq (st : Step) : c.circ.runs s η vals st = (decide (Plan.Allowed s η) &&
    (decide (st ≠ .give ∧ vals.lookup (.pre 0) = none) || Plan.bitsPass p.counts p.roots s vals) &&
    (st matches .pre _ || s.hd.kind ≠ .keygen || (p.trits η vals).isSome)) := by
  rw [hc]
  show (_ && Plan.mayRun p.counts p.roots s vals st && (p.whole u H).runs s η vals st) = _
  rw [Plan.mayRun, if_neg hk]
  congr 1
  exact if_neg hk
end Gyre.Async.Game.Wit
