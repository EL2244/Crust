import Model.Batch.PackedReal
import Model.Batch.PackedHonest
import Model.LC.Coin
set_option linter.unusedSectionVars false
namespace MM.Packed.Less
open Lean.Grind MM Sys MM.Index Lay Task Classical
attribute [local instance] Semiring.natCast Ring.intCast
variable {F E : Type} [Field F] [Field E] {ι : Type} [DecidableEq ι]

/-- Relation t of u' is slot k = t mod 648 for nonce t / 648: the 11 products of slot k of x_i and slot −k of ŝ_i, at the powers of w. -/
def uspCore (T : Task) (w : F) (t : Nat) : List (List (F × WAtom) × List (F × WAtom)) :=
  (List.range 11).map fun i =>
    ((List.range 256).map fun j => (w ^ (t % 648 * j), .nc (T.crd (t / 648 % T.K) (256 * i + j)).1 (T.crd (t / 648 % T.K) (256 * i + j)).2),
     (List.range 256).map fun j => (w ^ ((648 - t % 648) % 648 * j), .sh (256 * i + j)))

theorem uspCore_ok (T : Task) (w : F) (t : Nat) : (uspCore T w t).length = 11 ∧
    ∀ p ∈ uspCore T w t, ∀ x ∈ p.1 ++ p.2, match x.2 with | .nc p g => p < T.b ∧ g < T.κ | .sh j => j < 2816 := by
  refine ⟨by simp [uspCore], fun p hp x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  have hi := List.mem_range.1 hi
  have k : 0 < T.K := by have := T.K_eq; omega
  rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx <;> have hj := List.mem_range.1 hj
  · exact ⟨T.crd_lt (Nat.mod_lt _ k) (by omega), T.crd_slot_lt _ _⟩
  · show 256 * i + j < 2816; omega

/-- The same, with the products 0 · 0 that fill a piece. -/
def uspReal (T : Task) (w : F) (t : Nat) : List (List (F × WAtom) × List (F × WAtom)) := uspCore T w t ++ List.replicate (T.padN t) ([], [])
theorem uspReal_ok (T : Task) (w : F) (t : Nat) : (uspReal T w t).length = 11 + T.padN t ∧
    ∀ p ∈ uspReal T w t, ∀ x ∈ p.1 ++ p.2, match x.2 with | .nc p g => p < T.b ∧ g < T.κ | .sh j => j < 2816 := by
  refine ⟨by rw [uspReal, List.length_append, (uspCore_ok T w t).1, List.length_replicate], fun p hp x hx => ?_⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact (uspCore_ok T w t).2 p hp x hx
  · rw [(List.mem_replicate.1 hp).2] at hx; cases hx
theorem uspReal_take (T : Task) (w : F) (t : Nat) : (uspReal T w t).take 11 = uspCore T w t :=
  List.take_left' (uspCore_ok T w t).1
theorem lsum_uspReal (T : Task) (w : F) (t : Nat) (g : List (F × WAtom) × List (F × WAtom) → F) (h : g ([], []) = 0) :
    lsum (uspReal T w t) g = lsum (uspCore T w t) g := by
  have z : ∀ n, lsum (List.replicate n (([], []) : List (F × WAtom) × List (F × WAtom))) g = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, lsum_cons, ih, h]; grind
  rw [uspReal, lsum_append, z]; grind

theorem evalF_fm (T : Task) (ι' : Nat) (ev : Atom → F) (a : CF) :
    evalF ev (Real.fm T ι' a) = evalC (fun r => ev (.res (T.pmNo r.rnd (T.glob ι' r)))) a := by
  simp only [evalF, Real.fm, evalC, lsum_map]
theorem evalF_fms (T : Task) (ι' : Nat) (ev : Atom → F) (l : List Prd) :
    lsum (Real.fms T ι' l) (fun t => evalF ev t.1 * evalF ev t.2) = evalP (fun r => ev (.res (T.pmNo r.rnd (T.glob ι' r)))) l := by
  simp only [Real.fms, evalP, lsum_map, evalF_fm]

variable {T : Task} {L : Layout F E ι T} {H : List ι}
noncomputable def bits (T : Task) (σ : Nat → Nat → F) (ι' g i : Nat) : Bool := decide (σ (isrc T (4128 * T.c + (356 * ι' + i))) g = 1)
section main
variable (h : L.Ok H) (hh : (2 : F)⁻¹ * 2 = 1) (e1 : L.msk = fun i => Real.at' T (Real.rm T i) (Real.jOf T i))
  (e4 : L.fin = Real.at' T 11) (erm : L.rm = Real.rm T) {ι' : Nat} (hι : ι' < T.G)
  {σ : Nat → Nat → F} (hσ : ∀ n g, σ n g * σ n g = 1) (g : Nat)
include h hh e1 erm hι hσ

theorem env : Env (bits T σ ι' g)
    fun r => ideal T.c L.msk L.mxd (fun z => σ (isrc T z)) 11 (.res (T.pmNo r.rnd (T.glob ι' r))) g := by
  refine ⟨fun i hi => ?_, fun n x h5 h10 hx => ?_⟩
  · have m := T.glob_masked (r := ⟨4, i⟩) hι hi
    have a := Real.at_eq (F := F) (T := T) (.bits (356 * ι' + i)) (show 356 * ι' + i < 356 * T.G by omega)
    have e : L.msk (T.pmNo 4 (T.glob ι' ⟨4, i⟩)) = Real.spec T (.bits (356 * ι' + i)) := by
      rw [e1]; refine (Real.msk_eq m).trans ?_
      rw [show T.glob ι' ⟨4, i⟩ = Rel.num T (.bits (356 * ι' + i)) by simp only [glob, Rel.num]; omega]; exact a
    have s := hσ (isrc T (4128 * T.c + (356 * ι' + i))) g
    simp only [bits, ideal, e, Real.spec, evalS, evalF, lsum_cons, lsum_nil, decide_eq_true_eq]
    by_cases c : σ (isrc T (4128 * T.c + (356 * ι' + i))) g = 1 <;> simp only [c, decide_true, decide_false, if_true, Bool.false_eq_true,
      if_false] <;> grind
  · have m := T.glob_masked (r := ⟨n, x⟩) hι hx
    have ok : Rel.ok T (.coin n ι' x) := ⟨h5, h10, hι, hx⟩
    have e : L.msk (T.pmNo n (T.glob ι' ⟨n, x⟩)) = Real.spec T (.coin n ι' x) := by
      rw [e1]; exact (Real.msk_eq m).trans (Real.at_eq (.coin n ι' x) ok)
    show evalS _ _ (L.msk (T.pmNo n (T.glob ι' ⟨n, x⟩))) = _
    rw [e, Layout.evalS_congr (Real.spec_ok erm _ ok) (fun _ _ => rfl)
      fun a ha => Layout.ideal_stable h _ 10 11 (by omega) a (ha.mono h10) g]
    simp only [Real.spec, evalS, lsum_nil, evalF_fms]
    simp only [evalF, lsum_nil]; grind

include e4
omit h hh e1 erm hσ in
theorem last_eq {c x : Nat} (hc : c < 2) (hx : x < 124) : L.last σ (Rel.num T (.last ι' c x)) g
    = evalP (fun r => ideal T.c L.msk L.mxd (fun z => σ (isrc T z)) 11 (.res (T.pmNo r.rnd (T.glob ι' r))) g) (final c x).1
      + evalC (fun r => ideal T.c L.msk L.mxd (fun z => σ (isrc T z)) 11 (.res (T.pmNo r.rnd (T.glob ι' r))) g) (final c x).2 := by
  unfold Layout.last
  rw [e4, show Real.at' T 11 (Rel.num T (.last ι' c x)) = Real.spec T (.last ι' c x) from Real.at_eq (.last ι' c x) ⟨hι, hc, hx⟩]
  simp only [Real.spec, evalS, lsum_nil, evalF_fms, evalF_fm]; grind

theorem bit_is_less {c : Nat} (hc : c < 2) :
    L.last σ (2 * ι' + c) g = if wordR (bits T σ ι' g) c < 16291530649 then 1 else 0 :=
  (last_eq e4 hι g hc (x := 0) (by omega)).trans ((env h hh e1 erm hι hσ g).last_bit hc)
theorem keep_is_E_plus_r {c : Nat} (hc : c < 2) : L.last σ (2 * T.G + 123 * (2 * ι' + c)) g
    = ((2 ^ 27 * ((Lighter.above Lighter.row65p.F (sideW (bits T σ ι' g) c) : Int) - 1) + fineW (bits T σ ι' g) c + wordR (bits T σ ι' g) c : Int) : F) :=
  (last_eq e4 hι g hc (x := 1) (by omega)).trans ((env h hh e1 erm hι hσ g).last_keep hc)
theorem cell_is_onehot {c j : Nat} (hc : c < 2) (hj : j < 122) : L.last σ (2 * T.G + 123 * (2 * ι' + c) + (1 + j)) g
    = if Lighter.above Lighter.row65p.F (sideW (bits T σ ι' g) c) ≠ 0 ∧ wordR (bits T σ ι' g) c / 2 ^ 27 = j then 1 else 0 := by
  have := last_eq e4 hι (σ := σ) g hc (x := j + 2) (by omega)
  simp only [Rel.num, if_neg (show ¬ j + 2 = 0 by omega), show j + 2 - 1 = 1 + j by omega] at this
  exact this.trans ((env h hh e1 erm hι hσ g).last_cell hc hj)
end main

def sgn (T : Task) (σ : Nat → Nat → F) (e U l : Nat) : F := σ (isrc T (T.src e (T.c * U + l % T.c))) (l / T.c)
/-- The entry at coefficient l of unit U, with n first signs and the weights a and r. -/
def en (T : Task) (σ : Nat → Nat → F) (n : Nat) (a r : List Int) (U l : Nat) : F :=
  lsum (List.range n) (fun e => ((a.getD e 0 : Int) : F) * (4 : F)⁻¹ * sgn T σ e U l)
    + lsum (List.range n) (fun e => ((r.getD e 0 : Int) : F) * (4 : F)⁻¹ * sgn T σ e U l) * lsum (List.range 4) fun e => sgn T σ (n + e) U l

theorem nonce_is_block (e1 : L.msk = fun i => Real.at' T (Real.rm T i) (Real.jOf T i)) (e2 : L.mxd = Real.at' T 5) (e3 : L.non = Real.at' T 6)
    (σ : Nat → Nat → F) {p g : Nat} (hp : p < T.b) (he : T.c * g + p % T.c < 256) :
    evalS (fun z => σ (isrc T z) g) (fun a => ideal T.c L.msk L.mxd (fun z => σ (isrc T z)) 6 a g) (L.non p)
      = sgn T σ (T.nrun p - 1) (p / T.c) (T.c * g + p % T.c) * lsum (List.range (T.nu p)) fun u =>
          (((Real.part T p).mix (256 * T.uOf p) (256 * u) : Int) : F) * lsum (List.range 256) fun l => had 8 (T.c * g + p % T.c) l *
            en T σ (T.nrun p - 5) (Real.part T p).a ((Real.part T p).rows.getD 0 []) (T.mate p u / T.c) l := by
  have hr : p % T.c < T.c := Nat.mod_lt _ T.c_pos
  have cut : ∀ (f : Nat → F) (n d : Nat), (∀ e, n ≤ e → f e = 0) → lsum (List.range (n + d)) f = lsum (List.range n) f := fun f n d z => by
    induction d with
    | zero => rfl
    | succ d ih => rw [← Nat.add_assoc, lsum_range_succ, ih, z _ (by omega), Semiring.add_zero]
  have ws : ∀ (w : List Int) (q : Nat) (s : Nat → F), w.length ≤ 9 → lsum (Real.wsg T w q) (fun t => t.1 * s t.2)
      = lsum (List.range w.length) fun e => ((w.getD e 0 : Int) : F) * (4 : F)⁻¹ * s (T.src e q) := fun w q s hw => by
    rw [Real.wsg, lsum_map, show 9 = w.length + (9 - w.length) by omega, cut _ _ _ fun e he => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none he, Option.getD_none, Ring.intCast_zero]; grind]
    exact lsum_congr fun e he => by rw [if_pos (List.mem_range.1 he)]
  have sm : ∀ t q n g, t < 3 → q < T.b → ideal T.c L.msk L.mxd (fun z => σ (isrc T z)) (n + 1) (.res (T.b * t + q)) g
      = lsum (Real.sms T t q) fun x => x.1 * σ (isrc T x.2) g := fun t q n g ht hq => by
    have m := Real.msk_eq (F := F) (T.sm_masked ht hq)
    rw [Real.pm_sm] at m
    have : L.msk (T.b * t + q) = Real.spec T (.sm t q) := by
      rw [e1]; exact m.trans (Real.at_eq (.sm t q) ⟨ht, hq⟩)
    simp only [ideal, this, Real.spec, evalS, evalF, lsum_nil]
    grind
  have enq : ∀ U l, T.c * U + l % T.c < T.b → (U % 11 < 5 ↔ T.first p) → evalS (fun z => σ (isrc T z) (l / T.c))
      (fun a => ideal T.c L.msk L.mxd (fun z => σ (isrc T z)) 5 a (l / T.c)) (L.mxd (T.c * U + l % T.c))
      = en T σ (T.nrun p - 5) (Real.part T p).a ((Real.part T p).rows.getD 0 []) U l := fun U l hq hf => by
    have f : T.first (T.c * U + l % T.c) ↔ T.first p := by
      unfold Task.first at hf ⊢; rw [divmod_div _ (Nat.mod_lt _ T.c_pos)]; exact hf
    have ep : Real.part T (T.c * U + l % T.c) = Real.part T p := by unfold Real.part; simp only [f]
    have er : T.nrun (T.c * U + l % T.c) = T.nrun p := by unfold Task.nrun; simp only [f]
    have ln := Real.part_len (T := T) p
    have n9 : T.nrun p ≤ 14 := by unfold Task.nrun; split <;> omega
    have m : L.mxd (T.c * U + l % T.c) = Real.spec T (.en (T.c * U + l % T.c)) := by
      rw [e2]; exact Real.at_eq (.en _) hq
    have s0 := sm 0 _ 4 (l / T.c) (by omega) hq
    have s1 := sm 1 _ 4 (l / T.c) (by omega) hq
    rw [Real.sms, if_pos rfl, ep, ws _ _ (fun z => σ (isrc T z) (l / T.c)) (by omega)] at s0
    rw [Real.sms, if_neg (by omega), if_pos rfl, er, lsum_map] at s1
    rw [m]
    simp only [Real.spec, evalS, evalF, Real.one, lsum_cons, lsum_nil, s0, s1, ep]
    rw [ws _ _ (fun z => σ (isrc T z) (l / T.c)) (by omega), show (Real.part T p).a.length = T.nrun p - 5 by omega,
      show ((Real.part T p).rows.getD 0 []).length = T.nrun p - 5 by omega]
    simp only [en, sgn, Semiring.one_mul, Semiring.add_zero]
  have m : L.non p = Real.spec T (.nonce p) := by rw [e3]; exact Real.at_eq (.nonce p) hp
  have s2 := sm 2 p 5 g (by omega) hp
  rw [Real.sms, if_neg (by omega), if_neg (by omega)] at s2
  rw [m]
  simp only [Real.spec, evalS, evalF, Real.one, lsum_cons, lsum_nil, s2, lsum_map]
  rw [lsum_congr (l := List.range (T.nu p)) (g := fun u => (((Real.part T p).mix (256 * T.uOf p) (256 * u) : Int) : F) *
      lsum (List.range 256) fun l => had 8 (T.c * g + p % T.c) l *
        en T σ (T.nrun p - 5) (Real.part T p).a ((Real.part T p).rows.getD 0 []) (T.mate p u / T.c) l) fun u hu => ?_]
  · simp only [sgn, divmod_div _ hr, divmod_mod _ hr, Nat.div_add_mod]; grind
  · have hu := List.mem_range.1 hu
    have px := T.mate_lt hu
    have U : T.mate p u / T.c < 11 * T.K := div_lt_of_lt_mul' (T.b_eqc ▸ px.1)
    have f : T.mate p u / T.c % 11 < 5 ↔ T.first p := by
      rw [px.2.2]; unfold Task.nu at hu
      by_cases c : T.first p
      · simp only [c, if_true, iff_true]; omega
      · simp only [c, if_false, iff_false]; omega
    simp only [ideal.eq_3, px.2.1, mix, if_pos (show T.c * g + p % T.c < 2 ^ 8 from he)]
    rw [lsum_congr fun l _ => by rw [enq _ l (by rw [T.b_eqc]; exact divmod_lt (Nat.mod_lt _ T.c_pos) U) f]]
    grind
end MM.Packed.Less
