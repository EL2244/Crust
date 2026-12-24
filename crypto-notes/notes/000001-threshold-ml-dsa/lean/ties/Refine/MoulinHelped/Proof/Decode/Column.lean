import Refine.MoulinHelped.Proof.Decode.Lists
import Refine.MoulinHelped.Proof.Decode.Off
import Refine.MoulinHelped.Proof.Decode.Spec
import Refine.MoulinHelped.Proof.Decode.Twin
open Common Moulin MoulinMajority MoulinHelped
/-! # Columns of points -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset
variable {G : Setup} {ρ n t : ℕ} {σ : ℕ → Party G}

def entry (S : List U8) (v : List ℕ) (s : ℕ) : ℕ := v.getD ((nums S).idxOf s) 0
def ColFits (f : ℕ) (S : List U8) (Y : List ℕ) : decode.Column → Prop
  | .P v => Fits f Y fun s => (entry S (v.val.map (·.val)) s : Fp)
  | .Q v => Fits f Y fun s => (entry S (v.val.map (·.val)) s : Fq)
def colOff (f need : ℕ) (S : List U8) (Y : List ℕ) : decode.Column → List ℕ
  | .P v => offOf f need (fun s => (entry S (v.val.map (·.val)) s : Fp)) (nums S) Y
  | .Q v => offOf f need (fun s => (entry S (v.val.map (·.val)) s : Fq)) (nums S) Y

theorem getD_cast {T K : Type} [Semiring K] (g : T → ℕ) (l : List T) (i : ℕ) :
    (l.map fun a => (g a : K)).getD i 0 = ((l.map g).getD i 0 : ℕ) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[i]? <;> simp
theorem Fields.colP (Φ : Fields) (S : List U8) (v : List field.Fp) :
    Φ.P.col S v = fun s => (entry S (v.map (·.val)) s : Fp) := by
  funext s; rw [Arith.col, show Φ.P.val = _ from funext Φ.valP]; exact getD_cast _ _ _
theorem Fields.colQ (Φ : Fields) (S : List U8) (v : List field.Fq) :
    Φ.Q.col S v = fun s => (entry S (v.map (·.val)) s : Fq) := by
  funext s; rw [Arith.col, show Φ.Q.val = _ from funext Φ.valQ]; exact getD_cast _ _ _
theorem Whole.width {count : ℕ} {c : decode.Column} (h : Whole count c) : Plan.width c = count := by cases c <;> exact h.1

theorem column_off_spec (Φ : Fields) (c : decode.Column) (listed : Slice U8) (places : Slice Usize) (f need : Usize)
    (hs : Rising listed.val) (hc : Whole listed.val.length c) (hp : Within listed.val.length places.val) :
    decode.Column.off c listed places f need ⦃ r =>
      nums r.val = colOff f.val need.val listed.val (placed listed.val places.val) c ⦄ := by
  rcases c with v | v
  · have := off_at_spec Φ.P listed (alloc.vec.Vec.deref v) places f need hs
      (fun a ha => (Φ.goodP a).2 (hc.2 a (by simpa using ha))) (by simpa using hc.1) hp
    rwa [Φ.colP, deref_val] at this
  · have := off_at_spec Φ.Q listed (alloc.vec.Vec.deref v) places f need hs
      (fun a ha => (Φ.goodQ a).2 (hc.2 a (by simpa using ha))) (by simpa using hc.1) hp
    rwa [Φ.colQ, deref_val] at this
theorem first_misfit_spec (Φ : Fields) (m : decode.Misfit) (places : Slice Usize) (hs : Rising m.parties.val)
    (hc : ∀ c ∈ m.values.val, Whole m.parties.val.length c) (hp : Within m.parties.val.length places.val)
    (hf : m.degree.val < Usize.max) :
    decode.first_misfit m places ⦃ r => match r with
      | none => ∀ c ∈ m.values.val, ColFits m.degree.val m.parties.val (placed m.parties.val places.val) c
      | some k => ∃ h : k.val < m.values.val.length,
          ¬ ColFits m.degree.val m.parties.val (placed m.parties.val places.val) m.values.val[k.val] ∧
          ∀ j (h : j < m.values.val.length), j < k.val →
            ColFits m.degree.val m.parties.val (placed m.parties.val places.val) m.values.val[j] ⦄ := by
  unfold decode.first_misfit decode.first_misfit_loop
  have hp' : ∀ p ∈ places.val, p.val < (alloc.vec.Vec.deref m.parties).val.length := by simpa using hp.2
  step with points_at_spec Φ.P _ _ hp' as ⟨xp, hxp, hxp'⟩
  step with fit_new_spec Φ.P m.parties.val places (alloc.vec.Vec.deref xp) m.degree hs hp (by simpa using hxp)
    (by simpa using hxp') hf as ⟨p, hP⟩
  step with points_at_spec Φ.Q _ _ hp' as ⟨xq, hxq, hxq'⟩
  step with fit_new_spec Φ.Q m.parties.val places (alloc.vec.Vec.deref xq) m.degree hs hp (by simpa using hxq)
    (by simpa using hxq') hf as ⟨q, hQ⟩
  refine scan_loop _ (fun i => ∀ j (h : j < m.values.val.length), j < i →
    ColFits m.degree.val m.parties.val (placed m.parties.val places.val) m.values.val[j]) _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi n hI
    have hi' : i.val < m.values.val.length := by simpa using hi
    simp only [decode.first_misfit_loop.body, n, bind_tc_ok]
    step as ⟨c, hcv⟩
    have hw : Whole m.parties.val.length c := hc c (hcv ▸ List.getElem_mem _)
    have hb : (match c with
        | decode.Column.P v1 => decode.Fit.holds_at field.Fp.Insts.Moulin_coreFieldScalar p (alloc.vec.Vec.deref v1) places
        | decode.Column.Q v1 => decode.Fit.holds_at field.Fq.Insts.Moulin_coreFieldScalar q (alloc.vec.Vec.deref v1) places)
        ⦃ b => (b = true ↔ ColFits m.degree.val m.parties.val (placed m.parties.val places.val) c) ⦄ := by
      rcases c with v | v
      · have := hP (alloc.vec.Vec.deref v) (fun a ha => (Φ.goodP a).2 (hw.2 a (by simpa using ha))) (by simpa using hw.1)
        rwa [Φ.colP, deref_val] at this
      · have := hQ (alloc.vec.Vec.deref v) (fun a ha => (Φ.goodQ a).2 (hw.2 a (by simpa using ha))) (by simpa using hw.1)
        rwa [Φ.colQ, deref_val] at this
    refine spec_bind hb fun b hb => ?_
    split_ifs with h
    · simp only [spec_ok, true_and]
      intro j hj hl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · exact hI j hj hl
      · rw [← hcv]; exact hb.1 h
    · simp only [spec_ok]
      exact ⟨hi', by rw [← hcv]; exact fun x => h (hb.2 x), hI⟩
  · intro it n hI
    simp only [decode.first_misfit_loop.body, n, bind_tc_ok]
    refine (spec_ok _).2 fun c hcm => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcm
    exact hI j hj (by simpa using hj)

theorem Indexed.icc {l : List U8} (h : Indexed n l) : ∀ s ∈ nums l, s ∈ Icc 1 n := fun s hs => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs; exact mem_Icc.2 (h a ha)
variable (R : Committee G ρ n t σ) {S : List U8} (hS : Indexed n S)
include R hS
section
variable {c : decode.Column} {v : Party G → Twin} {w : ℕ → Twin} (hv : ∀ s ∈ nums S, v (σ s) = pointAt S c s + curve (G.f ρ) w s)
include hv
theorem fit_col {Y : List ℕ} (hY : Y ⊆ nums S) :
    (fit G.point (Y.map σ).toFinset (G.f ρ) v).isSome ↔ ColFits (G.f ρ) S Y c := by
  rcases c with l | l
  · exact fit_half halfP R hS.icc hv hY
  · exact fit_half halfQ R hS.icc hv hY
omit hv in
theorem off_half {K : Type} [_root_.Field K] (H : Half K) {u : ℕ → K}
    (hv : ∀ s ∈ nums S, v (σ s) = H.up (u s) + curve (G.f ρ) w s) {Y : List ℕ} (hY : Y ⊆ nums S) (hd : Y.Nodup) (need : ℕ) :
    (offOf (G.f ρ) need u (nums S) Y).map σ = (decode ρ v (Y.map σ)).elim [] fun a =>
      if Y.length - (off ρ v a (Y.map σ)).length < need then [] else off ρ v a ((nums S).map σ) := by
  rcases decode_half H R hS.icc hv hY hd with ⟨h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
  · rw [offOf, h1, h2]; rfl
  · rw [offOf, h1, h2, Option.elim_some, Option.elim_some, h3 Y hY, h3 _ (List.Subset.refl _), List.length_map]
    split_ifs <;> rfl
theorem off_col {Y : List ℕ} (hY : Y ⊆ nums S) (hd : Y.Nodup) (need : ℕ) :
    (colOff (G.f ρ) need S Y c).map σ = (decode ρ v (Y.map σ)).elim [] fun a =>
      if Y.length - (off ρ v a (Y.map σ)).length < need then [] else off ρ v a ((nums S).map σ) := by
  rcases c with l | l
  · exact off_half R hS halfP hv hY hd need
  · exact off_half R hS halfQ hv hY hd need
end
omit R hS in
theorem colOff_sublist (f need : ℕ) (S : List U8) (Y : List ℕ) (c : decode.Column) : (colOff f need S Y c).Sublist (nums S) := by
  have (K : Type) [_root_.Field K] (u : ℕ → K) : (offOf f need u (nums S) Y).Sublist (nums S) := by
    rw [offOf]; cases decodeK f u Y
    · exact List.nil_sublist _
    · rw [Option.elim_some]; split_ifs; exacts [List.nil_sublist _, List.filter_sublist]
  rcases c with l | l <;> exact this _ _
end Refine.Helped.Plan
