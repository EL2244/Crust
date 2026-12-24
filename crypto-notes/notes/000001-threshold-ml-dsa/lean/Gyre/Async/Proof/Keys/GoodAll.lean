import Gyre.Async.Proof.Fallback.Good
import Gyre.Async.Proof.Keys.GoodFits
import Gyre.Async.Proof.Lemmas.Sizes
open Common

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async.Game
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical

variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L) (u : Public) (H : Bytes → Common.Out)

theorem reshare_of_fromBlank {s : Sd L} (h : s.fromBlank = true) : s.hd.kind = .reshare := by
  simp only [Sid.fromBlank, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem reads_eq (s : Sd L) (η : Shape) (st : Step) : (p.circuit u H).reads s η st =
    if s.hd.kind = .sign then (p.base H (p.keyAt u s)).reads s η st else match st with
      | .pre k => if k < p.counts.nsteps s then (List.range k).map .pre else []
      | .give | .coms => (List.range (p.counts.nsteps s)).map .pre
      | .rho => if s.fromBlank then (List.range (p.counts.nsteps s)).map .pre else []
      | .pub => if s.fromBlank then (List.range (p.counts.nsteps s)).map .pre ++ [.rho] else []
      | _ => [] := rfl

theorem nattempts_eq (s : Sd L) (η : Shape) : (p.circuit u H).nattempts s η = p.sizes.tau s η := tau_eq p s η

theorem reads_lower (c : Ctx Fq (V L) ℕ) (hc : c.circ = p.circuit u H) (s : Sd L) (η : Shape) (st : Step) :
    ∀ v ∈ c.circ.reads s η st, v ∈ c.steps s η ∧ v.rank (c.circ.npre s η) < st.rank (c.circ.npre s η) ∧
      (v.needs = none ∨ v.needs = st.needs) := by
  intro v hv
  have hn : c.circ.npre s η = (p.whole u H).npre s η := by rw [hc]; rfl
  rw [hc, reads_eq] at hv
  rw [npre_eq] at hn
  by_cases hs : s.hd.kind = .sign
  · rw [if_pos hs] at hv hn
    have h := Sg.reads_lower (p := p) { c with circ := p.circ H (p.keyAt u s) } rfl s η st v hv
    have e : c.steps s η = Ctx.steps { c with circ := p.circ H (p.keyAt u s) } s η := by
      have ht : c.circ.nattempts s η = p.sizes.tau s η := by rw [hc, nattempts_eq]
      simp only [Ctx.steps, hn, ht]
      rfl
    rw [e, hn]
    exact h
  · rw [if_neg hs] at hv hn
    have pre {i : ℕ} (hi : i < p.counts.nsteps s) : Step.pre i ∈ c.steps s η :=
      List.mem_append_left _ (List.mem_map.2 ⟨i, by rw [hn]; exact List.mem_range.2 hi, rfl⟩)
    have all {m : ℕ} (hm : p.counts.nsteps s ≤ m) (hv : v ∈ (List.range (p.counts.nsteps s)).map Step.pre) :
        v ∈ c.steps s η ∧ v.rank (p.counts.nsteps s) < m ∧ v.needs = none := by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
      exact ⟨pre (List.mem_range.1 hi), (List.mem_range.1 hi).trans_le hm, rfl⟩
    rw [hn]
    cases st with
    | pre k =>
      simp only at hv
      split_ifs at hv with hk
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
        exact ⟨pre ((List.mem_range.1 hi).trans hk), List.mem_range.1 hi, .inl rfl⟩
      · cases hv
    | give | coms => exact (all le_rfl hv).imp_right (And.imp_right .inl)
    | rho =>
      simp only at hv
      split_ifs at hv
      · exact (all le_rfl hv).imp_right (And.imp_right .inl)
      · cases hv
    | pub =>
      simp only at hv
      split_ifs at hv with hb
      · rcases List.mem_append.1 hv with hv | hv
        · exact (all (Nat.le_succ _) hv).imp_right (And.imp_right .inl)
        · obtain rfl := List.mem_singleton.1 hv
          exact ⟨by simp [Ctx.steps, reshare_of_fromBlank hb, hb], Nat.lt_succ_self _, .inr rfl⟩
      · cases hv
    | _ => cases hv

variable (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (π : PadName L → V L)
  (strm : Sd L → ℕ → ℕ → ℕ → V L → Use → V L)

def Setup.encrypted (circ : Circ Fq (V L) ℕ) : Ctx Fq (V L) ℕ :=
  let ask s ds st j n hs ts v := υ ⟨s, ds, st, j, n, ⟨none, p.veiled s j hs, ts, v⟩⟩
  { p.bare τ u.1 circ 0 strm with
    pad := fun q s j r k => (p.draw (π (q, s, j, r, k, false)) (.point (.share k)), p.draw (π (q, s, j, r, k, true)) (.point (.opn k)))
    dealTag := p.tag
    weight := fun s ds st j hs v => let θ b := diag (nth (ask s ds st j 0 hs [] []) b); θ 27 * Whole.bitProd 27 θ v }

theorem weight_mem (hD : p.Dims) (hυ : Lies (·.s) υ) (circ : Circ Fq (V L) ℕ) (s : Sd L) (ds : List (Stmts ℕ (V L))) (st : Step) (j : ℕ)
    (hs : List (List (V L) × ℕ)) (q : ℕ) :
    (p.encrypted u τ υ π strm circ).weight s ds st j hs q ∈ Plan.spanOf Fq (p.ways.basis (degree s.committee)) (degree s.committee) := by
  have e : (p.encrypted u τ υ π strm circ).weight s ds st j hs q = algebraMap L (V L)
      (nth (υ ⟨s, ds, st, j, 0, ⟨none, p.veiled s j hs, [], []⟩⟩) 27 *
        ∏ b ∈ Finset.range 27, if q.testBit b then nth (υ ⟨s, ds, st, j, 0, ⟨none, p.veiled s j hs, [], []⟩⟩) b else 1) := by
    simp only [Setup.encrypted, Whole.bitProd, diag, map_mul, map_prod, apply_ite (algebraMap L (V L)), map_one]
  rw [e]
  refine inE_span p (hD _) (diag_inE (mul_mem (hυ.nth_mem ⟨s, ds, st, j, 0, _⟩ _) (prod_mem fun b _ => ?_)))
  split_ifs
  exacts [hυ.nth_mem ⟨s, ds, st, j, 0, _⟩ b, one_mem _]

variable (hD : p.Dims) (hτ : Lies sidOf τ) (hυ : Lies (·.s) υ)
include hD hτ hυ
theorem fits_encrypted : Plan.Fits (p.encrypted u τ υ π strm (p.circuit u H)) p.counts p.roots (p.whole u H) :=
  have h0 := fits p u H hD (c := { p.encrypted u τ υ π strm (p.circuit u H) with weight := 0 }) hτ rfl rfl rfl
  { h0 with weight := fun s ds st j hs q => weight_mem p u τ υ π strm hD hυ _ s ds st j hs q }

theorem fits_params : Plan.Fits (p.params u τ υ π (p.circuit u H) strm) p.counts p.roots (p.whole u H) :=
  have h := fits_encrypted p u H τ υ π strm hD hτ hυ
  { h with circ := rfl, digestW := h.digestW, weight := h.weight }

theorem good_encrypted (hw : 1 ≤ p.w ∧ p.w ≤ 4)
    (hb : ∀ r r' : V L, r * r = r → r' * r' = r' → u.1.part 0 256 r = u.1.part 0 256 r' → r = r') :
    (p.encrypted u τ υ π strm (p.circuit u H)).Good :=
  Plan.good_of_fits (fits_encrypted p u H τ υ π strm hD hτ hυ) hb
    (fun _ _ _ _ _ _ => by simp [Setup.encrypted, Setup.bare, Form.ev]) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ => by simp [Setup.encrypted, Setup.bare, Ctx.endsMeet, Ctx.chkEnds, Form.ev, List.range_succ])
    (fun _ _ _ _ _ _ _ _ => by simp [Setup.encrypted, Setup.bare, Ctx.endsMeet, Ctx.endVals, Form.ev, List.range_succ])
    (reads_lower p u H _ rfl)
    (fun s η r hs hr => by
      have hr : r < p.sizes.tau s η := (nattempts_eq p u H s η) ▸ hr
      show _ ∈ (p.circuit u H).reads s η _ ∧ _ ∈ (p.circuit u H).reads s η _ ∧ _ ∈ (p.circuit u H).reads s η _
      simp [reads_eq, hs, Setup.base, Step.attemptNo, hr])
    hw
    (fun s η h => by
      show _ ∈ (p.circuit u H).reads s η _
      simp [reads_eq, reshare_of_fromBlank h, h])
    fun s η => by
      show (p.circuit u H).reads s η _ = (p.circuit u H).reads s η _
      rw [reads_eq, reads_eq]
      split_ifs <;> rfl

theorem good_params (hw : 1 ≤ p.w ∧ p.w ≤ 4)
    (hb : ∀ r r' : V L, r * r = r → r' * r' = r' → u.1.part 0 256 r = u.1.part 0 256 r' → r = r') :
    (p.params u τ υ π (p.circuit u H) strm).Good :=
  good_lengths₂ (Luck.Deal.coord_good (good_encrypted p u H τ υ π strm hD hτ hυ hw hb) (show 2 ≤ 256 by decide)
    (Plan.boxP_fits (fits_encrypted p u H τ υ π strm hD hτ hυ) (dealClaims_le _) masks_fit) (coordClaims_le _)) _ _ _
    (dealMasked_len rfl _) (fun _ _ _ _ _ _ _ _ => Whole.chainMasked_length ..)
    fun _ _ _ _ _ _ _ _ => Whole.chainMasked_length ..

theorem good_game (hw : 1 ≤ p.w ∧ p.w ≤ 4)
    (hb : ∀ r r' : V L, r * r = r → r' * r' = r' → u.1.part 0 256 r = u.1.part 0 256 r' → r = r') :
    (p.game u H τ υ π).Good := good_params p u H τ υ π _ hD hτ hυ hw hb
end Gyre.Async.Game
