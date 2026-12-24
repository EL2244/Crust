import Gyre.Async.Proof.Model.LuckChain
import Gyre.Async.Proof.Model.LuckCheck
import Gyre.Async.Proof.Model.LuckDealChain
import Gyre.Async.Proof.Model.LuckVec
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Luck.Mul
open Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Hiding
open scoped Classical
variable {K L A P : Type} [CommRing K] [Field L] [Fintype L] [DecidableEq L] [CommRing A] [Algebra K A] [Algebra L A]
  [DecidableEq A] [DecidableEq P]
variable (c : Ctx K A P) (s : Sid P A) (Ds : List (Stmts P A)) (st : Step) (j : ℕ) (vals : List (Step × List A))

def pub : Pub P A := ⟨Ds, [], none, vals⟩
def x : Wire → A := c.wires Faults.none s (pub Ds vals) (c.truePt s j)
def cols : List (List A) := c.colsOn Faults.none s (pub Ds vals) st j (c.truePt s j)
def ms : List A := c.masksOn Faults.none s (pub Ds vals) st j (c.truePt s j)
def list : List (Triple K A Wire) := listOf c s (.first (c.shapes Faults.none s Ds)) vals st
variable (w ω : ℕ → A) (ts : List A)
def U : List A := tsOf s.f w (cols c s Ds st j vals) (ms c s Ds st j vals)
def err : A := ∑ g ∈ Finset.range (s.f + 1), ω g * (ts.getD g 0 - (U c s Ds st j vals w).getD g 0)
def xb (t : ℕ) : A := evL (x c s Ds j vals) ((w (t / (s.f + 1)) * ω (t % (s.f + 1))) • (tripleAt (list c s Ds st vals) t).1)
def yb (t : ℕ) : A := evL (x c s Ds j vals) (tripleAt (list c s Ds st vals) t).2.1
def S0 (m : ℕ) : A := ∑ t ∈ Finset.range (2 ^ m), xb c s Ds st j vals w ω t * yb c s Ds st j vals t + err c s Ds st j vals w ω ts
def shown (mk : ℕ → Wire) (v : List A) (n : ℕ) : A := x c s Ds j vals (mk n) + v.getD n 0

def King {n : ℕ} (hs : List (List A × ℕ)) (χ : Fin (n + 1) → L) : Prop := ∃ vals, c.MulTrue s (Ds.headD []) st vals ∧
  (cols c s Ds st j vals).length ≤ 2 ^ n ∧ ∃ k ∈ s.members, ∃ xs salt, hs[k - 1]? = some (xs, salt) ∧
    xs.length = (Ctx.vecFor (cols c s Ds st j vals) (ms c s Ds st j vals) k).length ∧
    xs ≠ Ctx.vecFor (cols c s Ds st j vals) (ms c s Ds st j vals) k ∧
    weighted (fun q => algebraMap L A (textWeight n χ q)) xs.dropLast + xs.getLastD 0 =
      evalCol (U c s Ds st j vals fun q => algebraMap L A (textWeight n χ q)) k
def Omega {n : ℕ} (ρ : Fin n → L) : Prop := ∃ vals, c.MulTrue s (Ds.headD []) st vals ∧ ts.length = s.f + 1 ∧
  ts ≠ U c s Ds st j vals w ∧
    err c s Ds st j vals w (fun g => algebraMap L A (∏ b : Fin n, if g.testBit b then ρ b else 1)) ts = 0
variable {m : ℕ} (mk : ℕ → Wire) (v : List A) (r : Fin m → L)
def Round (k : Fin m) (z : L) : Prop := ∃ vals, c.MulTrue s (Ds.headD []) st vals ∧
  pS (half c) m (S0 c s Ds st j vals w ω ts m) (fun _ => shown c s Ds j vals mk v) k r ≠
    tS m (xb c s Ds st j vals w ω) (yb c s Ds st j vals) k r ∧
  pS (half c) m (S0 c s Ds st j vals w ω ts m) (fun _ => shown c s Ds j vals mk v) (k + 1) (Function.update r k z) =
    tS m (xb c s Ds st j vals w ω) (yb c s Ds st j vals) (k + 1) (Function.update r k z)
def End (ζ : L) : Prop := ∃ vals, c.MulTrue s (Ds.headD []) st vals ∧
  pS (half c) m (S0 c s Ds st j vals w ω ts m) (fun _ => shown c s Ds j vals mk v) m r ≠
    tS m (xb c s Ds st j vals w ω) (yb c s Ds st j vals) m r ∧
  Meets (half c) m (xb c s Ds st j vals w ω) (yb c s Ds st j vals) (S0 c s Ds st j vals w ω ts m)
    (fun _ => shown c s Ds j vals mk v) (x c s Ds j vals (mk (2 * m + 2))) (x c s Ds j vals (mk (2 * m + 3))) r ζ
variable {c}

theorem king_card (hR : PreReadsPre c) (n : ℕ) (hs : List (List A × ℕ)) :
    (Finset.univ.filter (King (L := L) (n := n) c s Ds st j hs)).card * Fintype.card L ≤
      s.m * ((n + 1) * Fintype.card L ^ (n + 1)) := by
  by_cases h : ∃ vals, c.MulTrue s (Ds.headD []) st vals ∧ (cols c s Ds st j vals).length ≤ 2 ^ n
  swap
  · rw [Finset.filter_eq_empty_iff.2 fun z _ hz => h (hz.imp fun _ e => ⟨e.1, e.2.1⟩)]
    simp
  obtain ⟨vals, hv, hn⟩ := h
  generalize hC : cols c s Ds st j vals = C at hn
  generalize hM : ms c s Ds st j vals = M
  have hC' : ∀ col ∈ C, col.length = s.f + 1 := hC ▸ colsOn_len _ _ _ _ _ _ _
  have hM' : M.length = s.f + 1 := hM ▸ masksOn_len _ _ _ _ _ _ _
  let xs (k : ℕ) := ((hs[k - 1]?).map Prod.fst).getD []
  let E (k : ℕ) (χ : Fin (n + 1) → L) : Prop := (xs k).length = (Ctx.vecFor C M k).length ∧ xs k ≠ Ctx.vecFor C M k ∧
    ∑ q ∈ Finset.range C.length, algebraMap L A (textWeight n χ q) * ((xs k).getD q 0 - (Ctx.vecFor C M k).getD q 0) +
      ((xs k).getD C.length 0 - (Ctx.vecFor C M k).getD C.length 0) = 0
  refine le_trans (Nat.mul_le_mul_right _ (Deal.card_mono (q := fun χ => ∃ k ∈ s.members, E k χ) fun χ hχ => ?_))
    (card_exists_le s.members E fun k => ?_)
  · obtain ⟨vals', hv', -, k, hk, y, salt, hh, h1, h2, h3⟩ := hχ
    obtain rfl := mulTrue_vals c hR hv hv'
    obtain rfl : y = xs k := by simp only [xs, hh]; rfl
    rw [U, hC, hM] at h3
    rw [hC, hM] at h1 h2
    exact ⟨k, hk, h1, h2, Vec.king_sum k _ C hC' M hM' _ h1 h3⟩
  · by_cases hbad : (xs k).length = (Ctx.vecFor C M k).length ∧ xs k ≠ Ctx.vecFor C M k
    · have hl : (xs k).length = C.length + 1 := by simpa [Ctx.vecFor] using hbad.1
      obtain ⟨i, hi, hne⟩ := Vec.exists_getD_ne hbad.1 hbad.2
      refine le_trans (Nat.mul_le_mul_right _ (Deal.card_mono fun χ hχ => hχ.2.2))
        (check_share (L := L) hn (fun q => (xs k).getD q 0 - (Ctx.vecFor C M k).getD q 0) _ ?_)
      rcases Nat.lt_or_ge i C.length with h | h
      · exact Or.inr ⟨i, h, hne⟩
      · obtain rfl : i = C.length := by omega
        exact Or.inl hne
    · rw [Finset.filter_eq_empty_iff.2 fun z _ hz => hbad ⟨hz.1, hz.2.1⟩]
      simp

theorem omega_card (hR : PreReadsPre c) {n : ℕ} (hn : s.f + 1 ≤ 2 ^ n) :
    (Finset.univ.filter (Omega (L := L) (n := n) c s Ds st j w ts)).card * Fintype.card L ≤ n * Fintype.card L ^ n := by
  by_cases h : ∃ vals, c.MulTrue s (Ds.headD []) st vals ∧ ts.length = s.f + 1 ∧ ts ≠ U c s Ds st j vals w
  swap
  · rw [Finset.filter_eq_empty_iff.2 fun z _ hz => h (hz.imp fun _ e => ⟨e.1, e.2.1, e.2.2.1⟩)]
    simp
  obtain ⟨vals, hv, h1, h2⟩ := h
  obtain ⟨g, hg, hne⟩ := Vec.exists_getD_ne (h1.trans (by simp [U, tsOf])) h2
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual L A, ℓ (ts.getD g 0 - (U c s Ds st j vals w).getD g 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne ((Module.forall_dual_apply_eq_zero_iff L _).1 hall)
  refine le_trans (Nat.mul_le_mul_right _ (Deal.card_mono fun ρ hρ => ?_))
    (omega_share hn (fun g => ℓ (ts.getD g 0 - (U c s Ds st j vals w).getD g 0)) ⟨g, by omega, hℓ⟩)
  obtain ⟨vals', hv', -, -, h0⟩ := hρ
  obtain rfl := mulTrue_vals c hR hv hv'
  have h0 := congrArg ℓ h0
  rw [err, map_sum, map_zero] at h0
  refine Eq.trans (Finset.sum_congr rfl fun g' _ => ?_) h0
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem round_card (hR : PreReadsPre c) (h2 : 2 * half c = 1) (k : Fin m) :
    (Finset.univ.filter (Round c s Ds st j w ω ts mk v r k)).card ≤ 2 := by
  by_cases h : ∃ vals, c.MulTrue s (Ds.headD []) st vals
  · obtain ⟨vals, hv⟩ := h
    refine le_trans (Deal.card_mono fun z hz => ?_) (round_call (x := xb c s Ds st j vals w ω) (y := yb c s Ds st j vals)
      (S0 := S0 c s Ds st j vals w ω ts m) (g := fun _ => shown c s Ds j vals mk v) h2 (fun _ _ _ _ _ => ⟨rfl, rfl⟩) k r)
    obtain ⟨vals', hv', hz⟩ := hz
    obtain rfl := mulTrue_vals c hR hv hv'
    exact hz
  · rw [Finset.filter_eq_empty_iff.2 fun z _ hz => h (hz.imp fun _ e => e.1)]
    simp

theorem end_card (hR : PreReadsPre c) (h2 : 2 * half c = 1) :
    (Finset.univ.filter (End c s Ds st j w ω ts mk v r)).card ≤ 2 := by
  by_cases h : ∃ vals, c.MulTrue s (Ds.headD []) st vals
  · obtain ⟨vals, hv⟩ := h
    refine le_trans (Deal.card_mono fun z hz => ?_) (end_call (x := xb c s Ds st j vals w ω) (y := yb c s Ds st j vals)
      (S0 := S0 c s Ds st j vals w ω ts m) (g := fun _ => shown c s Ds j vals mk v) h2 (x c s Ds j vals (mk (2 * m + 2)))
      (x c s Ds j vals (mk (2 * m + 3))) r)
    obtain ⟨vals', hv', hz⟩ := hz
    obtain rfl := mulTrue_vals c hR hv hv'
    exact hz
  · rw [Finset.filter_eq_empty_iff.2 fun z _ hz => h (hz.imp fun _ e => e.1)]
    simp

variable {s Ds st j w ω ts mk v r}
theorem Round.reads {v' : List A} {r' : Fin m → L} {k : Fin m} {z : L} (h : Round c s Ds st j w ω ts mk v r k z)
    (hr : ∀ b : Fin m, b.1 < k.1 → r b = r' b) (hv : ∀ n < 2 * k.1 + 2, v.getD n 0 = v'.getD n 0) :
    Round c s Ds st j w ω ts mk v' r' k z := by
  obtain ⟨vals, hm, h1, h3⟩ := h
  have hup : ∀ b : Fin m, b.1 < k.1 + 1 → Function.update r k z b = Function.update r' k z b := by
    intro b hb
    by_cases hbk : b = k
    · subst hbk
      simp
    · rw [Function.update_of_ne hbk, Function.update_of_ne hbk]
      exact hr b (by have : b.1 ≠ k.1 := fun e => hbk (Fin.ext e); omega)
  have hd : ∀ i ≤ k.1 + 1, ∀ q q' : Fin m → L, (∀ b : Fin m, b.1 < i → q b = q' b) →
      pS (half c) m (S0 c s Ds st j vals w ω ts m) (fun _ => shown c s Ds j vals mk v) i q =
        pS (half c) m (S0 c s Ds st j vals w ω ts m) (fun _ => shown c s Ds j vals mk v') i q' := by
    intro i hi q q' hq
    simp only [pS]
    rw [Deal.sumAfter_point _ m _ _ i (q' := lift (A := A) q') fun b hb => by simp only [lift]; rw [hq b hb]]
    exact Deal.sumAfter_values _ m _ i fun n hn => by simp only [shown]; rw [hv n (by omega)]
  rw [hd k (by omega) r r' hr, tS_local k r r' hr] at h1
  rw [hd (k + 1) le_rfl _ _ hup, tS_local (k + 1) _ _ hup] at h3
  exact ⟨vals, hm, h1, h3⟩

section Set
attribute [local semireducible] Ctx.wire
variable (W : Sid P A → List (Stmts P A) → Step → ℕ → List (List A × ℕ) → ℕ → A) (l : Later K A P)
theorem serves_set : (Vec.setMul c W l).serves = c.serves := by
  funext F s η msgOf L V k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Ctx.serves, ih]
    rfl
theorem needs_set : (Vec.setMul c W l).needs = c.needs := by
  funext F s η msgOf V st
  simp only [Ctx.needs, Ctx.servedBy, serves_set]
  rfl
theorem mulTrue_set {D vals} (h : (Vec.setMul c W l).MulTrue s D st vals) : c.MulTrue s D st vals :=
  mulTrue_of_same (c := c) (c' := Vec.setMul c W l) (by funext F s D ms vals st; simp only [Ctx.needsOn, needs_set]; rfl)
    rfl rfl rfl rfl h
end Set

theorem lucky_calls {W l} {B : BoxP A P} {n nω k : ℕ} {χ : Fin (n + 1) → L} {ρ : Fin nω → L} {ζ : L} {pf : Proof P A}
    {xs : List A} (hk : k ∈ s.members) (hω : s.f + 1 ≤ 2 ^ nω)
    (hW : W s Ds st j pf.hashes = fun q => algebraMap L A (textWeight n χ q))
    (hf : ∀ vals, l.2 s (c.shapes Faults.none s Ds) (pub Ds vals) st j pf =
      mulFormsP (Vec.setMul c W l) B s (c.shapes Faults.none s Ds) (pub Ds vals) st j pf)
    (hm : B.rounds s (c.shapes Faults.none s Ds) st 2 = m) (hmk : B.mask s (c.shapes Faults.none s Ds) st 2 j = mk)
    {θ : ℕ → A} (hθ : ∀ vals, B.mulTheta s (c.shapes Faults.none s Ds) (pub Ds vals) st j pf.hashes pf.ts = θ)
    (hρ : ∀ b : Fin nω, θ b = algebraMap L A (ρ b))
    (hr : ∀ vals, chal (B.mulCalls s (c.shapes Faults.none s Ds) (pub Ds vals) st j pf.hashes pf.ts).rnd pf.masked = lift r)
    (hζ : ∀ vals, (B.mulCalls s (c.shapes Faults.none s Ds) (pub Ds vals) st j pf.hashes pf.ts).zeta pf.masked = algebraMap L A ζ)
    (hlen : ∀ vals i, st = .pre i → (c.circ.prods s (.first (c.shapes Faults.none s Ds)) vals i).length ≤ 2 ^ m)
    (hcol : ∀ vals, c.MulTrue s (Ds.headD []) st vals → (cols c s Ds st j vals).length ≤ 2 ^ n)
    (hL : (Vec.setMul c W l).LuckyVec s st j k Ds pf xs) :
    let w q := algebraMap L A (textWeight n χ q)
    King c s Ds st j pf.hashes χ ∨ Omega c s Ds st j w pf.ts ρ ∨
      (∃ b, Round c s Ds st j w (bitProd (s.f + 1) θ) pf.ts mk pf.masked r b (r b)) ∨
      End c s Ds st j w (bitProd (s.f + 1) θ) pf.ts mk pf.masked r ζ := by
  intro w
  obtain ⟨vals, hv', hrd, hE, ⟨salt, hh⟩, hsum, hts, hl, hne⟩ := hL
  have hv := mulTrue_set W l hv'
  rw [Vec.mulVals_set, Vec.truePt_set] at hl hne
  by_cases hU : pf.ts = U c s Ds st j vals w
  · refine Or.inl ⟨vals, hv, hcol vals hv, k, hk, xs, salt, hh, hl, hne, ?_⟩
    rw [← hU, ← hW]
    exact hsum
  have he : err c s Ds st j vals w (fun g => algebraMap L A (∏ b : Fin nω, if g.testBit b then ρ b else 1)) pf.ts =
      err c s Ds st j vals w (bitProd (s.f + 1) θ) pf.ts := Finset.sum_congr rfl fun g hg => by
    rw [Vec.bitProd_fin (Nat.lt_succ_iff.1 (Finset.mem_range.1 hg)) hω]
    simp only [map_prod, hρ, apply_ite (algebraMap L A), map_one]
  by_cases h0 : err c s Ds st j vals w (bitProd (s.f + 1) θ) pf.ts = 0
  · exact Or.inr (Or.inl ⟨vals, hv, hts, hU, he.trans h0⟩)
  obtain ⟨i, rfl⟩ := pre_of_mul _ hv.2.2
  have hmode : c.circ.mode s (.first (c.shapes Faults.none s Ds)) i = .mul := by
    cases Ds with
    | nil =>
      have h3 : 0 = if c.circ.rows s [] = 0 then 2 else 3 := of_decide_eq_true hrd
      split_ifs at h3
    | cons D Ds => exact hv.2.2
  subst hm hmk
  have hS := Vec.mul_sum_any (Vec.setMul c W l) B s (c.shapes Faults.none s Ds) (pub Ds vals) i j (x c s Ds j vals) hmode
    pf.hashes _ (hlen vals i rfl) pf.ts (U c s Ds (.pre i) j vals w) (by rw [show (Vec.setMul c W l).weight = W from rfl]; exact hW ▸ rfl)
  have hw : mulW (Vec.setMul c W l) B s (c.shapes Faults.none s Ds) (pub Ds vals) (.pre i) j pf.hashes pf.ts =
      fun t => w (t / (s.f + 1)) * bitProd (s.f + 1) θ (t % (s.f + 1)) := by
    funext t
    rw [mulW, omegaAt, hθ, show (Vec.setMul c W l).weight s (pub Ds vals).deals = W s Ds from rfl, hW]
  rw [hw, omegaAt, hθ] at hS
  let m := B.rounds s (c.shapes Faults.none s Ds) (.pre i) 2
  let mk := B.mask s (c.shapes Faults.none s Ds) (.pre i) 2 j
  have hM : Meets (half c) m (xb c s Ds (.pre i) j vals w (bitProd (s.f + 1) θ)) (yb c s Ds (.pre i) j vals)
      (S0 c s Ds (.pre i) j vals w (bitProd (s.f + 1) θ) pf.ts m) (fun _ => shown c s Ds j vals mk pf.masked)
      (x c s Ds j vals (mk (2 * m + 2))) (x c s Ds j vals (mk (2 * m + 3))) r ζ := by
    simp only [Ctx.endsOn, Ctx.endVals, show (2 : ℕ) ≠ 1 by decide, if_false] at hE
    rw [endsMeet_range, Vec.wires_set, Vec.truePt_set] at hE
    have e : ∀ e, (l.2 s (c.shapes Faults.none s Ds) (pub Ds vals) (.pre i) j pf e).ev (x c s Ds j vals) =
        ends (half c) m (lift r) (algebraMap L A ζ) (xb c s Ds (.pre i) j vals w (bitProd (s.f + 1) θ))
          (yb c s Ds (.pre i) j vals) (S0 c s Ds (.pre i) j vals w (bitProd (s.f + 1) θ) pf.ts m)
          (shown c s Ds j vals mk pf.masked) (x c s Ds j vals (mk (2 * m + 2))) (x c s Ds j vals (mk (2 * m + 3))) e := fun e => by
      rw [hf, mulFormsP, chainForm_ev, hr, hζ, hS, hw]
      rfl
    exact (congrArg₂ (· * ·) (e 0) (e 1)).symm.trans (Eq.trans hE (e 2))
  rcases first_lucky (fun e => h0 (add_eq_left.1 e)) _ _ r ζ hM with ⟨b, h1, h3⟩ | h
  · exact Or.inr (Or.inr (Or.inl ⟨b, vals, hv, h1, by rwa [Function.update_eq_self]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨vals, hv, h⟩))
end Gyre.Async.Luck.Mul
