import Rime.Counted.Proof.Plan
import Rime.Proof.Box.Join
import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Top
import Rime.Proof.KeyGeneration.Join
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Proof.Shake.ForgeTop
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.SignBase
open Rime.Bound Rime.Model
noncomputable section
set_option exponentiation.threshold 1500
namespace Rime.Counted
open Classical Finset Common Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Prog)
open Rime.Shake (root_mono headed_mono marker forger lift)
open Rime.Bound (pos_under)
variable {x : Caps}

structure Family.Le (H H' : Family x ℝ) : Prop where
  uf : ∀ use j, j ∉ x.W.C → H.forgery use j ≤ H'.forgery use j
  kem : ∀ r < x.W.qG, ∀ j < x.ρ.n ^ 2, ∀ m < x.W.qRun, H.kem r j m ≤ H'.kem r j m
  prf : ∀ r < x.W.qG, ∀ j, H.prf r j ≤ H'.prf r j
  key : ∀ r < x.W.qG, 0 ≤ H.mlwe r ∧ H.mlwe r ≤ H'.mlwe r
  sis : ∀ r < x.W.qG, H.sis r ≤ H'.sis r
def Fresh (v : Gains) : Prop := ∀ k n m μ, 0 ≤ v.freshX k n m μ
theorem Fresh.under {v : Gains} (h : Fresh v) (c n) : Fresh (v.under c n) := fun _ _ _ _ => h ..
variable {H H' : Family x ℝ} {a : ℝ} {b r : ℕ} {v : Gains}
theorem ideal_le (row : x.ρ ∈ Rime.rows) (ha : 2 ≤ a) (ht : 1 ≤ x.tries) (f : Fresh v) (k : 0 ≤ H.mlwe r ∧ H.mlwe r ≤ H'.mlwe r)
    (s : H.sis r ≤ H'.sis r) : 0 ≤ idealBound x H a r v ∧ idealBound x H a r v ≤ idealBound x H' a r v := by
  have h := Constants.holdsMasked _ row a ha
  have fit : (Core.Many.frame x.ρ x.W x.tries).Fit (Constants.figMasked x.ρ a) := ⟨h.common, h.above.1, ht⟩
  have l := Core.loopFactor_nonneg fit
  have e : 0 ≤ (Constants.figMasked x.ρ a).e := zero_le_one.trans h.common.e.1
  obtain ⟨dA, dE, cell, -⟩ := h.common.signs
  have m := fit.2.1
  have q : 0 ≤ (Core.Many.frame x.ρ x.W x.tries).least / ((Core.Many.frame x.ρ x.W x.tries).least - 1) :=
    div_nonneg (by linarith) (by linarith)
  have k0 := k.1
  simp only [idealBound]
  generalize Core.Many.frame x.ρ x.W x.tries = F at *
  generalize Constants.figMasked x.ρ a = φ at *
  generalize F.least / (F.least - 1) = w at *
  have u (y z) := root_mono (x := H.sis r + y) (x' := H'.sis r + y) (X := v.freshX 1 (8 * (F.na * (F.tries + 1)) + 8) (F.na * (F.tries + 1)) z)
    (by linarith) (f ..)
  constructor
  · split_ifs <;> positivity
  · refine mul_le_mul_of_nonneg_left (add_le_add (by linarith [k.2]) ?_) (by positivity)
    split_ifs
    · exact add_le_add (u ..) le_rfl
    · gcongr ?_ * (?_ * (?_ * (?_ + _)) + _ + _)
      exact u ..
theorem tried_le (row : x.ρ ∈ Rime.rows) (ha : 2 ≤ a) (ht : 1 ≤ x.tries) (f : Fresh v) (k : 0 ≤ H.mlwe r ∧ H.mlwe r ≤ H'.mlwe r)
    (s : H.sis r ≤ H'.sis r) : 0 ≤ boxBound x H a r v ∧ boxBound x H a r v ≤ boxBound x H' a r v := by
  have h := Constants.holdsMasked _ row a ha
  obtain ⟨i₀, i⟩ := ideal_le row ha ht f k s
  have e : 0 ≤ (Constants.figMasked x.ρ a).e := zero_le_one.trans h.common.e.1
  obtain ⟨dA, dE, -⟩ := h.common.signs
  have p := Core.passRate_nonneg x.G
  have θ : 0 ≤ 1 - 1 / (Constants.figMasked x.ρ a).a := by
    have := h.common.order
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  simp only [boxBound]
  generalize Constants.figMasked x.ρ a = φ at *
  generalize idealBound x H a r v = i₁ at *
  generalize 1 / Core.passRate x.G = P at *
  refine ⟨by positivity, mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _)
    (root_mono (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ θ) (Real.exp_pos _).le) le_rfl) (f ..))
    (by norm_num)) (Real.exp_pos _).le)) p⟩
  exact mul_le_mul_of_nonneg_left i (by positivity)
theorem masked_le (row : x.ρ ∈ Rime.rows) (ok : Choice.Ok ⟨a, b, x.tries⟩) (p : Pos v) (f : Fresh v)
    (k : 0 ≤ H.mlwe r ∧ H.mlwe r ≤ H'.mlwe r) (s : H.sis r ≤ H'.sis r) (N : ℕ) : sessionBound x H a b r v N ≤ sessionBound x H' a b r v N := by
  obtain ⟨t₀, t⟩ := tried_le row ok.1 ok.2.2.2 (f.under (max · 2) (Share.mine x.ρ N)) k s
  have θ : (0 : ℝ) ≤ 1 - 1 / b := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast ok.2.1
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t₀ t θ) (Real.exp_pos (1280 * Share.drawn x.ρ x.W * b / 2 ^ 116)).le
  exact add_le_add le_rfl (root_mono (by linarith) ((p _ _).1 _ (by positivity)).1)
theorem inRun_le (l : H.Le H') (hr : r < x.W.qG) (p : Pos v) (M n : ℕ) {z z' : ℝ} (e : z ≤ z') :
    runBound x H r v M n z ≤ runBound x H' r v M n z' := by
  have k := sum_le_sum (s := range (x.G.n ^ 2)) fun j hj => sum_le_sum (s := range x.G.W.qRun) fun m hm =>
    l.kem r hr j (mem_range.1 hj) m (mem_range.1 hm)
  have f := sum_le_sum (s := univ) fun j _ => l.prf r hr j
  exact root_mono (by linarith) (Join.hops_pos p _)
theorem keyed_le (row : x.ρ ∈ Rime.rows) (ok : Choice.Ok ⟨a, b, x.tries⟩) (l : H.Le H') (p : Pos v) (f : Fresh v) {e e' : ℝ}
    (he : e ≤ e') : keygenBound x H a b v e ≤ keygenBound x H' a b v e' := by
  have s (M n c d N) := sum_le_sum (s := range x.G.W.qG) fun r hr => inRun_le l (mem_range.1 hr) (pos_under p id M) M n
    (masked_le row ok (pos_under p c d) (f.under c d) (l.key r (mem_range.1 hr)) (l.sis r (mem_range.1 hr)) N)
  refine root_mono ?_ ((p _ _).1 _ (by positivity)).1
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl he) (s ..)) le_rfl) le_rfl
theorem side_le (row : x.ρ ∈ Rime.rows) (ok : Choice.Ok ⟨a, b, x.tries⟩) (l : H.Le H') (p : Pos v) (f : Fresh v) :
    bound x H a b v ≤ bound x H' a b v := by
  have q₁ := pos_under (pos_under p id (Shake.own x.ρ x.b x.N)) (max · 1) 0
  have q₃ := pos_under (pos_under q₁ (· + 1) 0) (Whole.weight true) 0
  have f₃ := (((f.under id (Shake.own x.ρ x.b x.N)).under (max · 1) 0).under (· + 1) 0).under (Whole.weight true) 0
  have s (use) (g : ℝ) := sum_le_sum (s := univ \ x.W.C) fun j hj => add_le_add (l.uf use j (mem_sdiff.1 hj).2) (le_refl g)
  exact add_le_add le_rfl (root_mono (add_le_add (add_le_add le_rfl (add_le_add (keyed_le row ok l q₃ f₃ (s false _))
    (headed_mono (G := x.G) q₃ (s true _)))) le_rfl) ((q₁ _ _).1 _ (by positivity)).1)

variable (x) (A : Adversary x)
def held : Family x ℝ := let L := (lift x.C x.S).run A
  { forgery use j := if h : Honest (G := x.G) j then
           (Shake.Plain.plain x.S).chance ((forger x.C x.S use ⟨j, h⟩).run ((marker x.C x.S).run A)) else 0
    kem r j m := if h : m < x.W.qRun then cca x.k.kem (heldKem x L r j ⟨m, h⟩) else 0
    prf r j := prf x.W₀.prf (heldPrf x L r j ())
    mlwe r := mlweAt x.ρ.dist.exact (heldKey x L r)
    sis r := selfTarget (heldSis x L r) }
theorem sum_good (f : HonestParty x.G → ℝ) (g : ℝ) :
    ∑ j, (f j + g) = ∑ j ∈ univ \ x.W.C, ((if h : Honest (G := x.G) j then f ⟨j, h⟩ else 0) + g) := by
  rw [sum_subtype (p := Honest (G := x.G)) (univ \ x.W.C) (fun j => by simp [Honest])]
  exact sum_congr rfl fun j _ => by rw [dif_pos j.2]
theorem sum_fin {n : ℕ} (f : Fin n → ℝ) : ∑ m, f m = ∑ m ∈ range n, if h : m < n then f ⟨m, h⟩ else 0 := by
  rw [sum_range]; exact sum_congr rfl fun m _ => by rw [dif_pos m.2]
section
variable (a : ℝ) (b r : ℕ) (v : Gains)
def ended (u : Gains) : Family x ℝ :=
  { held x A with sis r := Core.endAdv (frame x) u (heldBox x ((lift x.C x.S).run A) r) }
theorem ended_le {u} {Y : Family x ℝ} (l : (held x A).Le Y) : (ended x A u).Le Y :=
  ⟨l.uf, l.kem, l.prf, l.key, fun r hr => (min_le_left _ _).trans (l.sis r hr)⟩
theorem ideal_held : Core.endBound (frame x) (Constants.figMasked x.ρ a) v (heldBox x ((lift x.C x.S).run A) r) x.weak = idealBound x (ended x A v) a r v := by
  simp only [Core.endBound, Core.unsetBound, idealBound, ended, held, heldKey]; rfl
theorem masked_held (N : ℕ) : masked (W := x.W) x.U ⟨a, b, x.tries⟩ x.weak ((toDealt x.T x.U x.dl r).run
    (Shake.typedOf (w := wire x.suite) ((lift x.C x.S).run A))) v N =
      sessionBound x (ended x A (v.under (max · 2) (Share.mine x.ρ N))) a b r v N := by
  have d (B) : (toDealt x.T x.U x.dl r).run B = (bottom x.T x.U x.dl).run ((upper (G := x.G) x.U x.dl x.T r).run B) :=
    Rime.tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  simp only [masked, Core.Many.bound, sessionBound, boxBound, ← ideal_held, d, heldBox, above]
theorem inRun_held (u) (M n : ℕ) (z : ℝ) : solvers.run x.T (Model.claim x.weak) x.U x.dl
    (Shake.typedOf (w := wire x.suite) ((lift x.C x.S).run A)) v M n r z = runBound x (ended x A u) r v M n z := by
  simp only [Solvers.run, runBound, sum_fin (n := x.W.qRun), ended, held, heldKem, heldPrf, above, solvers]
def inmost : Gains := let w := Share.work x.ρ
  ((((Shake.spotted (v.under id (Shake.own x.ρ x.b x.N))).under (· + 1) 0).under (Whole.weight true) 0).under
    (max · (width x.G)) ((w + 1) * (2 * x.N + 2))).under (max · 2) (Share.mine x.ρ (2 * x.N + 2))
theorem side_held : Shake.Plain.side (w := wire x.suite) x.S x.b x.U x.dl ⟨a, b, x.tries⟩ x.weak A v x.N =
    bound x (ended x A (inmost x v)) a b v := by
  simp only [Shake.Plain.side, Shake.Plain.term, Shake.keyed, sum_good, masked_held, inRun_held x A _ _ (inmost x v)]
  rfl
end
set_option maxRecDepth 20000 in
theorem wired : Wired (wire (ρ := x.ρ) (W₀ := x.W₀) (k := x.k) x.suite) := by
  have i (n) : Function.Injective (B.bytes (n := n)) := List.ofFn_injective
  have l (n) (y : B n) : y.bytes.length = n := List.length_ofFn
  exact ⟨⟨i 2592, i 1568, i 1568, l 2592, l 1568⟩, l 1568, Or.inl (Eq.refl _)⟩
end Rime.Counted
