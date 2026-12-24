import MoulinTables.Statement.Two.Wire.Honest
import MoulinTables.Proof.Two.Wire.Sums
import SeedEngine.Proof.Pads
import Common.KeyOnly.Proof.Fixed

/-! # The messages under fixed oracles

Under fixed oracles a message is a function of its job. If `C⁺` has zero points, its terms are zero, and the points of a response give its values at the
lanes. -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (J : Job R)

def secretsAt : Label p → Secrets R
  | .commit a => (0, fun _ => hiddenAt g a)
  | .list _ => 0
  | .step v => (g (.coinKeys v.list.coin), fun i => hiddenAt g (attemptAt v i))
def lockAt (v : View p) (i : Fin 16) (j : p.Party) (k : Bunch R) : Vec 5 Fq := g (.hash (.lock v i j k))
def bodyAt (v : View p) (i : Fin 16) (j : p.Party) (k : Chain R) : Body R × Vec 5 Fq := g (.hash (.body v i j k))
def firstAt (a : Name) (j : p.Party) (i : Fin 5) (x : Res p i) (k : Fin (R.len i) → Res p i) : Exit R := g (.hash (.first a j i x k))
def lastAt (a : Name) (j : p.Party) (d : R.Digit) (k : Exit R) : R.K := g (.hash (.last a j d k))
def rowAt (a : Name) (j : p.Party) (t : Cell p) (o : p.Party) (k : R.K) : R.K := g (.hash (.row a j t o k))
def bundleAt (a : Name) (j : p.Party) (b : Bool) (k : R.K) : Bunch R := g (.hash (.bundle a j b k))
/-- The tables and bundles of a garbler. -/
def garbledAt (m : Named R) (a : Name) (j : p.Party) : Garbled R := let s := hiddenAt g a; let o := (s.1 j).2.2.2
  (fun i x => o.step i x + firstAt g a j i x fun e => (m.labels C' s j).1 i e + x * (m.labels C' s j).2 i e,
    fun d => o.2.2 (cellAt R d) + lastAt g a j d (o.exit d), fun b => (m.rho C C' s j · b) + bundleAt g a j b (m.seedAt C' s j b))
/-- The stream over the body of `j` at position `i`. -/
def streamAt (v : View p) (j : p.Party) (i : Fin 16) : Body R × Vec 5 Fq :=
  if Released v i then bodyAt g v i j (J.setting.chain C C' v (secretsAt g (.step v)) i j) else 0
def bareAt (j : p.Party) : Label p → Bare R
  | .commit a => if j ∈ R.garblers a then (0, garbledAt g C C' (J.setting.named (.attempt a)) a j) else 0
  | .list _ => 0
  | .step v => (fun i => if Released v i then
      J.setting.response C' v J.values i j + lockAt g v i j (J.setting.bunch C C' v (secretsAt g (.step v)) i j true) else 0, 0)
def streamsAt (j : p.Party) : (l : Label p) → l.Msg R × Bare R
  | .commit a => if j ∈ R.garblers a then
      (Label.gather j (.commit a) fun _ => (0, 0, fun t o => rowAt g a j t o (((hiddenAt g a).1 j).2.2.2.2.2 t)), 0) else 0
  | .list _ => 0
  | .step v => (Label.gather j (.step v) fun _ => (0, fun i => (streamAt g C C' J v j i).1), fun i => (streamAt g C C' J v j i).2, 0)
/-- The terms under pads. -/
def padded (j : p.Party) (l : Label p) : l.Msg R :=
  l.gather j fun O => term C' J.setting J.values (J.noise j) (secretsAt g l) j l O + ∑ i ∈ (O \ C).erase j, signed j i (g (.pads l) s(j, i))
/-- The message of `j`. -/
def sentAt (j : p.Party) (l : Label p) : l.Msg R × Bare R := (padded g C C' J j l, bareAt g C C' J j l) + streamsAt g C C' J j l

theorem fixed_each {Z α : Type} {V : Z → Type} {h : (z : Z) → V z} {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α}
    (hf : ∀ i, fixed h (f i) = .pure (a i)) : fixed h (each n f) = .pure a := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, fixed_bind, hf, PMF.pure_bind, fixed_bind, ih fun i => hf i.succ, PMF.pure_bind, fixed_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail a)
variable (H : Bytes → Out)
theorem fixed_look (z : Table R) : fixed (oracles H g) (look (A := fun _ : Bytes => Out) z) = .pure (g z) := rfl
theorem fixed_all {ι β : Type} [Fintype ι] {f : ι → With R Bytes (fun _ => Out) β} {a : ι → β} (hf : ∀ i, fixed (oracles H g) (f i) = .pure (a i)) :
    fixed (oracles H g) (all f) = .pure a := by
  rw [all, fixed_map, fixed_each (a := fun n => a ((Fintype.equivFin ι).symm n)) fun n => hf _, PMF.pure_map]
  simp
theorem fixed_hidden (a : Name) : fixed (oracles H g) (hidden (A := fun _ : Bytes => Out) a) = .pure (hiddenAt g a) := rfl
theorem fixed_secrets (l : Label p) : fixed (oracles H g) (secretsOf (A := fun _ : Bytes => Out) l) = .pure (secretsAt g l) := by
  cases l with
  | commit a => rfl
  | list l => rfl
  | step v =>
    rw [secretsOf, fixed_bind, fixed_look, PMF.pure_bind, fixed_bind, fixed_each (a := (secretsAt g (.step v)).2) fun i => rfl, PMF.pure_bind]; rfl
theorem fixed_garble (m : Named R) (a j) : fixed (oracles H g) (garble (A := fun _ : Bytes => Out) C C' m (hiddenAt g a) a j) =
    .pure (garbledAt g C C' m a j) := by
  rw [garble, fixed_bind, fixed_all g H (a := fun y : (i : Fin 5) × Res p i => (garbledAt g C C' m a j).1 y.1 y.2) fun _ => rfl, PMF.pure_bind, fixed_bind,
    fixed_all g H (a := (garbledAt g C C' m a j).2.1) fun _ => rfl, PMF.pure_bind, fixed_bind,
    fixed_all g H (a := (garbledAt g C C' m a j).2.2) fun _ => rfl, PMF.pure_bind]
  rfl
theorem fixed_send (j : p.Party) (l : Label p) :
    fixed (oracles H g) (send C C' J.setting J.values (J.noise j) j l) = .pure (sentAt g C C' J j l) := by
  have h₁ : fixed (oracles H g) (bare (A := fun _ : Bytes => Out) C C' J.setting J.values (secretsAt g l) j l) = .pure (bareAt g C C' J j l) := by
    cases l with
    | commit a =>
      simp only [bare, bareAt]; split_ifs
      · rw [fixed_map]; exact (congrArg (PMF.map _) (fixed_garble g C C' H _ a j)).trans (PMF.pure_map ..)
      · rfl
    | list l => rfl
    | step v =>
      rw [bare, fixed_map, fixed_each (a := (bareAt g C C' J j (.step v)).1) fun i => by simp only [bareAt]; split_ifs <;> rfl, PMF.pure_map]; rfl
  have h₂ : fixed (oracles H g) (streams (A := fun _ : Bytes => Out) C C' J.setting (secretsAt g l) j l) = .pure (streamsAt g C C' J j l) := by
    cases l with
    | commit a =>
      simp only [streams, streamsAt]; split_ifs
      · rw [fixed_map, fixed_all g H (a := fun y : Cell p × p.Party => rowAt g a j y.1 y.2 (((hiddenAt g a).1 j).2.2.2.2.2 y.1)) fun _ => rfl,
          PMF.pure_map]
      · rfl
    | list l => rfl
    | step v => rw [streams, fixed_map, fixed_each (a := streamAt g C C' J v j) fun i => by simp only [streamAt]; split_ifs <;> rfl, PMF.pure_map]; rfl
  rw [send, fixed_bind, fixed_secrets, PMF.pure_bind, fixed_bind, fixed_look, PMF.pure_bind, fixed_bind, h₁, PMF.pure_bind, fixed_bind, h₂, PMF.pure_bind]; rfl

variable {g C C' J} {ε : ℝ}
/-- All named points are zero. -/
def Zero (σ : Setting R) : Prop := σ.key = {} ∧ ∀ y, σ.named y = {}
theorem term_zero (hR : R.Ok ε) {σ : Setting R} (z : Zero σ) {i : p.Party} (hi : i ∈ C') (s : Secrets R) (l : Label p) (O : Finset p.Party) :
    term C' σ {} 0 s i l O = 0 := by
  cases l with
  | commit a =>
    have e : (σ.named (.attempt a)).atZero C' 0 i = 0 := funext fun k => by simp [Named.atZero, Points.fill_mem hR.zero.2.1 _ _ hi, z.2]
    simp only [term, Pi.zero_apply, e, app_zero, Points.fill_mem (hR.slots _).1 _ _ hi]
    simp only [z.2]
    ext <;> simp [modq]
  | list l => simp only [term, Points.fill_mem hR.zero.1 _ _ hi, z.2]; ext <;> simp
  | step v =>
    simp only [term, Points.fill_mem hR.zero.1 _ _ hi, Points.fill_mem (hR.zero.2.2 _) _ _ hi, Named.masked, weigh, Setting.coin, Setting.attempt, z.2]
    ext <;> simp
theorem response_zero (hR : R.Ok ε) {i : p.Party} (hi : i ∈ C') (s μ : Vec 5 Fq) (c : Chal) : response (R := R) C' {} {} s μ c i = 0 := funext fun t => by
  simp only [response, Points.fill_mem (hR.lanes _) _ _ hi]
  simp [show (fun _ : Fin (5 * 256) => (0 : Fq)) = 0 from rfl, scale_zero]

/-- The terms under pads sum to the total, entry by entry. -/
theorem sum_padded (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) (z : Zero J.setting) {l : Label p} (hl : Sums.Ready J l)
    {P O : Finset p.Party} (hP : ∀ j ∈ P, j ∉ C ∧ Sums.Sender j l) (hO : O \ C ⊆ P) :
    Sums.entry O l (∑ j ∈ P, padded g C C' J j l) = Sums.entry O l (J.total C C' (secretsAt g l) l) := by
  rw [← Sums.sum_terms J hp hR hC hf _ l hl O, sum_eq_zero (s := O ∩ C) fun i hi => term_zero hR z (hC (mem_inter.1 hi).2) _ _ _, add_zero,
    ← add_zero (∑ i ∈ O \ C, term C' J.setting J.values (J.noise i) _ i l O), ← SeedEngine.Proof.Pad.sum_signed (O \ C) (g (.pads l)), ← sum_add_distrib,
    map_sum, map_sum, ← sum_subset hO fun j hj hn => ?_]
  · exact sum_congr rfl fun j hj => Sums.entry_gather (hP j (hO hj)).2 (mem_sdiff.1 hj).1 _
  · have : j ∉ O := fun h => hn (mem_sdiff.2 ⟨h, (hP j hj).1⟩)
    rw [padded, Sums.gather_eq (hP j hj).2, map_sum]
    refine sum_eq_zero fun O' h' => ?_
    rw [Sums.entry_entry, if_neg fun e : O = O' => this (e ▸ (mem_filter.1 h').2)]

/-- **The points of a response give its values at the lanes.** -/
theorem decode_response (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) {S : Finset p.Party} (hS : #S = p.T) (s μ : Vec 5 Fq) (c : Chal) :
    decode (R := R) C S (response (R := R) C' {} {} s μ c) = μ + scale c s := funext fun i => by
  have pos : 0 < p.T - p.f := by have := hR.majority; omega
  let s₀ : Fin (p.T - p.f) := ⟨i % (p.T - p.f), Nat.mod_lt _ pos⟩
  let a := R.lanes.x s₀
  rw [decode, sum_eq_single_of_mem s₀ (by simp [s₀]) fun s hs ne => (ne (Fin.ext (mem_filter.1 hs).2)).elim,
    sum_subset sdiff_subset fun j hj hn => by rw [response_zero hR (hC (by simpa [hj] using hn))]; simp]
  have lane (s : Fin (p.T - p.f)) : R.ptsQ.Shares a Set.univ (p.T - p.f - 1) (fun j => R.lanes.weight (R.ptsQ.x j) univ s) (if s = s₀ then 1 else 0) := by
    refine ⟨Interp.zeros R.lanes.x (R.lanes.x s) (univ.erase s), (Interp.natDegree_zeros _ _ _).trans (by simp), ?_, fun j _ => by rw [Interp.eval_zeros]; unfold Points.weight; congr!⟩
    have := R.lanes.weight_point (mem_univ s) (mem_univ s₀)
    rw [Interp.eval_zeros]; unfold Points.weight at this; convert this
  have inner (l : Fin (p.T - p.f)) (k : Fin (5 * 256)) : R.ptsQ.Shares (R.lanes.x l) Set.univ #C' (fun j =>
      R.ptsQ.fill (R.lanes.x l) C' (μ k) (fun _ => 0) j + scale c (fun m => R.ptsQ.fill (R.lanes.x l) C' (s m) (fun _ => 0) j) k) (μ k + scale c s k) := by
    have e (j) (x : Fq) : R.ptsQ.fill (R.lanes.x l) C' x (fun _ => 0) j = R.ptsQ.phi (R.lanes.x l) C' (R.ptsQ.x j) * x := by simp [Points.fill, mul_comm]
    refine ((Points.Shares.phi R.ptsQ (R.lanes.x l) (R.lanes.x l) Set.univ C').mul_const (μ k + scale c s k)).congr (fun j _ => ?_)
      (by rw [Points.phi_slot (hR.lanes l), one_mul])
    simp only [e]
    rw [mul_add, show (fun m => R.ptsQ.phi (R.lanes.x l) C' (R.ptsQ.x j) * s m) = R.ptsQ.phi (R.lanes.x l) C' (R.ptsQ.x j) • s from rfl, scale_smul]; rfl
  have all (l : Fin (p.T - p.f)) : ∃ v, R.ptsQ.Shares a Set.univ #C' (fun j => ∑ k with k.val / (p.T - p.f) = i.val / (p.T - p.f) ∧ k.val % (p.T - p.f) = l.val,
      (R.ptsQ.fill (R.lanes.x l) C' (μ k) (fun _ => 0) j + scale c (fun m => R.ptsQ.fill (R.lanes.x l) C' (s m) (fun _ => 0) j) k)) v ∧
      (l = s₀ → v = μ i + scale c s i) := by
    obtain ⟨q, h1, h2, h3⟩ := Points.Shares.sum (univ.filter fun k : Fin (5 * 256) =>
      k.val / (p.T - p.f) = i.val / (p.T - p.f) ∧ k.val % (p.T - p.f) = l.val) fun k _ => inner l k
    refine ⟨_, ⟨q, h1, rfl, h3⟩, fun e => ?_⟩
    subst e
    rw [h2, sum_eq_single_of_mem i (by simp [s₀]) fun k hk ne => (ne (Fin.ext ?_)).elim]
    rw [← Nat.div_add_mod k (p.T - p.f), (mem_filter.1 hk).2.1, (mem_filter.1 hk).2.2]; exact Nat.div_add_mod ..
  choose v hv using all
  refine ((Points.Shares.sum univ fun l _ => (lane l).mul (hv l).1).interpolate (Set.subset_univ _) (by omega)).trans ?_
  simp [(hv s₀).2 rfl]
theorem decode_add (S : Finset p.Party) (Z Z' : p.Party → Vec 5 Fq) :
    decode (R := R) C S (fun j => Z j + Z' j) = decode (R := R) C S Z + decode (R := R) C S Z' := funext fun i => by
  simp only [decode, Pi.add_apply, mul_add, sum_add_distrib]
theorem decode_congr {S : Finset p.Party} {Z Z' : p.Party → Vec 5 Fq} (h : ∀ j ∈ S \ C, Z j = Z' j) : decode (R := R) C S Z = decode (R := R) C S Z' :=
  funext fun _ => sum_congr rfl fun _ _ => sum_congr rfl fun j hj => by rw [h j hj]

end MoulinTables.Two.Wire.Witness
