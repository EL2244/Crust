import MoulinTables.Statement.Wire.Honest
import MoulinTables.Proof.Wire.Pads.Message
import Common.KeyOnly.Proof.Fixed

/-! # The messages open what they should

Under fixed oracles a message is a function of its job. If `C⁺` has zero points, the messages of the honest senders sum to the totals, and the points of
a response give its values at the lanes. -/
noncomputable section
namespace MoulinTables.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p} (g : (z : Table R) → z.Val) (C C' : Finset p.Party) (J : Job R)

def secretsAt : Label p → Secrets R
  | .step v => (g (.coinKeys v.list.coin), fun i => g (.kitKeys (position v i).kit))
  | _ => 0
def lockAt (v : View p) (i : Fin 16) (j : p.Party) (k : R.K) : Vec 5 Fq := g (.hash (.lock v i j k))
def bodyAt (v : View p) (i : Fin 16) (j : p.Party) (k : Chain R) : (p.Party → R.K) × Vec 5 Fq := g (.hash (.body v i j k))
/-- The stream over the body of `j` at position `i`. -/
def streamAt (v : View p) (j : p.Party) (i : Fin 16) : (p.Party → R.K) × Vec 5 Fq :=
  if Released v i then bodyAt g v i j (J.setting.chain C' v (secretsAt g (.step v)) i j) else 0
def lockedAt (j : p.Party) : Label p → Fin 16 → Vec 5 Fq
  | .step v => fun i => if Released v i then
      J.setting.response C' v J.values i j + lockAt g v i j ((J.setting.kit v i).accept C' ((secretsAt g (.step v)).2 i) j) else 0
  | _ => 0
def streamsAt (j : p.Party) : (l : Label p) → l.Msg R × (Fin 16 → Vec 5 Fq)
  | .step v => (Label.gather j (.step v) fun _ => (0, 0, 0, fun i => (streamAt g C' J v j i).1), fun i => (streamAt g C' J v j i).2)
  | _ => 0
/-- The message of `j`. -/
def sentAt (j : p.Party) (l : Label p) : l.Msg R × (Fin 16 → Vec 5 Fq) :=
  (Pads.plain C C' J (secretsAt g l) j l (g (.pads l)), lockedAt g C' J j l) + streamsAt g C' J j l

theorem fixed_each {Z α : Type} {V : Z → Type} {h : (z : Z) → V z} {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α}
    (hf : ∀ i, fixed h (f i) = .pure (a i)) : fixed h (each n f) = .pure a := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, fixed_bind, hf, PMF.pure_bind, fixed_bind, ih fun i => hf i.succ, PMF.pure_bind, fixed_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail a)
theorem fixed_look (H : Bytes → Out) (z : Table R) : fixed (oracles H g) (look (A := fun _ : Bytes => Out) z) = .pure (g z) := rfl
theorem fixed_send (H : Bytes → Out) (j : p.Party) (l : Label p) :
    fixed (oracles H g) (send C C' J.setting J.values (J.noise j) j l) = .pure (sentAt g C C' J j l) := by
  cases l with
  | commit a => rfl
  | list l => rfl
  | step v =>
    have s : fixed (oracles H g) (secretsOf (A := fun _ : Bytes => Out) (.step v)) = .pure (secretsAt g (.step v)) := by
      rw [secretsOf, fixed_bind, fixed_look, PMF.pure_bind, fixed_bind, fixed_each (a := (secretsAt g (.step v)).2) fun i => rfl, PMF.pure_bind]; rfl
    have a : fixed (oracles H g) (locked (A := fun _ : Bytes => Out) C' J.setting J.values (secretsAt g (.step v)) j (.step v)) =
        .pure (lockedAt g C' J j (.step v)) := fixed_each fun i => by simp only [lockedAt]; split_ifs <;> rfl
    have b : fixed (oracles H g) (streams (A := fun _ : Bytes => Out) C' J.setting (secretsAt g (.step v)) j (.step v)) =
        .pure (streamsAt g C' J j (.step v)) := by
      rw [streams, fixed_map, fixed_each (a := streamAt g C' J v j) fun i => by simp only [streamAt]; split_ifs <;> rfl, PMF.pure_map]; rfl
    rw [send, fixed_bind, s, PMF.pure_bind, fixed_bind, fixed_look, PMF.pure_bind, fixed_bind, a, PMF.pure_bind, fixed_bind, b, PMF.pure_bind]; rfl

variable {g C C' J} {ε : ℝ}
/-- All named points are zero. -/
def Zero (σ : Setting R) : Prop := σ.key = {} ∧ ∀ y, σ.named y = {}
theorem term_zero (hR : R.Ok ε) {σ : Setting R} (z : Zero σ) {i : p.Party} (hi : i ∈ C') (s : Secrets R) (l : Label p) (O : Finset p.Party) :
    term C' σ {} 0 s i l O = 0 := by
  cases l with
  | commit a =>
    have e : (σ.named (.attempt a)).atZero C' 0 i = 0 := funext fun k => by simp [Named.atZero, Points.fill_mem hR.zero.2.2 _ _ hi, z.2]
    simp only [term, Pi.zero_apply, e, app_zero]
    ext <;> simp [modq]
  | list l => simp only [term, Points.fill_mem hR.zero.1 _ _ hi, z.2]; ext <;> simp
  | step v =>
    simp only [term, Points.fill_mem hR.zero.1 _ _ hi, Points.fill_mem hR.zero.2.1 _ _ hi, Points.fill_mem (hR.slots _).1 _ _ hi, Setting.masked,
      masked, Setting.coin, Setting.kit, Setting.attempt, z.1, z.2]
    ext <;> simp
theorem response_zero (hR : R.Ok ε) {i : p.Party} (hi : i ∈ C') (s μ : Vec 5 Fq) (c : Chal) : response (R := R) C' {} {} s μ c i = 0 := funext fun t => by
  simp only [response, Points.fill_mem (hR.lanes _) _ _ hi]
  simp [show (fun _ : Fin (5 * 256) => (0 : Fq)) = 0 from rfl, scale_zero]

/-- The terms under pads sum to the total, entry by entry. -/
theorem sum_plain (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) (z : Zero J.setting) (s : Secrets R) {l : Label p} (hl : Sums.Ready J l)
    (π : Sym2 p.Party → l.Msg R) {P O : Finset p.Party} (hP : ∀ j ∈ P, j ∉ C ∧ Sums.Sender j l) (hO : O \ C ⊆ P) :
    Sums.entry O l (∑ j ∈ P, Pads.plain C C' J s j l π) = Sums.entry O l (J.total C C' s l) := by
  rw [← Sums.sum_terms J hp hR hC hf s l hl O, sum_eq_zero (s := O ∩ C) fun i hi => term_zero hR z (hC (mem_inter.1 hi).2) _ _ _, add_zero,
    ← add_zero (∑ i ∈ O \ C, term C' J.setting J.values (J.noise i) s i l O), ← SeedEngine.Proof.Pad.sum_signed (O \ C) π, ← sum_add_distrib,
    map_sum, map_sum, ← sum_subset hO fun j hj hn => ?_]
  · exact sum_congr rfl fun j hj => Sums.entry_gather (hP j (hO hj)).2 (mem_sdiff.1 hj).1 _
  · have : j ∉ O := fun h => hn (mem_sdiff.2 ⟨h, (hP j hj).1⟩)
    rw [Pads.plain, Sums.gather_eq (hP j hj).2, map_sum]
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

end MoulinTables.Wire.Witness
