import SigningProofs.AuthoritySlots
import SigningProofs.PaddedLane
import SigningProofs.ClassParInstance
import SigningProofs.SealLaneImage
import SigningProofs.SignerTables
/-! Objects that meet hypotheses of the cited theorems. -/
namespace EitherOrderSigning
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List
namespace Toy
/-- a 2-of-3 account authorises two groups -/
def job : Job E := let cs := [cell [] (q []) 0 2 0, cell [] (q []) 0 2 1]; ⟨head 0 cs, 0, cs, q [], [0, 2], fun n => [2, 3].getD n 0⟩
theorem job_ok : job.Ok E (G []) :=
  ⟨by decide, fun | 0, _, rfl | 1, _, rfl => by decide +kernel, by decide, by decide, fun | 0, _, rfl | 1, _, rfl => by decide +kernel⟩
def P2 : Par := { C := 2 }
def body (A : Term) : Hd Term := ⟨0, [A], 0, 1, 0, 0, .adv 7, []⟩
/-- a transaction of one group in the recursive design, with its link and rows -/
def world : World E := let cs := [cell [] (s []) 0 1 0]; let b := body ((cell [] (s []) 0 1 0).word E)
  ⟨[], [1], [s []], fun _ _ => some (), fun f => { ev [] cs 0 { wit [] cs 0 (s []) 0 1 [(1, 0)] with m := b.m E.o P2 } with fR := f }⟩
theorem world_ok : let b := body ((cell [] (s []) 0 1 0).word E); Prof E (G []) P2 world ∧ Cov E (G []) P2 world (world.calls E (G []) P2 b) b :=
  ⟨⟨rfl, rfl, rfl, by decide, enc, by decide⟩, by decide +kernel, Subset.refl _, nk _⟩
end Toy
namespace FreeLink
open Toy
def worldF : World E := ⟨[], [1], [s1], fun _ _ => some (), h 199, fun _ => wt [] one 0, fun _ => rw' (wt [] one 0)⟩
theorem worldF_ok : Prof E G0 P2 worldF ∧ ∃ D, Cov E G0 P2 worldF D (body (wt [] one 0).A) fun _ => (wt [] one 0).kw :=
  ⟨⟨⟨rfl, rfl⟩, ⟨rfl, by decide⟩, enc, by decide⟩, _ :: _, by decide, by decide +kernel, subset_cons_self _ _, fun | 0, _ => .head _,
    nk _, fun _ _ e => by injection e with _ e; exact ofList_inj e⟩
end FreeLink
/-- a lane with one row, which compares the nodes 0 to 4 with the nodes 5 to 9, on any leaves -/
def LinkRounds.cir {K : Type} [Field K] (D : ℕ) (ω : K) (h : ω ≠ 0 ∧ 1 - ω ≠ 0) (lf : ℕ → ℕ → K) : LinkRounds.Cir K D :=
  { nr := 1, π a _ := a, lf i d := if 8000 ≤ i then 1 else lf i d, p0 := 0, p1 := 0, p2 := 0, p3 := 0, ω, o0 := _, o1 := _, o1' := _, o2 := _, o3 := _
    perm := ⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, ok := ⟨by omega, fun a _ => by omega, fun _ _ l => if_pos l, h⟩ }
open OneMessageSigner SignatureRows.ManyImage in
/-- the many-message row layout loads for every centred matrix and every table of cosines, its live rows are the first 2048, and the zero row meets its relation -/
theorem ManyMessageSet.par_ok (A : Fin 6 → Fin 10 → N → ℤ) (b0 : Fin 6 → N → ℤ) (hA : ∀ k j u, |A k j u| ≤ 4190208) (hb : ∀ k u, |b0 k u| ≤ 4190208)
    (C : ℕ → ℤ) (hC : ∀ k, |C k| ≤ 1024) : ∃ p : SignatureRows.ManyImage.Par, p.A = A ∧ p.b0 = b0 ∧ (p.Del = 512 ∧ p.gam = 32736 ∧ p.T1 = 67800 ∧ p.B2 = 793865263698) ∧
    (∀ a m u, p.S a m u = C ((u.val + 64 * ((256 * a + m.val) / 128)) * (2 * (m.val % 128) + 1) % 512)) ∧ (∀ r, (img p).live r ↔ r < 2048) ∧ R' p 0 := by
  have s : ∀ (f : N → ℤ) b, (∀ u, |f u| ≤ b) → ∑ u, |f u| ≤ 256 * b := fun f b h => by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ b fun u _ => h u
  refine ⟨{ n := 1024, T := 2, lt := 1, LN := 10, LH := 5, A, b0, S := _, Del := 512, gam := 32736, T1 := 67800, B2 := 793865263698, ok := by decide
            load := ⟨by decide, by decide, by decide, by decide, fun k => ?_, fun a i => ?_⟩ }, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl,
    fun r => show r / 2 ^ 1 < 1024 ∧ r % 2 ^ 1 < 2 ↔ _ by omega, ?_⟩
  · exact (add_le_add (Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => s _ _ (hA k j)) (s _ _ (hb k))).trans_lt (by simp)
  · exact (add_le_add_right (mul_le_mul_of_nonneg_right (s _ _ fun u => hC _) (by norm_num)) _).trans_lt (by norm_num)
  · exact ⟨fun k i => by simp [ring, RoundingExtraction.nmul], fun a i => by simp [form], by simp⟩
namespace SignatureRows.OneImage
open OneMessageSigner
/-- the check on loading, at Z = 507783 -/
def Fits (A : Fin 8 → Fin 7 → N → ℤ) : Prop := ∀ k, 507783 * (∑ j, ∑ i, |A k j i|) + 2 ^ 32 < 2 ^ 51
/-- the one-message row layout for 1024 groups of two rows, at Z = 507783 and U = 392960 -/
def par (A : Fin 8 → Fin 7 → N → ℤ) (hA : Fits A) : Par :=
  { a := A, Z := 507783, U := 392960, l1 := 4434562635, n := 1024, lt := 1, LN := 10, LH := 5, ok := by decide
    load := ⟨by norm_num, by norm_num, fun k => by have := hA k; omega, by norm_num⟩ }
/-- the layout loads for every matrix that passes the check, and its live rows are the first 2048 -/
theorem par_ok (A : Fin 8 → Fin 7 → N → ℤ) (hA : Fits A) :
    (par A hA).a = A ∧ (par A hA).Z = 507783 ∧ (par A hA).U = 392960 ∧ ∀ r, (img (par A hA)).live r ↔ r < 2048 :=
  ⟨rfl, rfl, rfl, fun r => show r / 2 ^ 1 < 1024 ∧ r % 2 ^ 1 < 1 + 1 ↔ _ by omega⟩
/-- entries of absolute value at most 2474644 pass the check -/
theorem fits_le (A : Fin 8 → Fin 7 → N → ℤ) (h : ∀ k j i, |A k j i| ≤ 2474644) : Fits A := fun k => by
  have : ∑ j, ∑ i, |A k j i| ≤ 4434562635 :=
    (Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h k j i).trans (by simp)
  omega
/-- a centred matrix can fail the check: no layout at Z = 507783 has every entry equal to (q - 1) / 2 -/
theorem par_sharp (p : Par) (z : p.Z = 507783) : p.a ≠ fun _ _ _ => 4190208 := fun e => by
  have a := p.load.2.2.1 0; have b := p.load.2.2.2
  rw [e] at a; rw [z] at b; simp at a; omega
theorem val_false (p : Par) (r c) : (img p).val (fun _ _ => false) r c = -off p c := by
  rw [Img.val, Finset.sum_eq_zero fun _ _ => by simp [bit], zero_sub]; rfl
/-- under the zero matrix the all-zero bits give a live row that fails the ring equation -/
theorem par_bad : ∃ (h : Fits 0) (r : ℕ) (y : Fin 8 × N), (img (par 0 h)).live r ∧ ¬ 8380417 ∣ EE (par 0 h) (fun _ _ => false) r y := by
  have h : Fits 0 := fits_le _ fun _ _ _ => by simp
  refine ⟨h, 0, (0, 0), ((par_ok _ _).2.2.2 0).2 (by omega), ?_⟩
  obtain ⟨a, -, u, -⟩ := par_ok 0 h
  generalize par 0 h = p at a u
  simp only [EE, RingIntegerLemmas.Ez, Function.comp_def, val_false, off, a, u, RoundingExtraction.nmul]
  simp
end SignatureRows.OneImage
namespace RingIntegerLemmas
open OneMessageSigner Finset
/-- for every matrix, any bits for the shift and the hashed planes extend to bits that meet the five stages -/
theorem stages_sat (A : Mat) (r : Pl 7) (g : Vec 8 (ℕ → Bool)) : ∃ B, B.r = r ∧ (∀ q, B.h q.1 (dv q.2) (md q.2) = g q) ∧ Stages A 1753 B := by
  let h : Pl 8 := fun i s m => g (i, idx s m)
  obtain ⟨a, b⟩ := OneMessageSigner.round (scale 2048 (rdF 12 h) + Av A (rd wr r))
  generalize ey : scale 2048 (rdF 12 h) + Av A (rd wr r) = y at a b
  choose t ht using fun p => (bin_reach 10 (rnd y p).val).2 (by omega)
  choose e he using fun p => (weights.2.1 (err y p)).2 (by have := b p; omega)
  obtain ⟨u, rh, vh, u', s⟩ := stages_fill (A := A) psi r (fun i s m => t (i, idx s m)) h (fun i s m => e (i, idx s m)) (by
    have e1 : rdF 10 (fun i s m => t (i, idx s m)) = rnd y := funext fun p => Fin.ext (by simp only [rdF, rd, idx_dv, ht, Int.toNat_natCast])
    have e2 : rd we (fun i s m => e (i, idx s m)) = err y := funext fun p => by simp only [rd, idx_dv, he]
    rw [e1, e2]
    show scale 8192 (rnd y) = scale 2048 (rdF 12 h) + (Av A (rd wr r) + mq (-err y))
    rw [mq_neg]; linear_combination a - ey)
  exact ⟨_, rfl, fun q => by simp only [h, idx_dv], s⟩
/-- for every matrix and grouping, any bits for t1 and any shift on [-160, 160] extend to bits that meet the capped stages -/
theorem stagesCap_sat (A : Fin 6 → Fin 10 → N → Fq) (grp) (t1 : Fin 6 → N → ℕ → Bool) (r : Fin 10 → N → Fin 321) :
    ∃ B P, B.t1 = t1 ∧ (∀ j n, wsum (wrCap j) (B.r j n) = r j n - 160) ∧ StagesCap A (1753 ^ 2) B 77356995 grp P := by
  choose rb hr using fun j n => show ∃ b, wsum (wrCap j) b = (r j n).val - 160 by
    unfold wrCap; split
    exacts [(wrZero_reach _).2 (by omega), (weWide_reach _).2 (by omega)]
  generalize ey : (fun i n => 512 * ((wsum (bin 14) (t1 i n) : ℤ) : Fq) - ∑ j, nm (A i j) (fun n => (wsum (wrCap j) (rb j n) : ℤ)) n) = y
  choose h hh using fun i n => (bin_reach 17 ((y i n).val / 64)).2 (by have := (y i n).val_lt; omega)
  choose e he using fun i n => (weWide_reach (-((y i n).val % 64))).2 (by omega)
  have s : ∀ {k} (f : Fin k → N → ℤ) (b : ℤ), (∀ j n, |f j n| ≤ b) → ∑ j, ∑ n, f j n ^ 2 ≤ k * (256 * b ^ 2) := fun f b l => by
    simpa using sum_le_card_nsmul univ _ _ fun j _ => sum_le_card_nsmul univ _ (b ^ 2) fun n _ => sq_le_sq' (abs_le.1 (l j n)).1 (abs_le.1 (l j n)).2
  obtain ⟨u, rh, vh, u', P, c⟩ := stagesCap_fill (A := A) (cap := 77356995) grp wMany (by norm_num) rb t1 h e (fun i n => by
      have : ((64 * ((y i n).val / 64) + (y i n).val % 64 : ℤ) : Fq) = y i n := by rw [Int.mul_ediv_add_emod]; simp
      rw [Int.cast_add, Int.cast_mul, ← hh] at this
      simp only [he, Int.cast_neg]; linear_combination congrFun₂ ey i n - this)
    ((add_le_add (s _ 160 fun j n => by rw [hr, abs_le]; omega) (s _ 63 fun i n => by rw [he, abs_le]; omega)).trans (by norm_num))
  exact ⟨_, P, rfl, hr, c⟩
end RingIntegerLemmas
namespace LinkRounds
open SignatureRows RoundByRound Finset
noncomputable local instance : Field (AdjoinRoot P8) := kIv.1.toField
theorem unit8 : IsUnit (AdjoinRoot.root P8) := (orderOf_pos_iff.1 (kIv.2.2 ▸ by norm_num)).isUnit
theorem root8 : AdjoinRoot.root P8 ≠ 0 ∧ 1 - AdjoinRoot.root P8 ≠ 0 :=
  ⟨unit8.ne_zero, fun e => by have := kIv.2.2; rw [← sub_eq_zero.1 e, orderOf_one] at this; norm_num at this⟩
/-- the one-row lane over K, whose leaves read the bits b with table entries T - 2^21 -/
noncomputable def cirK (D : ℕ) (T : ℕ → Fin 4 → Fin (2 ^ 22)) (b : ℕ → ℕ → Bool) : Cir (AdjoinRoot P8) D :=
  cir D (.root _) root8 fun i d => RingIntegerLemmas.leaf unit8.unit (∑ o, 2 ^ (32 * o.val) * (T i o - 2 ^ 21)) (b d i)
/-- its row has no error iff the sums over the leaves below 320 equal those over the next 320 -/
theorem cirK_row (D T b d) : (cirK D T b).err 0 d = 0 ↔ ∀ o, ∑ p ∈ ({0, 1, 2, 3, 4} : Finset (Fin 10)) ×ˢ (univ : Finset (Fin 64)),
    (T (64 * p.1 + p.2) o - 2 ^ 21 : ℤ) * (b d (64 * p.1 + p.2)).toInt =
    ∑ p ∈ ({5, 6, 7, 8, 9} : Finset (Fin 10)) ×ˢ (univ : Finset (Fin 64)), (T (64 * p.1 + p.2) o - 2 ^ 21 : ℤ) * (b d (64 * p.1 + p.2)).toInt := by
  have s : ∀ (L : Finset (Fin 10)) (f : Fin 10 × Fin 64 → ℤ), (∀ p, |f p| ≤ 2 ^ 21) → ∑ p ∈ L ×ˢ univ, max (f p) 0 ≤ 640 * 2 ^ 21 := fun L f h =>
    (sum_le_card_nsmul _ _ (2 ^ 21) fun p _ => by have := abs_le.1 (h p); omega).trans (by
      have : #(L ×ˢ (univ : Finset (Fin 64))) ≤ 640 := (card_le_univ _).trans (by simp)
      rw [nsmul_eq_mul]; omega)
  have t : ∀ i o, |(T i o - 2 ^ 21 : ℤ)| ≤ 2 ^ 21 := fun i o => by rw [abs_le]; omega
  have := row_eqs (cirK D T b) unit8.unit (orderOf_units.symm.trans kIv.2.2) (R := 0) (d := d) Nat.one_pos (fun a => show a.val < 125 by omega)
    (fun i o => T i o - 2 ^ 21) (fun i => i < 8000 && b d i) (fun i => by
      show ite _ _ _ = _
      split
      · next l => simp [RingIntegerLemmas.leaf, l.not_gt]
      · next l => simp [Nat.not_le.1 l])
    (fun o => (add_le_add (s _ _ fun _ => t ..) (s _ _ fun _ => (abs_neg _).trans_le (t ..))).trans_lt (by norm_num))
    (fun o => (add_le_add (s _ _ fun _ => (abs_neg _).trans_le (t ..)) (s _ _ fun _ => t ..)).trans_lt (by norm_num))
  simpa only [show ∀ a, (cirK D T b).π a 0 = a from fun _ => rfl, show ∀ p : Fin 10 × Fin 64, 64 * p.1.val + p.2.val < 8000 from fun p => by omega,
    decide_true, Bool.true_and] using this
/-- with an exact last check, its rounds doom the false claims and no others -/
theorem cirK_lane (D T b mu x v) : lane (fun c => BinaryFields.ev (.root P8) c) (cirK D T b) mu
    (fun s x v => v ≠ s * m2 D (pts Vx.y 13) (fun i d => (cirK D T b).lf i d + 1) x) x v ↔ v ≠ mu * m2 D (pts Vx.r 5) (cirK D T b).err x :=
  ⟨fun h e => lane_live _ (fun _ _ n => n rfl) (e ▸ h), fun n => lane_ok _ (RingIntegerLemmas.hit_K _ m8.1 m8.2) n fun _ _ _ => id⟩
end LinkRounds
namespace ManyMessageSet
open OneMessageSigner SignatureRows SignatureRows.ManyImage RoundingExtraction Finset Real
/-- For every centred matrix the layout loads with the rounded cosines. For any secret s on [-2, 2], the row with challenge 1 under the key
    t = (A s + b0) / 512 meets the relation and the ranges of rowSeal, and the all-zero bits give a live row that misses it. -/
theorem row_sat (A : Fin 6 → Fin 10 → I → Fq) (b0 : Fin 6 → I → Fq) (s : Fin 10 → I → Fin 5) : let C (k : ℕ) := _root_.round (1024 * cos (π * k / 256))
    ∃ (p : ManyImage.Par) (v : Ce → ℤ), (p.A = fun k j u => (A k j u).valMinAbs) ∧ (p.b0 = fun k u => (b0 k u).valMinAbs) ∧
    (∀ k, |C k - 1024 * cos (π * k / 256)| ≤ 1 / 2) ∧ (p.Del = 512 ∧ p.gam = 32736 ∧ p.T1 = 67800 ∧ p.B2 = 793865263698) ∧
    (∀ a m u, p.S a m u = C ((u.val + 64 * ((256 * a + m.val) / 128)) * (2 * (m.val % 128) + 1) % 512)) ∧
    R' p v ∧ (∀ k i, 0 ≤ v (.t k i) ∧ v (.t k i) < 2 ^ 14) ∧ (∀ k i, 0 ≤ v (.w k i) ∧ v (.w k i) < 2 ^ 8) ∧ v (.z 0) = 1 ∧
    (∀ (j : Fin 10) i, v (.x (j.castAdd 6) i) = s j i - 2) ∧ (img p).live 0 ∧ ¬ R' p ((img p).val (fun _ _ => false) 0) := by
  intro C
  have m : ∀ x : Fq, |x.valMinAbs| ≤ 4190208 := fun x => by have := x.natAbs_valMinAbs_le; rw [abs_le]; omega
  have hC : ∀ k, |C k - 1024 * cos (π * k / 256)| ≤ 1 / 2 := fun k => (abs_sub_comm ..).trans_le (abs_sub_round _)
  have c : ∀ k, |C k| ≤ 1024 := fun k => by
    have := abs_le.1 (hC k); have := abs_le.1 (abs_cos_le_one (π * k / 256))
    exact Int.lt_add_one_iff.1 (Int.cast_lt (R := ℝ).1 (by push_cast; rw [abs_lt]; constructor <;> linarith))
  obtain ⟨p, a, b, k, S, l, -⟩ := par_ok _ _ (fun k j u => m (A k j u)) (fun k u => m (b0 k u)) C c
  let y k i := (∑ j, nmul (p.A k j) (fun m => (s j m).val - 2) i + p.b0 k i) % 8380417
  have one : ∀ (f : I → ℤ) i, nmul f (fun u => if u = 0 then 1 else 0) i = f i ∧ nmul (fun u => if u = 0 then 1 else 0) f i = f i := fun f i =>
    ⟨by simp [nmul, sg, sub_eq_zero], (Fintype.sum_eq_single 0 fun _ e => by simp [e]).trans (by simp [sg])⟩
  refine ⟨p, fun | .x j i => Fin.addCases (m := 10) (n := 6) (fun j => (s j i).val - 2) (fun k => -(y k i % 512)) j | .t k i => y k i / 512
                 | .z u => if u = 0 then 1 else 0 | _ => 0, a, b, hC, k, S, ⟨fun j i => ?_, fun j i => ?_, ?_⟩, fun _ _ => by simp only [y]; omega, fun _ _ => by norm_num,
    rfl, fun _ _ => Fin.addCases_left .., (l 0).2 (by omega), fun h => ?_⟩
  · simp only [ring, one, Fin.addCases_left, Fin.addCases_right, k.1, y]; omega
  · simpa [form, S, k.2.2.1] using (c _).trans (by norm_num)
  · rw [k.2.2.2]
    refine (sum_le_card_nsmul univ _ _ fun j _ => sum_le_card_nsmul univ _ (512 ^ 2) fun i _ => ?_).trans (by simp)
    refine Fin.addCases (m := 10) (n := 6) (fun j => ?_) (fun j => ?_) j <;> simp only [Fin.addCases_left, Fin.addCases_right] <;> exact sq_le_sq' (by omega) (by omega)
  · have e : ∀ c, (img p).val (fun _ _ => false) 0 c = -off c := fun c => by
      rw [Img.val, Finset.sum_eq_zero fun _ _ => by simp [bit], zero_sub]; rfl
    have := h.norm
    rw [k.2.2.2] at this
    refine absurd ((card_nsmul_le_sum univ _ _ fun j _ => card_nsmul_le_sum univ _ (2 ^ 32) fun i _ => ?_).trans this) (by simp)
    simp only [e, off]; split <;> norm_num
end ManyMessageSet
namespace SignatureRows.OneImage
open OneMessageSigner RoundingExtraction
/-- the one-message layout for any matrix with entries on [-2474644, 2474644] -/
def parBox (A : Fin 8 → Fin 7 → N → Fin 4949289) : Par := par (fun k j i => A k j i - 2474644) (fits_le _ fun _ _ _ => by rw [abs_le]; omega)
/-- under the matrix whose entries are the polynomial 1, the all-zero bits give a bad live row, and an exact last check meets the other hypothesis of lane_one_words -/
theorem words_sat : let p := parBox fun _ _ i => if i = 0 then 2474645 else 2474644; let b := fun _ _ => false
    (p.a = fun _ _ i => if i = 0 then 1 else 0) ∧ (∃ r y, (img p).live r ∧ ¬ 8380417 ∣ EE p b r y) ∧
    Next (img p) b (fld _ _) fun th cj rz rw v => v ≠ lane (img p) b (fun a => ((fld (img p).LN (img p).LW).lift a).eval₂ (fld (img p).LN (img p).LW).ι th) cj rz rw := by
  intro p b
  have a : p.a = fun _ _ i => if i = 0 then 1 else 0 := funext₃ fun _ _ i => by show (Fin.val (ite ..) : ℤ) - _ = _; split <;> rfl
  refine ⟨a, ⟨0, (0, 0), ((par_ok _ _).2.2.2 0).2 (by omega), ?_⟩, fun _ _ _ _ _ => id⟩
  have u : p.U = 392960 ∧ p.Z = 507783 := ⟨rfl, rfl⟩
  clear_value p
  simp only [EE, RingIntegerLemmas.Ez, Function.comp_def, b, val_false, off, a, u, nmul]
  simp [sg]
  rw [Fintype.sum_eq_single 0 fun _ e => by simp [e]]; simp
end SignatureRows.OneImage
section
open DecisionTreeGames Classical Function
variable {Sg : Sig} {Λ : Lay} {n : ℕ} {α : Type} {w : Sg.Wc}
/-- every path ends on the commitment w -/
def AdvD.Ends (w : Sg.Wc) : AdvD Sg Λ n → Prop
  | hash _ k => ∀ c, (k c).Ends w | orc _ k => ∀ c, (k c).Ends w | trial _ _ _ _ k => ∀ c, (k c).Ends w | opn _ k => ∀ c, (k c).Ends w
  | fin _ _ u _ => u = w
def Adv.Ends (w : Sg.Wc) : Adv Sg n → Prop
  | hash _ k => ∀ c, (k c).Ends w | trial _ _ _ k => ∀ c, (k c).Ends w | opn _ k => ∀ s l, (k s l).Ends w | fin _ _ u _ => u = w
/-- every output meets P -/
def Prog.All (P : α → Prop) : Prog Sg α → Prop
  | ask _ k => ∀ c, (k c).All P | coin k => ∀ y c, (k y c).All P | out _ a => P a | stop => True
theorem loop_ends {t} {φ : Front Sg Λ t} {y k} (h : ∀ a C, (k a C).Ends w) (m) :
    ∀ a (C : Cache Sg Λ n), (∀ b e, C b = some e → (e.1, e.2.1) = (φ.kl y, φ.mu y)) → (loopD y k m a C).Ends w := by
  induction m with
  | zero => exact fun _ _ _ => h ..
  | succ m ih =>
    intro a C v
    rw [loopD]; split
    · dsimp only; split; exacts [h .., ih _ _ v]
    · intro o; dsimp only; split; · exact h ..
      refine ih _ _ fun b e z => ?_
      by_cases r : b = (φ.key y, φ.nm y a.length)
      · subst r; rw [update_self] at z; cases z; rfl
      · rw [update_of_ne r] at z; exact v b e z
theorem unfold_ends {F sd} (A : AdvD Sg Λ n) : ∀ T D O us, A.Ends w → (unfold F sd A T D O us).Ends w := by
  induction A with
  | hash x k ih => exact fun _ _ _ _ h c => ih c _ _ _ _ (h c)
  | orc x k ih => exact fun _ _ _ _ h => ih _ _ _ _ _ (h _)
  | trial i l mu u k ih => exact fun _ _ _ _ h c => ih c _ _ _ _ (h c)
  | opn i k ih => exact fun _ _ _ _ h _ _ => ih _ _ _ _ _ (h _)
  | fin => exact fun _ _ _ _ h => h
theorem red_all {q} {μ : Fin n → Fin (q + 2)} {t s} {P : α → Prop} {e} (he : ∀ i mu v, (e i mu w v).All P) (A : Adv Sg n) :
    ∀ π u, A.Ends w → (red μ t s e A π u).All P := by
  have r : ∀ π x (k : Sg.Ct → Prog Sg α), (∀ c, (k c).All P) → (read π x k).All P := fun π x k h => by unfold read; split; exacts [h _, h]
  induction A with
  | hash x k ih => exact fun _ _ h => r _ _ _ fun c => ih c _ _ (h c)
  | trial i l mu k ih => intro π u h y c; dsimp only; split; exacts [ih _ _ _ (h _), r _ _ _ fun c => ih _ _ _ (h _)]
  | opn i k ih => intro π u h; rw [red]; split; exacts [trivial, ih _ _ _ _ (h _ _)]
  | fin i mu v x => rintro π u rfl; rw [red]; split; exacts [he .., trivial]
theorem ex_all {P : α → Prop} {f : Fin3 Sg α → ℝ} (h : ∀ u, P u.2.1 → f u = 0) (B : Prog Sg α) : ∀ τ, B.All P → B.ex f τ = 0 := by
  induction B with
  | ask x k ih => exact fun τ b => (congrArg _ (funext₂ fun c τ => ih c τ (b c))).trans (look_const 0)
  | coin k ih => exact fun τ b => (congrArg _ (funext fun c => (congrArg _ (funext fun y => ih y c τ (b y c))).trans (avg_const 0))).trans (avg_const 0)
  | out x a => exact fun τ b => (congrArg _ (funext₂ fun c _ => h (x, a, c) b)).trans (look_const 0)
  | stop => exact fun _ _ => rfl
theorem fork_all {P : α → Prop} {R} (h : ∀ u u' : Fin3 Sg α, P u'.2.1 → ¬ R u u') (B : Prog Sg α) : ∀ τ, B.All P → B.fork R τ 0 = 0 := by
  have z : ∀ (B : Prog Sg α) x τ, B.All P → snap R B x τ 0 = 0 := fun B x τ b => funext fun u => by
    unfold snap; split; exacts [ex_all (fun u' p => ind_neg fun c => h u u' p c.2) B τ b, rfl]
  induction B with
  | ask x k ih => intro τ b; rw [Prog.fork, z _ _ _ b]; exact (congrArg _ (funext₂ fun c τ => ih c τ (b c))).trans (look_const 0)
  | coin k ih => exact fun τ b => (congrArg _ (funext fun c => (congrArg _ (funext fun y => ih y c τ (b y c))).trans (avg_const 0))).trans (avg_const 0)
  | out x a => intro τ b; rw [Prog.fork, z _ _ _ b]; exact look_const 0
  | stop => exact fun _ _ => rfl
/-- if no answer gives w a challenge, an attacker that ends on w yields no kernel vector and no advantage on keys -/
theorem ends_zero (h : ∀ c, Sg.sib c w = none) {A : (Fin n → Sg.Y) → Adv Sg n} (a : ∀ t, (A t).Ends w) (q) :
    (∀ {ι} [Fintype ι] (e : _ → ι → ℝ) b ω t, (solver A q ω t).fork (Ker e b t) (fun _ => none) 0 = 0) ∧ ∀ k d, advKey (test A q k d) = 0 := by
  refine ⟨fun e b ω t => fork_all (P := (·.1 = w)) (fun u u' p ⟨_, _, _, c, _⟩ => by rw [p, h] at c; cases c) _ _
    (red_all (w := w) (by exact fun _ _ _ _ => rfl) _ _ _ (a _)), fun k d => ?_⟩
  have : ∀ (μ : Fin n → Fin (q + 2)) s t, hyb A μ s t = 0 := fun μ s t => (val_ex ..).trans (ex_all (P := (·.2.1 = w))
    (fun u p => ind_neg fun ⟨_, c, _⟩ => by rw [p, h] at c; cases c) _ _ (red_all (w := w) (by exact fun _ _ _ => rfl) _ _ _ (a _)))
  have : test A q k d = fun _ => 0 := funext fun _ => by simp only [test, this, avg_const]
  simp only [advKey, this, avg_const, sub_self]
theorem srch_zero {t : Fin n → Sg.Y} {φ : Front Sg Λ t} {v} {y : φ.Rq} (m) : ∀ a τ, srch v y (fun _ _ => 0) m a τ = 0 := by
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih => intro a τ; simp only [srch, ih, ite_self, look_const]
end
namespace ManyMessageSet
open DecisionTreeGames FreeLink Classical
/-- the integer tables with the 192-bit coin as last test -/
noncomputable def factsCoin (a : MatPar) : TabFacts (tabB _ (fun k j i => (a.1 k j i).val) (fun k i => (a.2 k i).val) (testOk_coin (NegacyclicNorm.std 256))) Tables.β1 :=
  factsB ..
abbrev Wd := Fin (2 ^ 256)
noncomputable abbrev sgn (a : MatPar) : Impl (parSet a) fun _ : Shift => Tables.pub (NegacyclicNorm.std 256) := signerB _ _ _ (testOk_coin (NegacyclicNorm.std 256)) (Wd × Wd)
noncomputable instance (a) : Fintype (sgn a).Mu := (inferInstance : Fintype (Wd × Wd))
instance (a) : Nonempty (sgn a).Mu := (inferInstance : Nonempty (Wd × Wd))
def wd (k : ℕ) : Wd := .ofNat _ k
theorem wd_inj {a b} (x : a < 2 ^ 256) (y : b < 2 ^ 256) (e : wd a = wd b) : a = b := by
  simpa only [wd, Fin.val_ofNat, Nat.mod_eq_of_lt x, Nat.mod_eq_of_lt y] using congrArg Fin.val e
/-- 32-byte words and 64-byte strings for two keys, with the shift ρ and toy hashes; the hash on words reads the tag only -/
noncomputable def env (ρ : Shift) (a : MatPar) : HashEnv Wd (sgn a).sig 2 where
  o := ⟨fun t _ => wd (t + 1), fun k => wd k.toNat, (· < ·)⟩
  z0 := (0, 0)
  enc h := (Finset.univ : Finset (Fin 6 × I)).toList.map fun q => wd (h q.1 q.2)
  kd _ n v := wd (v 0 0 + 2 ^ 14 * n)
  mu k _ _ f := (k, f); sr θ _ k _ f _ := (θ.1 + k.1, f); slt k _ := k; sa s a := (s.1, s.2 + wd a); co k _ s := (k.1, s.2); rh k m := (k.1, m.2)
  r _ _ _ := Sum.elim (fun j => el _ (rOf ρ j)) 0
  rnd _ y k i := Fin.ofNat _ ((rep _ ((y + (parSet a).b0) k) i + 256) % 8380417 / 512)
  K0 i := (wd i, 0); kap0 _ := (0, 0); uw _ := 0; kl _ _ _ := ρ
  stop _ _ o := match o.1 with | .ok .. => true | _ => false
  lc := 512
def cls : Cls Wd := ⟨0, 2, 2, 2, 1, false, none'⟩
noncomputable abbrev front (ρ a) := frontJ (env ρ a) cls Wd rfl Wd fun p => p.1 + p.2
/-- a request to key 0 passes the device's checks, and with key 1 opened an output whose rows all carry w leaves the run without a collision -/
theorem front_ok (ρ a x w) : ∃ y o, (front ρ a x).key y = 0 ∧ (front ρ a x).go y ∧ (∀ h op, ((front ρ a x).pick h op o).2.2.1 = w) ∧ ∀ ch, ¬ (front ρ a x).Col [y] [1] o ch := by
  let E := (env ρ a).at x
  let au := E.o.H TermJoins.au []
  let c : Open Wd := ⟨0, hs E (alC E cls 0 0 1), 0, [hs E (owC au 0)], [0]⟩
  let p (kd) : RowPress E := ⟨⟨0, 0, ⟨0, [c.word E]⟩, 0, 1, [c], true, 0, au, kd, 0, (0, 0), 0⟩, 0, false, []⟩
  refine ⟨(p (E.kd 0 0 ((p 0).vk E)), 0), ([], ⟨0, []⟩, fun _ => ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, c, c, 0, 0, 0, 0, false,
    fun _ => ⟨(0, 0), E.top 0, 0, 0, []⟩, fun _ => E.rnd 0 0⟩, fun _ => E.rnd 0 0, 0, fun _ => (w, 0)⟩), rfl, ?_, fun _ _ => rfl, fun ch h => h ?_⟩
  · simp [front, frontJ, frontChosen, RowPress.called, RowPress.logged, okEither, p, c, au, Open.on, side, RowPress.vk]
    exact ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl⟩
  · have nk : ∀ c n v k c' n' f s a, NK (E := E) [.kd c n v, .mu k c' n' f, .sa s a] := fun _ _ _ _ _ _ _ _ _ => by simp [NK, KC.Same]
    have nc : ∀ (D : List (Call Wd)) T, D.map (·.1) = T → T.Nodup ∧ (∀ t ∈ T, t + 1 < 2 ^ 256) → NC E.o.H (z E) D := by
      rintro D _ rfl ⟨n, l⟩
      exact ⟨fun a x b y e => inj_on_of_nodup_map n x y (Nat.succ_injective (wd_inj (l _ (mem_map_of_mem x)) (l _ (mem_map_of_mem y)) e)),
        fun a x e => Nat.succ_ne_zero _ (wd_inj (b := 0) (l _ (mem_map_of_mem x)) (by positivity) e)⟩
    refine ⟨fun _ _ => ⟨⟨rfl, rfl⟩, fun a b x y => wd_inj x y, fun h h' e => funext₂ fun k i => Fin.ext ?_, by decide, ⟨Nat.zero_le _, nofun⟩,
      (nc ((p 0).calls E cls ++ [keyC E cls 0]) [DomainTagNumber.DS, TermJoins.au, oxT, DomainTagNumber.rk, DomainTagNumber.A, DomainTagNumber.al,
        DomainTagNumber.ow, TermJoins.ak] rfl (by decide)).mono ?_, nk _ _ _ _ _ _ _ _ _, nofun⟩, nk _ _ _ _ _ _ _ _ _, nofun⟩
    · exact wd_inj ((Fin.isLt _).trans (by norm_num)) ((Fin.isLt _).trans (by norm_num)) (map_inj_left.1 e (k, i) (by simp))
    · refine append_subset.2 ⟨append_subset.2 ⟨subset_append_left .., fun _ m => ?_⟩, nil_subset _⟩
      obtain ⟨i, s, rfl⟩ := mem_map.1 m
      have : i ∉ [(1 : Fin 2)] := (of_decide_eq_true (mem_filter.1 s).2).1
      obtain rfl : i = (0 : Fin 2) := Fin.ext (by have := mt (fun e => mem_singleton.2 (Fin.ext e)) this; omega)
      exact mem_append_right _ (.head _)
/-- auth_many_signer on these data, for an attacker that queries each oracle, makes a request that passes, opens the other key and outputs no group:
    its lattice and collision terms are zero, and the bound is below 2^-230 -/
theorem auth_sat (ρ) : ∃ A : Fam (fun a => (sgn a).sig) (fun _ => lay ..) fun a => front ρ a,
    (∀ a x, ∃ p u y o, A a x = .hash p (fun _ => .orc u fun _ => .press y fun _ => .opn 1 fun _ => .fin o) ∧ (front ρ a x).go y) ∧ (∀ a x, (A a x).Le 2 1 1 []) ∧
    advSIS 512 A 1 (fun a => (sgn a).emb) (1.458 * 1595771) = 0 ∧ (∀ k d, advLWE 512 A 1 k d = 0) ∧ mean 512 A false = 0 ∧
    let w : ℕ := 2 ^ 256; let n : ℕ := 2; let q : ℕ := 1; let R : ℕ := 512 * 1; let Q : ℕ := 2 + 1; let M : ℕ := Q + R + 2; let ee := Real.exp 1
    let b := mean 512 A false + ((Q + n) * n / w + 2 * (n + 3 * R) * (Q + n + 3 * R) / w ^ 2) +
      (1 + 1 / 2 ^ 62) * (ee * (q + 2) * (17 * M / w + √(17 * M * 0) + 2 * R * (Q + R + 1) * (1 / 2 ^ 167) ^ 32) + 2 * ee * n * 0)
    mean 512 A true ≤ b ∧ b ≤ 1 / 2 ^ 230 := by
  have : ∀ a, ∃ w, ∀ c, (sgn a).sig.sib c w = none := fun a => by
    obtain ⟨_, v, -⟩ := NegacyclicNorm.places (NegacyclicNorm.std 256)
    obtain ⟨m, l⟩ := exists_nat_gt (parSet a).T0
    exact ⟨(fun _ _ => 0, m), fun c => dif_neg fun h => l.not_ge (by simpa using (sgn a).spec _ h.1 (v 0))⟩
  choose w hw using this
  choose y o k g e c using fun a x => front_ok ρ a x (w a)
  let A : Fam (fun a => (sgn a).sig) (fun _ => lay ..) fun a => front ρ a := fun a x =>
    .hash ((0, 0), fun _ _ => 0) fun _ => .orc (.inl 0) fun _ => .press (y a x) fun _ => .opn 1 fun _ => .fin (o a x)
  have l : ∀ a x, (A a x).Le 2 1 1 [] := fun a x => (AdvW.le_all _ _ (y a x) 1 (by rw [k]; decide) (o a x)).1
  have z := fun a ω => ends_zero (hw a) (A := toT' 512 A a ω)
    (fun _ => unfold_ends _ _ _ _ _ fun _ _ => loop_ends (by exact fun _ _ _ _ => e ..) _ _ _ nofun) 1
  have si : advSIS 512 A 1 (fun a => (sgn a).emb) (1.458 * 1595771) = 0 := by simp only [advSIS, (z _ _).1, avg_const]
  have ky : ∀ k d, advLWE 512 A 1 k d = 0 := fun k d => by simp only [advLWE, (z _ _).2, avg_const, abs_zero]
  have cl : mean 512 A false = 0 := by
    simp only [mean, gameW, A, realW, Bool.false_eq_true, if_false, ind_neg (c _ _ _), avg_const, srch_zero, look_const]
  have s : ∀ m, Fintype.card (Fin m × Fin m) = m ^ 2 := fun m => by simp [pow_two]
  refine ⟨A, fun a x => ⟨_, _, _, _, rfl, g a x⟩, l, si, ky, cl, auth_many_signer (Sd := Wd) (Mu := Wd × Wd) (Nu := Wd) cls (testOk_coin _) (env ρ) rfl
    (fun p => p.1 + p.2) A (w := 2 ^ 256) l (by norm_num) (Ee_ok 1).1 rfl (Fintype.card_fin _) (s _) si.le fun k d => (ky k d).le, ?_⟩
  have : ((1 : ℝ) / 2 ^ 167) ^ 32 ≤ (1 / 2 ^ 167) ^ 2 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num)
  have e3 := Real.exp_one_lt_three.le
  rw [cl, mul_zero, mul_zero, Real.sqrt_zero]
  generalize ((1 : ℝ) / 2 ^ 167) ^ 32 = μ, (by positivity : 0 ≤ ((1 : ℝ) / 2 ^ 167) ^ 32) = μ0 at this ⊢
  have := mul_le_mul e3 this μ0 (by norm_num)
  norm_num at this ⊢
  linarith
end ManyMessageSet
namespace ManyMessageSet
open NegacyclicNorm DecisionTreeGames Finset
/-- the integer tables with the coin test, for any matrix and offset -/
noncomputable def tabCoin (a : MatPar) : Tab (parSet a) fun _ : Unit => Tables.pub (std 256) := tabB _ _ _ (testOk_coin _)
/-- the tests pass on the shift with all coefficients 108 when every coefficient of t + A r is 145 -/
theorem okOf_145 {K : Type} [CommRing K] [Algebra ℝ K] (N : Neg 256 K) (A b0 y) (s : ∀ k i, sh N A b0 (fun _ _ => ⟨300, by norm_num⟩) y k i = 145) :
    okOf N A b0 (fun _ _ => ⟨300, by norm_num⟩) y := by
  have e : ∀ j i, rOf (fun _ _ => ⟨300, by norm_num⟩) j i = 108 := fun _ _ => by norm_num [rOf]
  have c : Fintype.card I = 256 := Fintype.card_fin 256
  refine ⟨fun k i => ?_, ?_, ?_⟩
  · rw [t1Of, s]; norm_num
  · rw [sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [e], sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, c, mem_Icc]
    norm_num
  · rw [sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [eOf, s], sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, c, mem_Icc]
    norm_num
/-- and when every coefficient is q - 145, where the rounding wraps to t1 = 0 -/
theorem okOf_wrap {K : Type} [CommRing K] [Algebra ℝ K] (N : Neg 256 K) (A b0 y) (s : ∀ k i, sh N A b0 (fun _ _ => ⟨300, by norm_num⟩) y k i = 8380417 - 145) :
    okOf N A b0 (fun _ _ => ⟨300, by norm_num⟩) y ∧ ∀ k i, t1Of N A b0 (fun _ _ => ⟨300, by norm_num⟩) y k i = 0 := by
  have e : ∀ j i, rOf (fun _ _ => ⟨300, by norm_num⟩) j i = 108 := fun _ _ => by norm_num [rOf]
  have c : Fintype.card I = 256 := Fintype.card_fin 256
  refine ⟨⟨fun k i => ?_, ?_, ?_⟩, fun k i => ?_⟩
  · rw [t1Of, s]; norm_num
  · rw [sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [e], sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, c, mem_Icc]
    norm_num
  · rw [sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [eOf, s], sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, c, mem_Icc]
    norm_num
  · rw [t1Of, s]; norm_num
/-- for every matrix, secret and shift, some offset makes every coefficient of t + A r equal to v -/
theorem sh_const (A : Fin 6 → Fin 10 → I → Fin 8380417) (x r) {v : ℤ} (h : 0 ≤ v ∧ v < 8380417) : ∃ b, ∀ k i,
    sh (std 256) (fun k j i => (A k j i).val) (fun k i => ((b k i : Fin 8380417).val : ℤ)) r ((parSet (A, b)).f x) k i = v := by
  let f := (fPar (std 256) (fun k j i => (A k j i).val) 0).f
  choose b hb using fun k => mk_onto (std 256) ((mk _ fun _ => v) - f x k - f (Sum.elim (fun j => el _ (rOf r j)) 0) k)
  refine ⟨b, fun k i => ?_⟩
  have e : f x k + mk _ (fun i => (b k i).val) + f (Sum.elim (fun j => el _ (rOf r j)) 0) k = mk _ fun _ => v := by rw [hb]; ring
  refine (congrArg (fun y => ((rep (std 256) y i : ℕ) : ℤ)) e).trans ?_
  simp only [rep_mk, ZMod.val_intCast]; exact Int.emod_eq_of_lt h.1 h.2
/-- for every matrix and every secret, some offset lets a shift pass the tests -/
theorem okOf_key (A : Fin 6 → Fin 10 → I → Fin 8380417) (x) : ∃ b r, okOf (std 256) (fun k j i => (A k j i).val) (fun k i => ((b k i : Fin 8380417).val : ℤ)) r
    ((parSet (A, b)).f x) :=
  have ⟨b, h⟩ := sh_const A x _ (v := 145) (by norm_num)
  ⟨b, _, okOf_145 _ _ _ _ h⟩
/-- and some offset lets a shift pass with every coefficient of t + A r in [q - 256, q) -/
theorem okOf_key_wrap (A : Fin 6 → Fin 10 → I → Fin 8380417) (x) : ∃ b r,
    okOf (std 256) (fun k j i => (A k j i).val) (fun k i => ((b k i : Fin 8380417).val : ℤ)) r ((parSet (A, b)).f x) ∧
    ∀ k i, 8380417 - 256 ≤ sh (std 256) (fun k j i => (A k j i).val) (fun k i => ((b k i : Fin 8380417).val : ℤ)) r ((parSet (A, b)).f x) k i :=
  have ⟨b, h⟩ := sh_const A x _ (v := 8380417 - 145) (by norm_num)
  ⟨b, _, (okOf_wrap _ _ _ _ h).1, fun k i => (h k i).symm ▸ by norm_num⟩
/-- the tables meet the hypotheses that auth_many_tables puts on them; for every matrix and key of the signer built on them, some offset lets a shift pass -/
theorem tabCoin_ok : ∃ hR : ∀ a, (tabCoin a).Rlo ≤ √59694655 ∧ √66370634 ≤ (tabCoin a).Rhi, Nonempty (∀ a, TabFacts (tabCoin a) Tables.β1) ∧
    (∀ v : OneMessageSigner.Fq, Pr (fun b => (Tables.β1 b : OneMessageSigner.Fq) = v) ≤ 1 / 2 ^ 14) ∧
    ∀ A k, ∃ b r, let T := tabAt (tabCoin (A, b)) (hR _) Unit Unit; T.ok r ((parSet (A, b)).f (T.sk k)) :=
  ⟨fun _ => ⟨le_rfl, le_rfl⟩, ⟨fun _ => factsB _ _ _ _⟩, β1_point, fun A k => okOf_key A (skOf _ k)⟩
end ManyMessageSet
end EitherOrderSigning
#print axioms EitherOrderSigning.Toy.job_ok
#print axioms EitherOrderSigning.Toy.world_ok
#print axioms EitherOrderSigning.FreeLink.worldF_ok
#print axioms EitherOrderSigning.ManyMessageSet.par_ok
#print axioms EitherOrderSigning.ManyMessageSet.tabCoin_ok
#print axioms EitherOrderSigning.ManyMessageSet.okOf_key_wrap
#print axioms EitherOrderSigning.SignatureRows.OneImage.par_ok
#print axioms EitherOrderSigning.SignatureRows.OneImage.fits_le
#print axioms EitherOrderSigning.SignatureRows.OneImage.par_sharp
#print axioms EitherOrderSigning.SignatureRows.OneImage.par_bad
#print axioms EitherOrderSigning.RingIntegerLemmas.stages_sat
#print axioms EitherOrderSigning.RingIntegerLemmas.stagesCap_sat
#print axioms EitherOrderSigning.LinkRounds.cirK_row
#print axioms EitherOrderSigning.LinkRounds.cirK_lane
#print axioms EitherOrderSigning.ManyMessageSet.row_sat
#print axioms EitherOrderSigning.SignatureRows.OneImage.words_sat
#print axioms EitherOrderSigning.ManyMessageSet.factsCoin
#print axioms EitherOrderSigning.ManyMessageSet.front_ok
#print axioms EitherOrderSigning.ManyMessageSet.auth_sat
