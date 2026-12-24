import MoulinHelped.Adaptive.Static.Proof.Fast.TidyPieces
import MoulinHelped.Adaptive.Witness.Rounds
import MoulinHelped.Adaptive.Witness.Tie.Game
import MoulinHelped.Witness.NonzeroKeyFast.All
/-! # The sums of four rounds on honest points, under pads that cancel -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Fast.Witness
open Common Moulin Moulin.Engine Classical Finset Function Shared.Games Moulin.Proof MoulinHelped.MacField
open Shared.Gauss (Chal)
variable {G : Setup} {t : Task G} {p : ReadyBatch} {c : ℕ → OutputShares} {o : Party G → OutputShares}
/-- The last sum, read as integers, is the sum of the signers' shares of z read as integers. -/
theorem Honest.shut_lift (H : Honest t p c o) (ch : ℕ → Option Chal) (live : List ℕ) (hl : ∀ τ ∈ live, τ < t.attempts) (x y : Vals) (h : Party G) {τ : ℕ}
    (hτ : τ ∈ live) (hy : (MacField.element y (live.idxOf τ)).1 = -(MacField.wide (macOf t τ fun _ => c 0 .macKeys)).1) (k : Fin (5 * 256)) :
    ((replied t p o h fun i K => ((sentShut t i ch live x y).body K).sum) (1280 * live.idxOf τ + k)).1.val =
      ∑ i ∈ t.signers, ((weightIn t.signers i).2 * msq ((ch τ).getD 0) τ (o i) k).val := by
  set cc := (ch τ).getD 0
  have hk : (k : ℕ) < 1280 := k.2
  have one (i : Party G) (K : OutputShares) : (((sentShut t i ch live x y).body K).sum (1280 * live.idxOf τ + k)).1 =
      (lifted cc τ K k).1 + (shutter t live y K τ k).1 := by
    rw [sentShut_sum, Pi.add_apply, Prod.fst_add, rows_one (1280, 0) _ (idx_one hτ) hk, rows_one (1280, 0) _ (idx_one hτ) hk]
  have hsh : shutter t live y (total t p o) τ = ∑ i ∈ t.signers, shutter t live y (additiveShares t i (keeperKeep t p o i)) τ +
      shutter t live y (hubKeep t p o) τ := by
    let M : OutputShares →ₗ[Twin] Vals := IsLinearMap.mk' _ (lin_shutter t live y τ)
    show M (∑ i ∈ t.signers, _ + _) = ∑ i ∈ t.signers, M _ + M _
    rw [map_add, map_sum]
  have hz : (shutter t live y (total t p o) τ k).1 = 0 := by
    rw [shutter_congr t live y τ H.veiled]
    have e := congrArg (fun v : Vals => (v k).1) (fieldShut_veil t p (c 0) (c 0 .macKeys) (hl τ hτ) ch live y)
    simp only [MoulinMajority.cut, if_pos hk] at e
    rw [fieldShut_eq, lifted_zero _ τ ⟨rfl, rfl⟩, zero_add] at e
    rw [e]
    refine guarded_fst τ _ ?_ k
    rw [Prod.fst_add, hy, add_neg_cancel]
  have hhub : (lifted cc τ (hubKeep t p o) k).1 = 0 := by
    rw [lifted_zero _ τ ⟨if_neg nofun, if_neg nofun⟩]; rfl
  have hkeep (i : Party G) : msq cc τ (additiveShares t i (keeperKeep t p o i)) k = (weightIn t.signers i).2 * msq cc τ (o i) k := by
    rw [← (half_msq cc τ k).2]
    simp only [msq, additiveShares, keeperKeep, if_neg (show Output.nonce τ ≠ .part from nofun), if_neg (show Output.key ≠ .part from nofun),
      update_of_ne (show Output.nonce τ ≠ .part from nofun), update_of_ne (show Output.key ≠ .part from nofun), Pi.smul_apply]
  have hsum : (((replied t p o h fun i K => ((sentShut t i ch live x y).body K).sum) (1280 * live.idxOf τ + k)).1) =
      ∑ i ∈ t.signers, (((weightIn t.signers i).2 * msq cc τ (o i) k).val : Fp) := by
    have hsh' : ∑ i ∈ t.signers, (shutter t live y (additiveShares t i (keeperKeep t p o i)) τ k).1 +
        (shutter t live y (hubKeep t p o) τ k).1 = 0 := by
      rw [← hz, hsh, Pi.add_apply, Finset.sum_apply, Prod.fst_add, Prod.fst_sum]
    simp only [replied, Pi.add_apply, Finset.sum_apply, Prod.fst_add, Prod.fst_sum, one, sum_add_distrib, hhub, zero_add]
    rw [add_assoc, hsh', add_zero]
    exact sum_congr rfl fun i _ => by rw [lifted_at, hkeep]
  have hbound : ∑ i ∈ t.signers, ((weightIn t.signers i).2 * msq cc τ (o i) k).val < Moulin.P := by
    have h1 := sum_le_card_nsmul t.signers (fun i => ((weightIn t.signers i).2 * msq cc τ (o i) k).val) q
      fun i _ => (ZMod.val_lt _).le
    have h2 := Task.keepers_le H.ok H.task
    simp only [smul_eq_mul] at h1
    calc _ ≤ #t.signers * q := h1
      _ ≤ 128 * q := Nat.mul_le_mul_right _ h2
      _ < _ := by norm_num [q, Moulin.P]
  rw [hsum, ← Nat.cast_sum, ZMod.val_natCast, Nat.mod_eq_of_lt hbound]
variable (t p o) in
/-- The sum of a round whose messages carry the pads e. -/
def padSum (h : Party G) (f : Party G → Outgoing G OutputShares) (e : Party G → Vals) : Vals :=
  ∑ i ∈ t.signers, (f i).shown (bodyAt t p o f i + e i) + ((f h).body (hubKeep t p o)).sum
theorem padSum_all {h : Party G} {e : Party G → Vals} (he : ∑ i ∈ t.signers, e i = 0) (l n x st holds) :
    padSum t p o h (fun _ => briefSent l n x st (fun _ => False) holds) e = trueSum t p o h fun _ => briefSent l n x st (fun _ => False) holds := by
  refine congrArg (· + _) (funext fun k => ?_)
  have a := congrFun he k
  have a₁ := congrArg Prod.fst a
  have a₂ := congrArg Prod.snd a
  simp only [Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero] at a₁ a₂
  refine Prod.ext ?_ ?_ <;> simp only [Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, briefSent, MoulinMajority.cut, if_false, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;>
    split_ifs <;> simp only [sum_add_distrib, a₁, a₂, add_zero]
theorem padded_sums (H : Honest t p c o) (h0 : 0 < t.attempts) (h : Party G) {ch : ℕ → Option Chal} (hl : [0].filter (ch · ≠ none) = [0]) {e : ℕ → Party G → Vals}
    (he : ∀ k < 3, ∑ i ∈ t.signers, e k i = 0) {W X Y : Vals} (eW : W = padSum t p o h (fun _ => sentW p.A [0] (p.on [0])) (e 0))
    (eX : X = padSum t p o h (fun _ => sentGv t p.maskedKey ch [0] [0] W) (e 1)) (eY : Y = padSum t p o h (fun i => sentAcc t i ch [0] X) (e 2)) :
    (∀ k < 1536, (W k).2 = imaged p.A 0 (c 0) k) ∧ (X 0).1 = testShare t p.maskedKey ((ch 0).getD 0) 0 (c 0) ∧
    (∀ j ∈ t.signers, ∀ k, ownAt t j [0] k → (Y k).2 + ((bodyAt t p o (fun i => sentAcc t i ch [0] X) j + e 2 j) k).2 = 0) ∧
    (∑ j ∈ range 120 with Admitted t.row (X 0).1 j, (c 0 (.noise 0) (1 + j)).1 = 1 → ∀ k : Fin (5 * 256),
      let z := ((replied t p o h fun i K => ((sentShut t i ch [0] X Y).body K).sum) k).1.val
      (z : Fq) = msq ((ch 0).getD 0) 0 (c 0) k ∧ z = ∑ i ∈ t.signers, ((weightIn t.signers i).2 * msq ((ch 0).getD 0) 0 (o i) k).val) := by
  rw [sentW, padSum_all (he 0 (by omega))] at eW
  rw [sentGv, padSum_all (he 1 (by omega))] at eX
  obtain ⟨h1, h2, h3, -⟩ := true_sums t p o h H.ok H.task H.batch h0 H.fit H.pad hl eW eX rfl
  have a (k) := congrFun (he 2 (by omega)) k
  have m := List.mem_singleton_self 0
  refine ⟨h1, h2, fun j hj k hk => Eq.trans ?_ (h3 j hj k hk), fun acc k => ?_⟩
  · have a₂ := congrArg Prod.snd (a k)
    have cutOwn (i) (hi : i ∈ t.signers) (v : Vals) : ((sentAcc t i ch [0] X).shown v k).2 = if i = j then 0 else (v k).2 :=
      (if_pos hk.1).trans (if_congr ⟨fun u => (List.idxOf_inj ((mem_sort _).2 hi)).1 (u.2.symm.trans hk.2), fun u => u ▸ hk⟩ rfl rfl)
    rw [eY]
    simp only [padSum, trueSum, Pi.add_apply, Finset.sum_apply, Prod.snd_add, Prod.snd_sum, Pi.zero_apply, Prod.snd_zero] at a₂ ⊢
    rw [sum_congr rfl fun i hi => cutOwn i hi _, sum_congr rfl fun i hi => cutOwn i hi _]
    rw [← add_sum_erase _ _ hj] at a₂
    rw [← add_sum_erase _ _ hj, ← add_sum_erase _ _ hj, if_pos rfl, if_pos rfl, sum_congr rfl fun i hi => if_neg (mem_erase.1 hi).1,
      sum_congr rfl fun i hi => if_neg (mem_erase.1 hi).1]
    simp only [Pi.add_apply, Prod.snd_add, sum_add_distrib]
    linear_combination a₂
  · have ey : (MacField.element Y ([0].idxOf 0)).1 =
        (MacField.element (replied t p o h fun i K => ((sentAcc t i ch [0] X).body K).sum) ([0].idxOf 0)).1 := by
      refine congrArg ofCoords (funext fun b => ?_)
      show (Y (4 * 0 + b)).1 = (replied t p o h (fun i K => ((sentAcc t i ch [0] X).body K).sum) (4 * 0 + b)).1
      have a₁ := congrArg Prod.fst (a (4 * 0 + b))
      rw [eY]
      simp only [padSum, replied, Pi.add_apply, Finset.sum_apply, Prod.fst_add, Prod.fst_sum, Pi.zero_apply, Prod.fst_zero] at a₁ ⊢
      refine congrArg (· + _) (Eq.trans (sum_congr rfl fun i _ => if_pos (show 4 * 0 + b.val < 4 * 1 by omega)) ?_)
      simp only [Pi.add_apply, Prod.fst_add, sum_add_distrib, a₁, add_zero, bodyAt]
    have hy : (replied t p o h fun i K => ((sentAcc t i ch [0] X).body K).sum) = ((sentAcc t h ch [0] X).body (total t p o)).sum :=
      replied_lin t p o h (lin_sentAcc t h ch [0] X)
    have l : ∀ τ ∈ [0], τ < t.attempts := fun τ u => List.mem_singleton.1 u ▸ h0
    have hY := ey.trans (hy ▸ H.acc_fst ch [0] l X h m h2 acc)
    have u := H.shut_val ch [0] l X Y h m hY k
    have v := H.shut_lift ch [0] l X Y h m hY k
    rw [show 1280 * [0].idxOf 0 + k.val = k by simp] at u v
    exact ⟨u, v⟩
end MoulinHelped.Fast.Witness
namespace MoulinHelped.Adaptive.Witness.Sums
open Classical Finset Function Shared.Games Moulin.Proof Common
open Shared.Gauss (Chal)
open MoulinHelped.Fast.Witness (msq padSum bodyAt replied hubKeep keeperKeep)
variable {G : Setup} {C : Finset (Party G)} (t : MoulinHelped.Task (G.static C))

theorem up_sentW (p : MoulinHelped.ReadyBatch) (ts) : (sentW p.A ts (p.up.on ts) : Outgoing G _) = (MoulinHelped.sentW (G := G.static C) p.A ts (p.on ts)).up downShares := rfl
theorem up_sentGv (d ch ts live w) : sentGv t.up d ch ts live w = (MoulinHelped.sentGv t d ch ts live w).up downShares := by
  simp only [sentGv, briefSent, fieldGv, up_testShare, up_macOf, up_depositOf]; rfl
theorem up_sentAcc (i ch live x) : sentAcc t.up i ch live x = (MoulinHelped.sentAcc t i ch live x).up downShares := by
  have a : ownAt t.up i live = MoulinHelped.ownAt t i live := by funext k; simp only [ownAt, up_signers]; rfl
  have b : fieldAcc t.up ch live x = fun o => MoulinHelped.fieldAcc t ch live x (downShares o) := by
    funext o τ; simp only [fieldAcc, up_testGap, up_macOf, up_macTimes, up_depositOf]; rfl
  rw [sentAcc, a, b, up_signers]; rfl
theorem up_sentShut (i ch live x y) : sentShut t.up i ch live x y = (MoulinHelped.sentShut t i ch live x y).up downShares := by
  simp only [sentShut, briefSent, fieldShut, ownAt, up_signers, up_macTimes, up_depositOf]; rfl
/-- The sum of a round with the steps f and the pads e, where the coordinator forms its term as party j would. -/
def total (t : Task G) (o : Party G → OutputShares) (j : Party G) (f : Party G → Outgoing G OutputShares) (e : Party G → Vals) : Vals :=
  ∑ i ∈ t.signers, (f i).shown (term t i (f i) (o i) + e i) + coordinatorTerm t o (f j)
variable {t} {p : MoulinHelped.ReadyBatch} {o : Party G → MoulinHelped.OutputShares} (part : ∀ j, o j .part = MoulinHelped.depositShare t j p (o j))
include part
theorem term_up (f : Party G → MoulinHelped.Outgoing (G.static C) MoulinHelped.OutputShares) (i) :
    term t.up i ((f i).up downShares) (upShares (o i)) = bodyAt t p o f i := by
  rw [term, up_additiveShares, bodyAt, keeperKeep, ← part, update_eq_self]
  simp only [MoulinHelped.Outgoing.up, shares_down_up]; rfl
theorem coordinator_up (f : MoulinHelped.Outgoing (G.static C) MoulinHelped.OutputShares) :
    coordinatorTerm t.up (fun i => upShares (o i)) (f.up downShares) = (f.body (hubKeep t p o)).sum := by
  refine congrArg (fun K => (f.body K).sum) (funext fun x => ?_)
  simp only [downShares, hubKeep, up_holders, up_signers, ← part]
  exact ite_congr (propext (by cases x <;> simp [MoulinHelped.Output.up])) (fun _ => rfl) fun _ => rfl
theorem total_up (j) (f : Party G → MoulinHelped.Outgoing (G.static C) MoulinHelped.OutputShares) (e) :
    total t.up (fun i => upShares (o i)) j (fun i => (f i).up downShares) e = padSum t p o j f e := by
  simp only [total, padSum, term_up part, coordinator_up part, up_signers]; rfl
/-- On honest points and under pads that cancel, the replies give w, the test value, verdicts that pass and the response. -/
theorem replies (c : ℕ → MoulinHelped.OutputShares) (hG : (G.static C).Ok) (ht : t.Ok) (hb : ∃ S key K, t = .batch S key K ∧ K.slots = 0) (h0 : 0 < t.attempts)
    (fit : ∀ j x, x ≠ .pad → x ≠ .part → o j x = curve t.f c (G.point j) x) (pad : ∑ j ∈ t.holders, o j .pad = 0)
    {e : ℕ → Party G → Vals} (he : ∀ k < 3, ∑ i ∈ t.up.signers, e k i = 0) (j : Party G) :
    let o' (i : Party G) := upShares (o i); let W := total t.up o' j (fun _ => sentW p.A [0] (p.up.on [0])) (e 0)
    (∀ k < 1536, (W k).2 = MoulinHelped.imaged p.A 0 (c 0) k) ∧ ∀ (ch : ℕ → Option Chal) cc, ch 0 = some cc →
      let X := total t.up o' j (fun _ => sentGv t.up p.maskedKey ch [0] [0] W) (e 1); let Y := total t.up o' j (sentAcc t.up · ch [0] X) (e 2)
      let Z := ∑ i ∈ t.up.signers, term t.up i (sentShut t.up i ch [0] X Y) (o' i) + coordinatorTerm t.up o' (sentShut t.up j ch [0] X Y)
      (X 0).1 = MoulinHelped.testShare t p.maskedKey cc 0 (c 0) ∧
      (∀ i ∈ t.up.signers, (sentShut t.up i ch [0] X Y).holds (term t.up i (sentAcc t.up i ch [0] X) (o' i) + e 2 i)) ∧
      (∀ k < 1280, (coordinatorTerm t.up o' (sentShut t.up j ch [0] X Y) k).1 = ((∑ i ∈ t.holders \ t.signers, MoulinHelped.depositShare t i p (o i)) (2020 + k)).1) ∧
      (∑ n ∈ range 120 with Admitted t.row (MoulinHelped.testShare t p.maskedKey cc 0 (c 0)) n, (c 0 (.noise 0) (1 + n)).1 = 1 → ∀ k : Fin (5 * 256),
        (((Z k).1.val : ℕ) : Fq) = (c 0 (.nonce 0) k).2 + scale cc (fun k => (c 0 .key k).2) k ∧
        (Z k).1.val = ∑ i ∈ t.signers, ((MoulinHelped.weightIn t.signers i).2 * msq cc 0 (o i) k).val) := by
  intro o' W
  have H : MoulinHelped.Fast.Witness.Honest t p c o := ⟨hG, ht, hb, fun j _ x hx => fit j x (by rintro rfl; simp [MoulinHelped.Fast.Witness.Reads] at hx)
    (by rintro rfl; simp [MoulinHelped.Fast.Witness.Reads] at hx), pad⟩
  rw [up_signers] at he
  have eW : W = _ := total_up part j (fun _ => MoulinHelped.sentW p.A [0] (p.on [0])) (e 0)
  refine ⟨(MoulinHelped.Fast.Witness.padded_sums H h0 j (ch := fun _ => some 0) rfl he eW rfl rfl).1, fun ch cc hc => ?_⟩
  intro X Y Z
  have eX : X = padSum t p o j (fun _ => MoulinHelped.sentGv t p.maskedKey ch [0] [0] W) (e 1) := by simp only [X, up_sentGv]; exact total_up part j (fun _ => MoulinHelped.sentGv t p.maskedKey ch [0] [0] W) (e 1)
  have eY : Y = padSum t p o j (fun i => MoulinHelped.sentAcc t i ch [0] X) (e 2) := by simp only [Y, up_sentAcc]; exact total_up part j (fun i => MoulinHelped.sentAcc t i ch [0] X) (e 2)
  have eZ : Z = replied t p o j fun i K => ((MoulinHelped.sentShut t i ch [0] X Y).body K).sum := by
    simp only [Z, up_sentShut, up_signers, o', coordinator_up part, term_up part (fun i => MoulinHelped.sentShut t i ch [0] X Y)]; rfl
  obtain ⟨-, h₂, h₃, h₄⟩ := MoulinHelped.Fast.Witness.padded_sums H h0 j (List.filter_cons_of_pos (by simp [hc])) he eW eX eY
  rw [hc, Option.getD_some] at h₂ h₄
  refine ⟨h₂, fun i hi => ?_, fun k hk => ?_, fun gate k => eZ ▸ h₄ (h₂ ▸ gate) k⟩
  · rw [up_sentShut, up_sentAcc, term_up part (fun i => MoulinHelped.sentAcc t i ch [0] X)]
    exact h₃ i (up_signers t ▸ hi)
  · rw [up_sentShut, coordinator_up part, ← MoulinHelped.Fast.Witness.hub_shut t p o ch Y k]
    exact (congrArg (fun n => (((MoulinHelped.sentShut t j ch [0] X Y).body (hubKeep t p o)).sum n).1) (show k = 1280 * 0 + k by omega)).trans
      (MoulinHelped.rows_one (l := [0]) (1280, 0) _ rfl hk)
end MoulinHelped.Adaptive.Witness.Sums
