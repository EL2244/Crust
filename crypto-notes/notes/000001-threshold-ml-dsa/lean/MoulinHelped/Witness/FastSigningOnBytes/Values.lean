import MoulinHelped.Witness.Correct.Full
import MoulinHelped.Witness.Fast.VerField
import MoulinHelped.Witness.Fast.VerWave
import MoulinHelped.Witness.FastSigningOnBytes.Step
import MoulinHelped.Witness.FastSigningOnBytes.Wire
open Common.Hop Shared.Gauss Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Witness MoulinHelped.Witness.More
open MoulinHelped.Fast.Witness (afterW pickAt chOf muOf sentW_zero sentAcc_zero shares_zero)

attribute [local irreducible] pickOffset least
def fineCh : ℕ → Option Chal := fun τ => if τ = 0 then some Live.fineBall else none
theorem chOf_fine (r : Row) (A : Mat) (mu : Bytes) (p : ReadyBatch) (w : Vals) : chOf (pickAt fineTable r A mu (tildes p [0] w)) = fineCh := by
  funext τ
  by_cases h0 : τ = 0
  · subst h0
    obtain ⟨d, hd⟩ : ∃ d, tildes p [0] w 0 = some d := ⟨_, rfl⟩
    simp only [chOf, pickAt, fineCh, dif_pos (show 0 < 32 by norm_num), eval_each, hd, Option.elim, steer_fine (g := fineTable) fun _ => rfl,
      Option.map_some, if_true]
  · have hd : tildes p [0] w τ = none := by
      simp only [tildes, Option.map_eq_none_iff, List.idxOf?_eq_none_iff, List.mem_singleton]; exact h0
    simp only [chOf, pickAt, fineCh, if_neg h0]
    split_ifs
    · simp only [eval_each, hd, Option.elim, eval_pure, Option.map_none]
    · rfl
theorem live_fine : [0].filter (fineCh · ≠ none) = [0] := List.filter_cons_of_pos (by simp [fineCh])
variable (t : Task Tri) (own : Sit → OutputShares) (p : Sit → ReadyBatch) (d : ℕ → Fp) (msg ρ : Bytes)
def sentOf (f : Outgoing Tri OutputShares) (j : Sit) : Message Tri := { sum := f.shown ((f.body (additiveShares t j (own j))).sum + 0) }
def gvSent (j : Sit) : Message Tri := sentOf t own (sentGv t d fineCh [0] [0] 0) j
def gvSum : Vals := sumOf (bf t 1) (gvSent t own d)
def flightOf (n : ℕ) (j : Sit) : Outgoing Tri OutputShares := match n with
  | 0 => sentW (p j).A [0] ((p j).on [0]) | 1 => sentGv t d fineCh [0] [0] 0 | 2 => sentAcc t j fineCh [0] (gvSum t own d)
  | _ => sentShut t j fineCh [0] (gvSum t own d) 0
def stepsAfter (n : ℕ) (j : Sit) : Broadcast Tri → (Sit → Vals) → PostCommit Tri Unit := match n with
  | 0 => afterW t j (p j) [0] (muOf fineTable (p j) msg) | 1 => fun r _ => shortAcc t j fineCh [0] r.sum
  | 2 => fun r _ => shortShut t j fineCh [0] (gvSum t own d) r.sum | _ => fun _ _ => .fail
def bodyOf (n : ℕ) (j : Sit) : Message Tri := sentOf t own (flightOf t own p d n j) j
variable {t own p d}
theorem shown_zero {l n x st o h} : (briefSent (G := Tri) l n x st o h).shown 0 = 0 := by funext k; simp [briefSent, cut]
theorem sumOf_zero {n} {B : Sit → Message Tri} (u : ∀ j, (B j).sum = 0) : sumOf (bf t n) B = 0 := by
  have (m : ℕ × ℕ) : cut m (0 : Vals) = 0 := by funext k; simp [cut]
  rcases n with _ | _ | _ | _ | n <;> simp [sumOf, bf, fastRounds, u, this]
variable (z : ∀ j, own j .macKeys = 0 ∧ own j (.nonce 0) = 0 ∧ own j .part = 0)
include z
theorem whole_zero (j) : ((flightOf t own p d 0 j).body (additiveShares t j (own j))).sum + 0 = 0 ∧ ((flightOf t own p d 2 j).body (additiveShares t j (own j))).sum + 0 = 0 :=
  ⟨(add_zero _).trans (sentW_zero _ _ _ _ fun τ m => List.mem_singleton.1 m ▸ shares_zero t j (z j).2.1),
    (add_zero _).trans (sentAcc_zero _ _ _ _ _ _ (shares_zero t j (z j).1) (shares_zero t j (z j).2.2))⟩
theorem body_zero (j) : (bodyOf t own p d 0 j).sum = 0 ∧ (bodyOf t own p d 2 j).sum = 0 :=
  ⟨by rw [bodyOf, sentOf, (whole_zero z j).1]; simp only [flightOf, sentW, shown_zero],
    by rw [bodyOf, sentOf, (whole_zero z j).2]; simp only [flightOf, sentAcc, shown_zero]⟩
def briefOf (M : Vals) (hd : ∀ j, (p j).maskedKey = d) : Bv fineTable t own where
  f := flightOf t own p d
  k := stepsAfter t own p d msg
  B := bodyOf t own p d
  r := sealedOf t M fineCh ρ (bodyOf t own p d)
  c₀ := fineCh
  body _ _ := rfl
  next n u j s c a hc := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · show fixed _ (State.fastSettle _ _ _ (shortGv t j (p j) [0] _ (sumOf (bf t 0) _)) s) = _
      rw [sumOf_zero fun j => (body_zero z j).1]
      unfold shortGv
      rw [bare_picks s c a hc]
      have e := chOf_fine t.row (p j).A (muOf fineTable (p j) msg) (p j) 0
      show fixed _ (State.fastSettle _ _ _ (let c := chOf (pickAt fineTable t.row (p j).A (muOf fineTable (p j) msg) (tildes (p j) [0] 0))
        if [0].filter (c · ≠ none) ≠ [] then PartySteps.send (sentGv t (p j).maskedKey c [0] ([0].filter (c · ≠ none)) 0)
          fun r _ => shortAcc t j c ([0].filter (c · ≠ none)) r.sum else .fail) s) = _
      rw [e]; dsimp only; rw [live_fine, if_pos (by simp), hd j]; rfl
    · rfl
    · show fixed _ (State.fastSettle _ _ _ (shortShut t j fineCh [0] _ (sumOf (bf t 2) _)) s) = _
      rw [sumOf_zero fun j => (body_zero z j).2]; rfl
  holds n u j := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    exacts [trivial, trivial, fun k _ => by rw [(whole_zero z j).2]; exact add_zero _]
  gv n u j := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact (if_neg (by decide)).mpr nofun
    · refine (if_pos rfl).mpr ⟨rfl, ?_⟩
      rw [show (32 : ℕ) = 31 + 1 from rfl, List.range_succ_eq_map, List.countP_cons_of_pos (by simp [fineCh]), List.countP_eq_zero.2]
      intro τ m; obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; simp [fineCh]
    · exact (if_neg (by decide)).mpr nofun
    · exact (if_neg (by decide)).mpr nofun
  first j s a r' e := by
    show fixed _ (State.peek _ _ _ (shortGv t j (p j) [0] _ r'.sum)) = _
    rw [e.trans (sumOf_zero (t := t) (n := 0) (B := bodyOf t own p d 0) fun j => (body_zero z j).1)]
    unfold shortGv
    rw [peek_picks]
    have e := chOf_fine t.row (p j).A (muOf fineTable (p j) msg) (p j) 0
    show fixed _ (State.peek _ _ _ (let c := chOf (pickAt fineTable t.row (p j).A (muOf fineTable (p j) msg) (tildes (p j) [0] 0))
      if [0].filter (c · ≠ none) ≠ [] then PartySteps.send (sentGv t (p j).maskedKey c [0] ([0].filter (c · ≠ none)) 0)
        fun r _ => shortAcc t j c ([0].filter (c · ≠ none)) r.sum else .fail)) = _
    rw [e]; dsimp only; rw [live_fine, if_pos (by simp)]; exact fixed_pure ..
omit z
theorem sumOf_gv (kp : t.signers = univ) : gvSum t own d = ∑ j, (gvSent t own d j).sum := by
  have : gvSum t own d = cut (1, 8) (∑ j, (gvSent t own d j).sum) := by simp [gvSum, sumOf, bf, fastRounds, kp, Form.span, span]
  rw [this]; funext k
  simp only [cut, gvSent, sentOf, sentGv, briefSent, Finset.sum_apply, List.length_singleton, mul_one]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum] <;> split_ifs <;> simp
theorem lift_sum (x : Sit → Fq) : (((∑ j, ((x j).val : Fp)).val : ℕ) : Fq) = ∑ j, x j := by
  have b : ∑ j, (x j).val ≤ 3 * 8380417 := by
    refine (sum_le_card_nsmul _ _ 8380417 fun j _ => (ZMod.val_lt _).le).trans ?_
    rw [card_univ, Fintype.card_fin]; decide
  rw [← Nat.cast_sum, ZMod.val_cast_of_lt (b.trans_lt (by decide)), Nat.cast_sum]; simp
theorem wsum (ks : t.signers = univ) {X : ℕ → Vals} {y : Sit → Vals} (u : ∀ j, y j = curve 1 X (Tri.point j)) : ∑ j, weightIn t.signers j • y j = X 0 := by
  have := sum_weightIn_deg (trio_ok 1) (ρ := 0) (F := 1) (s := univ) (by rw [trio_on_zero]) (by rw [card_univ, Fintype.card_fin]; decide)
    (g := curve 1 X) ⟨X, fun _ => rfl⟩
  rw [ks, sum_congr rfl fun j _ => by rw [u j], this]; simp [curve, Finset.sum_range_succ]
theorem total_line {X : ℕ → Vals} {o : Sit → OutputShares} {x : Output} (u : ∀ j, o j x = curve 1 X (Tri.point j)) : secretOf univ 1 o x = X 0 := by
  have c : 1 + 1 ≤ #((((univ : Finset Sit) \ Tri.corrupt).sort (· ≤ ·)).take (1 + 1)).toFinset := by
    rw [List.toFinset_card_of_nodup ((sort_nodup ..).sublist (List.take_sublist ..)), List.length_take, length_sort, show Tri.corrupt = ∅ from rfl, sdiff_empty,
      card_univ, Fintype.card_fin]; decide
  have := through_deg (x := Tri.point) (trio_point_inj.mono (by simp)) (fun j _ => trio_point_le j) c (g := curve 1 X) ⟨_, fun _ => rfl⟩ 0
  rw [show X 0 = curve 1 X 0 by simp [curve, Finset.sum_range_succ], ← this]
  simp only [secretOf, through, Finset.sum_apply, Pi.smul_apply, u]
theorem scale_sum {n : ℕ} (c : Chal) (x : Sit → Vec n Fq) : scale c (∑ j, x j) = ∑ j, scale c (x j) := by
  funext k; simp only [scale, ringMul, Finset.sum_apply, mul_sum]; exact sum_comm
theorem shut_sum (ks : t.signers = univ) (z : ∀ j, own j .macKeys = 0 ∧ own j (.nonce 0) = 0 ∧ own j .part = 0) {X : ℕ → Vals} (X0 : X 0 = 0)
    (u : ∀ j, own j .key = curve 1 X (Tri.point j)) (k : Fin (5 * 256)) : (((∑ j, (bodyOf t own p d 3 j).sum) k).1.val : Fq) = 0 := by
  have one (j) : ((bodyOf t own p d 3 j).sum k).1 = ((scale Live.fineBall (fun k : Fin (5 * 256) => ((weightIn t.signers j • own j .key) k).2) k).val : Fp) := by
    have sh : shutter t [0] 0 (additiveShares t j (own j)) 0 = 0 := (shutter_congr t [0] 0 0 (o' := 0)
      ⟨shares_zero _ _ (z j).1, shares_zero _ _ (z j).2.2⟩).trans (Fast.Witness.shutter_zero ..)
    have lt : (k : ℕ) < 1280 := k.2
    have ky : additiveShares t j (own j) .key = weightIn t.signers j • own j .key := if_neg nofun
    simp only [bodyOf, sentOf, flightOf, sentShut, briefSent, cut, List.length_singleton, mul_one, if_pos lt, add_zero, byAttempt, Nat.div_eq_of_lt lt,
      Nat.mod_eq_of_lt lt, List.getElem?_cons_zero, Option.elim, fieldShut_eq, sh, lifted, ofP, Engine.nth, dif_pos k.2, shares_zero _ _ (z j).2.1,
      Pi.zero_apply, Prod.snd_zero, zero_add, fineCh, if_true, Option.getD_some, ky]
  rw [Finset.sum_apply, Prod.fst_sum, sum_congr rfl fun j _ => one j, lift_sum, ← Finset.sum_apply, ← scale_sum]
  have : (∑ j, fun k : Fin (5 * 256) => ((weightIn t.signers j • own j .key) k).2) = 0 := funext fun k => by
    rw [Finset.sum_apply, ← Prod.snd_sum, ← Finset.sum_apply, wsum ks u, X0]; rfl
  rw [this, Chain.scale_right]; rfl
theorem gv_sum (ks : t.signers = univ) {K : ℕ → OutputShares} (u : ∀ j, ∀ x ∈ read4, own j x = curve 1 (K · x) (Tri.point j)) :
    (gvSum t own d 0).1 = (gvPoints t d (fun _ => some Live.fineBall) [0] (K 0) 0).1 := by
  have lin := lin_gvPoints t d (fun _ => some Live.fineBall) [0]
  have one (j) : ((gvSent t own d j).sum 0).1 = ((weightIn t.signers j • gvPoints t d (fun _ => some Live.fineBall) [0] (own j)) 0).1 := by
    rw [← lin.map_smul, gv_reads _ _ _ (additiveShares t j (own j)) fun x hx => by
      rw [additiveShares, if_neg (by rintro rfl; simp [read4] at hx)]; rfl]
    simp [gvSent, sentOf, sentGv, briefSent, cut, byTry_one, fieldGv, ofP, ofQ, gvPoints, fineCh]
  rw [sumOf_gv ks, Finset.sum_apply, Prod.fst_sum, sum_congr rfl fun j _ => one j, ← Prod.fst_sum, ← Finset.sum_apply,
    wsum ks fun j => lin_keep lin (gv_reads _ _) (u j)]
end MoulinHelped.ByteMove.Run.Sign
