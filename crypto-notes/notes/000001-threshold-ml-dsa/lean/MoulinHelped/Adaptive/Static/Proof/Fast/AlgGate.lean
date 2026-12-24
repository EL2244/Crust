-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.AlgGate`.
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgShort
open Moulin MoulinMajority MoulinHelped.MacField MoulinHelped.Adaptive.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
open MoulinHelped.Adaptive.Brief (rows)
variable {G : Setup} (t : Task G) (p : ReadyBatch) (tot : OutputShares) (u : Vals)

def Task.terms : ℕ × ℕ := (512 + 2788 * t.attempts, (8 + 8 * #t.signers) * t.attempts)
def veilKeep : OutputShares := fun | .macKeys => u | .part => cut t.terms (depositProducts t p (update tot .macKeys u)) | _ => 0
def lack (gv gv' acc : Fp) : MacField.K := algebraMap Fp MacField.K (gv - gv') + AdjoinRoot.root _ * (algebraMap Fp MacField.K acc - 1)
def accOf (gv : Fp) (τ : ℕ) (o : OutputShares) : Fp := ∑ j ∈ range 120 with Admitted t.row gv j, (o (.noise τ) (1 + j)).1
theorem lack_eq_zero {gv gv' acc : Fp} : lack gv gv' acc = 0 ↔ gv' = gv ∧ acc = 1 := by
  have e : ofCoords ![gv - gv', acc - 1, 0, 0] = lack gv gv' acc := by
    rw [elem4_eq, Fin.sum_univ_four]
    show (gv - gv') • root4 ^ 0 + (acc - 1) • root4 ^ 1 + (0 : Fp) • root4 ^ 2 + (0 : Fp) • root4 ^ 3 = _
    rw [zero_smul, zero_smul, add_zero, add_zero, pow_zero, pow_one, Algebra.smul_def, Algebra.smul_def, mul_one, map_sub _ acc,
      map_one, mul_comm _ root4]
    rfl
  rw [← e, map_eq_zero_iff _ ofCoords.injective]
  constructor
  · intro h; exact ⟨(sub_eq_zero.1 (congrFun h 0)).symm, sub_eq_zero.1 (congrFun h 1)⟩
  · rintro ⟨rfl, rfl⟩
    rw [sub_self, sub_self]; funext k; fin_cases k <;> rfl

section Places
variable {n : ℕ × ℕ} {k : ℕ} (x y : Vals)
theorem cut_one (h : k < n.1) : (cut n x k).1 = (x k).1 := if_pos h
theorem cut_two (h : k < n.2) : (cut n x k).2 = (x k).2 := if_pos h
theorem cat_one (h : k < n.1) : (cat n x y k).1 = (x k).1 := if_pos h
theorem cat_two (h : k < n.2) : (cat n x y k).2 = (x k).2 := if_pos h
theorem cat_one' (h : n.1 ≤ k) : (cat n x y k).1 = (y (k - n.1)).1 := if_neg (by omega)
theorem cat_two' (h : n.2 ≤ k) : (cat n x y k).2 = (y (k - n.2)).2 := if_neg (by omega)
theorem cut_ext {x y : Vals} (h : ∀ k < n.1, (x k).1 = (y k).1) (h' : ∀ k < n.2, (x k).2 = (y k).2) : cut n x = cut n y :=
  funext fun k => Prod.ext (ite_congr rfl (h k) fun _ => rfl) (ite_congr rfl (h' k) fun _ => rfl)
theorem narrow_left (z : MacField.Kq) (k : ℕ) : (MacField.narrow (0, z) k).1 = 0 := by simp [MacField.narrow, nth_eq]
theorem narrow_right (z : MacField.K) (k : ℕ) : (MacField.narrow (z, 0) k).2 = 0 := by simp [MacField.narrow, nth_eq]
end Places

theorem guardOf_of {o o' : OutputShares} (h : o .macKeys = o' .macKeys) (τ : ℕ) : macOf t τ o = macOf t τ o' := by unfold macOf; rw [h]
theorem guarded_of {o o' : OutputShares} (h : o .macKeys = o' .macKeys) (τ : ℕ) (x : MacField.K × MacField.Kq) : macTimes t τ o x = macTimes t τ o' x := by
  unfold macTimes; rw [guardOf_of t h]
theorem veil_part : veilKeep t p tot u .part = cut t.terms (depositProducts t p (update tot .macKeys u)) := rfl
theorem part_fst {k : ℕ} (hk : k < 512) :
    (veilKeep t p tot u .part k).1 = (u (k / 128)).1 * (tot .key (2816 + k % 128)).1 := by
  rw [veil_part, cut_one _ (show k < 512 + 2788 * t.attempts by omega), depositProducts, cat_one _ _ hk]
  simp only [ofP, update_self, update_of_ne (show Output.key ≠ .macKeys from nofun)]
theorem deposited_fst (o : OutputShares) (τ : ℕ) {k : ℕ} (hk : k < 2788) :
    (depositProducts t p o (512 + 2788 * τ + k)).1 = (attemptProducts t p o τ k).1 := by
  rw [depositProducts, cat_one' _ _ (show 512 ≤ _ by omega)]
  dsimp only
  rw [show (512 + 2788 * τ + k - 512) / 2788 = τ by omega, show (512 + 2788 * τ + k - 512) % 2788 = k by omega]
theorem deposited_snd (o : OutputShares) (τ : ℕ) {k : ℕ} (hk : k < 8 + 8 * #t.signers) :
    (depositProducts t p o ((8 + 8 * #t.signers) * τ + k)).2 = (attemptProducts t p o τ k).2 := by
  rw [depositProducts, cat_two' _ _ (Nat.zero_le _)]
  dsimp only
  rw [Nat.sub_zero, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
theorem next_le {n τ K k : ℕ} (hτ : τ < K) (hk : k < n) : n * τ + k < n * K :=
  calc n * τ + k < n * (τ + 1) := by rw [mul_add_one]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hτ
theorem term_fst {τ k : ℕ} (hτ : τ < t.attempts) (hk : k < 2788) :
    (depositOf t τ (veilKeep t p tot u) k).1 = (attemptProducts t p (update tot .macKeys u) τ k).1 := by
  rw [← deposited_fst t p _ τ hk]
  exact cut_one (n := t.terms) _ (show 512 + 2788 * τ + k < 512 + 2788 * t.attempts by omega)
theorem term_snd {τ k : ℕ} (hτ : τ < t.attempts) (hk : k < 8 + 8 * #t.signers) :
    (depositOf t τ (veilKeep t p tot u) k).2 = (attemptProducts t p (update tot .macKeys u) τ k).2 := by
  rw [← deposited_snd t p _ τ hk]
  exact cut_two (n := t.terms) _ (next_le hτ hk)
theorem moving_update (τ k : ℕ) : authenticated t p.maskedKey τ (update tot .macKeys u) k = authenticated t p.maskedKey τ tot k := by
  simp only [authenticated, update_of_ne (show Output.cross τ ≠ .macKeys from nofun), update_of_ne (show Output.nonce τ ≠ .macKeys from nofun),
    update_of_ne (show Output.noise τ ≠ .macKeys from nofun)]
theorem elem4_times (y : Fp) : (ofCoords fun a => (u a).1 * y) = y • (MacField.wide u).1 := by
  rw [MacField.wide, ← map_smul]; exact congrArg _ (funext fun a => mul_comm _ _)

variable {τ : ℕ} (hτ : τ < t.attempts)
include hτ
theorem fieldGv_veil (c ts w) : cut (1, 8) (fieldGv t p.maskedKey c ts w (veilKeep t p tot u) τ) =
    cut (0, 8) (inner u (fieldW p.A tot τ - skip (0, 1536 * ts.idxOf τ) w) - macOf t τ fun _ => u) := by
  have z : testShare t p.maskedKey ((c τ).getD 0) τ (veilKeep t p tot u) = 0 :=
    (gvPoint_congr t (o := veilKeep t p tot u) (o' := 0) _ _ τ ⟨rfl, rfl, rfl, rfl⟩).trans (half_gvPoint t _ _ τ).at_zero
  funext k
  refine Prod.ext ?_ (ite_congr rfl (fun hk => ?_) fun _ => rfl)
  · simp only [cut, fieldGv, z, Pi.add_apply, Prod.fst_add, ofP, ofQ, add_zero, ite_self, Nat.not_lt_zero, if_false]
  · have hk : k < 8 := hk
    simp only [fieldGv, Pi.add_apply, Prod.snd_add, ofP, ofQ, zero_add, inner_sub, Pi.sub_apply, Prod.snd_sub]
    rw [term_snd t p tot u hτ (by omega), attemptProducts, cat_two _ _ hk, update_self,
      ← fieldW_congr p.A τ (update_of_ne (show Output.nonce τ ≠ .macKeys from nofun) u tot), Pi.add_apply, Prod.snd_add]
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (zero_add _) rfl) rfl
theorem gateGap_veil (c : Chal) (gv : Fp) : testGap t c gv τ (veilKeep t p tot u) =
    (MacField.wide u).1 * lack (testShare t p.maskedKey c τ tot) gv (accOf t gv τ tot) := by
  have x {k : ℕ} (hk : k < 377) : (ofCoords fun a => (depositOf t τ (veilKeep t p tot u) (377 * a + k)).1) =
      authenticated t p.maskedKey τ tot k • (MacField.wide u).1 := by
    rw [← elem4_times]
    refine congrArg _ (funext fun a => ?_)
    have := a.2
    rw [term_fst t p tot u hτ (by omega)]
    rw [attemptProducts, cat_one _ _ (show 377 * a.val + k < 1508 by omega), Pi.add_apply, Prod.fst_add, inner, narrow_left, add_zero, ofP]
    dsimp only
    rw [update_self, moving_update, show (377 * a.val + k) / 377 = a by omega, show (377 * a.val + k) % 377 = k by omega]
  have y {k : ℕ} (hk : k < 128) : (ofCoords fun a => (veilKeep t p tot u .part (128 * a + k)).1) =
      (tot .key (2816 + k)).1 • (MacField.wide u).1 := by
    rw [← elem4_times]
    refine congrArg _ (funext fun a => ?_)
    have := a.2
    rw [part_fst t p tot u (by omega), show (128 * a.val + k) / 128 = a by omega, show (128 * a.val + k) % 128 = k by omega]
  unfold testGap; dsimp only
  rw [sum_congr rfl fun k hk => by rw [x (by have := mem_range.1 hk; omega)],
    sum_congr rfl (s₁ := range 128) fun k hk => by rw [y (mem_range.1 hk)], x (by omega),
    sum_congr rfl (s₁ := filter _ _) fun j hj => x (by have := mem_range.1 (mem_filter.1 hj).1; omega)]
  have e1 : ∀ k ∈ range 256, authenticated t p.maskedKey τ tot k = (tot (.cross τ) k).1 +
      ∑ b ∈ range 11, scaleOf t.row b * slot p.maskedKey b (255 - k) * slot (fun g => (tot (.nonce τ) g).1) b k := fun k hk => if_pos (mem_range.1 hk)
  have e2 (j : ℕ) : authenticated t p.maskedKey τ tot (257 + j) = (tot (.noise τ) (1 + j)).1 := by
    rw [authenticated, if_neg (by omega), show 257 + j - 256 = 1 + j by omega]
  have e3 : authenticated t p.maskedKey τ tot 256 = (tot (.noise τ) 0).1 := if_neg (by omega)
  simp only [smul_smul, ← sum_smul, e2, e3, ← add_smul]
  rw [sum_congr rfl fun k hk => by rw [e1 k hk]]
  show testShare t p.maskedKey c τ tot • (MacField.wide u).1 - gv • (MacField.wide u).1 + _ * (accOf t gv τ tot • (MacField.wide u).1 - (MacField.wide u).1) = _
  simp only [lack, Algebra.smul_def, map_sub]; ring
theorem fieldAcc_veil (c live x) : let g : OutputShares := fun _ => u; let gv := (gvOf live x τ).getD 0
    cut (4, 8 * #t.signers) (fieldAcc t c live x (veilKeep t p tot u) τ) = cut (4, 8 * #t.signers)
      (MacField.narrow ((MacField.wide u).1 * lack (testShare t p.maskedKey ((c τ).getD 0) τ tot) gv (accOf t gv τ tot) - (MacField.wide (macOf t τ g)).1, 0) +
        ofQ fun k => (macTimes t τ g (MacField.wide (macOf t τ g) + MacField.element x (live.idxOf τ)) k).2) := by
  intro g gv
  refine cut_ext (fun k _ => ?_) fun k hk => ?_
  · rw [fieldAcc, gateGap_veil t p tot u hτ]; rfl
  · have hk : k < 8 * #t.signers := hk
    simp only [fieldAcc, Pi.add_apply, Prod.snd_add, narrow_right, ofQ, zero_add, guarded_add]
    rw [term_snd t p tot u hτ (by omega), attemptProducts, cat_two' _ _ (show 8 ≤ 8 + k by omega), Nat.add_sub_cancel_left,
      guarded_of t (o' := g) (update_self ..), guardOf_of t (o' := g) (update_self ..), guarded_of t (o := veilKeep t p tot u) (o' := g) rfl]
theorem fieldShut_veil (c live y) : let g : OutputShares := fun _ => u
    cut (1280, 0) (fieldShut t c live y (veilKeep t p tot u) τ) =
      cut (1280, 0) (macTimes t τ g (MacField.wide (macOf t τ g) + MacField.element y (live.idxOf τ))) := by
  intro g
  refine cut_ext (fun k hk => ?_) fun k hk => absurd hk (Nat.not_lt_zero _)
  have hk : k < 1280 := hk
  rw [fieldShut, lifted_zero (o := veilKeep t p tot u) _ τ ⟨rfl, rfl⟩, zero_add, guarded_add, Pi.add_apply, Pi.add_apply, Prod.fst_add,
    Prod.fst_add, guarded_of t (o := veilKeep t p tot u) (o' := g) rfl]
  refine congrArg (· + _) ((term_fst t p tot u hτ (show 1508 + k < 2788 by omega)).trans ?_)
  rw [attemptProducts, cat_one' _ _ (show 1508 ≤ 1508 + k by omega), Nat.add_sub_cancel_left,
    guarded_of t (o' := g) (update_self ..), guardOf_of t (o' := g) (update_self ..)]
omit hτ

variable (i : Party G) {live : List ℕ} (hl : ∀ τ ∈ live, τ < t.attempts)
theorem sentW_veil (A ts image) : ((sentW (G := G) A ts image).body (veilKeep t p tot u)).sum = 0 := by
  rw [sentW, briefSent_sum, show fieldW A (veilKeep t p tot u) = fieldW A 0 from
    funext fun τ => fieldW_congr (o := veilKeep t p tot u) (o' := 0) A τ rfl]
  exact (lin_sentW (G := G) A ts image).map_zero
include hl
theorem sentGv_veil (c ts w) {N : Vals} (hN : ∀ τ ∈ live, ∀ g < 1536, (N (1536 * ts.idxOf τ + g)).2 = imaged p.A τ tot g) :
    ((sentGv t p.maskedKey c ts live w).body (veilKeep t p tot u)).sum =
      rows live (0, 8) fun τ => inner u (skip (0, 1536 * ts.idxOf τ) (-(w - N))) - macOf t τ fun _ => u := by
  have wide (x : ℕ → Vals) : rows live (0, 8) x = rows live (1, 8) fun τ => cut (0, 8) (x τ) := by
    funext k
    refine Prod.ext ?_ (ite_congr rfl (fun hk => ?_) fun _ => rfl)
    · simp only [Brief.rows, cut, zero_mul, Nat.not_lt_zero, if_false, byAttempt]
      cases live[k / 1]? <;> simp
    · exact byTry_same (x := fun τ g => (x τ g).2) (x' := fun τ g => (cut (0, 8) (x τ) g).2) hk fun τ _ g hg => (cut_two _ hg).symm
  rw [sentGv, briefSent_sum, wide]
  refine rows_congr fun τ hτ => ?_
  rw [fieldGv_veil t p tot u (hl τ hτ), cut_cut, inner_congr (x := u) (x' := u) (y' := skip (0, 1536 * ts.idxOf τ) (-(w - N)))
    (fun _ _ => rfl) fun k hk => ?_]
  · rfl
  · rw [neg_sub]; exact congrArg (· - _) (hN τ hτ k hk).symm
theorem sentAcc_veil (c x) {N : Vals} (hN : ∀ τ ∈ live, (N (live.idxOf τ)).1 = testShare t p.maskedKey ((c τ).getD 0) τ tot) :
    let g : OutputShares := fun _ => u
    ((sentAcc t i c live x).body (veilKeep t p tot u)).sum = rows live (4, 8 * #t.signers) fun τ =>
      MacField.narrow ((MacField.wide u).1 * (algebraMap Fp MacField.K (-((x - N) (live.idxOf τ)).1) + AdjoinRoot.root _ *
        (algebraMap Fp MacField.K (accOf t ((gvOf live x τ).getD 0) τ tot) - 1)) - (MacField.wide (macOf t τ g)).1, 0) +
      ofQ fun k => (macTimes t τ g (MacField.wide (macOf t τ g) + MacField.element x (live.idxOf τ)) k).2 := by
  intro g
  rw [sentAcc, briefSent_sum]
  refine rows_congr fun τ hτ => (fieldAcc_veil t p tot u (hl τ hτ) c live x).trans ?_
  have e : (gvOf live x τ).getD 0 = (x (live.idxOf τ)).1 := by
    rw [gvOf, show live.idxOf? τ = some (live.idxOf τ) from ?_]; rfl
    clear hl hN
    induction live with
    | nil => cases hτ
    | cons a l ih =>
      by_cases e : a = τ
      · simp [List.idxOf?_cons, e]
      · simp [List.idxOf?_cons, e, List.idxOf_cons_ne _ e, ih ((List.mem_cons.1 hτ).resolve_left (Ne.symm e))]
  rw [lack, ← hN τ hτ, Pi.sub_apply, Prod.fst_sub, neg_sub, ← e]
theorem sentShut_veil (c x y) : let g : OutputShares := fun _ => u
    ((sentShut t i c live x y).body (veilKeep t p tot u)).sum =
      rows live (1280, 0) fun τ => macTimes t τ g (MacField.wide (macOf t τ g) + MacField.element y (live.idxOf τ)) := by
  intro g
  rw [sentShut, briefSent_sum]
  exact rows_congr fun τ hτ => fieldShut_veil t p tot u (hl τ hτ) c live y
omit hl

variable {u} {u' : Vals} (h : cut t.macCount u = cut t.macCount u')
include h
theorem guards_one {k : ℕ} (hk : k < 4 + 1284 * t.attempts) : (u k).1 = (u' k).1 :=
  (cut_one (n := t.macCount) u hk).symm.trans ((congrArg (fun v : Vals => (v k).1) h).trans (cut_one (n := t.macCount) u' hk))
theorem guards_two {k : ℕ} (hk : k < 1536 + (8 + 8 * #t.signers) * t.attempts) : (u k).2 = (u' k).2 :=
  (cut_two (n := t.macCount) u hk).symm.trans ((congrArg (fun v : Vals => (v k).2) h).trans (cut_two (n := t.macCount) u' hk))
theorem wide_guards : (MacField.wide u).1 = (MacField.wide u').1 := congrArg ofCoords (funext fun c => guards_one t h (by have := c.2; omega))
theorem inner_guards (y : Vals) : inner u y = inner u' y := inner_congr (fun _ hk => guards_two t h (by omega)) fun _ _ => rfl
theorem guardOf_guards (hτ : τ < t.attempts) : cut (1284, 8 + 8 * #t.signers) (macOf t τ fun _ => u) =
    cut (1284, 8 + 8 * #t.signers) (macOf t τ fun _ => u') := cut_ext (fun k hk => guards_one t h (by have : k < 1284 := hk; omega))
  fun k hk => guards_two t h (by have := next_le hτ (show k < 8 + 8 * #t.signers from hk); omega)
theorem guarded_guards (hτ : τ < t.attempts) (x : MacField.K × MacField.Kq) : macTimes t τ (fun _ => u) x = macTimes t τ (fun _ => u') x := by
  have e := guardOf_guards t h hτ
  have one {e' : ℕ} (he : e' < 320) : (MacField.element (macOf t τ fun _ => u) (e' + 1)).1 = (MacField.element (macOf t τ fun _ => u') (e' + 1)).1 :=
    congrArg ofCoords (funext fun c => by
      have := c.2
      exact (cut_one (n := (1284, 8 + 8 * #t.signers)) _ (show 4 * (e' + 1) + c.val < 1284 by omega)).symm.trans
        ((congrArg (fun v : Vals => (v _).1) e).trans (cut_one _ (show 4 * (e' + 1) + c.val < 1284 by omega))))
  have two {e' : ℕ} (he : e' < #t.signers) :
      (MacField.element (macOf t τ fun _ => u) (e' + 1)).2 = (MacField.element (macOf t τ fun _ => u') (e' + 1)).2 :=
    congrArg MacField.coordsq.symm (funext fun c => by
      have := c.2
      exact (cut_two (n := (1284, 8 + 8 * #t.signers)) _ (show 8 * (e' + 1) + c.val < 8 + 8 * #t.signers by omega)).symm.trans
        ((congrArg (fun v : Vals => (v _).2) e).trans (cut_two _ (show 8 * (e' + 1) + c.val < 8 + 8 * #t.signers by omega))))
  refine cut_ext (fun k _ => ?_) fun k hk => ?_
  · dsimp only; rw [Prod.fst_mul, Prod.fst_mul, one (Nat.mod_lt _ (by omega))]
  · have hk : k < 8 * #t.signers := hk
    dsimp only; rw [Prod.snd_mul, Prod.snd_mul, two (Nat.mod_lt _ (by omega))]
end MoulinHelped.Adaptive
