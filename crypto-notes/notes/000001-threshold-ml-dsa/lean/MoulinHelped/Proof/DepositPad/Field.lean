import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Model.Bytes.DepositPad
open Common MoulinMajority MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.DepositPad
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal)
variable {G : Setup}

theorem byTry_congr {V : Type} [Zero V] {L : List ℕ} {n k : ℕ} {x y : ℕ → ℕ → V} (hk : k < n * L.length)
    (h : ∀ τ ∈ L, ∀ g < n, x τ g = y τ g) : byAttempt L n x k = byAttempt L n y k := by
  unfold byAttempt
  rcases e : L[k / n]? with _ | τ
  · rfl
  · exact h τ (List.mem_of_getElem? e) _ (Nat.mod_lt _ (Nat.pos_of_ne_zero fun z => by simp [z] at hk))
theorem byTry_add {V : Type} [AddZeroClass V] (L : List ℕ) (n k : ℕ) (x y : ℕ → ℕ → V) :
    byAttempt L n x k + byAttempt L n y k = byAttempt L n (fun τ g => x τ g + y τ g) k := by
  unfold byAttempt; cases L[k / n]? <;> simp
theorem same_of {l : Link G} {L : List ℕ} {n : ℕ × ℕ} {x : OutputShares → ℕ → Vals} {step own holds} {o o' : OutputShares} (E : ℕ → Vals)
    (e : l.owes step = fun k => (byAttempt L n.1 (fun τ g => (E τ g).1) k, byAttempt L n.2 (fun τ g => (E τ g).2) k))
    (h₁ : ∀ τ ∈ L, ∀ g < n.1, (x (additiveShares l.task l.party o) τ g).1 + (E τ g).1 = (x (additiveShares l.task l.party o') τ g).1)
    (h₂ : ∀ τ ∈ L, ∀ g < n.2, (x (additiveShares l.task l.party o) τ g).2 + (E τ g).2 = (x (additiveShares l.task l.party o') τ g).2) :
    Same l (n.1 * L.length, n.2 * L.length) (briefSent L n x step own holds) o o' := by
  have one : cut (n.1 * L.length, n.2 * L.length) (((briefSent L n x step own holds : Outgoing G OutputShares).body (additiveShares l.task l.party o)).sum + l.owes step) =
      ((briefSent L n x step own holds : Outgoing G OutputShares).body (additiveShares l.task l.party o')).sum := by
    rw [e]; funext k; simp only [briefSent, cut, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs with hk <;> try rfl
    exacts [(byTry_add ..).trans (byTry_congr hk h₁), (byTry_add ..).trans (byTry_congr hk h₂)]
  refine ⟨one, fun v => ?_⟩
  show (briefSent L n x step own holds : Outgoing G OutputShares).shown (_ + l.owes step + v) = _
  rw [← one]; funext k; simp only [briefSent, cut, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs <;> rfl
theorem same_trans {l : Link G} {n s} {o o' o'' : OutputShares} (h : Same l n s o o')
    (e : (s.body (additiveShares l.task l.party o')).sum = (s.body (additiveShares l.task l.party o'')).sum) : Same l n s o o'' := by
  unfold Same at *; rw [← e]; exact h
theorem rising_eq {ts : List ℕ} (h : ts.Pairwise (· < ·)) (h' : ∀ τ ∈ ts, τ < 32) (p q : ℕ → Bool) (e : ∀ τ, p τ ↔ τ ∈ ts ∧ q τ) :
    (List.range 32).filter p = ts.filter q :=
  List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_range.filter _) (h.filter _) fun τ => by
    simp only [List.mem_filter, List.mem_range, e]; exact ⟨fun u => u.2, fun u => ⟨h' τ u.1, u⟩⟩

theorem getD_rows {α : Type} {n : ℕ} (F : ℕ → List α) (hF : ∀ τ, (F τ).length = n) (d : α) {τ e : ℕ} (he : e < n) :
    ∀ L : List ℕ, τ ∈ L → (L.flatMap F).getD (n * L.idxOf τ + e) d = (F τ).getD e d
  | [], m => nomatch m
  | a :: L, m => by
    by_cases u : a = τ
    · subst u; rw [List.flatMap_cons, List.idxOf_cons_self, mul_zero, zero_add, List.getD_append _ _ _ _ (by rwa [hF])]
    · rw [List.flatMap_cons, List.idxOf_cons_ne _ u, List.getD_append_right _ _ _ _ (by rw [hF, Nat.mul_succ]; omega), hF,
        show n * (L.idxOf τ).succ + e - n = n * L.idxOf τ + e by rw [Nat.mul_succ]; omega]
      exact getD_rows F hF d he L ((List.mem_cons.1 m).resolve_left (Ne.symm u))
def bytesOf (a : Chal) : Bytes := List.ofFn fun e => .ofNat 256 (a e % 3).toNat
theorem picks_rows (c : ℕ → Option Chal) : picksOf c = ((List.range 32).filter (c · ≠ none)).flatMap fun τ => bytesOf ((c τ).getD 0) := by
  unfold picksOf
  induction List.range 32 with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, ih]
    rcases h : c a with _ | x
    · rw [List.filter_cons_of_neg (by simp [h])]; rfl
    · rw [List.filter_cons_of_pos (by simp [h]), List.flatMap_cons, h]; simp only [Option.elim, Option.getD_some, bytesOf]
theorem read_back {a : Chal} (h : ∀ e, |a e| ≤ 1) (e : Fin 256) : ((((bytesOf a).getD e 0).val : ℤ) + 1) % 3 - 1 = a e := by
  rw [bytesOf, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact e.2), List.getElem_ofFn]
  have := abs_le.1 (h e)
  show ((((a e % 3).toNat % 256 : ℕ) : ℤ) + 1) % 3 - 1 = a e
  omega

variable (t : Task G) (i : Party G) (o : OutputShares) (δ : Vals)
theorem shares_part : additiveShares t i (update o .part (o .part + δ)) = update (additiveShares t i o) .part (additiveShares t i o .part + δ) := funext fun x => by
  by_cases h : x = .part
  · subst h; simp [additiveShares]
  · simp [additiveShares, h]
variable (K : OutputShares) (τ : ℕ)
local notation "K'" => update K Output.part (K Output.part + δ)
theorem term_add (k : ℕ) : depositOf t τ K' k = depositOf t τ K k + depositOf t τ (Pi.single Output.part δ : OutputShares) k := by
  simp only [depositOf, skip, update_self, Pi.single_eq_same, Pi.add_apply, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
theorem gap_add (c : Chal) (gv : Moulin.Fp) : testGap t c gv τ K' = testGap t c gv τ K + testGap t c gv τ (Pi.single Output.part δ : OutputShares) := by
  have x (k : ℕ) : (ofCoords fun a => (depositOf t τ K' (377 * a + k)).1) = (ofCoords fun a => (depositOf t τ K (377 * a + k)).1) +
      ofCoords fun a => (depositOf t τ (Pi.single Output.part δ : OutputShares) (377 * a + k)).1 := by
    rw [← map_add]; exact congrArg _ (funext fun a => by rw [term_add]; rfl)
  have y (k : ℕ) : (ofCoords fun a => (K' .part (128 * a + k)).1) = (ofCoords fun a => (K .part (128 * a + k)).1) +
      ofCoords fun a => ((Pi.single Output.part δ : OutputShares) .part (128 * a + k)).1 := by
    rw [← map_add, update_self, Pi.single_eq_same]; rfl
  have z : (MacField.wide ((Pi.single Output.part δ : OutputShares) .macKeys)).1 = 0 := by
    rw [Pi.single_eq_of_ne (show Output.macKeys ≠ Output.part from nofun)]; exact map_zero ofCoords
  unfold testGap; dsimp only
  simp only [x, y, z, update_of_ne (show Output.macKeys ≠ Output.part from nofun), smul_add, sum_add_distrib, smul_zero, mul_sub, mul_add,
    mul_zero]
  abel
theorem narrow_add (a b : MacField.K) (k : ℕ) : MacField.narrow (a + b, 0) k = MacField.narrow (a, 0) k + MacField.narrow (b, 0) k := by
  simp only [MacField.narrow, map_add, map_zero, Prod.mk_add_mk]; unfold nth; split_ifs <;> simp
theorem gv_add (d c ts w) (g : ℕ) : fieldGv t d c ts w K τ g + ofQ (fun k => (depositOf t τ (Pi.single Output.part δ : OutputShares) k).2) g =
    fieldGv t d c ts w K' τ g := by
  have a : testShare t d ((c τ).getD 0) τ K' = testShare t d ((c τ).getD 0) τ K := by
    simp only [testShare, update_of_ne (show Output.cross τ ≠ Output.part from nofun), update_of_ne (show Output.nonce τ ≠ Output.part from nofun),
      update_of_ne (show Output.key ≠ Output.part from nofun), update_of_ne (show Output.noise τ ≠ Output.part from nofun)]
  simp only [fieldGv, a, term_add, macOf, update_of_ne (show Output.macKeys ≠ Output.part from nofun), ofP, ofQ, Pi.add_apply, Prod.mk_add_mk,
    Prod.snd_sub, Prod.snd_add]
  exact Prod.ext (add_zero _) (by dsimp only; abel)
theorem acc_add (c live x) (g : ℕ) : fieldAcc t c live x K τ g + (MacField.narrow (testGap t ((c τ).getD 0) ((gvOf live x τ).getD 0) τ
    (Pi.single Output.part δ : OutputShares), 0) + ofQ fun k => (depositOf t τ (Pi.single Output.part δ : OutputShares) (8 + k)).2) g = fieldAcc t c live x K' τ g := by
  simp only [fieldAcc, gap_add, term_add, macTimes, macOf, update_of_ne (show Output.macKeys ≠ Output.part from nofun), Pi.add_apply,
    add_sub_right_comm, narrow_add, ofQ, Prod.snd_add]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
theorem shut_add (c live y) (g : ℕ) : fieldShut t c live y K τ g + skip (1508, 0) (depositOf t τ (Pi.single Output.part δ : OutputShares)) g =
    fieldShut t c live y K' τ g := by
  have a : lifted ((c τ).getD 0) τ K' = lifted ((c τ).getD 0) τ K := by
    simp only [lifted, update_of_ne (show Output.nonce τ ≠ Output.part from nofun), update_of_ne (show Output.key ≠ Output.part from nofun)]
  simp only [fieldShut, a, macTimes, macOf, update_of_ne (show Output.macKeys ≠ Output.part from nofun), Pi.add_apply, skip, term_add]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
end MoulinHelped.DepositPad
