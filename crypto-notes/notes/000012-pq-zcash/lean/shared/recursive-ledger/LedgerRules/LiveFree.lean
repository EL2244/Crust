import LedgerRules.LiveHist
/-! An instance with no collision at all (words are naturals), so hypotheses NC, NumInj, Gap.Ord can be met together;
    and a non-vacuity example for the gap rows. -/
namespace LedgerRules.ChainCircuits
open Safe
def prN (a b : Nat) : Nat := (a + b) * (a + b) + a
theorem prN_inj {a b c d} (h : prN a b = prN c d) : a = c ∧ b = d := by
  have k : ∀ {a b c d : Nat}, a + b < c + d → prN a b < prN c d := fun {a b c d} l => by
    have := Nat.mul_le_mul (Nat.succ_le_of_lt l) (Nat.succ_le_of_lt l)
    simp only [Nat.succ_mul, Nat.mul_succ] at this; unfold prN; omega
  have e : a + b = c + d := Nat.le_antisymm (Nat.le_of_not_lt fun l => by have := k l; omega)
    (Nat.le_of_not_lt fun l => by have := k l; omega)
  unfold prN at h; rw [e] at h; omega
def encN : List Nat → Nat | [] => 0 | x :: r => prN x (encN r) + 1
theorem encN_inj : ∀ {xs ys}, encN xs = encN ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encN] at h
  | _ :: _, [], h => by simp [encN] at h
  | _ :: _, _ :: _, h => by have := prN_inj (Nat.succ.inj h); rw [this.1, encN_inj this.2]
/-- hashes are odd, numbers are even -/
def natOps : Ops Nat where
  H t xs := 2 * prN (2 * t) (encN xs) + 1
  num z := 2 * z.toNat
  lt a b := a < b
theorem natOps_zero : zero natOps = 0 := by decide
theorem natOps_nc (D) : NC natOps.H (zero natOps) D := by
  refine ⟨fun a _ b _ e => ?_, fun a _ e => by rw [natOps_zero] at e; simp [natOps] at e⟩
  have := prN_inj (show prN (2 * a.1) (encN a.2) = prN (2 * b.1) (encN b.2) by simp only [natOps] at e; omega)
  exact Prod.ext (by omega) (encN_inj this.2)
theorem natOps_num : Safe.NumInj natOps := fun a b _ _ e => by simp only [natOps] at e; omega
theorem natOps_ord : Gap.Ord natOps.lt :=
  ⟨fun a => by simp [natOps], fun a b c => by simp only [natOps, decide_eq_true_eq]; omega,
   fun a b => by simp only [natOps, decide_eq_true_eq]; omega⟩

def exP : Par := { C := 2, lgE := 1, L := 1, dI := 3, dH := 4, MAX := 10, maxN := 2, room := 5 }
theorem exP_ok : exP.Ok := by constructor <;> first | exact fun _ => rfl | decide
/-- the example parameters with a lag -/
def exL : Par := { exP with lgE := 2, L := 0, lag := 2 }
theorem exL_ok : exL.Ok := by constructor <;> first | exact fun _ => rfl | decide
/-- the index turns lag blocks after the seam; a note of block 4 (epoch 1) lies under anchor 5 of index 0 -/
example : (List.range 12).map exL.x = [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2] ∧ (List.range 12).filter exL.turn = [6, 10] ∧
    4 / exL.E = exL.x 5 + 1 := by decide
/-- all hypotheses of gapChk_sound hold together, with reads in non-empty files, for both windows -/
example (two : Bool) : ∃ rows, (∀ r ∈ rows, r.shape = gapShape exP) ∧ exP.ok (gapChk exP two (val natOps)
    (hrOf natOps exP [[2], [4, 6], [], [8]]) (.ofNat (4 + two.toNat)) [(true, 5, 0), (true, 7, 1)] rows) = true := by
  obtain ⟨rows, h⟩ := Option.isSome_iff_exists.1 (gap_build_some natOps exP two natOps_ord (K := 8)
    (files := [[2], [4, 6], [], [8]]) (ps := [(true, 5, 0), (true, 7, 1)]) (x := 4 + two.toNat) (by cases two <;> decide)
    fun p _ _ w _ m => by
      have odd : nfAt natOps exP p.2.1 w % 2 = 1 := by show (2 * _ + 1) % 2 = 1; omega
      generalize nfAt natOps exP p.2.1 w = y at odd m
      match w, m with
      | 0, m | 1, m | 2, m | 3, m | _ + 4, m => simp at m <;> omega)
  have := gap_build_ok natOps exP two exP_ok (by simp) (by decide) (by decide) rfl (by cases two <;> decide) h
  exact ⟨rows, fun r m => (List.eq_replicate_iff.1 this.1).2 _ (List.mem_map_of_mem m), this.2⟩
end LedgerRules.ChainCircuits
