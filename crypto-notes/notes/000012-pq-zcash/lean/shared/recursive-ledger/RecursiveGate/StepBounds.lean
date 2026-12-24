import LedgerRules.StepBounds
import LedgerRules.RegistryIds
import RecursiveGate.Shape
import WalletProgram.StepBounds
/-! Counts at the places where they are used. -/
set_option maxRecDepth 100000
namespace StepBounds
open LedgerRules LedgerRules.ChainCircuits CompiledCircuits RecursiveGate DerivationTables

section
open RecursiveVerifier NodeText.WideChildren List
/-- what the test of a shape asks of the certificate that the search returns -/
def Found (n : RecursiveVerifier.Ln) : Prop := let N := n.t * 2 ^ n.d
  n.B + n.L * 2 ≤ 2 ^ 60 ∧ CorrAgreeCount.Cert N (n.k - 1) n.a n.cm n.cb n.cH ∧ CorrAgreeCount.bound N (n.k - 1) n.a n.cb n.cH ≤ n.B
/-- candidate i of the search: bound and certificate -/
def cand (n D a i : ℕ) : ℕ × ℕ × ℕ × ℕ := let m := i / 2 + 1; let B := m * a / D - i % 2
  let H := max ((n * m + 3 * (m * a) * B * (B + 1) - (D * B * (B + 1) * (2 * B + 1) + n * m ^ 3)) / (6 * (B + 1) * (m * a) - (3 * n * m * (m + 1) + 3 * D * B * (B + 1)))) (max B m)
  (CorrAgreeCount.bound n D a B H, m, B, H)
abbrev Fits (n D a i : ℕ) : Prop := let c := cand n D a i; CorrAgreeCount.Cert n D a c.2.1 c.2.2.1 c.2.2.2
def best (n D a : ℕ) (l : List ℕ) (y : ℕ × ℕ × ℕ × ℕ) := l.foldl (fun y i => if (cand n D a i).1 < y.1 ∧ Fits n D a i then cand n D a i else y) y
theorem best_spec (n D a) : ∀ l y, (best n D a l y).1 ≤ y.1 ∧ (∀ i ∈ l, Fits n D a i → (best n D a l y).1 ≤ (cand n D a i).1) ∧
    (best n D a l y = y ∨ ∃ i, Fits n D a i ∧ best n D a l y = cand n D a i)
  | [], _ => ⟨le_rfl, nofun, .inl rfl⟩
  | j :: l, y => by
    by_cases c : (cand n D a j).1 < y.1 ∧ Fits n D a j
    · have e : best n D a (j :: l) y = best n D a l (cand n D a j) := congrArg (best n D a l) (if_pos c)
      have ⟨p, q, r⟩ := best_spec n D a l (cand n D a j); rw [e]
      exact ⟨p.trans c.1.le, forall_mem_cons.2 ⟨fun _ => p, q⟩, .inr (r.elim (⟨j, c.2, ·⟩) id)⟩
    · have e : best n D a (j :: l) y = best n D a l y := congrArg (best n D a l) (if_neg c)
      have ⟨p, q, r⟩ := best_spec n D a l y; rw [e]
      exact ⟨p, forall_mem_cons.2 ⟨fun f => p.trans (Nat.le_of_not_lt fun h => c ⟨h, f⟩), q⟩, r⟩
/-- one of these candidates fits the level -/
def hinted (n : RecursiveVerifier.Ln) : Bool := [74, 75, 330, 331, 414, 415, 586, 587, 668, 669].any fun i =>
  Fits (n.t * 2 ^ n.d) (n.k - 1) n.a i ∧ (cand (n.t * 2 ^ n.d) (n.k - 1) n.a i).1 + n.L * 2 ≤ 2 ^ 60
def Best (l : List ℕ) (n : RecursiveVerifier.Ln) : Prop := (n.B, n.cm, n.cb, n.cH) = best (n.t * 2 ^ n.d) (n.k - 1) n.a l (2 ^ 64, 0, 0, 0)
theorem found_of {n} (u : Best (range 4000) n) (h : hinted n = true) : Found n := by
  unfold Best at u
  obtain ⟨i, m, f⟩ := any_eq_true.1 h; obtain ⟨f, b⟩ := of_decide_eq_true f
  have ⟨_, q, r⟩ := best_spec (n.t * 2 ^ n.d) (n.k - 1) n.a (range 4000) (2 ^ 64, 0, 0, 0); rw [← u] at q r
  have l : n.B ≤ _ := q i (mem_range.2 ((by decide : ∀ i ∈ [74, 75, 330, 331, 414, 415, 586, 587, 668, 669], i < 4000) i m)) f
  obtain r | ⟨j, g, r⟩ := r
  · have : n.B = 2 ^ 64 := congrArg (·.1) r
    omega
  · unfold Fits at g; rw [← r] at g
    have v : (cand (n.t * 2 ^ n.d) (n.k - 1) n.a j).1 = CorrAgreeCount.bound (n.t * 2 ^ n.d) (n.k - 1) n.a (cand (n.t * 2 ^ n.d) (n.k - 1) n.a j).2.2.1 (cand (n.t * 2 ^ n.d) (n.k - 1) n.a j).2.2.2 := rfl
    rw [← r] at v; exact ⟨by omega, g, v.ge⟩
theorem fold_best (n D a l y) : foldl (fun y i => let m := i / 2 + 1; let B := m * a / D - i % 2
    let H := max ((n * m + 3 * (m * a) * B * (B + 1) - (D * B * (B + 1) * (2 * B + 1) + n * m ^ 3)) / (6 * (B + 1) * (m * a) - (3 * n * m * (m + 1) + 3 * D * B * (B + 1)))) (max B m); let b := CorrAgreeCount.bound n D a B H
    if b < y.1 ∧ CorrAgreeCount.Cert n D a m B H then (b, m, B, H) else y) y l = best n D a l y :=
  congrArg (foldl · y l) (funext fun _ => funext fun _ => if_congr Iff.rfl rfl rfl)
theorem best_mk {R d t g k m a L l z} (h : z = best (t * 2 ^ d) (k - 1) a l (2 ^ 64, 0, 0, 0)) : Best l ⟨R, d, t, g, k, m, a, L, z.1, z.2.1, z.2.2.1, z.2.2.2⟩ := by
  subst h; rfl
theorem crt_found {x k e} : hinted (crt x k e) = true → Found (crt x k e) := found_of (best_mk (fold_best ..))
attribute [local irreducible] crt hinted Found
theorem levels_found (k z) : ∀ l, (lvOf k z l).all hinted = true → ∀ n ∈ lvOf k z l, Found n
  | [], _ => nofun
  | _ :: l, h => have ⟨a, b⟩ := Bool.and_eq_true_iff.1 h; forall_mem_cons.2 ⟨crt_found a, levels_found k z l b⟩
/-- The search among 4,000 certificates succeeds at every level of the shapes of shpBuilt. -/
theorem certificates : ∀ i ∈ ids, let e := Shp.shape i; ∀ n ∈ lvOf (e[6]! % 2 ^ 32) (mJ e) (lqOf e), Found n := fun i m =>
  levels_found _ _ _ ((by decide +kernel : ∀ i ∈ ids, let e := Shp.shape i; (lvOf (e[6]! % 2 ^ 32) (mJ e) (lqOf e)).all hinted = true) i m)
end

open LedgerRules.ChainCircuits.TransparentLane in
/-- Height 7 holds an account of up to 127 keys, with the leaf for its view root. -/
theorem view_keys (net o z vr) (f : z.keys.length < 128) {h} (l : 7 ≤ h) : let ws := (view net o z vr).ws
    troot net 5 h ws = troot net 5 7 ws ∧ ∀ i, tpath net 5 h ws i = tpath net 5 7 ws i := by
  have : (view net o z vr).ws.length ≤ 2 ^ 7 := by simp only [view, List.length_append, List.length_map]; split <;> simp <;> omega
  exact ⟨keys_root net 5 7 h _ this l, fun i => keys_path net 5 7 h _ i this l⟩
#print axioms certificates
#print axioms view_keys
end StepBounds
