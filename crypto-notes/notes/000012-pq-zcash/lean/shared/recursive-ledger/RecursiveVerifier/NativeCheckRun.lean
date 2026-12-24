import RecursiveVerifier.NativeCheck
import RecursiveVerifier.NodeFoldRun
import RecursiveVerifier.EvaluatorTables
/-! The native check gives the header's run, an accepted run of VL on the listed calls, and a true accumulator. -/
set_option linter.deprecated false
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField RecursiveVerifier.Tag ProductDecider
open TowerProofs (mle)
theorem φ_fE (ρ x) : φ (fE ρ x) = ev ρ x := rfl
theorem ls_fs (ρ l) : ls (fs ρ l) = vs ρ l := by simp only [ls, fs, vs, List.map_map]; rfl
theorem fs_get (ρ l) (i : ℕ) : φ (fs ρ l)[i]! = fn ρ l i := by rw [← ls_get, ls_fs, fn_vs]
theorem fs_len (ρ l) : (fs ρ l).size = l.length := by simp [fs]
theorem env_v (c m σ) {i} (h : i < 9000) : (FrameRows.v i).v (env c m σ) = m.getD i 0 := if_pos h
variable {c : Cf} {N : Nd} {S : Shp} {k : ByteArray} {C : ℕ → ByteArray} {m : List K} {pf : Array K} {r d : ℕ} {Y : Type} {sh : Y → Sh} {ok : ∀ x, (sh x).ok} {dm : ∀ x y, (sh x).dm = (sh y).dm → x = y} {hr : r < 256} {x : Y}
  (f : FitShape S) (e : sh x = S.sh d) (rk : m.getD 1 0 = .ofNat 64 r) (n : N.n ≤ 256 ∧ 12 ≤ N.nb) (kk : kOk k = true) (o : cOk (C (m.getD 0 0).toNat) S.zb S.nb = true) {B : ℕ → Cu → Prop}
  {F : List K → ByteArray} (hF : ∀ y, y.getD 5 0 = m.getD 0 0 → F y = C (m.getD 0 0).toNat)
include f e rk n kk o hF
attribute [local irreducible] Wp in
theorem wp_top {ρ : Env} (l : m.length = N.n) (v : ∀ i < 9000, (FrameRows.v i).v ρ = m.getD i 0) : Wp ρ B (top N (sp S d)) fun y =>
    fE ρ y.2.1.v1 = v1n k (fE ρ y.2.1.z) (fE ρ y.2.1.al) (fs ρ y.2.1.xz) (fs ρ y.2.1.rl) (fs ρ y.2.1.s) → fE ρ y.2.2.2 = v2n (C (m.getD 0 0).toNat) (fs ρ y.2.1.cf) (fs ρ y.2.1.xz) (fs ρ y.2.2.1) →
    ∃ g : DD, (Tag.kh7 1 N.n (cD N.ka) (m.getD · 0)).Runs (BB ρ B 99) g ∧ ∃ w, (builtIop sh ok dm hr (.of (m.getD · 0) 2)).Acc (BB ρ B 0) x (S.VL (kr k) fun y => Gm (F y)) (1 :: g.l ++ [m.getD 0 0, m.getD 1 0, 0], w) := by
  have hm : vk ρ (hdr N 0) = m := by rw [vk, hdr, map_R, ← l]; exact (R_cg fun i u => by rw [Nat.zero_add, v i (by omega)]).trans (R_get m 0)
  unfold top
  wp wp_kh7 N.ka (by omega) (by rw [hdr, len_R]; exact ⟨by unfold Nd.n; omega, n.1⟩) with g, a
  wp wp_ver (w := ⟨0, FrameRows.v 1, d⟩) (ok := ok) (dm := dm) (hr := hr) (fun q r => mbL (kr k q r)) f e ((v 1 (by omega)).trans rk) _ _ with y, ⟨u, lw, t⟩
  rw [hm, show (hdr N 0).length = N.n from len_R ..] at a
  rw [show vk ρ (cs 1 :: g.l ++ [FrameRows.v 0, FrameRows.v 1, cs 0]) = 1 :: (D4 ρ g).l ++ [m.getD 0 0, m.getD 1 0, 0] by rw [← v 0 (by omega), ← v 1 (by omega)]; rfl,
    show D4 ρ (FrameRows.v4 2) = .of (m.getD · 0) 2 by simp only [TowerProofs.Rows.D.of]; rw [← v 2 (by omega), ← v _ (by omega), ← v _ (by omega), ← v _ (by omega)]; rfl] at t
  refine .pure fun v1 v2 => ⟨_, a, t (fun y q r => mgL (256 * S.zb) (Gm (F y) q r)) ?_ ?_⟩
  · have := (congrArg φ v1).trans (v1_eq kk S _ _ _ ((fs_len ..).trans u.rl) ((fs_len ..).trans u.s))
    simp only [φ_fE, ls_fs, fs_get] at this; exact this
  · have := (congrArg φ v2).trans (v2_eq o (frM S (fun q r => mbL (kr k q r)) fun q r => mgL (256 * S.zb) (Gm _ q r)) (fun _ _ => rfl) ((fs_len ..).trans lw) fun q v => by rw [fs_get, ls_fs]; exact u.cf.2 q v)
    rw [Fr.v2_eq] at this; rw [hF _ rfl]; simp only [φ_fE, ls_fs] at this; exact this
/-- The native check is sound for any compression function c; B holds of the listed calls -/
theorem nat_ok (h : natOk c N (sp S d) k C m pf = true) (hC : ∀ i, 0 < i → i < 2 ^ N.ib → ∃ zb nb, nb ≤ N.nb ∧ cOk (C i) zb nb = true) (b : ∀ u ∈ natCalls c N (sp S d) k C m pf, B u.1 u.2) {ρ : Env} (rc : ρ.c = c) : m.length = N.n ∧
    (∃ g : DD, (Tag.kh7 1 N.n (cD N.ka) (m.getD · 0)).Runs (BB ρ B 99) g ∧ ∃ w, (builtIop sh ok dm hr (.of (m.getD · 0) 2)).Acc (BB ρ B 0) x (S.VL (kr k) fun y => Gm (F y)) (1 :: g.l ++ [m.getD 0 0, m.getD 1 0, 0], w)) ∧
      dE (m.drop 10) N.pt = mle (R N.pt (dE (m.drop 10))) (Mx (N.nb + 2) N.nb (Mt k C)) := by
  have w := fun σ l => wp_top (ok := ok) (dm := dm) (hr := hr) (B := B) f e rk n kk o hF (ρ := env c m σ) l (fun _ => env_v c m σ) {}
  unfold natOk at h; unfold natCalls natEnv at b
  generalize (top N (sp S d)).run {} = y at *
  dsimp only at h; generalize fill c (sp S d) k C m pf y.2 = σ at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨l, -⟩, z⟩, v1⟩, v2⟩, dc⟩ := h
  subst rc
  refine ⟨l, w _ l ⟨z, fun u v => b _ (List.mem_map_of_mem v)⟩ v1 v2, ?_⟩
  have := decider_ok kk (by omega) hC dc
  simp only [f3, φ_tab] at this
  exact ((if_pos (Nat.lt_succ_self _)).symm.trans this).trans (congrArg (mle · _) (R_cg fun i v => if_pos (Nat.lt_succ_of_lt v)))
#print axioms nat_ok
end RecursiveVerifier.NodeText
