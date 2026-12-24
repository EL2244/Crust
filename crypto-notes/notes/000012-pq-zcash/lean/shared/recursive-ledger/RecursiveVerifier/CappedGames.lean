import RecursiveVerifier.FoldLayout
import RecursiveVerifier.Fold
import RecursiveVerifier.CertifiedShapeStep
/-! The two games of the capped recursive design: the step at rank r, and FOLD. -/
open Finset Classical
namespace RecursiveVerifier
open TowerProofs TowerField TowerProofs.Rows Tag
/-- the layout of a shape with domain number dm -/
def Shp.sh (s : Shp) (dm : ℕ) : Sh := ⟨dm, segs s.zk (s.nb + 8) s.k0 s.kk s.mm s.li (s.mm + s.mq) (if s.zk then s.R + 2 + s.ns else 0) (2 ^ s.mm * s.H + s.r) s.H (2 ^ s.mm * (s.H + 3) - 1),
  ([s.t0, s.t1].getD · 0), ([s.d0, s.d1].getD · 0), ([s.ns + s.R + 3 * s.zk.toNat, 3 * 2 ^ s.kk].getD · 0)⟩
/-- pool shape, list shape, seal -/
def sp (i : Fin 3) : Shp := ![shZ, shY, shS] i
theorem sp_ok (i) : (sp i).ok := by fin_cases i; exacts [shapes_ok.1, shapes_ok.2.1, shapes_ok.2.2.1]
theorem sh0 : ∀ i, ((sp i).sh 0).ok ∧ ((sp i).sh 0).okShape ∧ ((sp i).sh 0).okClosed := by decide +kernel
variable (dm : Fin 3 → Fin 256) (i : Function.Injective dm) {r : ℕ} (hr : r < 256) (key : D)
@[reducible] def lay : Lay := builtIop (fun y => (sp y).sh (dm y)) (fun y => ⟨(dm y).2, (sh0 y).1.2⟩) (fun _ _ e => i (Fin.ext e)) hr key
/-- The step at rank r, all Q calls: every proof of the three shapes that is accepted on calls of the log, with true claims, has words in the log that satisfy the rows of the circuit it names -/
theorem step_r {kl : ℕ → ℕ → List ℕ} (G : Fin 3 → List K → ℕ → ℕ → Lc) (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384) (hG : ∀ y x q r, ∀ e ∈ G y x q r, e.1 + 256 * (sp y).zb < 2 ^ ((sp y).nb + 8)) {Q : ℕ} (q : Q ≤ 2 ^ 131) :
    (bun (xo r)).ideal.Rare (¬ (lay dm i hr key).Know (fun y => (sp y).VL kl (G y)) (fun y => (sp y).Dec kl (G y)) ·) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 132) + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  step_rows (lay dm i hr key) sp sp_ok G hk hG q
namespace Tag.Fo
variable (f : Fo) (N : Fr FF HiddenFolds.Cl) (g b : ℕ) (m : List K) (d : ℕ → List K)
/-- element i after the id word of child j: v1, v2, mu, z, xz, al, rl, s, rw -/
noncomputable def E (j i : ℕ) : FF := dE (m.drop (f.cw * j + 5)) i
noncomputable def L (j o n : ℕ) : List FF := (List.range n).map fun i => f.E m j (o + i)
/-- element i of the accumulator in the header of child j -/
noncomputable def A (j i : ℕ) : FF := dE ((d (2 * j) ++ d (2 * j + 1)).drop 10) i
noncomputable def vv (i : ℕ) : FF := if i % 3 = 0 then A d (i / 3) f.pt else f.E m (i / 3) (i % 3 - 1)
noncomputable def ww (i : ℕ) : ℕ → FF := let j := i / 3; let n := N.nb + 8
  if i % 3 = 0 then eqT ((List.range f.pt).map (A d j)) else if i % 3 = 1 then N.w1 g b (f.E m j 3) (f.E m j (4 + n)) (f.L m j 4 n) (f.L m j (5 + n) 8) fun c => f.E m j (13 + n + c)
  else N.w2 g b ((m.getD (f.cw * j + 4) 0).toNat % 256) (f.E m j 2) (f.E m j (4 + n)) (f.L m j 4 n) (f.L m j (77 + n) n)
/-- the fold as the parent's rows run it; e = pads -/
noncomputable def V (d e : ℕ → List K) : IOP (List K) HiddenFolds.Cl (List K) (List K × FF × List FF × FF) := .send f.n fun m => (fld dE ch (dE (e 0 ++ e 1)) (3 * f.k) f.pt (f.vv m d)).andThen fun o => .ret (m, o)
/-- if the folded claim is true for the table M, so are the three claims of each child -/
def Tru (M : ℕ → FF) (d : ℕ → List K) (a : List K × FF × List FF × FF) : Prop :=
  a.2.2.2 = (∑ i ∈ range (3 * f.k), a.2.1 ^ i * mle a.2.2.1 (f.ww N g b a.1 d i)) * mle a.2.2.1 M → ∀ i < 3 * f.k, f.vv a.1 d i = ip f.pt (f.ww N g b a.1 d i) M
/-- what the three claims say -/
theorem claims {s Mt j} (e : f.pt = g + b + 8 + s) (l : 14 ≤ g ∧ N.nb + 2 ≤ g ∧ 6 ≤ b ∧ N.nb ≤ b ∧ 5 ≤ s) (h0 : ∀ q < 3, Mt q = N.Mb q) (h : ∀ i < 3, f.vv m d (3 * j + i) = ip f.pt (f.ww N g b m d (3 * j + i)) (Mx g b Mt)) :
    let n := N.nb + 8; let id := (m.getD (f.cw * j + 4) 0).toNat % 256
    A d j f.pt = mle ((List.range f.pt).map (A d j)) (Mx g b Mt) ∧ f.E m j 0 = ∑ c ∈ range 64, mle (f.L m j (5 + n) 8) (fun y => N.M (f.E m j 3) (f.E m j (4 + n)) (f.L m j 4 n) (y + 256 * c)) * f.E m j (13 + n + c) ∧
    (id < 2 ^ (s - 5) → f.E m j 1 = mle (f.L m j (77 + n) n) fun y => ∑ q ∈ range 32, N.cf (f.E m j 2) (f.E m j (4 + n)) (f.L m j 4 n) q * mle ((f.L m j 4 n).drop 6) (Mt (q + 32 * id) · y)) := by
  have a := h 0 (by omega); have c := h 1 (by omega); have u := h 2 (by omega)
  simp only [vv, ww, Nat.mul_add_mod, Nat.mul_add_div three_pos, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, Nat.reduceSub, add_zero, reduceIte, Nat.mul_mod_right, Nat.mul_div_cancel_left _ three_pos] at a c u
  refine ⟨by rw [a, mle_eq, List.length_map, List.length_range], by rw [c, e, Fr.w1_ip ⟨l.1, l.2.2.1, by omega⟩ h0 _ _ (by simp [L])], fun z => ?_⟩
  rw [u, e]; exact Fr.w2_ip (N := { N with Mg := fun q => Mt (q + 32 * _) }) ⟨l.2.2.2.2, z⟩ (fun _ _ => rfl) _ _ (by simp [L]; omega) (by simp [L]; omega)
theorem V_safe [Fintype HiddenFolds.Cl] (ok : f.ok) (M e) : (f.V d e).Safe (1 / 2 ^ 152) (fun _ => f.Tru N g b M d) [] := fun m => by
  have : ((3 * f.k + 2 : ℕ) : ℝ) ≤ 2 ^ 33 := by have := ok.2.2.2.1.2.2; exact_mod_cast (by omega : 3 * f.k + 2 ≤ 2 ^ 33)
  have dr : IP.Draw (1 / 2 ^ 152) ((3 * f.k + 2 : ℕ) / Fintype.card FF) ch := ch_le (by rw [HiddenFolds.card_FF]; exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num))
  exact IP.Safe.andThen (fld_safe dE (by positivity) dr (dE (e 0 ++ e 1)) f.pt (f.vv m d) M (f.ww N g b m d)) fun _ y => y
end Tag.Fo
/-- FOLD, all Q calls, all ranks and ids at once: no fold on calls of the log leads from a false claim to a true one, and headers bind (kh7_inj) -/
theorem fold_rare (fo : ℕ → Fo) (ok : ∀ i, (fo i).ok) (N : ℕ → Fr FF HiddenFolds.Cl) (g b : ℕ) (M : ℕ → FF) {Q : ℕ} (q : Q ≤ 2 ^ 131) :
    (bun xoF).ideal.Rare (fun D => ¬ ((fl fo ok key).Know (fun x => (fo x.2).V) (fun x d _ => (fo x.2).Tru (N x.2) g b M d) D ∧ (fl fo ok key).Bind D)) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 152) + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  @Lt.rare (fl fo ok key) _ _ _ _ (fun x d e => (fo x.2).V_safe (N x.2) g b d (ok _) M e) le_rfl _ q
/-- n ranks, FOLD at each rank but the lowest, the history child, collisions; each term at all Q calls -/
noncomputable def total (n Q : ℝ) : ℝ := n * (BlakeCipher.ρ * (Q * (1 / 2 ^ 132) + 1 / 2 * Q ^ 2 / 2 ^ 256)) + (n - 1) * (BlakeCipher.ρ * (Q * (1 / 2 ^ 152) + 1 / 2 * Q ^ 2 / 2 ^ 256)) + BlakeCipher.ρ * (Q * (1 / 2 ^ 140) + 1 / 2 * Q ^ 2 / 2 ^ 256) + 1 / 2 * Q ^ 2 / 2 ^ 256
theorem bits : total 21 (0.749 * 2 ^ 126) < 1 ∧ total 21 (0.76 * 2 ^ 108) < 1 / 2 ^ 20 := by simp only [total, BlakeCipher.ρ]; norm_num
#print axioms step_r
#print axioms fold_rare
#print axioms Tag.Fo.claims
end RecursiveVerifier
