import Sylvanite.Spec.Math.Nizk.Key
import Sylvanite.Proof.Math.Nizk.KeyRel
import Sylvanite.Proof.Math.Nizk.Adapter
import Sylvanite.Proof.Math.Nizk.NumCheck
import Sylvanite.Proof.Math.Nizk.TailBSound
import Sylvanite.Proof.Math.PkCert.Privacy
import Sylvanite.Proof.Math.Projection.Front
import Sylvanite.Proof.Math.Renyi.Challenge
/-!
The key proof in the random-oracle model: extraction, zero knowledge given `z`, the revealed `z = R s + y` with its
guard matrix `R` of independent `Bin_1` entries, and the short coefficients of keys that pass the test.
-/
open ENNReal Matrix
namespace Sylvanite.Nizk.KeyCfg
open Math.PkCert Sylvanite.Neg KeyLayout
variable {P : Params} (c : KeyCfg P)

theorem card_digest : (Fintype.card Digest : ℝ≥0∞) = 2 ^ num(digestBits) := by
  have hw : Fintype.card Word = 2 ^ 64 := by
    rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
  rw [Fintype.card_fun, hw, Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- What an extracted witness satisfies. -/
def Rel (H : Hashes P) (pk : PubKey H) (A : P.MatA) (w : P.PkWit) : Prop :=
  w.Encrypts ⟨pk.mat, A⟩ ∧ c.C.Good w

variable {c} {lam a : ℕ} (ok : c.Ok lam a) (H : Hashes P)
include ok

theorem Ok.front_sound : (c.tail H).front.Sound
    (fun st W => Math.Projection.normSq ((c.guard).s st W) < c.C.B2.toNat) ((2 : ℝ≥0∞) ^ lam)⁻¹ :=
  Front.ofProj_sound_left _ _ ok.guard ok.rows (ok.cols.mul_left _) ok.blocksR

/-- The straight-line extractor. -/
noncomputable def ext : (c.sys H).L → PubKey H → P.MatA → (c.sys H).Proof → P.PkWit :=
  (TailB.rbr (ok.wf H) (ok.front_sound H) ok.num.thr).sysExt _ fun _ _ => c.wit

/-- **Extraction.** An accepted key proof yields a key witness with (K1*). -/
theorem sys_extracts : (c.sys H).Extracts (c.Rel H) (ext ok H)
    fun T => T * ((2 : ℝ≥0∞) ^ lam)⁻¹ + 3 * T ^ 2 / 2 ^ num(digestBits) := by
  have h := Iop.toSys_extracts (D := Digest) (tab := fun _ _ => c.table)
    (TailB.rbr (ok.wf H) (ok.front_sound H) ok.num.thr) (ok.wf H).pos
    (fun i _ => ok.num.eps_le _ _ _ _ le_rfl i) ok.num.epsQuery_le
    (wit := fun _ _ => c.wit) (RelW := c.Rel H) fun pk A W h => by
      obtain ⟨_, _, -, hB, -⟩ := ok.guard
      exact (rel_of_holds ok.layout h.2).good ok.fits
        (normSq_guard (st := (pk, A)) W ▸ by have := h.1; omega)
  have e := card_digest
  rwa [e] at h

/-- **Zero knowledge** given `z`. -/
theorem sim_zk : (sim ok H).ZK (c.Hon H) (2 * 2 ^ c.logD + 6 + 2 ^ 32 + 1)
    fun T => (4 * T + 3) / 2 ^ num(digestBits) := by
  have h := (TailB.hvzk (ok.wf H)).sysSim_zk (D := Digest) (tab := fun _ _ => c.table)
    (by show 2 ≤ 3; omega) (ok.wf H).pos ok.l_le (ok.hon H)
  refine ⟨h.len, fun st ctx w m hw T L hL D hD => Sampler.Close.mono
    (h.close st ctx w m hw T L hL D hD) ?_⟩
  have e := card_digest
  rw [e, ZMod.card]
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl
    (add_le_add ok.num.fresh_le le_rfl))) (mul_le_mul' le_rfl ok.num.hidden_le)) (le_of_eq ?_)
  rw [div_eq_mul_inv]; push_cast; ring

omit ok in
/-- The integer coefficients of the secret ring elements, in table order. -/
noncomputable def coefZ (w : P.PkWit) (j : Fin (ne P * P.N)) : ℤ :=
  coeff (Sum.elim (grp₀ w.Pr w.Pu) (Sum.elim (grp₁ w.Pv) fun b => P.incl (w.kt b))
    ((eIx P).symm (finProdFinEquiv.symm j).1)) (finProdFinEquiv.symm j).2

/-- The proof reveals `z = R s + y` modulo `q`. -/
theorem sim_proj (pk A w) (y : Fin c.J → ℤ) (x : Raw c.B) :
    (sim ok H).proj pk A w y x = fun i : Fin c.J =>
      (((x.binZ 0 c.J (ne P * P.N) *ᵥ coefZ w + y) i : ℤ) : ZMod P.q) := by
  have hs : ∀ j, (c.guard).s (pk, A) (c.table w y) j = (coefZ w j : ℤ) := fun j => by
    obtain ⟨⟨e, j⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨e, rfl⟩ := (eIx P).surjective e
    rw [guard_s, eltOf_table w y ok.layout, coefZ]
    simp only [Equiv.symm_apply_apply]
    rcases e with (e | e) | e | e <;> exact Math.PkCert.coeff_map _ _ _
  funext i
  refine (congrFun (Front.ofProj_proj c.guard c.noProj (pk, A) x (c.table w y))
    (Fin.castAdd 0 i)).trans ?_
  simp only [Fin.addCases_left, hs, table_mask, Raw.bin_eq, mulVec, dotProduct, Pi.add_apply]
  push_cast; rfl

/-- The guard matrix has independent `Bin_1` entries. -/
theorem sim_chal : (sim ok H).Dchal.map (fun x : Raw c.B => x.binZ 0 c.J (ne P * P.N))
    = Privacy.binMat Sampler.pairDiff (Fin c.J) (Fin (ne P * P.N)) := by
  have := congrArg (PMF.map Prod.fst) (Raw.law_bin (B := c.B) (J₁ := 0) (c₁ := 0) ok.rows
    (ok.cols.mul_left (ne P)) (by simp) (by simp) ok.blocksR (by simp))
  rw [PMF.map_comp, PMF.map_bind] at this
  refine this.trans ?_
  simp only [PMF.map_comp, Function.comp_def]
  conv_rhs => rw [← PMF.bind_pure (Privacy.binMat _ _ _)]
  congr 1; funext R; exact PMF.map_const _ _

omit ok in
/-- Keys that pass the test have short coefficient vectors. -/
theorem sum_coefZ_le {w : P.PkWit} (h : c.C.Test w) :
    ∑ j, coefZ w j ^ 2 ≤ c.C.g₀.F2 + c.C.g₁.F2 + c.C.g₂.F2 := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← (eIx P).sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := Fin P.m × P.Col), add_assoc]
  simp only [coefZ, Equiv.symm_apply_apply]
  exact add_le_add h.1.le.1 (add_le_add h.2.1.le.1 h.2.2.le.1)

end Sylvanite.Nizk.KeyCfg
