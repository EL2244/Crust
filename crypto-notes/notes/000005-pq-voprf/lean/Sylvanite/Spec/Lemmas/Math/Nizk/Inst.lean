import Sylvanite.Spec.Nizk.Inst
import Sylvanite.Spec.Lemmas.Math.Nizk.Prob
import Sylvanite.Spec.Lemmas.Math.Nizk.TailBAlg
import Sylvanite.Spec.Lemmas.Math.Sampler.Positions
import Sylvanite.Spec.Lemmas.Math.Sampler.Bin1
import Sylvanite.Spec.Math.Ntt
/-!
Challenges drawn from uniform streams are sub-uniform and rarely rejected, the evaluation points are distinct and
nonzero, and the two tails built from streams are well formed under bounds on the parameters.
-/
open ENNReal
namespace Sylvanite.Nizk
open Privacy Sampler

variable {B : ℕ}

/-- A sampler run on one stream of a uniform raw challenge sees uniform words. -/
theorem Raw.pr_run {α : Type} {p : Sampler α} {n : ℕ} (h : Reads p n) (hB : n ≤ 17 * B)
    (sid : Fin 2) (E : α → Prop) :
    Pr (U (Raw B)) (fun x => E (p.run (x.stream sid)).1) = Pr p.dist E := by
  rw [← h.uniform_run_blocks hB, Pr_map]
  exact Pr_U_coord sid fun y : Fin B → Block => E (p.run (Hash.flat (extend y))).1

theorem SubUnif.map {X C C' : Type} [Fintype X] [Nonempty X] [Fintype C] [Fintype C']
    {f : X → Option C} (h : SubUnif f) (e : C ≃ C') : SubUnif fun x => (f x).map e := by
  intro c
  rw [← Fintype.card_congr e]
  refine (Pr_mono' _ fun x hx => ?_).trans (h (e.symm c))
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hx
  simpa using ha

section
variable {q bits : ℕ} [NeZero q]

theorem Raw.unif_subUnif (hq : q ≤ 2 ^ bits) (hb : bits ≤ 64) {n : ℕ} (hB : n * 256 ≤ 17 * B) :
    SubUnif (Raw.unif (B := B) q bits n) := by
  intro c
  refine (Raw.pr_run (reads_vec q bits n) hB 0 (· = some c)).trans_le ?_
  rw [Pr_eq_apply]
  simpa using vec_some_le hq hb n c

omit [NeZero q] in
theorem Raw.unif_none (hb : bits ≤ 64) (h2 : 2 ^ bits ≤ 2 * q) {n : ℕ} (hB : n * 256 ≤ 17 * B) :
    Pr (U (Raw B)) (fun x => x.unif q bits n = none) ≤ n * (2 ^ 256)⁻¹ := by
  refine (Raw.pr_run (reads_vec q bits n) hB 0 (· = none)).trans_le ?_
  rw [Pr_eq_apply]
  exact (vec_none_le hb n).trans (by gcongr; exact rej_le_half h2)

theorem Raw.mat_subUnif (hq : q ≤ 2 ^ bits) (hb : bits ≤ 64) {r n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (ix : ι ≃ Fin n) (hB : r * n * 256 ≤ 17 * B) :
    SubUnif (Raw.mat (B := B) q bits r ix) :=
  (Raw.unif_subUnif hq hb hB).map
    ((Equiv.arrowCongr (((Equiv.refl _).prodCongr ix).trans finProdFinEquiv).symm
      (Equiv.refl _)).trans (Equiv.curry _ _ _))

end

theorem Raw.posOk {g logN l : ℕ} (hg : g ≤ 64) (hN : logN ≤ 64) (hB : l * 256 + 1 ≤ 17 * B) :
    PosOk (Raw.grind (B := B) g) (Raw.pos g logN l) logN l g where
  shape x S h := by
    obtain ⟨-, h1, h2⟩ := run_queries h
    exact ⟨h2, h1.1, h1.2⟩
  unif S := by
    refine (Pr_mono' _ fun x hx => hx.2).trans ?_
    refine (Raw.pr_run (reads_queries g logN l) hB 0 (· = some S)).trans_le ?_
    rw [Pr_eq_apply]
    refine (queries_some_le hg hN l S).trans_eq ?_
    rw [Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
    simp

/-! ### Evaluation points -/

section
variable {F : Type} [Field F] {logn : ℕ} {ψ : F}

theorem nttPoint_injOn (h2 : (-1 : F) ≠ 1) (h : ψ ^ 2 ^ logn = -1) :
    Set.InjOn (nttPoint logn ψ) (Finset.range (2 ^ logn)) := fun _ hi _ hj e =>
  nttPoint_inj h2 h (by simpa using hi) (by simpa using hj) e

theorem nttPoint_ne_zero (h : ψ ^ 2 ^ logn = -1) (i : ℕ) : nttPoint logn ψ i ≠ 0 := by
  intro e
  have := Neg.nttPoint_pow logn h i
  rw [e, zero_pow (by positivity)] at this
  simp at this

/-- A root of `X^(2^logk) + 1` is not a root of `X^(2^logn) + 1` for `logk < logn`. -/
theorem nttPoint_ne_of_lt (h2 : (-1 : F) ≠ 1) (h : ψ ^ 2 ^ logn = -1) {logk : ℕ} {y : F}
    (hy : y ^ 2 ^ logk = -1) (hk : logk < logn) (i : ℕ) : nttPoint logn ψ i ≠ y := by
  intro e
  have := Neg.nttPoint_pow logn h i
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [e, add_assoc, pow_add, pow_mul, hy, pow_succ, mul_comm, pow_mul] at this
  exact h2 (by simpa using this.symm)
end

theorem neg_one_ne_one {q : ℕ} [Fact q.Prime] (h : q ≠ 2) : (-1 : ZMod q) ≠ 1 := by
  have : Fact (2 < q) := ⟨lt_of_le_of_ne (Fact.out : q.Prime).two_le h.symm⟩
  exact ZMod.neg_one_ne_one

/-! ### The two tails -/

variable {q : ℕ} [Fact q.Prime] {St : Type}

section
variable {K : Type} [Field K] [Algebra (ZMod q) K] [Fintype K] {m k e nz : ℕ}
  {bits logN μ l η g : ℕ} (basis : Module.Basis (Fin e) (ZMod q) K)

theorem TailA.ofStreams_wf {ψ : ZMod q} (front : Front (ZMod q) St (Raw B) m k nz)
    (hq2 : q ≠ 2) (hq : q ≤ 2 ^ bits) (hb : bits ≤ 64) (hg : g ≤ 64) (hN : logN ≤ 64)
    (hψ : ψ ^ 2 ^ logN = -1) (hμ : 1 ≤ μ) (hcube : m + 2 * μ ≤ 2 ^ μ) (hk : 2 * μ ≤ k)
    (hBΓ : η * (m + e + e) * 256 ≤ 17 * B) (hBγ : e * nz * 256 ≤ 17 * B)
    (hBr : e * 256 ≤ 17 * B) (hBp : l * 256 + 1 ≤ 17 * B) :
    (TailA.ofStreams B bits logN μ l η g basis (nttPoint logN ψ) front).Wf g where
  mu_pos := hμ
  cube := hcube
  cols := hk
  pt_inj := nttPoint_injOn (neg_one_ne_one hq2) hψ
  pt_ne i _ := nttPoint_ne_zero hψ i
  uΓ := by
    convert Raw.mat_subUnif hq hb (TailA.rowIx m e) hBΓ
    rfl
  uγ := by
    convert (Raw.mat_subUnif hq hb (Equiv.refl (Fin nz)) hBγ).map
      ((Equiv.piComm _).trans (Equiv.piCongrRight fun _ => basis.equivFun.symm.toEquiv))
    rfl
  ur := by
    convert (Raw.unif_subUnif hq hb hBr).map basis.equivFun.symm.toEquiv
    rfl
  pos := Raw.posOk hg hN hBp

omit [Fintype K] in
/-- The sampler of a sumcheck challenge rarely fails. -/
theorem TailA.ofStreams_decr_none (pt : ℕ → ZMod q) (front : Front (ZMod q) St (Raw B) m k nz)
    (hb : bits ≤ 64) (h2 : 2 ^ bits ≤ 2 * q) (hBr : e * 256 ≤ 17 * B) :
    Pr (U (Raw B)) (fun x => (TailA.ofStreams B bits logN μ l η g basis pt front).decr x = none)
      ≤ e * (2 ^ 256)⁻¹ :=
  (Pr_mono' _ fun _ hx => Option.map_eq_none_iff.1 hx).trans (Raw.unif_none hb h2 hBr)
end

/-- The parameters of SPEC 8.3: `k = 2^logk`, `dq = 2 (k + l) + k - 1`, `nb = ⌈(dq - k - l) / k⌉`. -/
theorem TailB.ofStreams_wf {Grp : Type} {m k nz nc bits logN logk l η ρ nb dq g : ℕ}
    {ψ ψk : ZMod q} (front : Front (ZMod q) St (Raw B) m k nz)
    (quad : Quad (ZMod q) St (Fin nc) Grp m k)
    (hq2 : q ≠ 2) (hq : q ≤ 2 ^ bits) (hb : bits ≤ 64) (hg : g ≤ 64) (hN : logN ≤ 64)
    (hψ : ψ ^ 2 ^ logN = -1) (hψk : ψk ^ 2 ^ logk = -1) (hk : k = 2 ^ logk) (hlt : logk < logN)
    (hdq : dq = 2 * (k + l) + (k - 1)) (hnb : nb = (dq - (k + l) + k - 1) / k)
    (hBΓ : η * (m + ρ * nb + ρ) * 256 ≤ 17 * B) (hBβ : ρ * (nz + nc) * 256 ≤ 17 * B)
    (hBp : l * 256 + 1 ≤ 17 * B) :
    (TailB.ofStreams B bits logN l η ρ nb dq g (nttPoint logN ψ)
      (fun c : Fin k => nttPoint logk ψk c) front quad).Wf g := by
  have hk0 : 0 < k := hk ▸ Nat.two_pow_pos _
  have h2 := neg_one_ne_one hq2
  subst hnb
  obtain ⟨s1, s2, s3⟩ := TailB.spec_shifts (k := k) (d := k + l) (dq := dq) hk0 (by omega)
    (fun u => min ((u + 1) * k) (dq - (k + l))) fun _ => rfl
  exact
  { k_ne := by
      have : (2 : ZMod q) ≠ 0 := fun h => h2 (by linear_combination -h)
      rw [hk]; push_cast; exact pow_ne_zero _ this
    ω_inj := fun a b e => Fin.ext (nttPoint_inj h2 hψk (hk ▸ a.2) (hk ▸ b.2) e)
    pt_inj := nttPoint_injOn h2 hψ
    pt_ne := fun i _ => nttPoint_ne_zero hψ i
    pt_off := fun i _ c => nttPoint_ne_of_lt h2 hψ (Neg.nttPoint_pow logk hψk c) hlt i
    deg_lin := by omega
    deg_quad := .inr hdq.ge
    shift_le := s1
    shift_prev := s2
    shift_top := s3
    uΓ := by
      convert Raw.mat_subUnif hq hb (TailB.rowIx m ρ _) hBΓ
      rfl
    uβ := by
      convert Raw.mat_subUnif hq hb finSumFinEquiv hBβ
      rfl
    pos := Raw.posOk hg hN hBp }

end Sylvanite.Nizk
