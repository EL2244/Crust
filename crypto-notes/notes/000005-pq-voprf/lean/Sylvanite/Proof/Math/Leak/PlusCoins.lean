import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Leak.Plus
import Sylvanite.Proof.Math.Protocol.Instances
/-! The rejection pattern of a stream is independent of the values that are kept. -/
open ENNReal PMF
namespace Sylvanite
open Privacy Nizk

namespace Sampler
variable {α β : Type}

/-! ### The values are those of the plain samplers -/

theorem triesL_snd (f : Word → Option α) (t) :
    ((triesL f t).bind fun r => pure r.2) = tries f t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [triesL, tries, bind]
    congr 1; funext w
    cases f w with
    | some a => rfl
    | none => exact (bind_assoc' ..).trans ih

theorem manyL_snd (p : Sampler (Words × Option α)) (n) :
    ((manyL p n).bind fun r => pure r.2) = many (p.bind fun r => pure r.2) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [manyL, many, bind_assoc', ← ih]
    congr 1; funext ⟨l, o⟩
    cases o with
    | none => rfl
    | some a => simp only [bind_assoc', bind]

theorem vecL_snd (q bits n : ℕ) (f : (Fin n → ZMod q) → α) :
    ((vecL q bits n f).bind fun r => pure r.2) = (vec q bits n).bind fun o => pure (o.map f) := by
  simp only [vecL, vec, uniform, ← triesL_snd, ← manyL_snd, bind_assoc', bind, Option.map_map]
  rfl

theorem run_vecL (q bits n : ℕ) (f : (Fin n → ZMod q) → α) (s) :
    ((vecL q bits n f).run s).1 =
      (rejects q bits n s, (((vec q bits n).bind fun o => pure (o.map f)).run s).1) := by
  rw [← vecL_snd, run_bind, vecL, run_bind]; rfl

theorem reads_triesL (f : Word → Option α) (t) : Reads (triesL f t) t := by
  induction t with
  | zero => exact .pure _ _
  | succ t ih =>
    refine .word _ _ fun w => ?_
    split
    · exact .pure _ _
    · exact ih.bind (m := 0) fun _ => .pure _ _

theorem reads_manyL {p : Sampler (Words × Option α)} {c} (h : Reads p c) (n) :
    Reads (manyL p n) (n * c) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (_ * _)]
    refine h.bind fun ⟨l, o⟩ => ?_
    cases o with
    | none => exact .pure _ _
    | some a => exact ih.bind (m := 0) fun _ => .pure _ _

theorem reads_vecL (q bits n : ℕ) (f : (Fin n → ZMod q) → α) : Reads (vecL q bits n f) (n * 256) :=
  have h : Reads (uniformL q bits) 256 := reads_triesL _ cap
  ((reads_manyL h n).bind (m := 0) fun _ => .pure _ _).mono (Nat.add_zero _).le

/-! ### Independence -/

/-- A pattern and whether the sampler succeeds are drawn first, then a value from `ν`. -/
def Indep (μ : PMF (Words × Option α)) (ν : PMF α) : Prop :=
  ∃ π : PMF (Words × Bool), μ = π.bind fun x =>
    if x.2 then ν.map fun a => (x.1, some a) else PMF.pure (x.1, none)

theorem split_some (p : PMF (Option α)) (ν : PMF α) (k : ℝ≥0∞) (h : ∀ a, p (some a) = k * ν a) :
    p = (p.map Option.isSome).bind fun b => if b then ν.map some else PMF.pure none := by
  classical
  have hk : ∑' a, p (some a) = k := by simp [h, ENNReal.tsum_mul_left]
  rw [PMF.bind_map]
  ext o
  rw [bind_apply, ← (Equiv.optionEquivSumPUnit.{0} α).symm.tsum_eq, Summable.tsum_sum
    ENNReal.summable ENNReal.summable]
  cases o with
  | none => simp [map_apply]
  | some a =>
    have : (ν.map some) (some a) = ν a := by
      rw [map_apply, tsum_eq_single a] <;> simp +contextual [eq_comm]
    simp [this, ENNReal.tsum_mul_right, hk, h a]

theorem indep_triesL {f : Word → Option α} {ν : PMF α} {k : ℝ≥0∞}
    (h : ∀ a, once f (some a) = k * ν a) (t) : Indep (triesL f t).dist ν := by
  induction t with
  | zero => exact ⟨PMF.pure ([], false), by simp [triesL]⟩
  | succ t ih =>
    obtain ⟨π, e⟩ := ih
    refine ⟨((once f).map Option.isSome).bind fun b =>
      if b then PMF.pure ([[1]], true) else π.map fun x => ([0] :: x.1, x.2), ?_⟩
    have : (triesL f (t + 1)).dist = (once f).bind fun
        | some a => PMF.pure ([[1]], some a)
        | none => (triesL f t).dist.map fun r => ([0] :: r.1, r.2) := by
      rw [triesL, dist, once, PMF.bind_map]
      congr 1; funext w
      simp only [Function.comp]
      cases f w with
      | some a => rfl
      | none => exact dist_map _ _
    rw [this]
    conv_lhs => rw [split_some _ ν k h]
    simp only [PMF.bind_bind]
    congr 1; funext b
    cases b with
    | true => simp [PMF.bind_map, Function.comp_def]; rfl
    | false =>
      simp only [Bool.false_eq_true, if_false, PMF.pure_bind, e, PMF.bind_map, PMF.map_bind,
        Function.comp_def]
      congr 1; funext x
      split <;> simp [PMF.map_comp, PMF.pure_map, Function.comp_def]

/-- `n` independent values. -/
noncomputable def iid (ν : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | n + 1 => ν.bind fun a => (iid ν n).map (a :: ·)

theorem indep_manyL {p : Sampler (Words × Option α)} {ν : PMF α} (h : Indep p.dist ν) (n) :
    Indep (manyL p n).dist (iid ν n) := by
  obtain ⟨π, e⟩ := h
  induction n with
  | zero => exact ⟨PMF.pure ([], true), by simp [manyL, iid, PMF.pure_map]⟩
  | succ n ih =>
    obtain ⟨π', e'⟩ := ih
    refine ⟨π.bind fun x => if x.2 then π'.map fun y => (x.1 ++ y.1, y.2)
      else PMF.pure (x.1, false), ?_⟩
    rw [manyL, dist_bind, e, PMF.bind_bind, PMF.bind_bind]
    congr 1; funext x
    split
    · simp only [PMF.bind_map, Function.comp_def, dist_map, e', PMF.map_bind]
      rw [PMF.bind_comm]
      congr 1; funext y
      split
      · simp only [iid, PMF.map_bind, PMF.map_comp, Function.comp_def, Option.map_some]
      · simp [PMF.pure_map]
    · simp

theorem Indep.map {μ : PMF (Words × Option α)} {ν : PMF α} (h : Indep μ ν) (f : α → β) :
    Indep (μ.map fun o => (o.1, o.2.map f)) (ν.map f) := by
  obtain ⟨π, e⟩ := h
  refine ⟨π, ?_⟩
  rw [e, PMF.map_bind]
  congr 1; funext x
  split <;> simp [PMF.map_comp, PMF.pure_map, Function.comp_def]

theorem Indep.close {μ : PMF (Words × Option α)} {ν : PMF α} (h : Indep μ ν) :
    Close (μ.map Prod.snd none) μ ((μ.map Prod.fst).bind fun l => ν.map fun a => (l, some a)) := by
  obtain ⟨π, e⟩ := h
  have e1 : μ.map Prod.fst = π.map Prod.fst := by
    rw [e, PMF.map_bind, PMF.map]
    congr 1; funext x
    split
    · rw [PMF.map_comp]; exact PMF.map_const _ _
    · exact PMF.pure_map _ _
  have e2 : Pr π (fun x => x.2 = false) ≤ μ.map Prod.snd none := by
    rw [← Pr_eq_apply, Pr_map, e, Pr_bind, Pr_eq_tsum]
    refine ENNReal.tsum_le_tsum fun x => ?_
    split
    · rename_i h; simp [h]
    · exact zero_le
  rw [e1, PMF.bind_map]
  conv => enter [2]; rw [e]
  simpa using Close.bind_of_bad (ε := 0) _ e2 fun x hx => Close.of_eq (by simp_all)

theorem iid_toVec (q : ℕ) [NeZero q] (n : ℕ) :
    (iid ((uniformOfFintype (ZMod q)).map ZMod.val) n).map (toVec q n) =
      uniformOfFintype (Fin n → ZMod q) := by
  induction n with
  | zero =>
    ext x; simp [iid, PMF.pure_map, Subsingleton.elim x (toVec q 0 [])]
  | succ n ih =>
    rw [uniform_fin_succ, ← ih, iid, PMF.map_bind, PMF.bind_map]
    congr 1; funext a
    simp only [Function.comp_def, PMF.map_comp]
    congr 1; funext l i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [toVec]

theorem indep_vecL {q bits : ℕ} [NeZero q] (hq : q ≤ 2 ^ bits) (hb : bits ≤ 64) (n : ℕ)
    (f : (Fin n → ZMod q) → α) :
    Indep (vecL q bits n f).dist ((uniformOfFintype (Fin n → ZMod q)).map f) := by
  classical
  have h1 : Indep (uniformL q bits).dist ((uniformOfFintype (ZMod q)).map ZMod.val) := by
    refine indep_triesL (k := q / 2 ^ bits) (fun v => ?_) _
    rw [once_filter_some hb (· < q), map_apply]
    by_cases h : v < q
    · rw [if_pos ⟨h, h.trans_le hq⟩, tsum_eq_single (v : ZMod q)]
      · rw [if_pos (ZMod.val_cast_of_lt h).symm, uniformOfFintype_apply, ZMod.card, div_eq_mul_inv,
          mul_right_comm, ENNReal.mul_inv_cancel (by simp [NeZero.ne]) (by simp), one_mul]
      · intro x hx; rw [if_neg]; rintro rfl; simp at hx
    · rw [if_neg fun e => h e.1, ENNReal.tsum_eq_zero.2, mul_zero]
      intro x; rw [if_neg]; rintro rfl; exact h (ZMod.val_lt x)
  have := (indep_manyL h1 n).map fun l => f (toVec q n l)
  rwa [← dist_map, show (fun l => f (toVec q n l)) = f ∘ toVec q n from rfl, ← PMF.map_comp,
    iid_toVec] at this

/-- Pattern and values are close to a pattern and independent uniform values. -/
theorem vecL_close {q bits : ℕ} [NeZero q] (h1 : q ≤ 2 ^ bits) (h2 : 2 ^ bits ≤ 2 * q)
    (hb : bits ≤ 64) (n : ℕ) [Fintype α] [Nonempty α] {f : (Fin n → ZMod q) → α}
    (hf : Function.Bijective f) :
    Close (n * (2 ^ 256)⁻¹) (vecL q bits n f).dist
      (((vecL q bits n f).dist.map Prod.fst).bind fun l =>
        (uniformOfFintype α).map fun a => (l, some a)) := by
  classical
  rw [← uniform_map_equiv (Equiv.ofBijective f hf)]
  refine Close.mono (indep_vecL h1 hb n f).close ?_
  rw [← dist_map, vecL_snd, dist_map]
  refine le_trans ?_ ((vec_none_le hb n).trans (mul_le_mul_right (rej_le_half h2) _))
  rw [map_apply, tsum_eq_single none]
  · simp
  · rintro (_ | r) h
    · exact absurd rfl h
    · simp

end Sampler

namespace Consts
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {lam a : ℕ}

theorem run_patCl (s) : ((C.patCl c k).run s).1 =
    ((shows C.hashes c k).coinsCl s, ((proofs C.hashes c k).coinsCl.run s).1) :=
  Sampler.run_vecL ..

theorem run_patPk (s) : ((C.patPk c k).run s).1 =
    ((shows C.hashes c k).coinsPk s, ((proofs C.hashes c k).coinsPk.run s).1) :=
  Sampler.run_vecL ..

theorem patCl_close (hc : c.Ok) : Close (c.nCoins * (2 ^ 256)⁻¹) (C.patCl c k).dist
    (((C.patCl c k).dist.map Prod.fst).bind fun l => (C.coinsCl c k).map fun a => (l, some a)) :=
  Sampler.vecL_close (α := TailA.Coins (ZMod P.q) K c.nr c.k c.l c.η) hc.q_le hc.q_ge hc.bits_le _
    c.coinsOf_bijective

variable (C c k) in
noncomputable def coinsPlus : PMF (C.seededPlus c k).CCl :=
  Proofs.plusCoins (N := proofs C.hashes c k) (C.patCl c k) (C.coinsCl c k)

theorem run_patPk_law {n} (hL : C.Long n (k.nCoins * 256)) :
    (Strm.law C.B fun s => ((C.patPk c k).run s.word).1) = (C.patPk c k).dist :=
  (Sampler.reads_vecL P.q k.bits k.nCoins k.coinsOf).uniform_run_blocks hL.pk

theorem run_patCl_law {n} (hL : C.Long (c.nCoins * 256) n) :
    (Strm.law C.B fun s => ((C.patCl c k).run s.word).1) = (C.patCl c k).dist :=
  (Sampler.reads_vecL P.q c.bits c.nCoins c.coinsOf).uniform_run_blocks hL.cl

/-- `key_law` for any function of the stream of the prover's coins. -/
theorem key_law_with (N : Proofs P C.hashes) {n n'} (hL : C.Long n n') {γ : Type} (fc : Strm C.B → γ) :
    ((uniformOfFintype (C.seeding N).KT).map fun t => ((C.seeding N).rho t,
        (C.seeding N).keyCoins t, (C.seeding N).keyMask t, fc (t.2 (.inr (.inr (.inr ())))))) =
      (uniformOfFintype Digest).bind fun s => (C.suite N).keyCoins.bind fun c =>
        (C.suite N).DpkMask.bind fun m => (Strm.law C.B fc).map fun r => (s, c, m, r) := by
  classical
  have hB : ∀ r c, r ≤ max P.n P.m → c ≤ (P.e + 1) * P.m → (r * c * P.N + 15) / 16 ≤ 17 * C.B :=
    fun r c hr hc => le_trans (by gcongr) hL.key
  have hm : P.m ≤ (P.e + 1) * P.m := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have e1 := C.cbdMat_law N P.n (Equiv.refl (Fin P.m)) hL.one (hB _ _ (le_max_left ..) hm)
  have e2 := C.cbdMat_law N P.n (κ := P.Col) finProdFinEquiv hL.one (hB _ _ (le_max_left ..) le_rfl)
  have e3 := C.cbdMat_law N P.m (κ := P.Col) finProdFinEquiv hL.one (hB _ _ (le_max_right ..) le_rfl)
  have e4 : (C.suite N).Dk = Strm.law C.B fun s => wideP P fun i => s.word i := by
    have := Strm.law_take hL.wide fun l => ((Spec.Sample.wide l : ℕ) : P.F)
    rw [Sample.words, PMF.map_comp] at this
    exact this.symm.trans (congrArg (Strm.law C.B) (funext fun s => by simp only [wideP, Strm.take]))
  exact key_gen (C.suite N) (C.cbdMat P.n (Equiv.refl _)) (C.cbdMat P.n finProdFinEquiv)
    (C.cbdMat P.m finProdFinEquiv) (fun s => wideP P fun i => s.word i)
    (fun s => N.pkMask (C.gaussL C.ladG C.Jg s)) fc e1.symm e2.symm e3.symm e4 rfl

end Consts

namespace Suites

protected theorem _root_.Sylvanite.SuiteId.long (s : SuiteId) : s.C.Long (s.cl.nCoins * 256) (s.key.nCoins * 256) :=
  ⟨by cases s <;> decide +kernel, by cases s <;> decide +kernel, by cases s <;> decide +kernel, by cases s <;> decide +kernel, by cases s <;> decide +kernel⟩

end Suites
end Sylvanite
