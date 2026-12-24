import Sylvanite.Spec.Lemmas.Math.Protocol.ConcreteSmall
import Sylvanite.Spec.Lemmas.Math.Nizk.ClientNum
import Sylvanite.Spec.Instance
import Sylvanite.Spec.Lemmas.Eqns.Spec.Instance
/-!
On uniform tapes that are long enough the secrets have the laws of the suite's samplers, and the provers' coins are
close to uniform.
-/
open ENNReal PMF
namespace Sylvanite
open Privacy Params

section
variable {ι κ X β : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype X]
  [Nonempty X]
local notation "U" => uniformOfFintype

theorem bindU_prod {Y : Type} [Fintype Y] [Nonempty Y] (F : X × Y → PMF β) :
    (U (X × Y)).bind F = (U X).bind fun a => (U Y).bind fun b => F (a, b) := by
  rw [uniform_prod, PMF.bind_bind]; simp only [PMF.bind_map]; rfl

theorem bindU_sum (F : (ι ⊕ κ → X) → PMF β) :
    (U (ι ⊕ κ → X)).bind F =
      (U (ι → X)).bind fun a => (U (κ → X)).bind fun b => F (Sum.elim a b) := by
  rw [← uniform_map_equiv (Equiv.sumArrowEquivProdArrow ι κ X).symm, PMF.bind_map, bindU_prod]; rfl

theorem bindU_unit (F : (Unit → X) → PMF β) :
    (U (Unit → X)).bind F = (U X).bind fun a => F fun _ => a := by
  rw [← uniform_map_equiv (Equiv.funUnique Unit X).symm, PMF.bind_map]; rfl

theorem bindU_succ {n : ℕ} (F : (Fin (n + 1) → X) → PMF β) :
    (U (Fin (n + 1) → X)).bind F =
      (U X).bind fun a => (U (Fin n → X)).bind fun r => F (Fin.cons a r) := by
  rw [uniform_fin_succ, PMF.bind_bind]; simp only [PMF.bind_map]; rfl

theorem bind_piPMF {α : Type} (f : X → α) (F : (ι → α) → PMF β) :
    (piPMF fun _ : ι => (U X).map f).bind F = (U (ι → X)).bind fun a => F fun i => f (a i) := by
  rw [← piPMF_map, piPMF_uniform, PMF.bind_map]; rfl

open Classical in
theorem blind_gen (S : Suite) {Y C : Type} (fs : X → _) (fw : X → _) (fβ : _ → (_ → X) → _)
    (fr : X → _) (fy : X → Y) (fm : Y → X → S.cl.Mask) (fc : X → C)
    (hs : S.Dsel = (U X).map fs) (hw : S.Dw = piPMF fun _ => (U X).map fw)
    (hβ : ∀ μ, S.Dβ μ = (U (Fin S.P.G × S.P.Blk → X)).map (fβ μ))
    (hr : S.Dr = piPMF fun _ => (U X).map fr) (he : S.De = piPMF fun _ => (U X).map fr)
    (hm : S.Dmask = ((U X).map fy).bind fun y => (U X).map (fm y)) (h x) :
    ((U (Consts.BlindId S.P → X)).map fun t => (fs (t (.inl ())),
      (if ∃ j, S.P.slots (fun γ => fw (t (.inr (.inl γ)))) j = 0 then none else some
        { w := fun γ => fw (t (.inr (.inl γ)))
          β := fβ (fun b j => S.P.mult h b * S.muOf (S.slotX x (fs (t (.inl ()))))
            (S.P.slots fun γ => fw (t (.inr (.inl γ)))) j) fun γb => t (.inr (.inr (.inl γb)))
          r := fun γ => fr (t (.inr (.inr (.inr (.inl γ)))))
          e₀ := fun γ => fr (t (.inr (.inr (.inr (.inr (.inl γ))))))
          mask := fm (fy (t (.inr (.inr (.inr (.inr (.inr (.inl 0))))))))
            (t (.inr (.inr (.inr (.inr (.inr (.inl 1))))))) } : Option S.Enc),
      fc (t (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))) =
      S.Dsel.bind fun sel => (S.encCoins h (S.slotX x sel)).bind fun c =>
        ((U X).map fc).map fun r => (sel, c, r) := by
  simp only [PMF.map, Function.comp_def, bindU_sum, bindU_unit, bindU_succ, Sum.elim_inl,
    Sum.elim_inr, hs, Suite.encCoins, Bind.bind, PMF.bind_bind, PMF.pure_bind, Fin.cons_zero,
    Fin.cons_one, PMF.bind_const]
  refine congrArg _ (funext fun s₀ => ?_)
  rw [hw, bind_piPMF]
  refine congrArg _ (funext fun w => ?_)
  split_ifs
  · simp only [PMF.bind_const, Pure.pure, PMF.pure_bind]
  · simp only [hβ, hr, he, hm, bind_piPMF, PMF.bind_bind, PMF.bind_map, Function.comp_def,
      Pure.pure, PMF.pure_bind]

theorem key_gen (S : Suite) {D C : Type} [Fintype D] [Nonempty D] (f₁ : X → _) (f₂ : X → _)
    (f₃ : X → _) (fk : X → _) (fm : X → _) (fc : X → C)
    (h₁ : S.ηMat (Fin S.P.n) (Fin S.P.m) = (U X).map f₁)
    (h₂ : S.ηMat (Fin S.P.n) S.P.Col = (U X).map f₂)
    (h₃ : S.ηMat (Fin S.P.m) S.P.Col = (U X).map f₃) (hk : S.Dk = (U X).map fk)
    (hm : S.DpkMask = (U X).map fm) :
    ((U (D × (Consts.KeyId S.P → X))).map fun t => (t.1,
      (⟨f₁ (t.2 (.inl 0)), f₁ (t.2 (.inl 1)), f₂ (t.2 (.inl 2)), f₂ (t.2 (.inl 3)),
        f₃ (t.2 (.inl 4)), fun b => fk (t.2 (.inr (.inl b)))⟩ : S.P.KeyCoins),
      fm (t.2 (.inr (.inr (.inl ())))), fc (t.2 (.inr (.inr (.inr ())))))) =
      (U D).bind fun s => S.keyCoins.bind fun c => S.DpkMask.bind fun m =>
        ((U X).map fc).map fun r => (s, c, m, r) := by
  have c2 : ∀ (a b : X) (r : Fin 3 → X), (Fin.cons a (Fin.cons b r : Fin 4 → X) : Fin 5 → X) 2 = r 0
      ∧ (Fin.cons a (Fin.cons b r : Fin 4 → X) : Fin 5 → X) 3 = r 1
      ∧ (Fin.cons a (Fin.cons b r : Fin 4 → X) : Fin 5 → X) 4 = r 2 := fun _ _ _ => ⟨rfl, rfl, rfl⟩
  have c3 : ∀ (a : X) (r : Fin 2 → X), (Fin.cons a r : Fin 3 → X) 2 = r 1 := fun _ _ => rfl
  simp only [Suite.keyCoins, Bind.bind, h₁, h₂, h₃, hk, hm, bind_piPMF, PMF.bind_bind,
    PMF.bind_map, Pure.pure, PMF.pure_bind, Function.comp_def, PMF.map_comp]
  simp only [PMF.map, Function.comp_def, bindU_prod, bindU_sum, bindU_unit, bindU_succ,
    Sum.elim_inl, Sum.elim_inr, c2, c3, Fin.cons_zero, Fin.cons_one, PMF.bind_const]
end

namespace Consts
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes)

theorem blind_law (h x) :
    ((uniformOfFintype (C.seeding N).BT).map fun t => ((C.seeding N).sel t,
        (C.seeding N).enc h ((C.suite N).slotX x ((C.seeding N).sel t)) t, (C.seeding N).prover t)) =
      (C.suite N).Dsel.bind fun sel =>
        ((C.suite N).encCoins h ((C.suite N).slotX x sel)).bind fun c =>
          (Strm.law C.B fun s => (N.coinsCl.run s.word).1).map fun r => (sel, c, r) := by
  exact blind_gen (C.suite N) C.sel (C.gaussV C.ladW P.m) C.beta (C.gaussV C.ladR P.n)
    (C.gaussL C.ladY0 C.J0) (fun y s => N.clMask y (C.gaussL C.ladY1 C.J1 s))
    (fun s => (N.coinsCl.run s.word).1) rfl rfl (fun _ => rfl) rfl rfl rfl h x

theorem key_law (hB : ∀ r c, r ≤ max P.n P.m → c ≤ (P.e + 1) * P.m →
      (r * c * P.N + 15) / 16 ≤ 17 * C.B) (h1 : (P.N + 15) / 16 ≤ 17 * C.B) (h12 : 12 ≤ 17 * C.B) :
    ((uniformOfFintype (C.seeding N).KT).map fun t => ((C.seeding N).rho t,
        (C.seeding N).keyCoins t, (C.seeding N).keyMask t, (C.seeding N).keyProver t)) =
      (uniformOfFintype Digest).bind fun s => (C.suite N).keyCoins.bind fun c =>
        (C.suite N).DpkMask.bind fun m =>
          (Strm.law C.B fun s => (N.coinsPk.run s.word).1).map fun r => (s, c, m, r) := by
  classical
  have hm : P.m ≤ (P.e + 1) * P.m := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have e1 := C.cbdMat_law N P.n (Equiv.refl (Fin P.m)) h1 (hB _ _ (le_max_left ..) hm)
  have e2 := C.cbdMat_law N P.n (κ := P.Col) finProdFinEquiv h1 (hB _ _ (le_max_left ..) le_rfl)
  have e3 := C.cbdMat_law N P.m (κ := P.Col) finProdFinEquiv h1 (hB _ _ (le_max_right ..) le_rfl)
  have e4 : (C.suite N).Dk = Strm.law C.B fun s => wideP P fun i => s.word i := by
    have := Strm.law_take h12 fun l => ((Spec.Sample.wide l : ℕ) : P.F)
    rw [Sample.words, PMF.map_comp] at this
    exact this.symm.trans (congrArg (Strm.law C.B) (funext fun s => by simp only [wideP, Strm.take]))
  exact key_gen (C.suite N) (C.cbdMat P.n (Equiv.refl _)) (C.cbdMat P.n finProdFinEquiv)
    (C.cbdMat P.m finProdFinEquiv) (fun s => wideP P fun i => s.word i)
    (fun s => N.pkMask (C.gaussL C.ladG C.Jg s)) (fun s => (N.coinsPk.run s.word).1)
    e1.symm e2.symm e3.symm e4 rfl

/-- The streams are long enough. -/
structure Long (nCl nPk : ℕ) : Prop where
  key : (max P.n P.m * ((P.e + 1) * P.m) * P.N + 15) / 16 ≤ 17 * C.B
  one : (P.N + 15) / 16 ≤ 17 * C.B
  wide : 12 ≤ 17 * C.B
  cl : nCl ≤ 17 * C.B
  pk : nPk ≤ 17 * C.B

theorem faithful {Dcl : PMF N.CCl} {Dpk : PMF N.CPk} {ε : ℝ≥0∞} {nCl nPk : ℕ}
    (hL : C.Long nCl nPk) (rcl : N.coinsCl.Reads nCl) (rpk : N.coinsPk.Reads nPk)
    (ccl : Close ε N.coinsCl.dist (Dcl.map some)) (cpk : Close ε N.coinsPk.dist (Dpk.map some))
    (hcl : ∀ st K w m, N.cl.prove st K w m = Comp.coin Dcl >>= N.proveCl st K w m)
    (hpk : ∀ st A w m, N.pk.prove st A w m = Comp.coin Dpk >>= N.provePk st A w m) :
    (C.seeding N).Faithful Dcl Dpk ε where
  cl := hcl
  pk := hpk
  key := by
    rw [C.key_law N (fun r c hr hc => le_trans (by gcongr) hL.key) hL.one hL.wide]
    refine Close.bind_left fun s _ => Close.bind_left fun c _ => Close.bind_left fun m _ => ?_
    have := cpk.map fun r => (s, c, m, r)
    rwa [PMF.map_comp, ← rpk.uniform_run_blocks hL.pk] at this
  blind h x := by
    rw [C.blind_law N]
    refine Close.bind_left fun s _ => Close.bind_left fun c _ => ?_
    have := ccl.map fun r => (s, c, r)
    rwa [PMF.map_comp, ← rcl.uniform_run_blocks hL.cl] at this

end Consts

theorem reads_readCoins {q n : ℕ} {α : Type} (bits : ℕ) (e : (Fin n → ZMod q) ≃ α) :
    (readCoins bits e).Reads (n * 256) :=
  ((Sampler.reads_vec q bits n).bind (m := 0) fun _ => .pure _ _).mono (Nat.add_zero _).le

theorem readCoins_close {q n bits : ℕ} [NeZero q] {α : Type} [Fintype α] [Nonempty α]
    (e : (Fin n → ZMod q) ≃ α) (h1 : q ≤ 2 ^ bits) (h2 : 2 ^ bits ≤ 2 * q) (h3 : bits ≤ 64) :
    Close (n * (2 ^ 256)⁻¹) (readCoins bits e).dist ((uniformOfFintype α).map some) := by
  have h := (Sampler.vec_close h1 h3 n).map (Option.map e)
  rw [readCoins, Sampler.dist_map, ← uniform_map_equiv e, PMF.map_comp]
  rw [PMF.map_comp] at h
  exact Close.mono h (mul_le_mul_right (Sampler.rej_le_half h2) _)

end Sylvanite
