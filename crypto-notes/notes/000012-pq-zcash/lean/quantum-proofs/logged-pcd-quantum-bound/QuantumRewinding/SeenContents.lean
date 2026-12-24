import QuantumRewinding.ClockMainTheorem
import QuantumRewinding.HonestInstance
import QuantumRewinding.WiderInstances
import QuantumRewinding.BasicInWider
/-! If h_dg and h_tr are injective and h_nm is injective on the contents of accepted paths, all hash terms are 0. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding
open Classical
set_option synthInstance.maxSize 2048

theorem Game.Valid.adv_injOn {E F Str Dg : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype Str] {h : Str → Dg}
    {g : Game E F Str Dg} (v : g.Valid h) {S : Set Str} (i : Set.InjOn h S) (ψ : E)
    (hs : ∀ k m, (g.out k).B m (g.K k ψ) ≠ 0 → m ∈ S) : g.adv ψ = 0 := by
  rw [Game.adv, abs_eq_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  have p := (v.ok k ψ).pre
  have q := (v.ok k ψ).orth
  have hs := hs k
  generalize g.K k ψ = y at *
  generalize g.out k = o at *
  show _ - ∑ m, _ = 0
  by_cases e : ∃ m, h m = o.dig ∧ o.B m y ≠ 0
  · obtain ⟨m, e, n⟩ := e
    rw [Finset.sum_eq_single m (fun m' a ne => by_contra fun c => ne (i (hs _ c) (hs _ n) ((mem_filter.1 a).2.trans e.symm)))
      (fun a => (a (mem_filter.2 ⟨mem_univ _, e⟩)).elim)] at p
    rw [Finset.sum_eq_single m (fun m' _ ne => by
      rw [← p, ← Module.End.mul_apply, q.orth _ _ ne]; simp) (by simp), p, sub_self]
  · rw [Finset.sum_eq_zero fun m a => by_contra fun c => e ⟨m, (mem_filter.1 a).2, c⟩] at p
    simp [← p]
theorem diagG_seen {B ι S D : Type} [Fintype B] [Fintype ι] [Fintype S] {c : ℝ} {p : ι → B → Prop} {dig : ι → D}
    {v : ι → S → B → Prop} {T : ι → Reg B ℂ →ₗ[ℂ] Reg B ℂ} {h : S → D} (ok : (diagG c p dig v T).Valid h) {U : Set S}
    (i : Set.InjOn h U) (hs : ∀ i m b, p i b → v i m b → m ∈ U) (x : Reg B ℂ) : (diagG c p dig v T).adv x ≤ 0 :=
  (ok.adv_injOn i x fun ⟨j, _⟩ m ne => by
    have : pj (v j m) ((((√c)⁻¹ : ℝ) : ℂ) • pj (p j) x) ≠ 0 := ne
    rw [map_smul, ← Module.End.mul_apply, pj_mul] at this
    obtain ⟨b, k⟩ := pj_ne_zero (right_ne_zero_of_smul this)
    exact hs j m b k.2 k.1).le

/-- The contents that occur on accepted paths. -/
def Data.seen (M : Data) : Set M.Cont := {R | ∃ b, M.acc b ∧ ∃ j ≤ M.dep b.1, M.ct b.1 j = R}
def WideBottomModel.Data.seen (M : WideBottomModel.Data) : Set M.Cont := {R | ∃ b, M.acc b ∧ ∃ j ≤ M.dep b.1, M.ct b.1 j = R}
theorem Data.seen_I {M : Data} {z c R b} (k : M.hasI (z, c, R) b) : R ∈ M.seen :=
  let ⟨a, j, hj, e⟩ := k; ⟨b, a, j, hj, congrArg (·.2.2) e⟩
theorem Data.seen_L {M : Data} {β R R' b} (k : M.hasL (.inl (β, R, R')) b) : R ∈ M.seen ∧ R' ∈ M.seen :=
  let ⟨a, j, hj, e⟩ := Data.hasL_inl.1 k
  ⟨⟨b, a, j + 1, hj, congrArg (·.2.1) e⟩, b, a, j, hj.le, congrArg (·.2.2) e⟩
section
variable {M : Data} [Fintype M.Msg] (h : M.Hyp) {Φ : FP M} {t : Tree M} (ht : t.Hyp) (i1 : Function.Injective M.hdg)
  (i2 : Function.Injective t.htr) (i3 : Set.InjOn M.hnm M.seen) (φ : M.Hs)
include ht i1 i2 i3
theorem Par.advFinal_seen {P : Par M} (hP : P.Hyp) (hΦ : Φ.Hyp P.ν) : Par.AdvFinal hP h Φ t φ 0 0 0 0 0 where
  dg0 := le_rfl
  tr0 := le_rfl
  dg i _ j _ := ((Par.fillG_valid hP h hΦ ht i j 0).adv_inj i1 φ).le
  tr j _ l _ := ((Par.fillG_valid hP h hΦ ht 0 j (l + 1)).adv_inj i2 φ).le
  nm := diagG_seen (Par.nameG_valid hP h) i3 (fun _ _ _ _ k => Data.seen_I k) φ
  nm1 := diagG_seen (Par.nameG1_valid hP h) i3 (fun _ _ _ _ ⟨_, k⟩ => (Data.seen_L k).1) φ
  nm2 := diagG_seen (Par.nameG2_valid hP h) i3 (fun _ _ _ _ k => (Data.seen_L k).2) φ
  cdg := (Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, _, _, _, _, a, b⟩ => a (i1 b)).le
  ctr := (Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, _, _, _, _, _, _, a, b⟩ => a (i2 b)).le
theorem APar.advFinal_seen {P : APar M} (hP : P.Hyp) (hΦ : Φ.Hyp P.ν) : APar.AdvFinal hP h Φ t φ 0 0 0 0 0 where
  dg0 := le_rfl
  tr0 := le_rfl
  dg i _ j _ := ((APar.fillG_valid hP h hΦ ht i j 0).adv_inj i1 φ).le
  tr j _ l _ := ((APar.fillG_valid hP h hΦ ht 0 j (l + 1)).adv_inj i2 φ).le
  nm := diagG_seen (APar.nameG_valid hP h) i3 (fun _ _ _ _ k => Data.seen_I k) φ
  nm1 := diagG_seen (APar.nameG1_valid hP h) i3 (fun _ _ _ _ ⟨_, k⟩ => (Data.seen_L k).1) φ
  nm2 := diagG_seen (APar.nameG2_valid hP h) i3 (fun _ _ _ _ k => (Data.seen_L k).2) φ
  cdg := (Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, _, _, _, _, a, b⟩ => a (i1 b)).le
  ctr := (Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, _, _, _, _, _, _, a, b⟩ => a (i2 b)).le
end
/-- If no accepted leaf has a witness, the extractor outputs none. -/
theorem Par.extractor_none {M : Data} [Fintype M.Msg] {P : Par M} (hP : P.Hyp) (h : M.Hyp) (Φ : FP M)
    (no : ∀ b, M.acc b → ∀ m w, ¬ M.Rel (M.ct b.1 0) m w) (φ : M.Hs) :
    (Par.extractor hP h Φ).pr (fun o => Par.wit o.1 o.2.1 o.2.2) φ = 0 := by
  refine Finset.sum_eq_zero fun ⟨u, k⟩ _ => ?_
  dsimp only
  split_ifs with c
  · have c : Par.wit u _ _ := c
    have z : pj (M.hasI u) = 0 := pj_false fun b ⟨a, j, hj, e⟩ => by
      subst e
      cases j with
      | zero => exact no b a _ _ c.2.2
      | succ j => exact c.1 (h.ANode b a j hj)
    simp [Par.extractor, Prog.bind, Prog.meas, z]
  · rfl

namespace WideBottomModel
variable {M : Data}
theorem Data.seen_key {z b k} (a : M.acc b) : M.key z b k ∈ M.seen := ⟨b, a, _, by
  split_ifs with c
  exacts [(Nat.sub_le _ _).trans c.choose_spec.1, (Nat.sub_le _ _).trans (Nat.zero_le _)], rfl⟩
theorem Par.names_seen {P : Par M} (hP : P.Hyp) (h : M.Hyp) (i3 : Set.InjOn M.hnm M.seen) (φ : M.Hs) :
    P.nameG.adv φ ≤ 0 ∧ P.nameG1.adv φ ≤ 0 ∧ P.nameG2.adv φ ≤ 0 :=
  ⟨diagG_seen (Par.nameG_valid hP h) i3 (fun _ _ b _ ⟨a, j, hj, e⟩ => ⟨b, a, j, hj, congrArg (·.2.2) e⟩) φ,
   diagG_seen (Par.nameG1_valid hP h) i3 (fun _ _ b _ ⟨_, a, j, hj, _, e⟩ => ⟨b, a, j, hj, congrArg (·.2.1) e⟩) φ,
   diagG_seen (Par.nameG2_valid hP h) i3
    (fun _ _ b _ ⟨a, j, hj, _, e⟩ => ⟨b, a, j - 1, (Nat.sub_le _ _).trans hj, congrArg (·.2.2) e⟩) φ⟩
theorem Par.keys_seen {P : Par M.ext} (hP : P.Hyp) (h : M.Hyp) (lf : ¬ M.bot) {nx : M.Item → M.Idx × M.Slot} (ch : M.Chain nx)
    (i3 : Set.InjOn M.hnm M.seen) (φ : M.Hs) (k : ℕ) : (P.keyT nx k).adv φ ≤ 0 ∧ (P.keyR nx k).adv φ ≤ 0 :=
  ⟨diagG_seen (Par.keyT_valid hP h lf ch k) i3 (by rintro _ _ _ p rfl; exact Data.seen_key p.1.1) φ,
   diagG_seen (Par.keyR_valid hP h lf ch k) i3 (by rintro _ _ _ p rfl; exact Data.seen_key p.1.1) φ⟩
end WideBottomModel

end QuantumRewinding
