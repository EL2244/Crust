import HashSignerSecurity.IdealWorld
open Finset BigOperators Classical Function
namespace HashSigs.OracleWorlds
variable {t : Ty} {Q : t.U → ℕ} [Nonempty t.Out] [Nonempty t.Dig] (A : AbsDig t) (mk : t.Ad → List t.Val → t.Msg)

theorem birthday {Ω W U : Type} [Fintype Ω] [Nonempty Ω] [Fintype W] [Nonempty W] [Fintype U] (l : U → Lens Ω W)
    (h : ∀ u u' ω v, u' ≠ u → (l u').get ((l u).set ω v) = (l u').get ω) :
    pr (fun ω => ¬ Injective fun u => (l u).get ω) ≤ crd U ^ 2 / 2 * (1 / crd W) := by
  let e := Fintype.equivFin U
  let s : Finset (U × U) := univ.filter fun x => e x.1 < e x.2
  have hs : (s.card : ℝ) ≤ crd U ^ 2 / 2 := by
    have h1 : s.card = (univ.filter fun x : U × U => e x.2 < e x.1).card :=
      card_bij (fun x _ => x.swap) (by simp [s]) (fun a _ b _ h => Prod.swap_injective h)
        (fun b hb => ⟨b.swap, by simpa [s] using hb, rfl⟩)
    have h2 : (univ.filter fun x : U × U => e x.2 < e x.1).card ≤
        (univ.filter fun x : U × U => ¬ e x.1 < e x.2).card :=
      card_le_card fun x hx => by
        simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact not_lt.2 hx.le
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset (U × U))) (fun x => e x.1 < e x.2)
    rw [card_univ, Fintype.card_prod] at h3
    have h4 : 2 * s.card ≤ Fintype.card U * Fintype.card U := by simp only [s] at h1 ⊢; omega
    have h5 : (2 * s.card : ℝ) ≤ crd U * crd U := by exact_mod_cast h4
    nlinarith
  calc _ ≤ pr (fun ω => ∃ x ∈ s, (l x.1).get ω = (l x.2).get ω) := by
        refine pr_mono fun ω hω => ?_
        simp only [Injective, not_forall] at hω
        obtain ⟨a, b, hab, hne⟩ := hω
        rcases lt_trichotomy (e a) (e b) with k | k | k
        · exact ⟨(a, b), by simpa [s] using k, hab⟩
        · exact absurd (e.injective k) hne
        · exact ⟨(b, a), by simpa [s] using k, hab.symm⟩
    _ ≤ ∑ x ∈ s, pr (fun ω => (l x.1).get ω = (l x.2).get ω) := pr_exists_mem _ _
    _ ≤ ∑ x ∈ s, 1 / crd W := by
        refine sum_le_sum fun x hx => ?_
        have hne : x.2 ≠ x.1 := by
          intro k; simp [s, k] at hx
        unfold pr
        rw [(l x.1).expect]
        refine expect_le univ_nonempty fun ω _ => ?_
        rw [← pr_eq ((l x.2).get ω)]
        exact pr_mono fun v hv => by beta_reduce at hv; rwa [(l x.1).gs, h _ _ _ _ hne] at hv
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hs (by positivity)

noncomputable def lSeed (u : t.U) : Lens (Om t Q) t.Seed :=
  ⟨fun ω => ω.seed u, fun ω v => {ω with seed := update ω.seed u v}, by simp, by simp⟩
noncomputable def lKa (u : t.U) : Lens (Om t Q) t.K :=
  ⟨fun ω => ω.k1 u, fun ω v => {ω with k1 := update ω.k1 u v}, by simp, by simp⟩
noncomputable def lKb (u : t.U) : Lens (Om t Q) t.K :=
  ⟨fun ω => ω.k2 u, fun ω v => {ω with k2 := update ω.k2 u v}, by simp, by simp⟩
noncomputable def lP (u : t.U) : Lens (Om t Q) t.P :=
  ⟨fun ω => ω.p u, fun ω v => {ω with p := update ω.p u v}, by simp, by simp⟩
noncomputable def lR (i : t.U × t.O × t.M) : Lens (Om t Q) t.R :=
  ⟨fun ω => ω.R i.1 i.2, fun ω v => {ω with R := update ω.R i.1 (update (ω.R i.1) i.2 v)}, by simp, by simp⟩
noncomputable def lV (i : t.U × t.Ad) : Lens (Om t Q) t.Out :=
  ⟨fun ω => ω.V i.1 i.2, fun ω v => {ω with V := update ω.V i.1 (update (ω.V i.1) i.2 v)}, by simp, by simp⟩
noncomputable def lS (i : t.U × t.Sec) : Lens (Om t Q) t.Val :=
  ⟨fun ω => ω.S i.1 i.2, fun ω v => {ω with S := update ω.S i.1 (update (ω.S i.1) i.2 v)}, by simp, by simp⟩
noncomputable def lH (x : t.P × t.Ad × t.Msg) : Lens (Om t Q) t.Out :=
  ⟨fun ω => ω.H x, fun ω v => {ω with H := update ω.H x v}, by simp, by simp⟩
noncomputable def lH8 (x : PtKeys t) : Lens (Om t Q) (t.Zs × t.Dig) :=
  ⟨fun ω => (ω.Z8 x, ω.H8 x), fun ω v => {ω with H8 := update ω.H8 x v.2, Z8 := update ω.Z8 x v.1}, by simp, by simp⟩
def lL : Lens (Om t Q) ((u : t.U) → Fin (Q u) → t.Dig) :=
  ⟨fun ω => ω.L, fun ω v => {ω with L := v}, by simp, by simp⟩
def lW : Lens (Om t Q) (World t) :=
  ⟨fun ω => ω.world, fun ω v => {ω with seed := v.seed, B11 := v.B11, B9 := v.B9, B12 := v.B12, H := v.H, H8 := v.H8, Z8 := v.Z8},
    fun _ _ => rfl, fun _ _ => rfl⟩

variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Fintype t.C] [Fintype t.Dig] [Fintype t.Zs] [Nonempty t.Zs] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
theorem partGood : PartGood A Q := by
  have h1 := birthday (lSeed (t := t) (Q := Q)) (fun u u' ω v h => by simp [lSeed, h])
  have h2 := birthday (lKa (t := t) (Q := Q)) (fun u u' ω v h => by simp [lKa, h])
  have h3 := birthday (lKb (t := t) (Q := Q)) (fun u u' ω v h => by simp [lKb, h])
  have h4 := birthday (lP (t := t) (Q := Q)) (fun u u' ω v h => by simp [lP, h])
  have h5 := birthday (fun u => lV (t := t) (Q := Q) (u, A.top)) (fun u u' ω v h => by simp [lV, h])
  have := (pr_or _ _).trans (add_le_add h1 ((pr_or _ _).trans (add_le_add h2 ((pr_or _ _).trans
    (add_le_add h3 ((pr_or _ _).trans (add_le_add h4 h5)))))))
  refine le_trans (pr_mono fun ω h => ?_) (this.trans (le_of_eq (by ring)))
  simp only [Good, not_and_or] at h
  exact h
end HashSigs.OracleWorlds
