import Model.SR.Ends
namespace E2E.SR
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {α : Type}

/-- The step keeps the relation, and a dispute is not answered by cut. -/
def Uncut (c : Cx) (q : RCmd K) : Prop := ∀ s x σ z, RInv c s x σ z →
  Tri c (Lost c.U) (rstep c.U c.cap c.E c.np c.named s q) (sstep0 c.cd c.U c.cap c.E c.np c.nk c.cm c.named σ q) x z
    fun a y b v => Rel c a y b v ∧ (q.isHear && a.1.isCut) = false
theorem Keeps.uncut {c : Cx} {q : RCmd K} (h : Keeps c q) (e : q.isHear = false) : Uncut c q := fun s x σ z R =>
  (h s x σ z R).mono (fun _ _ _ _ p => ⟨p, by rw [e]; rfl⟩) fun _ _ d => d
theorem sub_le {γ : Type} (d : Dist γ) {f g : γ → Rat} (h : d.E (fun r => f r + (-1) * g r) ≤ 0) : d.E f ≤ d.E g := by
  rw [E_add, E_mul_left] at h; grind
theorem stops_le {c : Cx} (hk : ∀ q : RCmd K, Uncut c q) (fin : Env → α → RWorld K → BP K Bool) {T : Prog (RCmd K) (RAns K) α} {T'}
    (h : Stops T T') : ∀ s x σ z, RInv c s x σ z → En.valL c (orCut fin c.E) T' s x ≤ En.valL c (fin c.E) T s x := by
  have nn : ∀ (T : Prog (RCmd K) (RAns K) α) s x, 0 ≤ En.valL c (fin c.E) T s x := fun _ _ _ =>
    E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
  induction h with
  | ret a => intro s x σ z _; simp only [En.valL, via, run, E_pure, orCut]; exact Rat.le_refl
  | coin d _ ih => intro s x σ z R; simp only [En.valL, via, run, E_bind]; exact E_mono _ fun b => ih b s x σ z R
  | @ask q f g _ ih =>
    intro s x σ z R
    rw [En.valL_ask, En.valL_ask]
    refine sub_le _ (Rat.le_trans (hk q _ x _ z (R.wake q) _ (fun _ => 0) (fun r r' p => ?_) (fun r d => ?_) (fun _ => Rat.le_refl)
      fun _ _ => En.stable_const 0) (le_of_eq' (E_zero _)))
    · have := ih r.1.1 p.2 _ _ _ _ p.1.2; grind
    · have := En.lost c (orCut fin c.E) (g r.1.1) _ r.2 d; have := nn (f r.1.1) r.1.2 r.2; grind
theorem nocut_of (K : Kem1) (hk : ∀ (c : Cx) (q : RCmd K), Uncut c q) {β : Type} (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat)
    (named : Bool) (A : RAdv K β) (A' : RAdv K (Option β)) (fin : Env → β → RWorld K → BP K Bool) (sm : np ≤ 2 ^ 120)
    (h : ∀ E, Stops (A E) (A' E)) : rplay U cap np named (Borne U) A' (orCut fin) (boxESys K cd nk cm) ≤
      rplay U cap np named (Borne U) A fin (boxESys K cd nk cm) := by
  unfold rplay rprog
  refine E_mono _ fun E => ?_
  have i1 : ∀ F : SB K → Rat, (boxESys K cd nk cm).init.E F = F ({}, {}) := fun F => (E_map _ _ _).trans (E_pure _ _)
  have a := stops_le (c := ⟨cd, U, cap, E, np, nk, cm, named, sm⟩) (hk _) fin (h E) {} ({}, {}) {} (En.z0 cap) (En.rinv0 _)
  unfold Prog.out Dist.Pr
  rw [E_map, E_bind, E_map, E_bind]
  exact Rat.le_trans (le_of_eq' ((i1 _).trans (E_run_bind ..))) (Rat.le_trans a (le_of_eq' ((i1 _).trans (E_run_bind ..)).symm))

end E2E.SR
