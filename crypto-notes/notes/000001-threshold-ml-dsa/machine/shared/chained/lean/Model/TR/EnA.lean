import Model.TR.Ideal
import Model.TR.Twin
import Model.SK.Eff
namespace E2E.TR.En
set_option linter.unusedSectionVars false
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} [Tb K] {α β : Type}

def z0 (cap : Caps) : RW K := ⟨({}, {}), [], [], iw0 cap, []⟩
theorem stable_const (a : Rat) : Stable (K := K) fun _ => a := ⟨fun _ _ _ => rfl, fun Γ k => by
  cases h : look Γ k with
  | some y => rw [lz_some h]
  | none => rw [lz_none h]; exact (PF.E_one (Fr.lawG_mass k) a).symm⟩

variable (c : Cx) (fin : α → RWorld K → BP K Bool) (G : α → Sh K → IW → Rat)
noncomputable def valL (T : Prog (RCmd K) (RAns K) α) (s : RWorld K) (x : SB K) : Rat :=
  ((T.via (rctrl c.U c.cap c.E c.np c.named) s).run (c.st K) x).E fun r =>
    ((if Borne c.U r.1.2 then fin r.1.1 r.1.2 else .ret false).run (c.st K) r.2).E fun u => ind u.1
noncomputable def valR (T : Prog (RCmd K) (RAns K) α) (σ : Sh K) (z : RW K) : Rat :=
  (((T.via (sstep c.cd c.U c.cap c.E c.np c.nk c.cm c.named) (σ, z.x)).via (implG c.U c.cap c.E) (z.used, z.known, z.w)).run lzG z.Γ).E fun r =>
    G r.1.1.1 r.1.1.2.1 r.1.2.2.2
theorem valL_ask (q : RCmd K) (k : RAns K → Prog (RCmd K) (RAns K) α) (s : RWorld K) (x : SB K) : valL c fin (.ask q k) s x =
    ((rctrl c.U c.cap c.E c.np c.named s q).run (c.st K) x).E fun r => valL c fin (k r.1.1) r.1.2 r.2 := by
  simp only [valL, via, E_run_bind]
theorem valR_ask (q : RCmd K) (k : RAns K → Prog (RCmd K) (RAns K) α) (σ : Sh K) (z : RW K) : valR c G (.ask q k) σ z =
    (runR c (sctrl c.cd c.U c.cap c.E c.np c.nk c.cm c.named σ q) z).E fun r => valR c G (k r.1.1) r.1.2 r.2 := by
  rw [Fr.E_runR]
  simp only [valR, via, sstep, Prog.map, Fr.via_bind, run, E_pure]
omit c in
theorem wake_log (s : RWorld K) (q : RCmd K) : (s.wake q).log = s.log := by cases q <;> rfl
omit c in
theorem all_supp {Q A γ τ : Type} {p : γ → Prop} {T : Prog Q A γ} (h : SK.All p T) {st : Step τ Q A} {t : τ} {r : γ × τ}
    (hr : (T.run st t).Supp r) : p r.1 := by
  induction T generalizing t with
  | ret x => rw [supp_pure hr]; exact h
  | ask q f ih => obtain ⟨u, _, hr⟩ := supp_bind hr; exact ih u.1 (h u.1) hr
  | coin d f ih => obtain ⟨b, _, hr⟩ := supp_bind hr; exact ih b (h b) hr
theorem log_grows (s : RWorld K) (q : RCmd K) : SK.All (fun r => ∀ e ∈ s.log, e ∈ r.2.log) (rctrl c.U c.cap c.E c.np c.named s q) :=
  (SK.L.rctrl_all c.U c.cap c.E c.np c.named s q).mono fun r h e he => by
    rw [← wake_log s q] at he
    cases h <;> rename_i l _ <;> rw [l] <;> simp [he]
theorem lost (T : Prog (RCmd K) (RAns K) α) (s : RWorld K) (x : SB K) (d : Doom c.U s) : valL c fin T s x ≤ 0 := by
  induction T generalizing s x with
  | ret a => simp only [valL, via, run, E_pure, if_neg d.not_borne]; exact Rat.le_refl
  | coin e k ih => simp only [valL, via, run, E_bind]; exact E_le_const _ Rat.le_refl fun b _ => ih b s x d
  | ask q k ih =>
    rw [valL_ask]
    exact E_le_const _ Rat.le_refl fun r hr => ih _ _ _ (d.mono (all_supp (log_grows c s q) hr))
theorem valR_stable (T : Prog (RCmd K) (RAns K) α) (σ : Sh K) (z : RW K) : Stable fun Γ => valR c G T σ { z with Γ := Γ } :=
  Fr.stab_run ((T.via (sstep c.cd c.U c.cap c.E c.np c.nk c.cm c.named) (σ, z.x)).via (implG c.U c.cap c.E) (z.used, z.known, z.w))
    (fun r => G r.1.1.1 r.1.1.2.1 r.1.2.2.2) fun a => stable_const (G a.1.1 a.1.2.1 a.2.2.2)
variable {c fin G}
theorem val_le (hk : ∀ q : RCmd K, Keeps c q)
    (hw : ∀ q s x σ z, RInv (K := K) c s x σ z → RInv c (s.wake q) x { σ with w := σ.w.wake q } z) (hG : ∀ a σ w, 0 ≤ G a σ w)
    (he : ∀ o s x σ z, RInv c s x σ z → ((fin o s).run (c.st K) x).E (fun u => ind u.1) ≤ G o σ z.w)
    (T : Prog (RCmd K) (RAns K) α) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (H : RInv c s x σ z) :
    valL c fin T s x ≤ valR c G T σ z := by
  induction T generalizing s x σ z with
  | ret a =>
    simp only [valL, valR, via, run, E_pure]
    split
    · exact he a s x σ z H
    · simp only [run, E_pure, ind_false]; exact hG ..
  | coin d k ih => simp only [valL, valR, via, run, E_bind]; exact E_mono _ fun b => ih b s x σ z H
  | ask q k ih =>
    rw [valL_ask, valR_ask]
    refine hk q _ x _ z (hw q s x σ z H) _ _ (fun r r' h => ?_) (fun r d => lost c fin _ _ _ d) (fun _ => E_nonneg _ fun _ => hG ..)
      fun b z => valR_stable c G (k b.1) b.2 z
    rw [h.1]; exact ih _ _ _ _ _ h.2

theorem rplay_le (hk : ∀ (c : Cx) (q : RCmd K), Keeps c q)
    (hw : ∀ (c : Cx) q s x σ z, RInv (K := K) c s x σ z → RInv c (s.wake q) x { σ with w := σ.w.wake q } z)
    (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (small : np ≤ 2 ^ 120) (A : RAdv K α)
    (φ : α → Sh K → β) (fin : Env → α → RWorld K → BP K Bool) (fin' : Env → β → World → Prog VQ VA Bool)
    (h0 : ∀ E, RInv (K := K) ⟨cd, U, cap, E, np, nk, cm, named, small⟩ {} ({}, {}) {} (z0 cap))
    (he : ∀ E o s x σ z, RInv ⟨cd, U, cap, E, np, nk, cm, named, small⟩ s x σ z →
      ((fin E o s).run (kst K cd nk cm) x).E (fun u => ind u.1) ≤ ((fin' E (φ o σ) z.w.1).run (vst E cap (unifT Om)) z.w.2).Pr (·.1)) :
    rplay U cap np named (Borne U) A fin (boxGSys K cd nk cm true false) ≤
      play (wide U cap) cap false (fun E => ((simRun K cd U cap np nk cm named A E).via implS ([], [])).map fun r => φ r.1.1 r.1.2.1)
        fin' eng := by
  refine Rat.le_trans ?_ (play_lazy (wide U cap) cap _ fin')
  rw [play_eq]
  unfold rplay rprog
  refine E_mono _ fun E => ?_
  have i1 : ∀ F : SB K → Rat, (boxGSys K cd nk cm true false).init.E F = F ({}, {}) := fun F => (E_map _ _ _).trans (E_pure _ _)
  have a := val_le (c := ⟨cd, U, cap, E, np, nk, cm, named, small⟩) (fin := fin E)
    (G := fun o σ w => ((fin' E (φ o σ) w.1).run (vst E cap (unifT Om)) w.2).Pr (·.1)) (hk _) (hw _)
    (fun _ _ _ => E_nonneg _ fun _ => ind_nonneg _) (he E) (A E) {} ({}, {}) {} (z0 cap) (h0 E)
  have b := stageS U cap E (simRun K cd U cap np nk cm named A E)
    (fun o w => ((fin' E (φ o.1 o.2.1) w.1).run (vst E cap (unifT Om)) w.2).Pr (·.1)) fun _ _ => E_nonneg _ fun _ => ind_nonneg _
  rw [E_run_map]
  refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans a b)
  unfold Prog.out Dist.Pr
  rw [E_map, E_bind]
  exact (i1 _).trans (E_run_bind ..)

end E2E.TR.En
