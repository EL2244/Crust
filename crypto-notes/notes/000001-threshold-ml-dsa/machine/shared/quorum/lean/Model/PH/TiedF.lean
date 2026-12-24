import Model.SKC.Top
/-! As Model/SKC/Fold, for any payment at the end. -/
namespace E2E.SKC
open MM Fields Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SR
attribute [local irreducible] unifT
variable {K : Kem1} (c : Cx) (p : IW → Lb → (TP → Option Big) → Bool)

noncomputable def hiP : AT K → Sh K → RW K → Lb → Rat
  | .ret _, _, z, lb => ind (p z.w lb (lkX z.x))
  | .coin d k, σ, z, lb => d.E fun b => hiP (k b) σ z lb
  | .ask q k, σ, z, lb => (runR c (sc c σ q) z).E fun r => after σ r.1.2 r.2.w.1 lb fun l => hiP (k r.1.1) r.1.2 r.2 l
noncomputable def midP : AT K → Sh K → SB K → GS K × IW → Lb → Rat
  | .ret _, _, x, t, lb => ind (p t.2 lb (lkX x))
  | .coin d k, σ, x, t, lb => d.E fun b => midP (k b) σ x t lb
  | .ask q k, σ, x, t, lb => ((sc c σ q x).run (stS c) t).E fun r => after σ r.1.1.2 r.2.2.1 lb fun l => midP (k r.1.1.1) r.1.1.2 r.1.2 r.2 l
theorem hiP_nonneg (T : AT K) (σ z lb) : 0 ≤ hiP c p T σ z lb := by
  induction T generalizing σ z lb with
  | ret a => exact ind_nonneg _
  | coin d k ih => exact E_nonneg _ fun b => ih b _ _ _
  | ask q k ih => exact E_nonneg _ fun r => after_nonneg fun l => ih _ _ _ _
theorem midP_nonneg (T : AT K) (σ x t lb) : 0 ≤ midP c p T σ x t lb := by
  induction T generalizing σ x t lb with
  | ret a => exact ind_nonneg _
  | coin d k ih => exact E_nonneg _ fun b => ih b _ _ _ _
  | ask q k ih => exact E_nonneg _ fun r => after_nonneg fun l => ih _ _ _ _ _
theorem hiP_stable (T : AT K) (σ : Sh K) (z : RW K) (lb) : Stable fun Γ => hiP c p T σ { z with Γ := Γ } lb := by
  induction T generalizing σ z lb with
  | ret a => exact En.stable_const (ind (p z.w lb (lkX z.x)))
  | coin d k ih =>
    refine ⟨fun Γ Γ' e => E_congr _ fun b => (ih b σ z lb).1 Γ Γ' e, fun Γ x => ?_⟩
    simp only [hiP]; rw [E_comm]; exact E_congr _ fun b => (ih b σ z lb).2 Γ x
  | ask q k ih =>
    exact stable_runR c (sc c σ q) (fun r => after σ r.1.2 r.2.w.1 lb fun l => hiP c p (k r.1.1) r.1.2 r.2 l)
      (fun b z => stable_after (σ := σ) (σ' := b.2) (w := z.w.1) (lb := lb) fun l => ih b.1 b.2 z l) z
theorem val_hiP (f : RWorld K → Bool) (hf : ∀ s x σ z lb, RInv c s x σ z → Tied1 c.W z.w.1 lb (lkX z.x) → f s = true → p z.w lb (lkX z.x) = true)
    (T : AT K) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (lb : Lb) (H : RInv c s x σ z) (N : Named s) (hl : ∀ n, lb n = s.rids[n]?) :
    En.valL c (fun _ s => .ret (f s)) T s x ≤ hiP c p T σ z lb := by
  induction T generalizing s x σ z lb with
  | ret a =>
    simp only [En.valL, hiP, via, run, E_pure]
    split <;> simp only [run, E_pure, ind_false]
    · cases b : f s
      · exact ind_nonneg _
      · rw [hf s x σ z lb H (tied_of H fun n y e => (hl n).trans e) b]; exact Rat.le_refl
    · exact ind_nonneg _
  | coin d k ih => simp only [En.valL, hiP, via, run, E_bind]; exact E_mono _ fun b => ih b s x σ z lb H N hl
  | ask q k ih =>
    rw [En.valL_ask]
    refine ((keeps c q _ x _ z (H.wake q)).post (post_all (ctrl_all c.np c.named s q N))) _ _ (fun r r' ⟨h, n, st⟩ => ?_)
      (fun r d => En.lost c _ _ _ _ d) (fun _ => after_nonneg fun _ => hiP_nonneg c p _ _ _ _)
      fun b z => stable_after (σ := σ) (σ' := b.2) (w := z.w.1) (lb := lb) fun l => hiP_stable c p (k b.1) b.2 z l
    have e0 : σ.w.rids = s.rids := H.inv.rids
    have e1 : r'.1.2.w.rids = r.1.2.rids := h.2.inv.rids
    rw [h.1]
    unfold after ann
    rw [e0, e1]
    rcases st with st | ⟨lg, y, st⟩
    · rw [st, List.getElem?_eq_none (Nat.le_refl _)]
      exact ih _ _ _ _ _ _ h.2 n (st ▸ hl)
    · rw [st, List.getElem?_concat_length]
      dsimp only [Option.map]
      rw [if_neg (not_fixed h.2 N lg st)]
      refine ih _ _ _ _ _ _ h.2 n fun m => ?_
      unfold label
      rw [if_pos ((hl _).trans (List.getElem?_eq_none (Nat.le_refl _))), st]
      unfold upd; split
      · rename_i e; rw [e, List.getElem?_concat_length]
      · rename_i e
        rw [hl m]
        by_cases l : m < s.rids.length
        · rw [List.getElem?_append_left l]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
theorem hiP_mid (T : AT K) (σ : Sh K) (z : RW K) (lb : Lb) (g : GT K) (h : Fr.Alike z.used z.known z.Γ g) :
    hiP c p T σ z lb ≤ midP c p T σ z.x ((g, z.used), z.w) lb := by
  induction T generalizing σ z lb g with
  | ret a => exact Rat.le_refl
  | coin d k ih => exact E_mono _ fun b => ih b σ z lb g h
  | ask q k ih =>
    simp only [hiP, midP]
    rw [Fr.E_runR]
    refine Rat.le_trans (Fr.stage2 c.U c.cap c.E (sc c σ q z.x)
      (fun a t Γ => after σ a.1.2 t.2.2.1 lb fun l => hiP c p (k a.1.1) a.1.2 ⟨a.2, t.1, t.2.1, t.2.2, Γ⟩ l)
      (fun a t w => after σ a.1.2 w.1 lb fun l => midP c p (k a.1.1) a.1.2 a.2 (t, w) l)
      (fun _ _ _ => after_nonneg fun _ => midP_nonneg c p _ _ _ _ _)
      (fun a u kn w Γ Γ' al => after_le fun l => ih _ _ ⟨a.2, u, kn, w, Γ⟩ l Γ' al) _ _ _ _ _ h) (le_of_eq' ?_)
    exact E_run_via implS (ist c.U c.cap c.E (unifT Om)) (sc c σ q z.x) (g, z.used) z.w fun r : ((RAns K × Sh K) × SB K) × GS K × IW =>
      after σ r.1.1.2 r.2.2.1 lb fun l => midP c p (k r.1.1.1) r.1.1.2 r.1.2 r.2 l
noncomputable def payP (r : Unit × S1) : Rat := ind (p (r.2.1.1.1, r.2.1.2) r.2.1.1.2 (look r.2.2))
theorem midP_out (hL : StmtLift K) (T : AT K) (qR qM : Nat) (h1 : Budget RCmd.isRo T qR) (h2 : Budget RCmd.isMsg T qM) (σ : Sh K)
    (x : SB K) (g : GS K) : ∃ B : Prog Q1 A1 Unit, Budget isR B (qR + 86 * qM) ∧ ∀ (w : IW) lb tb, Sync x tb →
      midP c p T σ x (g, w) lb ≤ (B.run (st1 c) (((w.1, lb), w.2), tb)).E (payP p) := by
  induction T generalizing qR qM σ x g with
  | ret a =>
    refine ⟨.ret (), trivial, fun w lb tb sy => le_of_eq' ?_⟩
    simp only [midP, run, E_pure, payP]
    rw [show lkX x = look tb from funext sy]
  | coin d k ih =>
    have : ∀ b, ∃ B : Prog Q1 A1 Unit, d.Supp b → Budget isR B (qR + 86 * qM) ∧ ∀ (w : IW) lb tb, Sync x tb →
        midP c p (k b) σ x (g, w) lb ≤ (B.run (st1 c) (((w.1, lb), w.2), tb)).E (payP p) := fun b => by
      by_cases hb : d.Supp b
      · obtain ⟨B, p⟩ := ih b qR qM (h1 b hb) (h2 b hb) σ x g; exact ⟨B, fun _ => p⟩
      · exact ⟨.ret (), fun q => absurd q hb⟩
    obtain ⟨B, hB⟩ := axiomOfChoice this
    refine ⟨.coin d B, fun b hb => (hB b hb).1, fun w lb tb sy => ?_⟩
    simp only [midP, run, E_bind]; exact E_mono_supp fun b hb => (hB b hb).2 w lb tb sy
  | ask q k ih =>
    obtain ⟨T', b1, b2⟩ := hL c.cd c.U c.cap c.E c.np c.nk c.cm c.named σ q
    obtain ⟨B, hB⟩ := axiomOfChoice fun r : ((RAns K × Sh K) × SB K) × GS K =>
      ih r.1.1.1 _ _ (h1.2 r.1.1.1) (h2.2 r.1.1.1) r.1.1.2 r.1.2 r.2
    refine ⟨((T' x).via implT g).bind fun r => (say (ann σ r.1.1.2)).bind fun _ => B r, ?_, fun w lb tb sy => ?_⟩
    · have a1 := h1.1; have a2 := h2.1
      refine (Budget.bind (implT_bud _ g _ (b1 x)) fun r => Budget.bind (n := 0) ?_ fun _ => (hB r).1).mono (by omega)
      unfold say; split
      · exact ⟨Nat.le_refl _, fun _ => trivial⟩
      · trivial
    · rw [E_run_bind, implT_E]
      refine b2 _ (stS c) x (g, w) tb _ _ sy (fun a y t tb' sy' => ?_) fun _ => E_nonneg _ fun _ => ind_nonneg _
      have := fun l => (hB ((a, y), t.1)).2 t.2 l tb' sy'
      unfold after say
      dsimp only
      split
      · rename_i e _
        simp only [Prog.bind, run, E_bind, st1, ext, stB, Prog.wrap, ctrlB, E_map]
        split
        · exact E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _
        · simp only [run, E_pure]; exact this _
      · exact this _
theorem lazy_eqP (B : Prog ((Cmd ⊕ Nat × Y) ⊕ TK) (Ans ⊕ VB) Unit) (G : (Unit × ((World × Lb) × TieTab)) × VSt → Bool) :
    (B.run (Prog.wrap (ctrlL c.W c.cap c.E) (vst c.E c.cap (unifT Om))) ((({}, fun _ => none), []), (iw0 c.cap).2)).E
      (fun r => ind (G ((r.1, r.2.1), r.2.2.1))) ≤ ((runL c.W c.cap c.E B).out (low eng c.cap.run)).Pr G := by
  have i0 : ∀ (n : Nat) (G : List LSt → Rat), (iid (Dist.pure (none : LSt)) n).E G = G (List.replicate n none) := fun n => by
    induction n with
    | zero => intro G; simp [iid]
    | succ n ih => intro G; simp only [iid, E_bind, E_pure, E_map, ih]; rfl
  have i2 : ∀ G : Fr.LS → Rat, (low engL c.cap.run).init.E G = G ([], List.replicate c.cap.run none) := fun G =>
    (E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (i0 _ _)))
  have a := E_run_via (vault c.E) (Fr.lst c.cap (unifT Om)) (B.via (ctrlL c.W c.cap c.E) (({}, fun _ => none), [])) .init
    ([], List.replicate c.cap.run none) fun r : (Unit × ((World × Lb) × TieTab)) × Fr.VS => ind (G (r.1, r.2.1))
  have b := E_run_via (ctrlL c.W c.cap c.E) (vst c.E c.cap (unifT Om)) B (({}, fun _ => none), []) (iw0 c.cap).2
    fun r : Unit × ((World × Lb) × TieTab) × Fr.VS => ind (G ((r.1, r.2.1), r.2.2.1))
  have lo := SysClose.par (PG.sysClose_refl (oracleH RunOut)) (PG.sysClose_ansR (Fr.engL_close.vec c.cap.run))
  rw [Rat.zero_add, Rat.mul_zero] at lo
  refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans (lo _ (runL c.W c.cap c.E B) _ (test_ind G)) (le_of_eq' (Rat.add_zero _)))
  unfold Prog.out runL
  rw [E_map, E_bind]
  exact ((i2 _).trans (a.trans b)).symm
end E2E.SKC
