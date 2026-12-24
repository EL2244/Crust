import Model.AR.LinkA
import Model.AR.LinkDefs
import Model.AL.Bud
/-! The game with adaptive corruption on lazy runs, step by step. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist Prog E2E.AD E2E.AR.Fr E2E.AL
attribute [local irreducible] unifT

noncomputable def lstA (cap : Caps) : Step LS LQA LAA := (lowA engLA cap.run).step
noncomputable def vstA (G : End) (E : Env) (cap : Caps) : Step VS VQA VAA := Prog.wrap (vaultA G E) (lstA cap)
theorem vstN_eq (G : End) (E : Env) (cap : Caps) : vstN G E cap = Prog.wrap (vaultN G E) (lst cap (unifT Om)) := rfl
abbrev IA := (Setup × World) × VS
noncomputable def istW (G : End) (cap : Caps) (E : Env) : Step IA CmdA AnsA := Prog.wrap (ctrlA cap E false) (vstA G E cap)

variable (G : End) (E : Env) (cap : Caps) {α : Type}
namespace Lk
theorem lstA_eng (s : LS) (n : Nat) (q : NQ) (g : LAA × LS → Rat) : (lstA cap s (.inr (n, q))).E g = match s.2[n]? with
      | none => 0
      | some u => (stLA u q).E fun r => g (.inr r.1, (s.1, s.2.set n r.2)) := by
  have e : (lstA cap s (.inr (n, q))).E g = (vecStep stLA s.2 (n, q)).E fun r => g (.inr r.1, (s.1, r.2)) :=
    (E_map _ _ _).trans (E_map (fun r : EA × List LSt => ((.inr r.1 : LAA), r.2)) (vecStep stLA s.2 (n, q)) _)
  rw [e]; unfold vecStep
  cases s.2[n]? with
  | none => simp
  | some u => simp only [E_map]
theorem liftE_run (N : Nat × Nat) (T : Prog LQ LA α) (s : LS) (g : α × LS → Rat) :
    ((liftE N T).run (lstA cap) s).E g = (T.run (lst cap (unifT Om)) s).E g := by
  induction T generalizing s with
  | ret x => rfl
  | coin d k ih => simp only [liftE, run, E_bind]; exact E_congr _ fun b => ih b s
  | ask q k ih =>
    simp only [liftE, run, E_bind]
    rcases q with x | ⟨n, R | x⟩
    · have a : ∀ F : LAA × LS → Rat, (lstA cap s (.inl x)).E F = (lazy (univ Y) s.1 x).E fun r => F (.inl r.1, (r.2, s.2)) := fun F =>
        (E_map _ _ _).trans (E_map (fun r : Y × Table Bytes Y => ((.inl r.1 : LAA), r.2)) _ _)
      have b : ∀ F : LA × LS → Rat, (lst cap (unifT Om) s (.inl x)).E F = (lazy (univ Y) s.1 x).E fun r => F (.inl r.1, (r.2, s.2)) := fun F =>
        (E_map _ _ _).trans (E_map (fun r : Y × Table Bytes Y => ((.inl r.1 : LA), r.2)) _ _)
      rw [upQ, a, b]; exact E_congr _ fun r => ih _ _
    all_goals
      rw [upQ, lstA_eng, lst_eng]
      cases s.2[n]? with
      | none => rfl
      | some u => simp only [stLA, E_map]; exact E_congr _ fun r => ih _ _
theorem corruptionAll_run (pl : List (Nat × Id)) (s : LS) (g : List Om × LS → Rat) :
    ((corruptionAll pl).run (lstA cap) s).E g = (expoAll pl s.2).E fun r => g (r.1, (s.1, r.2)) := by
  induction pl generalizing s g with
  | nil => simp only [corruptionAll, expoAll, run, E_pure]
  | cons x l ih =>
    simp only [corruptionAll, expoAll, run, E_bind, lstA_eng]
    cases s.2[x.1]? with
    | none => exact (E_zero_dist _).symm
    | some u => simp only [stLA, E_map, E_bind, E_run_map, ih]
def isForge : VQA → Nat | .q (.forge ..) _ => 1 | _ => 0
theorem cost_forge : Cost isForge 101 0 0 :=
  ⟨fun _ _ _ => ⟨fun _ => .refl, fun _ _ _ => .refl, fun _ => .refl, fun _ _ _ => .refl, fun _ => .refl, .refl⟩,
   fun _ _ => .refl, fun _ _ _ _ _ _ => .refl, fun _ _ _ _ _ => .refl, fun _ _ => .refl⟩
end Lk
open Lk
theorem liftA_run (N : Nat × Nat) (T : Prog VQ VA α) (s : VS) (g : α × VS → Rat) :
    ((liftA N T).run (vstA G E cap) s).E g = (T.run (vstN G E cap) s).E g := by
  induction T generalizing s with
  | ret x => rfl
  | coin d k ih => simp only [liftA, run, E_bind]; exact E_congr _ fun b => ih b s
  | ask q k ih =>
    have a : ∀ F : VAA × VS → Rat, (vstA G E cap s (.q q N)).E F = (vstN G E cap s q).E fun r => F (.a r.1, r.2) := fun F => by
      simp only [vstA, vstN_eq, Prog.wrap, vaultA, E_map, E_run_map, liftE_run]
    simp only [liftA, run, E_bind, a]
    exact E_congr _ fun r => ih _ _
/-- Without a call forge, the end does not show. -/
theorem vstN_run (T : Prog VQ VA α) (h : Budget (fun x => isForge (.q x (0, 0))) T 0) (s : VS) (g : α × VS → Rat) :
    (T.run (vstN G E cap) s).E g = (T.run (vst E cap (unifT Om)) s).E g := by
  induction T generalizing s with
  | ret x => rfl
  | coin d k ih => simp only [run, E_bind]; exact E_congr_supp fun b hb => ih b (h b hb) s
  | ask q k ih =>
    have a : vstN G E cap s q = vst E cap (unifT Om) s q := by
      have := h.1
      cases q <;> first | rfl | cases this
    simp only [run, E_bind, a]
    exact E_congr _ fun r => ih _ ((h.2 r.1).mono (by omega)) _
variable (U : Setup)
theorem istW_step (w : IW) (q : CmdA) (g : AnsA × IA → Rat) : (istW G cap E ((U, w.1), w.2) q).E g =
    (istA cap E (U, w) q).E fun r => g (r.1, ((r.2.1, r.2.2.1), r.2.2.2)) := by
  cases q with
  | c q =>
    simp only [istW, istA, Prog.wrap, ctrlA, E_map, E_run_map, liftA_run]
    exact vstN_run G E cap _ ((ctrl1_bud cost_forge (Nat.le_refl _) (0, 0) ..).mono (by simp)) _ _
  | corrupt D i => simp only [istW, istA, vstA, Prog.wrap, ctrlA, vaultA, run, E_map, E_bind, E_run_map, corruptionAll_run, E_pure]
theorem istW_run (T : Prog CmdA AnsA α) (w : IW) (g : α × IA → Rat) : (T.run (istW G cap E) ((U, w.1), w.2)).E g =
    (T.run (istA cap E) (U, w)).E fun r => g (r.1, ((r.2.1, r.2.2.1), r.2.2.2)) := by
  induction T generalizing U w with
  | ret x => simp only [run, E_pure]
  | coin d k ih => simp only [run, E_bind]; exact E_congr _ fun b => ih b U w
  | ask q k ih => simp only [run, E_bind, istW_step]; exact E_congr _ fun r => ih _ r.2.1 r.2.2
omit G in
theorem istA_cor (w : IW) (p : Party) (g : AnsA × Setup × IW → Rat) :
    (istA cap E (wide U cap, w) (.corrupt (· / (cap.run + 1) = p.1) p.2)).E g =
      (corI U cap p w).E fun r => g (.opened r.1.1 r.1.2, wide (U.add p) cap, r.2) := by
  simp only [istA, corI, E_map, wide_add]
omit G in
theorem liftC_run (T : Prog Cmd Ans α) (w : IW) (g : α × Setup × IW → Rat) : ((liftC T).run (istA cap E) (wide U cap, w)).E g =
    (T.run (ist U cap E (unifT Om)) w).E fun r => g (r.1, wide U cap, r.2) := by
  induction T generalizing w with
  | ret x => simp only [liftC, run, E_pure]
  | coin d k ih => simp only [liftC, run, E_bind]; exact E_congr _ fun b => ih b w
  | ask q k ih => simp only [liftC, run, E_bind, istA, E_map]; exact E_congr _ fun r => ih _ _

theorem lowA_init (F : LS → Rat) : (lowA engLA cap.run).init.E F = F (iw0 cap).2.2 := by
  have i0 : ∀ (n : Nat) (G : List LSt → Rat), (iid (Dist.pure (none : LSt)) n).E G = G (List.replicate n none) := fun n => by
    induction n with
    | zero => intro G; simp [iid]
    | succ n ih => intro G; simp only [iid, E_bind, E_pure, E_map, ih]; rfl
  exact (E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans (i0 _ _)))
/-- From lazy to true runs, for events on the output and the vault. -/
theorem vstA_le (T : Prog VQA VAA α) (f : α × VSt → Bool) : (T.run (vstA G E cap) (iw0 cap).2).E (fun r => ind (f (r.1, r.2.1))) ≤
    ((T.via (vaultA G E) .init).out (lowA engA cap.run)).Pr f := by
  refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans (lowA_close cap.run _ (T.via (vaultA G E) .init) _ (test_ind f)) (le_of_eq' (Rat.add_zero _)))
  unfold Prog.out
  rw [E_map, E_bind]
  exact ((lowA_init cap _).trans (E_run_via (vaultA G E) (lstA cap) T .init (iw0 cap).2.2 fun r : α × VS => ind (f (r.1, r.2.1)))).symm
theorem istA_le (A : Prog CmdA AnsA α) (f : (α × Setup × World) × VSt → Bool) :
    (A.run (istA cap E) (U, iw0 cap)).E (fun r => ind (f ((r.1, r.2.1, r.2.2.1), r.2.2.2.1))) ≤
      (((A.via (ctrlA cap E false) (U, {})).via (vaultA G E) .init).out (lowA engA cap.run)).Pr f :=
  Rat.le_trans (le_of_eq' ((E_run_via (ctrlA cap E false) (vstA G E cap) A (U, {}) (iw0 cap).2
    fun r : α × IA => ind (f ((r.1, r.2.1), r.2.2.1))).trans (istW_run G E cap U A (iw0 cap) _)).symm) (vstA_le G E cap _ f)
theorem stPlay : StPlay := fun G U cap α A fin => by
  refine E_mono _ fun E => Rat.le_trans (le_of_eq' ?_) (Rat.le_trans (vstA_le G E cap (progA U cap false A (fin E) E) (·.1))
    (le_of_eq' ?_))
  · unfold progA
    rw [E_run_bind]
    simp only [liftA_run]
    exact ((E_run_via (ctrlA cap E false) (vstA G E cap) (A E) (U, {}) (iw0 cap).2
      fun r : α × IA => ((fin E r.1 r.2.1.1 r.2.1.2).run (vstN G E cap) r.2.2).E fun u => ind u.1).trans
      (istW_run G E cap U (A E) (iw0 cap) _)).symm
  · unfold Dist.Pr vaultSysA
    rw [PG.out_over]
    simp only [Prog.out, E_map, E_bind, E_run_map, id]

end E2E.AR
