import Flurry.Proof.SettleKernel
import Common.Basic
import Common.Oracle
import Common.Prog
import Common.MLDSA
import Common.Dist
import Common.Tools.Mean
/-! # The ideal world of Masks under asking is at most masked -/
noncomputable section
open Common
namespace Flurry.Settle
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} (g : (z : Bytes ⊕ Own G) → Plain G z)

def idealAt : Kernel (Beyond G) (Seen G) := fun c s => Common.fixed g (passing (Masks.ideal G.Cᶜ none) c s)
theorem ideal_sides : Sides g (idealAt g) := fun z t => by
  show Common.fixed g (_ <$> call z) = _
  rw [fx_map, fx_call, PMF.pure_map]
theorem ideal_call (x : Ask G) (s : Seen G) : idealAt g (.inr x) s = Masks.ideal G.Cᶜ none x s := fx_sample ..
/-- The public states agree, the states agree but for the debts, and the game's state follows them. -/
def Near' (x : (Mem G × Mid G) × Seen G) (y : Mem G × Mid G) : Prop :=
  y.1 = x.1.1 ∧ ∃ φ d, y.2 = owing d x.1.2 ∧ Track x.1.1 x.1.2.log φ x.2 ∧ Owes x.1.1 φ x.2 d
theorem spotted_now {m : Mem G} {t a ct k} (I : m.Inv) (ha : m.tokens t = some a) (hc : a.bound = some ct)
    (hk : m.keys a.key = some k) (y : Bytes) (K : Mid G) :
    Spotted m (logged' g k ct y K).log ct (k.kid, bound g k ct y) :=
  have e := (found I ha hc hk).1
  ⟨e.symm, _, y, List.mem_cons_self⟩
variable (A : Mat) (rho : Rho)
theorem right_step (x : Call G) (s t) (F F' : _ → ℝ≥0∞) (I : s.1.1.Inv) (h : Near' s t)
    (bad : ∀ r s', s'.1.2.dead → F (r, s') = 0) (hF : ∀ r s' t', Near' s' t' → F (r, s') ≤ F' (r, t')) :
    mean (askK (idealAt g) A rho x s) F ≤ mean (atFixed g (guard (masked A)) rho A x t) F' := by
  obtain ⟨⟨m, K⟩, s⟩ := s
  obtain ⟨m', K'⟩ := t
  obtain ⟨e1, φ, d, e2, tr, ow⟩ := h
  dsimp only at e1 e2 tr ow I
  subst e1 e2
  by_cases hx : IsAnswer x
  · cases x with
    | answer t sd =>
      rcases cases_answer m' t with ⟨a, ct, k, ha, hc, hk⟩ | h'
      · rw [ask_found A rho sd K ha hc hk (ideal_sides g), plain_found A rho sd _ ha hc hk (masked A) rfl fun _ => rfl,
          (calm_front A k ct sd).1 d K trivial, fx_map, mean_map]
        refine mean_mono _ fun r hr => ?_
        have ex := (calm_front A k ct sd).ext K r hr
        obtain ⟨_ | u, K1⟩ := r
        · exact hF _ _ _ ⟨rfl, φ, d, rfl, tr.mono (still_taken ..) ex.2.1, ow.mono (still_taken ..)⟩
        · simp only [Option.elim_some]
          split_ifs with fit
          · have tr' : Track m' (logged' g k ct u.2.1 K1).log φ s :=
              tr.mono ⟨rfl, List.Subset.refl _⟩ (List.Subset.trans ex.2.1 (List.subset_cons_self ..))
            have n := tr'.now I ha hc hk fit
            have sp := spotted_now g I ha hc hk u.2.1 K1
            rw [ideal_call, Masks.ideal, if_pos (tr'.passes _ n), fx_masked]
            by_cases fin : Final ct.S k.i fun j => (j, ct) ∈ m'.answered
            · rw [if_pos fin, if_pos ((tr'.last n).2 fin), mean_pure]
              refine le_of_eq_of_le ((mean_map ..).trans (mean_pure ..)) ?_
              rw [ow.now n]
              exact hF _ _ _ ⟨rfl, _, d, rfl, tr'.after _ _ n sp t _ _, ow.after _ _ n t _ _ (fun _ _ => rfl) fun u => (u fin).elim⟩
            · rw [if_neg fin, if_neg fun u => fin ((tr'.last n).1 u), mean_map]
              refine le_of_eq_of_le (mean_map ..) (mean_mono _ fun z _ => ?_)
              exact hF _ _ _ ⟨rfl, _, _, rfl, tr'.after _ _ n sp t _ _,
                ow.after _ _ n t _ _ (fun _ e => update_of_ne e ..) fun _ => update_self ..⟩
          · exact (bad _ _ trivial).trans_le zero_le
      · rw [askK, served, answer_lost _ _ _ _ _ h', run_pure, PMF.pure_map, atFixed, answer_lost _ _ _ _ _ h', fx_pure,
          mean_pure, mean_pure]
        exact hF _ _ _ ⟨rfl, φ, d, rfl, tr, ow⟩
    | _ => exact hx.elim
  · rw [ask_calm A rho (ideal_sides g) x hx, mean_map, atFixed, atFixed, masked_step rho A x hx,
      (calm_step m' rho A x hx).1 d (m', K) ⟨rfl, List.Subset.refl _⟩, fx_map, mean_map]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨st, ex⟩ := calm_top A rho x hx _ r hr
    exact hF _ _ _ ⟨rfl, φ, d, rfl, tr.mono st ex.2.1, ow.mono st⟩
theorem right {I : Mem G → Prop} (L : Lasting I) (E : Event G) (p : Prog (Call G) Call.Reply (Forgery G)) :
    worth (askK (idealAt g) A rho) (endsBy (idealAt g) (guard (asking A)) A rho E) p ((.empty, .empty 0), .empty) ≤
      worth (atFixed g (guard (masked A)) rho A) (ends g (guard (masked A)) A (wins E) rho) p (.empty, .empty 0) := by
  refine (worth_le_bad (fun s t => I t.1 ∧ Near' s t) (fun s => s.1.2.dead)
    (fun x s d => asking_dead A rho (ideal_sides g) x s d) (fun f s d => ?_) (fun f s t h => ?_)
    (fun x s t F F' h bad hF => ?_) p).2 _ _ ⟨L.start, rfl, fun _ => (0, 0), 0, rfl, Track.start _, Owes.start _⟩
  · obtain ⟨s, t⟩ := s
    rw [ends_ask A rho (ideal_sides g), ends_eq]
    exact mean_zero fun r hr => verdict_zero fun u => u.2.2 (((calm_checks A f).ext _ r hr).1 d)
  · obtain ⟨⟨m, K⟩, s⟩ := s
    obtain ⟨m', K'⟩ := t
    obtain ⟨-, e1, φ, d, e2, -⟩ := h
    dsimp only at e1 e2
    subst e1 e2
    rw [ends_ask A rho (ideal_sides g), ends_eq, ends_eq]
    have e := (calm_checks A f).1 d K trivial
    refine le_of_eq (Eq.trans ?_ (congrArg (fun q => mean (Common.fixed g q) _) e).symm)
    rw [fx_map, mean_map]; rfl
  · refine (right_step g A rho x s t F (fun r => if I r.2.1 then F' r else ⊤) (h.2.1 ▸ L.inv _ h.1) h.2 bad
      fun r s' t' n => ?_).trans (mean_mono _ fun r hr => ?_)
    · split_ifs with i
      exacts [hF r s' t' ⟨i, n⟩, le_top]
    · rw [if_pos (fx_leaves g (L.step _ _ _ (masked A) rho A x t h.1) r hr)]
end Flurry.Settle
