import Flurry.Proof.StrongTop
import Flurry.Proof.End
import Flurry.Proof.Pick
/-! # The one-more form's last step: one of the points is not set, and its signature solves SelfTargetMSIS -/
noncomputable section
open Common
namespace Flurry.Strong
open Classical Finset Function Ending
open scoped ENNReal
variable {G : Setting} {w τ : ℕ} {g : Fn G} {rho : Rho} {A : Mat} {t : Vec 6 Fq}

/-- The output of toSis. -/
def chosen (f : Many G w) (_ : Prop) (x : Fin f.m → Read) (_ : Mem G) (K : Kept G) : World.Target :=
  ((List.ofFn fun i => ((x i).1, (x i).2.1, (f.sig i).z)).find? fun y => K.set (y.1 ++ w1Encode y.2.1) = none).getD ([], 0, 0)
/-- On a good state of the invariant, the wrapper's event makes the output a solution. -/
theorem chosen_solves {m K} (h : Held g rho A τ t m K) (hI : m.Inv) (few : #G.C < G.T) (tw : ¬ Twin g τ t m K)
    {f : Many G w} {K' K''} (c : More K K')
    (c' : More K K'') (told : Told K' f.pk.encode f.msg (muAt g K f.pk f.msg)) {ok ok' x}
    (won : wonAt Past τ (wrapped (hashAt g K) rho A f) ok x m K') :
    Solved g A t (chosen f ok' (pointsBy (hashAt g K) f) m K'') := by
  obtain ⟨⟨good, backs, many⟩, at'⟩ := won
  have a : Apart (hashAt g K) rho A f := by
    by_contra n
    simp [wrapped, if_neg n] at many
  simp only [wrapped, if_pos a, List.length_replicate] at backs many at'
  obtain ⟨pass, epk, eA⟩ := a
  have pk := epk.symm.trans (aimed (h.mild c.mild) hI good backs at')
  have inj := (eA (encodings.2.2.2.1 _ _ pk).1).2
  obtain ⟨i, free⟩ : ∃ i, K.set (pointAt g K f.pk f.msg (f.sig i)) = none := by
    by_contra all
    push Not at all
    obtain ⟨own, io, ho⟩ := set_complete h hI few c good tw backs at' epk told
    have le := Set.encard_le_encard_of_injOn (f := fun i => own (pointAt g K f.pk f.msg (f.sig i))) (s := Set.univ)
      (t := complete m f.r f.msg) (fun i _ => ho _ (all i)) fun i _ j _ e =>
        inj (encodings.2.1 (List.append_cancel_left (io (all i) (all j) e)))
    simp only [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at le
    exact absurd many (not_lt.2 le)
  unfold chosen
  rw [c'.mild.2]
  generalize e : List.find? _ _ = o
  cases o with
  | none => exact absurd (decide_eq_true free) (List.find?_eq_none.1 e _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  | some y =>
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_find?_eq_some e)
    have free := List.find?_some e
    exact solved_at h few (pass j) pk (fun e => (eA e).1) (of_decide_eq_true free)
/-- The last step for the wrapper. -/
theorem ends_strong (keeping : Keeping) : Ends := by
  intro G w 𝒜 τ few hP hπ
  obtain ⟨I, hI⟩ := keeping G few hP
  refine to_problem hπ τ _ (wrap 𝒜) (fun A t => play (code A (target A t τ)) A .empty 𝒜
    (readingAll (code A (target A t τ)) A chosen)) fun g A t μ hμ => ?_
  rw [Ending.mean_play, ← mean_const (unif Rho) (G.U ^ 2 * μ), ← mean_add]
  refine mean_mono _ fun rho _ => ?_
  rw [worth_wrap _ (fun s => hashAt g s.2) (atFixed_f (F := hashAt g) (fun y K => fx_readF y K) rho A)]
  refine worth_twin hI hμ (fun _ _ => ?_) (fun f s hs tw => ?_) _
  · exact mean_le _ fun _ _ => ind_le_one _
  obtain ⟨K1, c1, told, e1⟩ := fx_reading (g := g) (rho := rho) (A := A) (make := target A t τ) (wonAt Past τ)
    (wrapped (hashAt g s.2) rho A f) s.2
  obtain ⟨K2, c2, e2⟩ := gives_readingAll (gives_fips (g := g) (c := code A (target A t τ)) (I := More s.2)
    (F := hashAt g s.2) (fun y K c => c.hash g ▸ fx_readF y K) fun y d K c => c.trans (.note K y d)) A chosen rho f s.2 (.refl _)
  rw [ends, e1, e2, mean_pure, mean_pure]
  exact ind_mono fun won => chosen_solves (ok' := True) hs.2 (hI.inv _ hs.1) few tw c1 c2 told won
end Flurry.Strong
