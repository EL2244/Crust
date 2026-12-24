import Model.PB.Flat
import Model.PB.Early
import Model.PB.RA
import Model.PB.RBRun
import Model.PB.RBForm
namespace E2E.PB
open Skel Skel.Dist Skel.Prog Classical MM
attribute [local irreducible] unifT unifNat draws keyLaw

theorem linkB_init (E : Env) (cap : Caps) (k : FKey) (j : Nat) :
    LinkB E cap k j ([], {}) ({}, {}) [] where
  core := rfl
  out := rfl
  live := fun _ h => nomatch h
  tbl := fun _ _ h => nomatch h
  kr := by rw [if_pos (Nat.zero_le _)]
  ten := fun _ _ h => nomatch h
  tes := fun _ h => nomatch h
  d2n := fun _ _ h => nomatch h
  d2s := fun _ h => nomatch h
  blen := rfl
  bsum := Nat.zero_le _
  bat := fun _ _ _ h => nomatch h.1
  phs := fun _ h => nomatch h
  one := fun _ _ _ _ h => nomatch h
  pz := fun _ _ h => by rcases h with h | h <;> cases h
  psi := fun _ _ _ h => nomatch h.1
  cz := fun _ _ _ h => nomatch h.1
  gate := fun _ _ _ h => nomatch h.1
  ret := fun _ _ _ h => nomatch h.1
  msgs := fun _ h => nomatch h
  sg := rfl

theorem winF_nonneg (E : Env) (k : FKey) (s τ) : 0 ≤ winF E k s τ := by
  unfold winF
  split
  · split
    · split
      · exact Rat.le_refl
      · exact E_nonneg _ fun _ => ind_nonneg _
    · exact Rat.le_refl
  · exact Rat.le_refl

theorem val_g2_le_gF (hZ : StmtZ) (E : Env) (cap : Caps) {k : FKey} (j : Nat) (hs : Short k.s) (hp : k.pass = true)
    {α : Type} (T : Prog VQ VA α) :
    val (guarded E cap (core2 E k j)) (won j) T ([], {}) [] ≤ val (coreF E cap k j) (winF E k) T ({}, {}) [] := by
  refine val_le_cont (guarded E cap (core2 E k j)) (coreF E cap k j) (fun s => won j s []) (winF E k) (Inv E cap k j)
    (LinkB E cap k j) (inv_keeps E cap k j) (fun _ => ind_nonneg _) (winF_nonneg E k) (fun s s' τ _ hL => ?_)
    (fun s s' τ q f f' hI hL hC => ?_) T _ _ _ (inv_init E cap k j) (linkB_init E cap k j)
  · have : ¬ Won j s.1 := fun hw => by
      have := hL.live
      unfold Won at hw
      split at hw
      · rename_i e; rw [e] at this; exact this _ List.mem_cons_self trivial
      · rename_i e; rw [e] at this; exact this _ List.mem_cons_self trivial
      · exact hw
    unfold won
    rw [decide_eq_false this]
    exact winF_nonneg E k _ _
  · rw [ex_guarded]
    split
    · rename_i hl
      have : StepB E cap k j q := by
        cases q with
        | hash x => exact stepB_hash E cap k j x
        | new R => exact stepB_new E cap k j R
        | join n i l kn src => exact stepB_join E cap k j n i l kn src
        | reply n i x => exact stepB_reply E cap k j n i x
        | fin n i => exact stepB_fin E cap k j n i
        | peek n i l kn => exact stepB_peek E cap k j n i l kn
        | form n i w => exact stepB_form E cap k j hs hp n i w
        | encResp n i I l c => exact stepB_encResp E cap k j n i I l c
        | store n i p k' d => exact stepB_store E cap k j n i p k' d
        | forge n k' M σ => exact stepB_forge E cap k j n k' M σ
        | guess n p x => exact stepB_guess E cap k j hZ hs n p x
      exact this s s' τ f f' hI hL hl hC
    · exact ex_nonneg _ _ hC.nn

end E2E.PB

namespace E2E
open Skel Skel.Dist PB

theorem hopB : StmtB := fun hZ E cap j α T => by
  refine Rat.le_trans (wonAt_le E cap j T) ?_
  rw [val_early]
  refine Rat.le_trans (E_mono _ fun k => val_g1_le_g2 E cap k j T []) ?_
  refine E_mono_supp fun k hk => ?_
  cases hp : k.pass with
  | false => rw [val_fail E cap k j (fkey_short hk) hp]; exact Rat.le_refl
  | true => 
    rw [if_pos rfl]
    exact Rat.le_trans (val_g2_le_gF hZ E cap j (fkey_short hk) hp T) (le_of_eq' (realWin_eq E cap k j T).symm)

end E2E
