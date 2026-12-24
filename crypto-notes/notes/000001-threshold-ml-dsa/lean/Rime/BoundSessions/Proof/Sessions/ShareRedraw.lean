import Rime.BoundSessions.Proof.Sessions.ShareHideRun
import Rime.BoundSessions.Proof.Sessions.ShareRedrawFit
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}

def fixHost {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : Host V Unit := fun x _ => .pure (g x, ())
variable (g : (z : Low ρ W ⊕ ℕ) → Wider ρ W z)
def Second : Tie ρ Unit Unit := fun _ _ S _ _ => ∀ w ∈ S, w.a.x = g (.inr w.a.n) ∧ w.a' = { w.a with x := 0 }
theorem fits_second : Fits (fixHost g) (fixHost g) ahead behind (Second g) where
  mono := fun _ _ _ _ _ _ _ i _ s w hw => i w (s hw)
  read x K n S _ _ i := (Le.refl _ _).mono fun _ _ _ _ j => ⟨j.1, i⟩
  f y c n S _ _ i := (Le.refl _ _).mono fun _ _ _ _ j => ⟨j.1, i⟩
  mask i q a lab v K n S _ _ j := Le.inner (I := Second g K.cells n S)
    (fun z _ _ _ i => (Le.refl _ _).mono fun _ _ _ _ j => ⟨j.1, i⟩) j i q a lab v K
  close A st c n S _ _ i _ _ := Le.draw _ fun
    | none => Le.pure (.inl ⟨rfl, rfl, i⟩)
    | some _ => (Le.refl (lowIn (.tok n)) ()).bind fun cm _ _ _ ⟨e, _⟩ F F' le => by
      subst e
      show avg ((PMF.pure _).bind _) F ≤ avg ((unif (Wraps ρ)).bind _) F'
      rw [PMF.pure_bind]
      show avg ((unif (Wraps ρ)).bind _) F ≤ _
      rw [avg_bind', avg_bind']
      refine le_of_le_of_eq (avg_le_avg _ fun pad _ => ?_) (mean_unif_equiv (Equiv.addLeft (highs A (g (.inr n)))) _)
      refine (avg_pure ..).le.trans (le_of_le_of_eq ?_ (avg_pure ..).symm)
      refine le _ _ _ _ (.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, ?_⟩)
      rintro w (rfl | hw)
      · exact ⟨rfl, rfl⟩
      · exact i w hw
  shown w c n S _ _ i _ hw := Le.draw _ fun sd => Le.congr (Le.pure (a := { w.a with sd := sd }) (a' := { w.a with sd := sd })
    ⟨rfl, fun y hy => i y hy.1⟩) rfl (by
      rw [(i w hw).2]
      refine (PMF.pure_bind ..).trans ?_
      show PMF.pure (Tok.mk _ (g (.inr w.a.n)) _ _ _, _) = _
      rw [← (i w hw).1]; rfl)

variable {T : Tab (Low.Ans (ρ := ρ) (W := W))} {U : Tab (Wider ρ W)}
def Third : Tie ρ (Tab (Wider ρ W)) (Tab (Low.Ans (ρ := ρ) (W := W))) := fun _ n S U T => (∀ z, True → U (.inl z) = T z) ∧
  (∀ j, n ≤ j → U (.inr j) = none) ∧ ∀ w ∈ S, U (.inr w.a.n) = none ∧ w.a' = w.a
theorem Third.read {c n S} (i : Third c n S U T) (z : Low ρ W) :
    Le (wideHost ρ W) (lowHost' ρ W) (lowIn z) U (call z) T fun a U' a' T' => a' = a ∧ Third c n S U' T' :=
  Le.peek (by rw [law_lowIn, i.1 z trivial]) (law_low' z) (fun _ => ⟨rfl, i⟩) fun v _ => ⟨rfl, update_both i.1 z v,
    fun j l => (update_of_ne (by simp) ..).trans (i.2.1 j l),
    fun w hw => ⟨(update_of_ne (by simp) ..).trans (i.2.2 w hw).1, (i.2.2 w hw).2⟩⟩
theorem fits_third : Fits (wideHost ρ W) (lowHost' ρ W) behind (redrawn false) Third where
  mono := fun _ _ _ _ _ _ _ i l s => ⟨i.1, fun j k => i.2.1 j (l.trans k), fun w hw => i.2.2 w (s hw)⟩
  read x K n S U T i := Le.reads (fun _ => i.read _) i _ x
  f y c n S U T i := i.read _
  mask i q a lab v K n S U T j := by
    have := Le.inner (low := lowIn) (low' := call) (I := Third K.cells n S) (fun z _ _ _ i => i.read z) j i q a lab v K
    rwa [via_call] at this
  close A st c n S U T i _ _ := Le.draw _ fun
    | none => Le.pure (.inl ⟨rfl, rfl, i.1, fun j l => i.2.1 j (by omega), i.2.2⟩)
    | some _ => (i.read (.tok n)).bind fun cm U' _ T' ⟨e, j⟩ => by
      subst e
      refine Le.draw _ fun sw => Le.pure (.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, j.1, fun k l => j.2.1 k (by omega), ?_⟩)
      rintro w (rfl | hw)
      · exact ⟨j.2.1 n le_rfl, rfl⟩
      · exact j.2.2 w hw
  shown w c n S U T i hn hw := by
    rw [(i.2.2 w hw).2]
    refine Le.draw _ fun sd => Le.bind (Le.peek (μ := many ρ) (o := none) (by rw [law_cell, (i.2.2 w hw).1]) (law_sample _ T)
      (J := fun x U' x' T' => x' = x ∧ Third c n {v ∈ S | v.a.n ≠ w.a.n} U' T')
      (fun _ => ⟨rfl, i.1, i.2.1, fun y hy => i.2.2 y hy.1⟩) fun x _ => ⟨rfl, fun z _ => ?_, fun j l => ?_, fun y hy => ⟨?_, (i.2.2 y hy.1).2⟩⟩)
      fun _ _ _ _ j => Le.pure ⟨by rw [j.1], j.2⟩
    · exact (update_of_ne (by simp) ..).trans (i.1 z trivial)
    · have := hn w hw
      exact (update_of_ne (by simp; omega) ..).trans (i.2.1 j l)
    · exact (update_of_ne (by simpa using hy.2) ..).trans (i.2.2 y hy.1).1
instance (z : Low ρ W ⊕ ℕ) : Countable (Wider ρ W z) := by
  rcases z with (x | _ | _ | _ | _) | _
  · cases x <;> infer_instance
  all_goals infer_instance
theorem redraws (T : Tools) : Redraws := by
  intro ρ W C' weak B _ _
  rw [stored, stored, chance_lazy T, chance_lazy T]
  refine ENNReal.toReal_mono (avg_ne_top _ fun _ => ind_le_one _) ?_
  have same {σ σ' : Type} (a : Bool) (_ : σ) (a' : Bool) (_ : σ') (e : a' = a) : indB a ≤ indB a' := by rw [e]
  have one := Fits.play C' fits_first (t := fun _ => none) (t' := fun _ => none)
    ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ h => h.elim⟩ weak false B (fun r => indB r.1) (fun r => indB r.1) same
  have three := Fits.play C' fits_third (t := fun _ => none) (t' := fun _ => none)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => h.elim⟩ weak false B (fun r => indB r.1) (fun r => indB r.1) same
  refine one.trans (le_trans ?_ three)
  rw [law_lazy, law_lazy, ← avg_map' _ Prod.fst indB, ← avg_map' _ Prod.fst indB, ← lazy_eq_map, ← lazy_eq_map]
  refine averaged _ _ _ _ (widerLaw ρ W) _ _ indB indB fun g => ?_
  show avg _ indB ≤ avg _ indB
  rw [Quantum.fixed_eq_lawWith, Quantum.fixed_eq_lawWith, avg_map', avg_map']
  exact Fits.play C' (fits_second g) (fun _ h => h.elim) weak false B _ _ same
end Rime.BoundSessions.Share
