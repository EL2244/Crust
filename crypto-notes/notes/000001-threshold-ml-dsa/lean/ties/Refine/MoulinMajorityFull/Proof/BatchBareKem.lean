import Refine.MoulinMajorityFull.Proof.LocalFlowNs
import Refine.MoulinMajorityFull.Proof.LocalNamed
import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Bare
open Classical Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} {X : Tables}

def Same (X : Tables) (p q : Prg α) : Prop := ∀ l, exec X p.run l = exec X q.run l ∧ pointsAsked X p.run l = pointsAsked X q.run l
theorem same_refl (p : Prg α) : Same X p p := fun _ => ⟨rfl, rfl⟩
theorem same_bind (p : Prg α) {f g : α → Prg β} (h : ∀ a l l', exec X p.run l = (.ok (.ok a), l') → Same X (f a) (g a)) :
    Same X (p >>= f) (p >>= g) := fun l => by
  rw [exec_prg_bind, exec_prg_bind, pointsAsked_prg_bind, pointsAsked_prg_bind]
  rcases e : exec X p.run l with ⟨(_ | a) | _ | _, l'⟩ <;> first | exact ⟨rfl, rfl⟩ | skip
  exact ⟨(h a l l' e l').1, congrArg _ (h a l l' e l').2⟩
theorem Same.meets {T L : Type} {line : L → Line} {kind : T → Halt → Prop} {c l R} {p q : Prg α} (e : Same X p q)
    (h : Meets X line kind c q l R) : Meets X line kind c p l R := by
  unfold Meets at h ⊢; rw [(e l).1, (e l).2]; exact h
theorem tail_late (K : Kem) {y : Landing G} (h : y.n ≠ 0) (H : Here G) : (Here.takeTail K y).run H = (tailRest y H).run H := by
  rw [takeTail_rest]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, if_neg (show ¬ (y.n = 0 ∧ H.bare = false) from fun u => h u.1), lift, StateT.run_lift]
theorem tailRest_n (y : Landing G) (H S : Here G) {v H' l l'} (h : exec X ((tailRest y H).run S).run l = (.ok (.ok (v, H')), l')) :
    H'.l.n = H.l.n := by
  change exec X (Run.prog (tailRest y H) S) l = _ at h
  unfold tailRest at h
  obtain ⟨_, _, h⟩ := exec_lift_bind X _ _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := exec_lift_bind X _ _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := exec_lift_bind X _ _ _ _ _ _ h
  obtain ⟨_, H₂, l₂, hs, h⟩ := exec_bind_ok X _ _ _ _ _ _ h
  obtain ⟨rfl, -⟩ := exec_set_eq X _ _ _ _ _ _ hs
  obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h
  rfl
theorem early_same {S : Type} (o : S → PartyState G) (hd af) (tl tl' : Landing G → StateT S Prg (Broadcast G × (Party G → Vals))) (I : S → Prop)
    (h : ∀ b e li sp st s y s' l l', I s → exec X ((hd b e li sp st).run s).run l = (.ok (.ok (.done y, s')), l') →
      (tl y).run s' = (tl' y).run s' ∧ ∀ v s₁ l₁ l₂, exec X ((tl' y).run s').run l₁ = (.ok (.ok (v, s₁)), l₂) →
        ∀ u s₂ l₃ l₄, exec X ((af e li sp).run s₁).run l₃ = (.ok (.ok (u, s₂)), l₄) → I s₂) (e : PreCommit G α) :
    ∀ s, I s → Same X ((earlyP ⟨o, hd, tl, af⟩ e).run s) ((earlyP ⟨o, hd, tl', af⟩ e).run s) := by
  induction e with
  | done _ => exact fun _ _ => same_refl _
  | fail => exact fun _ _ => same_refl _
  | ask x _ => exact x.elim
  | send m k ih =>
    intro s hs
    simp only [earlyP, Role.oneRound, StateT.run_bind, StateT.run_get, pure_bind, LawfulMonad.bind_assoc]
    refine same_bind _ ?_
    rintro ⟨y | m', s'⟩ l l' he
    · obtain ⟨a, b⟩ := h _ _ _ _ _ s y s' l l' hs he
      simp only [StateT.run_map, bind_map_left, a]
      refine same_bind _ ?_
      rintro ⟨⟨r, u⟩, s₁⟩ l₁ l₂ h₁
      simp only [StateT.run_bind]
      refine same_bind _ ?_
      rintro ⟨u', s₂⟩ l₃ l₄ h₂
      exact ih r u s₂ (b _ _ _ _ h₁ _ _ _ _ h₂)
    · exact same_refl _
theorem early_kem (K K' : Kem) (e : PreCommit G α) (H : Here G) (hn : H.l.n ≠ 0) :
    Same X ((earlyP (partyRole K) e).run H) ((earlyP (partyRole K') e).run H) := by
  refine early_same _ _ _ _ _ (·.l.n ≠ 0) (fun b e li sp st s y s' l l' hs he => ?_) e H hn
  obtain ⟨a, b⟩ := sendHead_n X _ _ _ _ _ s s' y l l' he
  have hy : y.n ≠ 0 := a ▸ hs
  refine ⟨(tail_late K hy s').trans (tail_late K' hy s').symm, fun v s₁ l₁ l₂ h₁ u s₂ l₃ l₄ h₂ => ?_⟩
  rw [tail_late K' hy] at h₁
  obtain ⟨-, rfl, -⟩ := exec_pure_eq X _ _ _ _ _ _ h₂
  rw [tailRest_n y s' s' h₁, b]; omega
end Refine.MoulinMajorityFull.Bare
