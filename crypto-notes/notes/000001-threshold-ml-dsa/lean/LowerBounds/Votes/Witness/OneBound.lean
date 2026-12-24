import LowerBounds.Votes.Witness.OneSound2
import LowerBounds.Votes.Proof.Cert.Bound
import LowerBounds.Votes.Proof.Cert.Numbers
/-! The bound at one secret, and a control: with no soundness a certificate can be empty. -/

namespace LowerBounds.Votes.Cert.One
open Finset LowerBounds.Votes.Cert

noncomputable section

theorem inst_bites : 1 ≤ certBits 10 0 1 1 :=
  bits_ge (n := 5) _ (10 - 0.02 - (1 + 3) / (0 + 1) - 5) (by norm_num) (by norm_num)
    (by push_cast; ring) (by norm_num) (by norm_num)

theorem cert_inst : certBits 10 0 1 1 ≤ 11 := by
  have h := cert_bound (Sc1 11) 10 0 (le_refl _) (le_refl _) (by norm_num) (by norm_num)
    (by simp [Fintype.card_bool, Fintype.card_fin]) (sound1 (s := 11) (by norm_num))
  unfold certBits; exact_mod_cast h

theorem inst_honest (ω : Bs 11) (G : Pt 1 (Bs 11) Empty → Bs 11) :
    ((Sc1 11).V ((W1 11).pub ω) (pinsOf (W1 11) G ω) (((Sc1 11).enc ((W1 11).pub ω) fun a => (W1 11).x a ω).run G)).run G
      = true := ((Sc1 11).honest ω G).1

theorem inst_sound_lt_one (Qb : ℕ) (h : Qb ≤ 2 ^ (10 - 1)) : (1 + (Qb : ℝ)) / 2 ^ 10 < 1 := by
  have : (Qb : ℝ) ≤ 512 := by exact_mod_cast h
  rw [div_lt_one (by positivity)]; linarith

def W0 : World Unit Unit Unit Unit Unit 1 where
  w := fun _ => 1
  w_nonneg := fun _ => zero_le_one
  w_sum := by simp
  st := fun _ _ => ()
  own := fun _ => ()
  x := fun _ _ => ()
  own_det := fun _ _ _ _ => rfl
  pub := fun _ => ()

def Sc0 : Scheme W0 Empty (Bs 11) 0 1 0 where
  V := fun _ _ _ => .ask (.inl (0, ())) fun _ => .ret true
  enc := fun _ _ => .ret fun i => i.elim0
  V_bnd := fun _ _ _ => Alg.bound_ask_succ fun _ => Alg.bound_ret _ _
  enc_bnd := fun _ _ => Alg.bound_ret _ _
  honest := by
    intro ω G
    refine ⟨rfl, ?_, ?_⟩
    · intro a; fin_cases a; simp [W0]
    · intro b a hba; exact absurd hba (by fin_cases b; fin_cases a; simp)

theorem control_not_sound : ¬ Sound Sc0 10 0 := by
  intro hS
  have h := cert_bound Sc0 10 0 (le_refl _) (le_refl _) (by norm_num) (by norm_num)
    (by simp [Fintype.card_bool, Fintype.card_fin]) hS
  have hb := inst_bites
  unfold certBits at hb
  push_cast at h hb
  linarith

end
end LowerBounds.Votes.Cert.One
