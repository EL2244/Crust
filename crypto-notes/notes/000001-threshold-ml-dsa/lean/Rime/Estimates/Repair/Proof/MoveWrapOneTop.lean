import Rime.Estimates.Repair.Proof.MoveWrapOneEarly
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
variable {G : Setting} {T : Signer G} [M : Caps]
theorem calls_wKeys (c : WCall G ⊕ Z3 T → Bool) (z : Z3 T) : Law.Calls c (wKeys.route z) 1 := Law.calls_map.2 (calls_one _)
theorem calls_keys {β : Type} {p : Prog (Z3 T) (V3 T) β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) (c : WCall G ⊕ Z3 T → Bool) :
    Law.Calls c (p.via wKeys.route) n := by
  simpa using calls_via (k := 1) h fun z => by simpa using calls_wKeys c z
theorem mhost_ora (lv : ℕ) (z : Ora T) (s : Over G) : mhost lv (.ora z) s = (·, s) <$> below (.ora z) := by
  unfold mhost; split <;> rfl
theorem wLayer_profile (c : Win) {o' : WCall G → Bool} (ho : ∀ n x, o' (.ask n x) = true) :
    (wLayer T c).Profile Call.isOra o' fun k => max k 1 := by
  rintro x ⟨s, t⟩ hx
  cases x with
  | ora z =>
    refine ⟨wKeys.route (Sum.inr (Sum.inl z)), ?_, fun k => ?_⟩
    · show (Law.nest (mhost 3) down (.ora z) (s, t)).via wKeys.route = _
      unfold Law.nest; rw [mhost_ora]; rfl
    · rcases z with y | _ | _ | _
      · cases y <;> first | exact ⟨ho _ _, le_max_left _ _, fun _ => trivial⟩ | exact ⟨le_max_right _ _, fun _ => trivial⟩
      all_goals exact ⟨le_max_right _ _, fun _ => trivial⟩
  | _ => cases hx
theorem wLayer_steps {C' : PieceSet G} {ld : Party G} {w : ℕ} (fit : Fit T C' ld w) (c : Win) (o' : WCall G ⊕ Z3 T → Bool) :
    (wLayer T c).Steps Call.isOra o' (fun _ => True) (Keygen.work G w) where
  first _ := spends_of (calls_keys (paced fit c 3).first _) (leaves_true _)
  host x s _ _ := spends_of (calls_keys ((paced fit c 3).host x s) _) (leaves_true _)
  last a s _ := calls_keys ((paced fit c 3).last a s) _
omit M in
theorem card_key : (Fintype.card Key : ℝ) = 2 ^ 256 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
theorem wraps_two (tl : Tools) : Each fun _ _ _ b v _ n => Hop v n (b 2) (b 3) M.messages M.messages 256 := by
  intro G T c C' ld w A v N fit hv hN
  have : Nonempty (wLayer T c).σ := ⟨(over0 (fun _ => none), ⟨0, fun _ => none, none, [], [], [], fun _ => T.empty, []⟩)⟩
  have h := keyed_layer tl (fun _ : WX G => unif Dig) M.messages
    (fun _ => (Finset.card_filter_le _ _).trans (by simp)) (wLayer T c) (wLayer_profile c fun _ _ => rfl)
    (wLayer_steps fit c _) hv hN
  rw [early_chance tl c A, late_chance tl c A, flat_chance, flat_chance, card_key, Fintype.card_fin] at h
  exact h
end Rime.Estimates.Repair.Moves
