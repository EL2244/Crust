import Rime.Estimates.Repair.Proof.MoveWrapOneTop
import Rime.Estimates.Repair.Proof.MoveWrapPadEarly
import Rime.Estimates.Repair.Proof.MoveWrapTwoWorld
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Wrap
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
variable {G : Setting} {T : Signer G} [M : Caps]
theorem calls_pKeys (c : PCall ⊕ Z3 T → Bool) (z : Z3 T) : Law.Calls c (pKeys.route z) 1 := Law.calls_map.2 (calls_one _)
theorem calls_pkeys {β : Type} {p : Prog (Z3 T) (V3 T) β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) (c : PCall ⊕ Z3 T → Bool) :
    Law.Calls c (p.via pKeys.route) n := by
  simpa using calls_via (k := 1) h fun z => by simpa using calls_pKeys c z
theorem pLayer_profile (c : Win) {o' : PCall → Bool} (ho : ∀ n x, o' (.ask n x) = true) :
    (pLayer T c).Profile Call.isOra o' fun k => max k 1 := by
  rintro x ⟨s, t⟩ hx
  cases x with
  | ora z =>
    refine ⟨pKeys.route (Sum.inr (Sum.inl z)), ?_, fun k => ?_⟩
    · show (Law.nest (mhost 4) down (.ora z) (s, t)).via pKeys.route = _
      unfold Law.nest; rw [mhost_ora]; rfl
    · rcases z with y | _ | _ | _
      · cases y <;> first | exact ⟨ho _ _, le_max_left _ _, fun _ => trivial⟩ | exact ⟨le_max_right _ _, fun _ => trivial⟩
      all_goals exact ⟨le_max_right _ _, fun _ => trivial⟩
  | _ => cases hx
theorem pLayer_steps {C' : PieceSet G} {ld : Party G} {w : ℕ} (fit : Fit T C' ld w) (c : Win) (o' : PCall ⊕ Z3 T → Bool) :
    (pLayer T c).Steps Call.isOra o' (fun _ => True) (Keygen.work G w) where
  first _ := spends_of (calls_pkeys (paced fit c 4).first _) (leaves_true _)
  host x s _ _ := spends_of (calls_pkeys ((paced fit c 4).host x s) _) (leaves_true _)
  last a s _ := calls_pkeys ((paced fit c 4).last a s) _
omit M in
theorem card_dig : (Fintype.card Dig : ℝ) = 2 ^ 512 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
theorem wraps_three (tl : Tools) : Each fun _ _ _ b v _ n => Hop v n (b 3) (b 4) M.messages M.messages 512 := by
  intro G T c C' ld w A v N fit hv hN
  have : Nonempty (pLayer T c).σ := ⟨(over0 (fun _ => none), ⟨0, fun _ => none, none, [], [], [], fun _ => T.empty, []⟩)⟩
  have h := keyed_layer tl (fun _ : Unit => unif (Fin G.width → Key)) M.messages
    (fun _ => (Finset.card_filter_le _ _).trans (by simp)) (pLayer T c) (pLayer_profile c fun _ _ => rfl)
    (pLayer_steps fit c _) hv hN
  rw [early_pchance tl c A, late_pchance tl c A, ← canon_chance tl c A, ← true_chance c A,
    ← tl.renames.1 ℕ (Option (WX G)) (WX G) (fun _ => Dig) (fun _ => unif Dig) ((rLayer T c).run A), false_chance tl c A,
    flat_chance, flat_chance, card_dig, Fintype.card_fin] at h
  exact h
end Rime.Estimates.Repair.Moves.Wrap
