import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Repair.Proof.MoveCount
import Rime.Estimates.Repair.Proof.OverSpec
import Shared.Circuit.Base1
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Shape
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.Count
open Rime.Estimates.Repair.Still.Keygen (Fit)
variable {G : Setting} {T : Signer G} [M : Caps] {α β : Type}

def lift : Still.Call T ⊕ Spot G → (Last G ⊕ Still.Call T) ⊕ Spot G
  | .inl x => .inl (.inr x)
  | .inr z => .inr z
theorem calls_up {C : (Last G ⊕ Still.Call T) ⊕ Spot G → Bool} {p : Mid T α} {n : ℕ} (h : Law.Calls (fun y => C (lift y)) p n) :
    Law.Calls C (up p) n := by
  refine Law.calls_mono (calls_via (k := 1) h fun y => ?_) (by simp)
  rcases y with x | z <;> exact calls_call _ (by simp [lift])
section
variable {C : (Last G ⊕ Still.Call T) ⊕ Spot G → Bool} {e τ a b d s' κ : ℕ} (m : Marks (fun y => C (lift y)) e τ a b d s')
  (hk : ∀ x : Last G, (C (.inl (.inl x))).toNat ≤ κ) (s : Over G)
include m hk
theorem calls_kem (x : Last G) : Law.Calls C (kem (T := T) x) κ := calls_call _ (hk x)
theorem calls_lastChecked (r : RecoveryData G) (no : β) (f : Dig → Over G → Top T (β × Over G)) {K : ℕ}
    (hf : ∀ gid s', Law.Calls C (f gid s') K) : Law.Calls C (lastChecked s r no f) (τ * (G.n + 4) + K) := by
  unfold lastChecked
  refine calls_add (calls_up (calls_elim' (calls_pure _) fun p => m.check _ p r)) fun o => ?_
  split
  · split
    · exact calls_pure _
    · exact hf _ _
  · exact calls_pure _
theorem calls_lastGive (n : ℕ) (hm : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (g k : ℕ) :
    Law.Calls C (lastGive (T := T) s n hm gid i q ek g k) (κ + e + (s' + τ * 2)) := by
  unfold lastGive
  split
  · dsimp only
    split
    · refine Law.calls_mono (calls_add (m := s' + (τ * 2 + 0)) (calls_kem m hk _) fun c => ?_) (by omega)
      split
      · exact calls_add (calls_up (calls_call _ (m.spare ..))) fun _ => calls_add (calls_up (calls_plain m ..)) fun _ => calls_pure _
      · exact calls_pure _
    · refine Law.calls_mono (calls_add (m := s' + (τ * 2 + 0)) (calls_up (Law.calls_map.2 (calls_side m _))) fun c => ?_) (by omega)
      split
      · exact calls_add (calls_up (calls_call _ (m.spare ..))) fun _ => calls_add (calls_up (calls_plain m ..)) fun _ => calls_pure _
      · exact calls_pure _
  · exact calls_pure _
theorem calls_lastOffers (k : ℕ) (gid : Dig) (q : Party G) (bp : Party G × Parcel G) :
    Law.Calls C (lastOffers (T := T) k gid q bp) (κ + τ * 2) := by
  unfold lastOffers
  refine calls_add (calls_kem m hk _) fun r => ?_
  split
  · exact Law.calls_map.2 (calls_up (calls_plain m ..))
  · exact calls_pure _
abbrev lastBound (G : Setting) (e τ a b d s κ : ℕ) : ℕ := bound G e τ a b d s + κ * (G.n + 1)
theorem lastAct_calls (x : Call T) (hx : x.isOra = false) : Law.Calls C (lastAct x s) (lastBound G e τ a b d s' κ) := by
  have la : a ≤ max (max a b) (d + s') := le_trans (le_max_left a b) (le_max_left _ _)
  have lb : b ≤ max (max a b) (d + s') := le_trans (le_max_right a b) (le_max_left _ _)
  have lds : d + s' ≤ max (max a b) (d + s') := le_max_right _ _
  unfold lastBound bound
  cases x
  case ora z => cases hx
  case publish k r q =>
    dsimp only [lastAct]
    split
    · refine Law.calls_mono (calls_lastChecked m hk s r _ _ (K := κ + 0) fun gid s'' => ?_) (by ring_nf; omega)
      refine calls_elim' (Law.calls_mono (calls_pure _) (Nat.zero_le _)) fun l => calls_add (calls_kem m hk _) fun o => ?_
      split <;> exact calls_pure _
    · exact calls_pure _
  case give n q ek =>
    dsimp only [lastAct]
    split
    · split
      · split
        · exact Law.calls_mono (calls_lastGive m hk _ ..) (by ring_nf; omega)
        · exact calls_pure _
      · exact Law.calls_mono (calls_lastGive m hk _ ..) (by ring_nf; omega)
    · exact calls_pure _
  case take k r q l' =>
    dsimp only [lastAct]
    split
    · refine Law.calls_mono (calls_lastChecked m hk s r _ _
        (K := κ + (G.n * (κ + τ * 2) + (d + (e + e + s')))) fun gid s'' => ?_) (by ring_nf; omega)
      split
      · rename_i cc heq
        have hl : l'.length ≤ G.n := by
          split at heq
          · exact ‹_ ∧ _›.1
          · cases heq
        refine calls_add (calls_kem m hk _) fun _ => calls_add (Law.calls_mono (calls_mapM' fun b _ => calls_lastOffers m hk ..)
          (Nat.mul_le_mul ((List.length_filter_le _ _).trans hl) le_rfl)) fun _ =>
            calls_add (calls_up (calls_call _ (m.adopt ..))) fun _ => calls_ite (Law.calls_map.2 (calls_up (calls_cover m 1 ..))) (calls_pure _)
      · exact calls_pure _
    · exact calls_pure _
  all_goals exact Law.calls_mono (calls_up (act_calls m 1 s _ hx)) (by simp only [bound]; omega)
theorem lastHost_calls (x : Call T) (hx : x.isOra = false) :
    Law.Calls C ((lastMoves T).host x s) (lastBound G e τ a b d s' κ) := by
  show Law.Calls C (if s.lost then _ else _) _
  exact calls_ite (Law.calls_map.2 (Law.calls_mono (calls_up (refused_calls m x hx)) (Nat.zero_le _))) (lastAct_calls m hk s x hx)
end
def msgs : (Last G ⊕ Still.Call T) ⊕ Spot G → Bool
  | .inl (.inr y) => !y.isOra
  | _ => false
theorem marks_msgs' : Marks (fun y => msgs (T := T) (lift y)) 0 0 1 1 1 1 :=
  marks_none (fun _ => rfl) (fun _ => rfl) (fun _ _ => Bool.toNat_le _) (fun _ _ => Bool.toNat_le _) (fun _ _ _ => Bool.toNat_le _)
    fun _ _ _ => Bool.toNat_le _
end Rime.Estimates.Repair.Moves.Shape
