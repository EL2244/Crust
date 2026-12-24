import Rime.BoundSessions.Proof.KeyGeneration.DrawZero
import Rime.Proof.KeyGeneration.DrawMake
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box')
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Couple
export Rime.Keygen.Couple (Cp avg_add core count_make cp_bind cp_next cp_pure few madeBox repeat_le rest rest_make val_add val_bind val_const val_mono val_pure val_sample yes)
end Rime.BoundSessions.Keygen.Couple
noncomputable section
namespace Rime.BoundSessions.Keygen.Couple
open Classical Function Shared.Games Common Finset
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G}
theorem val_must {S α : Type} (h : Host T S) (F : Option α → S → ℝ≥0∞) (c : Prop) (f : Unit → Act T α) (t : S) :
    Hop.val h F (must c >>= f).run t = if c then Hop.val h F (f ()).run t else F none t := by
  unfold must; split
  · rw [pure_bind]
  · exact val_pure ..
theorem val_up {S α β : Type} (h : Host T S) (F : Option α → S → ℝ≥0∞) (p : Low T β) (f : β → Act T α) (t : S) :
    Hop.val h F (up p >>= f).run t = Hop.val h (fun b => Hop.val h F (f b).run) p t := by
  rw [show (up p >>= f).run = p >>= fun b => (f b).run by simp [up], val_bind]
abbrev ZeroAt (s : Box' T) := Zero (T := T) (few (core s))
theorem zero_make (s : Box' T) (m i pid mine) (I) :
    Stays (C' := C') (ld := ld) 0 1 (tab T) (tab T) ZeroAt (fun s => rest s.made) I s (.make m i pid mine) := fun t t' F F' r one _ z k => by
  simp only [act, val_must, show 0 < 13 by omega, show 1 < 13 by omega]
  split
  swap; · rw [z]; exact zero_le
  rename_i g
  simp only [val_up, val_sample]
  refine le_trans ?_ (add_le_add le_rfl (rest_make (x := (i, 0)) g.1 g.2.1))
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl (repeat_le (fun m a => (r.low m a).1) i)))
  rw [← avg_const (unif Key) (rest _), ← avg_add, ← avg_add]
  refine avg_le_avg fun x _ => ?_
  by_cases n : ∃ m, (few (core s)).made m = some (i, x)
  · rw [if_pos n]; exact (val_mono _ one _ _).trans ((val_const ..).le.trans (le_add_left le_add_self))
  · rw [if_neg n]
    have c : rest (update s.made m (some (i, 0))) = rest (update s.made m (some (i, x))) := by
      rw [rest, rest, (count_make g.1 g.2.1).1, (count_make g.1 g.2.1).1]
    rw [add_zero, ← val_add, c]
    refine cp_next (C := fun a u u' => ZeroAt a.2 u u' ∧ a.2.made = update s.made m (some (i, x)))
      (zero_even (madeBox s m i pid mine x) m pid .nonce True _ yes) (fun _ => ?_) t t' F _
      (r.make g.1 g.2.1 g.2.2.1 g.2.2.2.1 fun m' e => n ⟨m', e⟩) (fun _ => z) (fun u _ _ => (z u).le.trans zero_le) fun a u u' b => ?_
    · exact cp_pure fun _ _ r => ⟨r, rfl⟩
    · exact b.2 ▸ k a u u' b.1
theorem idle_avg {S α : Type} {h : Host T S} (q : PMF α) {F : α → S → ℝ≥0∞} (e : ∀ a, Idle h (F a)) : Idle h fun u => avg q fun a => F a u :=
  fun β p t => by
    simp only [← e _ β p t, Hop.val, avg, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]; exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm ..
theorem cp_length {S S' α ι : Type} {h : Host T S} {h' : Host T S'} {A D N} {l : List ι} {f f' : ι → Act T α}
    (e : ∀ i, Cp h h' D N A (fun _ => A) (f i) (f' i)) : Cp h h' D N A (fun x u u' => A u u' ∧ x.length = l.length) (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact cp_pure fun _ _ r => ⟨r, rfl⟩
  | cons i l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact cp_next (e i) fun _ => cp_bind ih fun _ => cp_pure fun _ _ r => ⟨r.1, by simp [r.2]⟩
end Rime.BoundSessions.Keygen.Couple
