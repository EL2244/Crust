import Quantum.Proof.LoggedBase
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # CutOff: a tree cut where live branches never go -/
noncomputable section
namespace Quantum.Log
open Classical Common Matrix
variable {Q α : Type} {R : Q → Type} {S : Regs}

theorem alike_bind_leaves {β : Type} {P : β → Prop} {p : Prog Q R β} {f g : β → Prog Q R α} (hp : Leaves P p)
    (h : ∀ v, P v → Alike (f v) (g v)) : Alike (p.bind f) (p.bind g) := by
  induction p with
  | ret b => exact h b hp
  | draw q k ih => exact Alike.draw q fun b _ => ih b (hp b)
  | ask x k ih => exact .ask x fun r => ih r (hp r)
theorem cut_alike {c : Q → Bool} {a : α} {t : Tree S Q R α} {ψ n} (h : t.Live c ψ n) :
    Alike ((t.cut c a n).shadow ψ) (t.shadow ψ) := by
  induction t generalizing ψ n with
  | ret b => exact .refl _
  | draw p k ih => exact Alike.draw p fun b hb => ih b (h b hb)
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := h
    unfold Tree.cut
    by_cases hx : c x
    · have hn : n ≠ 0 := by intro e; subst e; simp [hx] at h1
      rw [if_pos hx, if_neg hn]
      exact .ask x fun r => ih r (by simpa [hx] using h2 r)
    · rw [if_neg hx]
      exact .ask x fun r => ih r (by simpa [hx] using h2 r)
  | act m op k ih => exact Alike.draw _ fun i hi => ih i (h i hi)
  | layer l f k ih =>
    show Alike ((every f).bind fun v => (k.cut c a n).shadow (shift l v ψ)) ((every f).bind fun v => k.shadow (shift l v ψ))
    exact alike_bind_leaves h fun v hv => ih hv
theorem cut_caps {c o : Q → Bool} {a : α} {t : Tree S Q R α} {ok q d h n} (ht : t.Caps o ok q d h) :
    (t.cut c a n).Caps o ok q d h := by
  induction t generalizing q d h n with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih =>
    unfold Tree.cut
    split_ifs
    · trivial
    · exact ⟨ht.1, fun r => ih r (ht.2 r)⟩
    · exact ⟨ht.1, fun r => ih r (ht.2 r)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
  | layer l f k ih => exact ⟨ht.1, ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
theorem cut_counts {c o : Q → Bool} {a : α} {t : Tree S Q R α} {ok q d h n} (ht : t.Caps o ok q d h) :
    (t.cut c a n).Caps c ok q d n := by
  induction t generalizing q d h n with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih =>
    unfold Tree.cut
    by_cases hx : c x
    · by_cases hn : n = 0
      · rw [if_pos hx, if_pos hn]; trivial
      · rw [if_pos hx, if_neg hn]
        exact ⟨by simp [hx]; omega, fun r => by simpa [hx] using ih r (ht.2 r)⟩
    · rw [if_neg hx]
      exact ⟨by simp [hx], fun r => by simpa [hx] using ih r (ht.2 r)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
  | layer l f k ih => exact ⟨ht.1, ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
theorem cutOff : CutOff := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hc => ⟨cut_alike hl, cut_caps hc, cut_counts hc⟩
end Quantum.Log
