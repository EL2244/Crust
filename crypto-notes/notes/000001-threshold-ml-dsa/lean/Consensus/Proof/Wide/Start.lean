import Consensus.Proof.Wide.Global
import Consensus.Statement.Start
/-! The chain above a start z, for any rules of voting. -/
namespace Consensus.Frame
open Common Finset Classical

variable {G : Setting} {L : Log} {P : Segments} {z : Header}

variable (G L P z) in
/-- The turns of the chain above z, by depth. -/
inductive RootFrom : ℕ → Header → Prop
  | zero : RootFrom 0 z
  | succ {k T s w} : RootFrom k T.turn → InT G L T → s <:+ L → Few s T → On G L P s T w → w ≠ T.turn → w.IsTurn →
      RootFrom (k + 1) w
variable (G L P z) in
/-- Headers of the chain above z. -/
def LineFrom (h : Header) : Prop :=
  h = z ∨ ∃ k T s, RootFrom G L P z k T.turn ∧ InT G L T ∧ s <:+ L ∧ Few s T ∧ On G L P s T h

theorem RootFrom.above {k : ℕ} {w : Header} (h : RootFrom G L P z k w) : Above G L z w := by
  induction h with
  | zero => exact .refl
  | succ _ _ _ _ hon _ _ ih => exact ih.trans hon.above
theorem RootFrom.inv {k : ℕ} {w : Header} (h : RootFrom G L P z k w) : k = 0 ∧ w = z ∨ ∃ m T s, k = m + 1 ∧
    RootFrom G L P z m T.turn ∧ InT G L T ∧ s <:+ L ∧ Few s T ∧ On G L P s T w ∧ w ≠ T.turn ∧ w.IsTurn := by
  cases h with
  | zero => exact .inl ⟨rfl, rfl⟩
  | succ a b c d e f g => exact .inr ⟨_, _, _, rfl, a, b, c, d, e, f, g⟩
theorem RootFrom.reach {m : ℕ} {w : Header} (hw : RootFrom G L P z m w) {k : ℕ} (hk : k < m) :
    ∃ u, RootFrom G L P z (k + 1) u ∧ Above G L u w := by
  induction hw with
  | zero => omega
  | @succ m T s w hm hT hs hF hon hne hturn ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · obtain ⟨u, hu, hua⟩ := ih h
      exact ⟨u, hu, hua.trans hon.above⟩
    · subst h; exact ⟨w, .succ hm hT hs hF hon hne hturn, .refl⟩
theorem LineFrom.root {T : Term} (hT : InT G L T) (h : LineFrom G L P z T.turn) : ∃ k, RootFrom G L P z k T.turn := by
  rcases h with h | ⟨k, T', s, hk, hT', hs, hF, hon⟩
  · exact ⟨0, h ▸ .zero⟩
  · by_cases e : T.turn = T'.turn
    · exact ⟨k, e ▸ hk⟩
    · exact ⟨k + 1, .succ hk hT' hs hF hon e hT.1.1⟩

namespace Run
variable (R : Run G L P)
include R

theorem unique_from {k : ℕ} {w w' : Header} (hw : RootFrom G L P z k w) (hw' : RootFrom G L P z k w') : w = w' := by
  induction hw generalizing w' with
  | zero => rcases hw'.inv with ⟨-, e⟩ | ⟨_, _, _, e, -⟩; exacts [e.symm, by omega]
  | @succ k T s w hk hT hs hF hon hne hturn ih =>
    rcases hw'.inv with ⟨e, -⟩ | ⟨_, T', s', e, hk', hT', hs', hF', hon', hne', hturn'⟩
    · omega
    obtain rfl := Nat.add_right_cancel e
    obtain rfl := InT.eq R.apart hT hT' (ih hk')
    exact TExt.eq_of_height (R.on_top hs' hF' hs hF hT hon' hne' hturn' hon)
      (TExt.height_le (R.on_top hs hF hs' hF' hT hon hne hturn hon'))

theorem from_line {h : Header} (ht : From L z h) : LineFrom G L P z h := by
  induction ht with
  | start => exact .inl rfl
  | @few T h s _ he hacc hF ih =>
    obtain ⟨why, hd⟩ := hacc
    obtain ⟨hT, -⟩ := R.accept_facts (hd.mono he)
    obtain ⟨k, hk⟩ := LineFrom.root hT ih
    exact .inr ⟨k, T, s, hk, hT, he, hF, (R.accepted_on he hF hT s (List.suffix_refl _) h ⟨why, hd⟩).1⟩
  | @settled T h c _ hd hq hset ih =>
    obtain ⟨hT, -⟩ := R.accept_facts hd
    obtain ⟨k, hk⟩ := LineFrom.root hT ih
    obtain ⟨early, he, hF, hR⟩ := hset
    exact .inr ⟨k, T, early, hk, hT, he, hF, R.settled_on hd hq he hF hR⟩
  | @parent x y _ hne hf ih =>
    obtain ⟨r, t, ht⟩ := did_iff.1 hf
    obtain ⟨hxp, -⟩ := R.sound _ _ _ ht
    have hy : Hashed L y := mem_hashed (ht.subset List.mem_cons_self) (by simp [Call.inputs])
    rcases ih with e | ⟨k, T, s, hk, hT, hs, hF, hon⟩
    · exact absurd e hne
    by_cases e : x = T.turn
    · rcases hk.inv with ⟨-, e'⟩ | ⟨m, T', s', -, hk', hT', hs', hF', hon', hne', -⟩
      · exact absurd (e.trans e') hne
      · exact .inr ⟨m, T', s', hk', hT', hs', hF', (e ▸ hon').parent R.apart (e ▸ hne') hy hxp⟩
    · exact .inr ⟨k, T, s, hk, hT, hs, hF, hon.parent R.apart e hy hxp⟩

theorem cmp_from {h h' : Header} (hh : LineFrom G L P z h) (hh' : LineFrom G L P z h') :
    Above G L h h' ∨ Above G L h' h := by
  have gen : ∀ {x}, LineFrom G L P z x → Above G L z x := by
    rintro x (e | ⟨k, T, s, hk, -, -, -, hon⟩)
    · rw [e]; exact .refl
    · exact hk.above.trans hon.above
  rcases hh with e | ⟨k, T, s, hk, hT, hs, hF, hon⟩
  · exact .inl (e ▸ gen hh')
  rcases hh' with e | ⟨k', T', s', hk', hT', hs', hF', hon'⟩
  · exact .inr (e ▸ gen (.inr ⟨k, T, s, hk, hT, hs, hF, hon⟩))
  have under : ∀ {k T s x u}, RootFrom G L P z k T.turn → InT G L T → s <:+ L → Few s T → On G L P s T x →
      RootFrom G L P z (k + 1) u → Above G L x u := by
    intro k T s x u hk hT hs hF hx hu
    rcases hu.inv with ⟨e, -⟩ | ⟨_, T'', s'', e, hk'', hT'', hs'', hF'', hon'', hne'', hturn''⟩
    · omega
    obtain rfl := Nat.add_right_cancel e
    obtain rfl := InT.eq R.apart hT'' hT (R.unique_from hk'' hk)
    exact TExt.above (R.on_top hs'' hF'' hs hF hT hon'' hne'' hturn'' hx)
  rcases lt_trichotomy k k' with hkk | rfl | hkk
  · obtain ⟨u, hu, huw⟩ := hk'.reach hkk
    exact .inl ((under hk hT hs hF hon hu).trans (huw.trans hon'.above))
  · obtain rfl := InT.eq R.apart hT hT' (R.unique_from hk hk')
    exact (R.on_cmp₂ hs hF hs' hF' hT hon hon').imp TExt.above TExt.above
  · obtain ⟨u, hu, huw⟩ := hk.reach hkk
    exact .inr ((under hk' hT' hs' hF' hon' hu).trans (huw.trans hon.above))

theorem on_final_from {T : Term} {s : Log} {x : Header} (ht : FinalFrom G L z T.turn) (hT : InT G L T) (hs : s <:+ L)
    (hF : Few s T) (hx : On G L P s T x) : FinalFrom G L z x := by
  have up := hx.above
  cases hx with
  | root => exact ht
  | @step o e y _ _ hseg _ _ hxy =>
    obtain ⟨p, hp, A, hq, hA, hv⟩ := R.final hseg
    exact .under ht hT.1 hs hF hp hq hA hv (R.top_hashed hseg) up (TExt.above hxy)
theorem final_from {h : Header} (hh : LineFrom G L P z h) : FinalFrom G L z h := by
  have root : ∀ {k w}, RootFrom G L P z k w → FinalFrom G L z w := by
    intro k w hw
    induction hw with
    | zero => exact .start
    | succ _ hT hs hF hon _ _ ih => exact R.on_final_from ih hT hs hF hon
  rcases hh with e | ⟨k, T, s, hk, hT, hs, hF, hon⟩
  · exact e ▸ .start
  · exact R.on_final_from (root hk) hT hs hF hon

end Run
end Consensus.Frame
