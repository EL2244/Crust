import Consensus.Proof.Side
import Consensus.Statement.Start
/-! The chain above a start z, built by depth as the true chain is built above genesis. -/
noncomputable section
namespace Consensus
open Common Classical Finset

section
variable (G : Setting) (L : Log) (z : Header)
inductive RootZ : ℕ → Header → Prop
  | zero : RootZ 0 z
  | succ {k T s w} : RootZ k T.turn → InT G L T → s <:+ L → Few s T → OnT G L s T w → w ≠ T.turn → w.IsTurn → RootZ (k + 1) w
def LineZ (h : Header) : Prop := h = z ∨ ∃ k T s, RootZ G L z k T.turn ∧ InT G L T ∧ s <:+ L ∧ Few s T ∧ OnT G L s T h

variable {G L z}
theorem RootZ.zero_eq {w : Header} (h : RootZ G L z 0 w) : w = z := by cases h; rfl
theorem RootZ.succ_inv {k : ℕ} {w : Header} (h : RootZ G L z (k + 1) w) : ∃ T s, RootZ G L z k T.turn ∧ InT G L T ∧
    s <:+ L ∧ Few s T ∧ OnT G L s T w ∧ w ≠ T.turn ∧ w.IsTurn := by
  cases h with
  | succ a b c d e f g => exact ⟨_, _, a, b, c, d, e, f, g⟩
theorem RootZ.above {k : ℕ} {w : Header} (h : RootZ G L z k w) : Above G L z w := by
  induction h with
  | zero => exact .refl
  | succ _ _ _ _ hon _ _ ih => exact ih.trans hon.above
theorem LineZ.root {T : Term} (hT : InT G L T) (h : LineZ G L z T.turn) : ∃ k, RootZ G L z k T.turn := by
  rcases h with h | ⟨k, T', s, hk, hT', hs, hF, hon⟩
  · exact ⟨0, h ▸ .zero⟩
  · by_cases e : T.turn = T'.turn
    · exact ⟨k, e ▸ hk⟩
    · exact ⟨k + 1, .succ hk hT' hs hF hon e hT.1.1⟩
theorem RootZ.reach {m : ℕ} {w : Header} (hw : RootZ G L z m w) {k : ℕ} (hk : k < m) :
    ∃ u, RootZ G L z (k + 1) u ∧ Above G L u w := by
  induction hw with
  | zero => omega
  | @succ m T s w hm hT hs hF hon hne hturn ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · obtain ⟨u, hu, hua⟩ := ih h
      exact ⟨u, hu, hua.trans hon.above⟩
    · subst h; exact ⟨w, .succ hm hT hs hF hon hne hturn, .refl⟩

variable (hS : Sound G L) (hC : Clean G L) (hA : Apart G L) (hL : 2 ≤ G.length)
include hS hC hA hL

theorem RootZ.unique {k : ℕ} {w w' : Header} (hz : RootZ G L z k w) (hz' : RootZ G L z k w') : w = w' := by
  induction hz generalizing w' with
  | zero => exact hz'.zero_eq.symm
  | @succ k T s w hk hT hs hF hon hne hturn ih =>
    obtain ⟨T', s', hk', hT', hs', hF', hon', hne', hturn'⟩ := hz'.succ_inv
    have := InT.eq hA hT hT' (ih hk')
    subst this
    rcases List.suffix_or_suffix_of_suffix hs hs' with h | h
    · have a := OnT.top hS hC hA hs' hF' hT.1 hL (hon.mono' h) hne hturn (hon'.mono' (List.suffix_refl _))
      have b := OnT.top hS hC hA hs' hF' hT.1 hL hon' hne' hturn' (hon.mono' h)
      exact TExt.eq_of_height b (TExt.height_le a)
    · have a := OnT.top hS hC hA hs hF hT.1 hL hon hne hturn (hon'.mono' h)
      have b := OnT.top hS hC hA hs hF hT.1 hL (hon'.mono' h) hne' hturn' hon
      exact TExt.eq_of_height b (TExt.height_le a)

omit hC hL in
theorem LineZ.parent {x y : Header} (hx : LineZ G L z x) (hxz : x ≠ z) (hf : Did L (.fetch x y)) : LineZ G L z y := by
  obtain ⟨r, t, ht⟩ := did_iff.1 hf
  obtain ⟨hxp, hx0⟩ := hS _ _ _ ht
  have hm : (Call.fetch x y, r) ∈ L := ht.subset (by simp)
  have hy : Hashed L y := mem_hashed hm (by simp [Call.inputs])
  suffices ∀ k T s, RootZ G L z k T.turn → InT G L T → s <:+ L → Few s T → OnT G L s T x → LineZ G L z y by
    rcases hx with e | ⟨k, T, s, hk, hT, hs, hF, hon⟩
    · exact absurd e hxz
    · exact this k T s hk hT hs hF hon
  intro k
  induction k with
  | zero =>
    intro T s hk hT hs hF hon
    cases hon with
    | root => exact absurd hk.zero_eq hxz
    | @step o p u _ ho hfin hpz hox hne hxu =>
      rcases Relation.ReflTransGen.cases_tail_iff _ _ _ |>.1 hox with e | ⟨w, how, hwx⟩
      · exact absurd e.symm hne
      · have hwy : w = y := eq_of_digest hA hwx.2.2.1 hy (by rw [← hwx.1.1.2.1, hxp])
        subst hwy
        by_cases hwo : o = w
        · subst hwo; exact Or.inr ⟨0, T, s, hk, hT, hs, hF, ho⟩
        · exact Or.inr ⟨0, T, s, hk, hT, hs, hF, .step ho hfin hpz how hwo (Relation.ReflTransGen.head hwx hxu)⟩
  | succ k ih =>
    intro T s hk hT hs hF hon
    cases hon with
    | root =>
      obtain ⟨T', s', hk', hT', hs', hF', hon', -⟩ := hk.succ_inv
      exact ih T' s' hk' hT' hs' hF' hon'
    | @step o p u _ ho hfin hpz hox hne hxu =>
      rcases Relation.ReflTransGen.cases_tail_iff _ _ _ |>.1 hox with e | ⟨w, how, hwx⟩
      · exact absurd e.symm hne
      · have hwy : w = y := eq_of_digest hA hwx.2.2.1 hy (by rw [← hwx.1.1.2.1, hxp])
        subst hwy
        by_cases hwo : o = w
        · subst hwo; exact Or.inr ⟨k + 1, T, s, hk, hT, hs, hF, ho⟩
        · exact Or.inr ⟨k + 1, T, s, hk, hT, hs, hF, .step ho hfin hpz how hwo (Relation.ReflTransGen.head hwx hxu)⟩

theorem From.line {h : Header} (ht : From L z h) : LineZ G L z h := by
  induction ht with
  | start => exact Or.inl rfl
  | @few T h s _ he hacc hF ih =>
    obtain ⟨why, hd⟩ := hacc
    obtain ⟨hT, -⟩ := accept_facts hS (hd.mono he)
    obtain ⟨k, hk⟩ := LineZ.root hT ih
    exact Or.inr ⟨k, T, s, hk, hT, he, hF,
      (accepted_on hS hC hA he hF hT.1 hL s (List.suffix_refl _) h ⟨why, hd⟩).1⟩
  | @settled T h c _ hd hq hset ih =>
    obtain ⟨hT, -⟩ := accept_facts hS hd
    obtain ⟨k, hk⟩ := LineZ.root hT ih
    obtain ⟨early, he, hF, hR⟩ := hset
    exact Or.inr ⟨k, T, early, hk, hT, he, hF, settled_on hS hC hA hL hd hq he hF hR⟩
  | parent _ hne hf ih => exact LineZ.parent hS hA ih hne hf

theorem LineZ.cmp {h h' : Header} (hh : LineZ G L z h) (hh' : LineZ G L z h') : Above G L h h' ∨ Above G L h' h := by
  have gen : ∀ {x}, LineZ G L z x → Above G L z x := by
    intro x hx
    rcases hx with e | ⟨k, T, s, hk, -, -, -, hon⟩
    · rw [e]; exact .refl
    · exact hk.above.trans hon.above
  rcases hh with e | ⟨k, T, s, hk, hT, hs, hF, hon⟩
  · exact Or.inl (e ▸ gen hh')
  rcases hh' with e | ⟨k', T', s', hk', hT', hs', hF', hon'⟩
  · exact Or.inr (e ▸ gen (Or.inr ⟨k, T, s, hk, hT, hs, hF, hon⟩))
  have same : ∀ {T s s' x x'}, InT G L T → s <:+ L → Few s T → OnT G L s T x →
      s' <:+ L → Few s' T → OnT G L s' T x' → Above G L x x' ∨ Above G L x' x := by
    intro T s s' x x' hT hs hF hx hs' hF' hx'
    rcases List.suffix_or_suffix_of_suffix hs hs' with hh | hh
    · exact (OnT.cmp hS hC hA hs' hF' hT.1 hL (hx.mono' hh) hx').imp TExt.above TExt.above
    · exact (OnT.cmp hS hC hA hs hF hT.1 hL hx (hx'.mono' hh)).imp TExt.above TExt.above
  have under : ∀ {k T s x u}, RootZ G L z k T.turn → InT G L T → s <:+ L → Few s T → OnT G L s T x →
      RootZ G L z (k + 1) u → Above G L x u := by
    intro k T s x u hk hT hs hF hx hu
    obtain ⟨T'', s'', hk'', hT'', hs'', hF'', hon'', hne'', hturn''⟩ := hu.succ_inv
    have := InT.eq hA hT'' hT (RootZ.unique hS hC hA hL hk'' hk)
    subst this
    rcases List.suffix_or_suffix_of_suffix hs hs'' with hh | hh
    · exact TExt.above (OnT.top hS hC hA hs'' hF'' hT''.1 hL hon'' hne'' hturn'' (hx.mono' hh))
    · exact TExt.above (OnT.top hS hC hA hs hF hT''.1 hL (hon''.mono' hh) hne'' hturn'' hx)
  rcases lt_trichotomy k k' with hkk | rfl | hkk
  · obtain ⟨u, hu, huw⟩ := RootZ.reach hk' hkk
    exact Or.inl ((under hk hT hs hF hon hu).trans (huw.trans hon'.above))
  · have := InT.eq hA hT hT' (RootZ.unique hS hC hA hL hk hk')
    subst this
    exact same hT hs hF hon hs' hF' hon'
  · obtain ⟨u, hu, huw⟩ := RootZ.reach hk hkk
    exact Or.inr ((under hk' hT' hs' hF' hon' hu).trans (huw.trans hon.above))


omit hS hC hA in
theorem OnT.finalFrom {T : Term} {s : Log} {x : Header} (ht : FinalFrom G L z T.turn) (hT : InT G L T) (hs : s <:+ L)
    (hF : Few s T) (hx : OnT G L s T x) : FinalFrom G L z x := by
  have up := hx.above
  cases hx with
  | root => exact ht
  | @step o p y _ ho hfin hpy hox hne' hxy =>
    obtain ⟨A, hq, hA, hv⟩ := hfin
    exact .under ht hT.1 hs hF (hpy.facts hL).payload hq hA hv (hpy.facts hL).hx up (TExt.above hxy)

omit hS hC hA in
theorem RootZ.final {k : ℕ} {w : Header} (hw : RootZ G L z k w) : FinalFrom G L z w := by
  induction hw with
  | zero => exact .start
  | succ _ hT hs hF hon _ _ ih => exact OnT.finalFrom hL ih hT hs hF hon

omit hS hC hA in
theorem LineZ.final {h : Header} (hh : LineZ G L z h) : FinalFrom G L z h := by
  rcases hh with e | ⟨k, T, s, hk, hT, hs, hF, hon⟩
  · exact e ▸ .start
  · exact OnT.finalFrom hL (hk.final hL) hT hs hF hon
end

theorem start_safety : StartSafety := fun G n A hL =>
  bound_of_core G n A _ fun _ hS hC hA e => by
    rcases e with ⟨_, _, _, hx, hy, a, b⟩ | ⟨_, _, hx, a⟩ | e
    · exact (LineZ.cmp hS hC hA hL (hx.line hS hC hA hL) (hy.line hS hC hA hL)).elim a b
    · exact a ((hx.line hS hC hA hL).final hL)
    · exact not_framed hS hC hA e

theorem once_from : OnceFrom := by
  intro G n A log hl h ⟨early, he, ht⟩
  have hS : Sound G log := of_support (play_leaves G n A) hl
  induction ht with
  | genesis d => exact ⟨_, d.mono he, .start⟩
  | few _ a f ih => obtain ⟨g, d, t⟩ := ih; exact ⟨g, d, .few t he a f⟩
  | settled _ a q s ih =>
    obtain ⟨g, d, t⟩ := ih
    obtain ⟨first, hf, hF, hR⟩ := s
    exact ⟨g, d, .settled t (a.mono he) q ⟨first, hf.trans he, hF, hR⟩⟩
  | parent _ a ih =>
    obtain ⟨g, d, t⟩ := ih
    refine ⟨g, d, .parent t ?_ (a.mono he)⟩
    rintro rfl
    obtain ⟨r, u, hu⟩ := did_iff.1 (a.mono he)
    exact (hS _ _ _ hu).2 (Fin.ext (launch_height hS d))

theorem Above.height {G : Setting} {log : Log} {x y : Header} (h : Above G log x y) : x = y ∨ x.height < y.height := by
  induction h with
  | refl => exact .inl rfl
  | tail _ l ih =>
    have := l.1.1.1
    rcases ih with rfl | ih
    · exact .inr (Fin.lt_def.2 (by omega))
    · exact .inr (Fin.lt_def.2 (by have := Fin.lt_def.1 ih; omega))
theorem FinalFrom.above {G : Setting} {L : Log} {z h : Header} (c : FinalFrom G L z h) : Above G L z h := by
  induction c with
  | start => exact .refl
  | under _ _ _ _ _ _ _ _ _ a _ ih => exact ih.trans a
theorem from_joins : FromJoins := by
  intro G log good z z' h a b
  induction b with
  | start => exact a
  | few _ he x f ih => exact .few ih he x f
  | settled _ x q s ih => exact .settled ih x q s
  | parent t ne d ih =>
    refine .parent ih ?_ d
    rintro rfl
    rcases (good _ _ a).above.height with u | u
    · exact ne u
    rcases (good _ _ t).above.height with v | v
    · exact ne v.symm
    · exact lt_asymm u v

theorem entered_from : EnteredFrom := by
  intro log z h e
  induction e with
  | start => exact .start
  | turn _ he d q p ih =>
    rcases p with f | s
    · exact .few ih he ⟨_, d⟩ f
    · exact .settled ih (d.mono he) q s

theorem joint_safety : JointSafety := fun G n A hL =>
  bound_of_core G n A _ fun log hS hC hA e => by
    rcases e with e | e | ⟨h, t, a⟩
    · exact (core G log hL hS hC hA).1 e
    · exact (core G log hL hS hC hA).2 e
    · exact a (finality_core G log hL hS hC hA h t)

end Consensus
