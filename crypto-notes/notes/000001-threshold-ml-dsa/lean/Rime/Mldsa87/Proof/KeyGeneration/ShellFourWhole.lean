import Rime.Mldsa87.Proof.KeyGeneration.ShellFourBytes
import Rime.Mldsa87.Proof.KeyGeneration.ShellInvFacts
import Rime.Mldsa87.Proof.KeyGeneration.ShellRunGo
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Mldsa87.Keygen.Shell.Four
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {F : Kept T} {p : Description G} {D : Data G}
structure Member (g : (z : Ora T ⊕ Cell G) → Below T z) (F : Kept T) (p : Description G) (D : Data G) (q : Past G) (s₂ e₂ E z b x w) : Prop where
  at₄ : At₄ g F p q D.e₁ s₂ e₂ E D.e₃ z D.e₄ D.V₄ D.P b x D.gid w
  two : ∀ a, (e₂ a).1 = D.e₂ a
  view : view₁ (plainly g) p D.e₁ = D.V₁ ∧ v₂ g p D.e₁ e₂ = D.V₂ ∧ tossOf g p D.e₁ e₂ = (D.rho, D.sid)
  second : secondOf (plainly g) q.sigma q.rs D.V₁ = D.e₂ q.i
  third : third g p q D.e₁ e₂ E = D.e₃ q.i
  si : siAt (plainly g) q.i q.rs D.V₂ = D.e₄ q.i
  ran : Ran (reads g q.i) (asked (reads g q.i) (plan (T := T) p q.i (inst₂ g p q D.e₁ s₂) (.two e₂)).run) (plan p q.i (inst₂ g p q D.e₁ s₂) (.two e₂)) ∧
    Ran (reads g q.i) (asked (reads g q.i) (plan (T := T) p q.i (inst₃ g p q D.e₁ e₂ E) (.three D.e₃ z)).run)
      (plan p q.i (inst₃ g p q D.e₁ e₂ E) (.three D.e₃ z))
theorem member {ms} (h : Inv g F) (hp : F.1.1.description = some p) (w : Whole F.1 ms D) {j} (hj : Honest j) :
    ∃ q : Past G, F.1.2.past[ms j]? = some q ∧ q.i = j ∧ ∃ s₂ e₂ E z b x w, Member g F p D q s₂ e₂ E z b x w := by
  obtain ⟨q, a, rfl, -, s₂, e₂, k, ps, tr, z, k', got, b, x, h2, st⟩ := w j hj
  have c := h.chain hp a
  obtain ⟨-, e₁', s₂', e₂', E, e₃', z', e₄', V, P, b', y, gid, w, u⟩ := c.at₄ (x := _) (by rw [st]; rfl)
  have n0 := u.three.two.one.nth; have n1 := u.three.two.nth; have n2 := u.three.nth; have n3 := u.nth
  have r1 := c.ran n1; have r2 := c.ran n2
  rw [st] at n0 n1 n2 n3
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq, Reply.one.injEq, Reply.two.injEq,
    Reply.three.injEq, Reply.four.injEq, Message.certification.injEq, Message.two.injEq, Message.three.injEq, Message.four.injEq, inst₂, inst₃,
    Run.two.injEq, Run.three.injEq] at n0 n1 n2 n3
  obtain ⟨-, rfl, ⟨m2, -⟩, -⟩ := n0
  obtain ⟨⟨-, -, v1, -⟩, rfl, ⟨m3, -⟩, -⟩ := n1
  obtain ⟨⟨-, -, -, v2, -, r, s, -⟩, ⟨rfl, rfl⟩, m4, -⟩ := n2
  obtain ⟨-, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := n3
  exact ⟨q, a, rfl, _, _, _, _, _, _, _, u, h2, ⟨v1.symm, v2.symm, Prod.ext r.symm s.symm⟩, v1 ▸ m2.symm, m3.symm, v2 ▸ m4.symm, r1, r2⟩
theorem below_at {β : Type} (f : Party G → β) {i j : Party G} (h : j < i) : ((below i).map f)[j.val]? = some (f j) := by
  have e : below i = (List.finRange G.n).take i := by
    refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ((List.pairwise_lt_finRange _).filter _)
      ((List.pairwise_lt_finRange _).sublist (List.take_sublist ..)) fun k => ?_
    rw [List.mem_take_iff_getElem]
    simp only [below, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.getElem_finRange, List.length_finRange]
    exact ⟨fun l => ⟨k, lt_min l k.2, rfl⟩, fun ⟨n, l, e⟩ => e ▸ (lt_min_iff.1 l).1⟩
  rw [List.getElem?_map, e, List.getElem?_take_of_lt h, List.getElem?_eq_getElem (by simp)]; simp
theorem below_off {β : Type} (f : Party G → β) {i j : Party G} (h : i ≤ j) : ((below i).map f)[j.val]? = none := by
  rw [List.getElem?_eq_none_iff, List.length_map, below, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  simp only [decide_eq_true_eq]; rw [filter_gt_eq_Iio, Fin.card_Iio]; exact h
variable {q q' : Past G} {s₂ e₂ E z b x w s₂' e₂' E' z' b' x' w'}
theorem Member.pair (a : Apart mark F.2) (u : Member g F p D q s₂ e₂ E z b x w) (u' : Member g F p D q' s₂' e₂' E' z' b' x' w') (l : q.i < q'.i) :
    gotOf (plainly g) q'.i q'.sigma D.V₁ D.V₂ q.i (z' q.i) =
      (payloadOf (plainly g) q.rs q.i q'.i, at' g (.give (pairAt (plainly g) q.i q.sigma D.V₂ q'.i (D.e₂ q'.i).ek))) := by
  have t := u'.at₄.three.test.2.1 q.i (by simp [below, l])
  have m : q'.i ∈ above q.i := by simp [above, l]
  rw [← u.third] at t; dsimp only [Shell.third, thirdOf] at t
  rw [map_at _ m, u.view.1, u.view.2.1, u'.view.2.1, u.two] at t
  have h1 := u.at₄.three.two.noted.has (u.ran.1.2 ((ran_two u.ran.1).2.2.1 _ m).2) rfl
  have h2 := u'.at₄.three.noted.has (u'.ran.2.2 ((ran_three u'.ran.2).1 q.i (by simp [below, l])).2) rfl
  have v : view₂ (reads g q.i) (view₁ (plainly g) p D.e₁) (fun j => (e₂ j).1) = D.V₂ := u.view.2.1
  rw [v, u.two] at h1
  rw [u.view.1, u'.view.2.1] at h2
  have := h1.same a h2 (congrArg some (Option.some.inj t))
  simp only [Point.tag.injEq] at this
  have e1 : takeAt (plainly g) q'.i q'.sigma D.V₁ D.V₂ q.i (z' q.i).1 = pairAt (plainly g) q.i q.sigma D.V₂ q'.i (D.e₂ q'.i).ek := this.1.symm
  have e2 : (z' q.i).2 = (outOf (plainly g) q.i q.sigma q.rs D.V₂ q'.i (D.e₂ q'.i).ek).1.2 := this.2.symm
  rw [gotOf, e1, e2]
  exact Prod.ext (hide_twice _ _ (by rw [payloadOf, List.length_map]; exact len_sent ..)) rfl
end Rime.Mldsa87.Keygen.Shell.Four
