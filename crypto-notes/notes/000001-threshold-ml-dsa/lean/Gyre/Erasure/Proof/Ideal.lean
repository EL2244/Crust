import Gyre.Erasure.Ideal
import Gyre.Erasure.Proof.Order
import Gyre.Reshare.Proof.KeyIs
/-! # Erasure in the game on ideal links: the proof -/
noncomputable section
namespace Gyre.Erasure
open Common Gyre.Circuit Gyre.Reshare Classical Finset
open Gyre.Engine (Setup Party Poly gyre)
variable {p : Setup}

def depth : Name p → ℕ | .born .. => 0 | .moved old .. => depth old + 1
theorem Frees.later {label} {x y : Name p} (h : Frees label x y) :
    y.root = x.root ∧ (depth x < depth y ∨ depth x = depth y ∧ label x < label y) := by
  cases y with
  | born => cases h
  | moved old =>
    rcases h with rfl | ⟨⟨c, r, M, V, rfl⟩, l⟩
    exacts [⟨rfl, .inl (Nat.lt_succ_self _)⟩, ⟨rfl, .inr ⟨rfl, l⟩⟩]
theorem survivor {s : State p} {label gone} (h : Proved s label gone) {g} (hg : g ∈ gone) : ∃ y : Name p, y.Fit ∧ y.com.Ok ∧
    y.root = g.2.root ∧ ∀ j ∈ y.com.members \ p.C, (j, y) ∉ gone ∧ (s.stored j y).isSome := by
  haveI : Nonempty (Name p) := ⟨g.2⟩
  choose! Y fit ok frees full using h
  obtain ⟨m, hm, rt, top⟩ := exists_last (fun a b => depth (Y a) < depth (Y b) ∨ depth (Y a) = depth (Y b) ∧ label (Y a) < label (Y b))
    (fun _ _ _ => by omega) (fun _ => by omega) (·.2.root = g.2.root) gone ⟨g, hg, rfl⟩
  have e := (frees m hm).later.1.trans rt
  exact ⟨Y m, fit m hm, ok m hm, e, fun j hj => ⟨fun q => top _ q e (frees _ q).later.2, full m hm j hj⟩⟩
theorem pr_imp {α : Type} {H E} (m : Prog Empty (fun _ => Unit) α) {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    (World.plain H E).Pr (m >>= fun a => pure (P a)) ≤ (World.plain H E).Pr (m >>= fun a => pure (Q a)) := by
  refine Env.closed.pr_le_ofReal (Env.pr_nonneg _ _) ?_
  have law (P : α → Prop) : mean (Env.closed.law (m >>= fun a => pure (P a))) Common.ind = mean (Env.closed.law m) fun a => Common.ind (P a) := by
    refine (congrArg (mean · Common.ind) (Engine.closed_law_bind _ _)).trans ?_
    rw [mean_bind]
    exact congrArg _ (funext fun a => (congrArg (mean · Common.ind) (Env.closed.law_pure _)).trans (mean_pure _ _))
  refine le_of_le_of_eq ?_ (Env.ofReal_pr _ _).symm
  rw [← mean_ind_true, ← mean_ind_true]
  exact (law P).trans_le ((mean_mono _ fun a _ => ind_mono (h a)).trans_eq (law Q).symm)
theorem lasts : Lasts := fun p H E 𝒜 qG a hb => by
  refine le_trans (pr_imp _ ?_) (Reshare.keeps p H E 𝒜 qG a hb)
  rintro ⟨_, s, _⟩ ⟨label, gone, pr, x, hx, fit, hg, no⟩
  refine ⟨x, hx, fit, fun ⟨key, short, im, all⟩ => no ⟨key, short, im, ?_⟩⟩
  obtain ⟨y, fy, ok, rt, held⟩ := survivor pr hg
  obtain ⟨P, hP⟩ := all y fy rt
  have : (y.com.members \ p.C).Nonempty := by
    have f : y.com.Fit := by cases y; exacts [fy, fy.2]
    have := card_sdiff_add_card_inter y.com.members p.C
    rw [inter_comm] at this
    exact card_pos.1 (by have := ok.2.1; have := ok.2.2.1; unfold Committee.Fit at f; omega)
  obtain ⟨i, hi⟩ := this
  refine ⟨y, fy, ok, rt, P, fun k => ⟨(hP k).1, (hP k).2.1 ⟨i, (held i hi).2⟩⟩, fun j hj => ⟨(held j hj).1, ?_⟩⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (held j hj).2
  rw [hv]; exact congrArg some (funext fun k => (hP k).2.2 j v (stored_mem hv))
end Gyre.Erasure
