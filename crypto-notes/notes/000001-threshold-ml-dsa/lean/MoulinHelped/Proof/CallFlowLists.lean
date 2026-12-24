import MoulinHelped.Proof.FlowStage
import MoulinHelped.Proof.LinkCoreDeep
import MoulinHelped.Proof.LinkCoreFol
import MoulinHelped.Proof.Packed.CallPlan
import MoulinHelped.Proof.Packed.FlowAll
open MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core
variable {G : Setup} {β : Type} {t : Task G} {P : Plan} {j : Party G}

theorem reach_deep {Q : β → Prop} {p : Program Affine β} {n : ℕ} (h : Deep Q p n) : ∀ {cur seen} {γ γ' : List (Got G)} {b s},
    reach p cur seen γ = some (.inl (b, s, γ')) → γ.length = n + γ'.length := by
  induction h with
  | done u => intro _ _ _ _ _ _ e; cases e; simp
  | fail => intro _ _ _ _ _ _ e; cases e
  | step _ ih =>
    intro _ _ γ _ _ _ e
    rcases γ with _ | ⟨x, γ⟩
    · cases e
    · have := ih _ e
      rw [List.length_cons]; omega
def depth : Stage G → ℕ | .c3 .. => 2 | .c5 .. => 4 | .c6 .. => 5 | _ => 0
def Lists' : Stage G → Prop | .c1 .. | .c3 .. | .c5 .. | .c6 .. => True | _ => False
theorem check_depth {out r l} {γ : List (Got G)} {σ} (h : P.checkStage t out r l γ = some (.inl σ)) (u : Lists' σ) :
    γ.length = depth σ := by
  rcases γ with _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, _ | ⟨g₄, _ | ⟨g₅, γ⟩⟩⟩⟩⟩⟩
  all_goals simp only [Plan.checkStage] at h
  · cases h; rfl
  all_goals
    rcases e₀ : t.coinOf g₀ with _ | r₀ <;> rw [e₀] at h <;> simp only [Option.elim_none, Option.elim_some] at h
    · cases h
  · cases h; exact u.elim
  · cases h; rfl
  all_goals
    rcases e₂ : t.coinOf g₂ with _ | r₂ <;> rw [e₂] at h <;> simp only [Option.elim_none, Option.elim_some] at h
    · cases h
  · cases h; exact u.elim
  · cases h; rfl
  all_goals
    rcases e₄ : t.coinOf g₄ with _ | r₄ <;> rw [e₄] at h <;> simp only [Option.elim_none, Option.elim_some] at h
    · cases h
  · split_ifs at h; cases h; rfl
  · rcases e₅ : fit G.point t.dealers.toFinset t.f fun j => skip (8, 16) (g₅.2 j) with _ | v <;> rw [e₅] at h <;>
      simp only [Option.elim_none, Option.elim_some] at h <;> split_ifs at h <;> cases h
    exact u.elim
theorem lists_stage {n σ} (h : (P.sentAt t j n σ).lists) : Lists' σ := by cases σ <;> trivial
theorem thin (x) : Van (8, 0) (narrow (x, 0)) := fun i => ⟨(van_narrow _ i).1, fun _ => by simp [narrow, Moulin.Engine.nth]⟩
theorem van_if {n x} {c : Prop} [Decidable c] (h : Van n x) : Van n (if c then x else 0) := by split_ifs; exacts [h, van_zero _]
theorem listsFit_packed {γ s f} (ok : Ok t) (hj : j ∈ t.parties) (e : (t.plan.party t j).after (heardOf γ) = .send s f) (hl : s.lists) :
    ∃ F ∈ t.rounds.getD γ.length [], Pure.Lists F ∧ j ∈ F.senders t ∧ ∀ o, cut (Form.span (F.entry t j)) ((s.body o).entry j) = (s.body o).entry j := by
  obtain ⟨lt, -, rfl⟩ := Call.stage_fly stages ok e
  obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed ok.packed
  generalize γ.length = n at *
  have dealer {x} (h : (Packed.listSent j (Task.batch S key ⟨K, k + 1, w, T⟩).dealers.toFinset ∅ x).lists) :
    j ∈ (Task.batch S key ⟨K, k + 1, w, T⟩).dealers := List.mem_toFinset.1 (of_decide_eq_true h)
  interval_cases n <;> try cases hl
  · refine ⟨.list [(false, 8), (false, 8), (true, 16)], List.mem_singleton_self _, trivial, dealer hl, fun o => Eq.symm (Van.cut ?_)⟩
    exact van_if (van_cat (n := (8, 0)) (van_narrow _))
  · refine ⟨.list [(false, 8)], List.mem_singleton_self _, trivial, dealer hl, fun o => Eq.symm (Van.cut ?_)⟩
    exact van_if (thin _)
  · refine ⟨.list [(false, 8)], List.mem_singleton_self _, trivial, dealer hl, fun o => Eq.symm (Van.cut ?_)⟩
    exact van_if (thin _)
  · refine ⟨.echo "gate" _ _ [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)], List.mem_singleton_self _, trivial,
      (mem_sort _).2 hj, fun o => Eq.symm (Van.cut ?_)⟩
    refine van_if ?_
    simp only [Field.entry, gate, Task.k_batch, Nat.succ_ne_zero, if_false, dealtTo, if_true, mem_sort]
    split_ifs
    exacts [van_cat (n := (24, 0)) (van_cat (n := (24, 0)) (van_narrow _)), van_cat (n := (24, 0)) (van_zero (0, 0))]

theorem listsFit : ListsFit := fun G t j γ₀ s f hG hb hj e hl => by
  by_cases k0 : t.slots = 0
  swap; · exact listsFit_packed ⟨hG, hb.1, k0⟩ hj e hl
  rw [show γ₀.length = (heardOf γ₀).length from (List.length_map ..).symm]
  generalize heardOf γ₀ = γ at *
  obtain ⟨σ, st, rfl⟩ := (member_fly k0).1 ⟨f, e⟩
  have u := lists_stage hl
  obtain ⟨ok, hb⟩ := hb
  rcases t with _ | ⟨S, key, K, k, w, T⟩ | _
  · cases hb
  swap; · cases hb
  obtain rfl : k = 0 := k0
  have len : γ.length = 10 + depth σ := by
    rcases γ with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, γ⟩⟩⟩
    · cases st; exact u.elim
    · cases st; exact u.elim
    · cases st; exact u.elim
    simp only [Plan.stage, Task.receivers, if_true, Plan.engineStage] at st
    split_ifs at st
    split at st
    · cases st
    · cases st; exact u.elim
    · rename_i out seen γ' e'
      have deep : ∀ e live, Deep Short ((Task.batch S key ⟨K, 0, w, T⟩).plan.program e live) 7 := fun _ _ => deep_batching _ _ _ ok.2.2.2.1 _
      have := reach_deep (deep _ _) e'
      have := check_depth st u
      simp only [List.length_cons]; omega
  rw [len]
  have dealer (h : (listSent j (Task.batch S key ⟨K, 0, w, T⟩).dealers.toFinset ∅ (fun _ => 0)).lists) : j ∈ (Task.batch S key ⟨K, 0, w, T⟩).dealers :=
    List.mem_toFinset.1 (of_decide_eq_true h)
  cases σ <;> try exact u.elim
  · refine ⟨.list [(false, 8), (true, 16)], List.mem_singleton_self _, trivial, dealer hl, fun o => ?_⟩
    exact (congrArg (cut (8, 16)) (if_pos (List.mem_toFinset.2 (dealer hl)))).trans
      ((van_narrow _).cut.symm.trans (if_pos (List.mem_toFinset.2 (dealer hl))).symm)
  · refine ⟨.list [(false, 8)], List.mem_singleton_self _, trivial, dealer hl, fun o => ?_⟩
    exact (congrArg (cut (8, 0)) (if_pos (List.mem_toFinset.2 (dealer hl)))).trans
      ((thin _).cut.symm.trans (if_pos (List.mem_toFinset.2 (dealer hl))).symm)
  · refine ⟨.list [(false, 8)], List.mem_singleton_self _, trivial, dealer hl, fun o => ?_⟩
    exact (congrArg (cut (8, 0)) (if_pos (List.mem_toFinset.2 (dealer hl)))).trans
      ((thin _).cut.symm.trans (if_pos (List.mem_toFinset.2 (dealer hl))).symm)
  · refine ⟨.echo "gate" _ _ [(false, 8), (true, 16)] [(false, 24), (false, 8)], List.mem_singleton_self _, trivial,
      (mem_sort _).2 hj, fun o => Eq.symm (Van.cut ?_)⟩
    simp only [Plan.sentAt, listSent, if_pos hj, Field.entry, Task.k_batch, if_true]
    by_cases c : j ∈ (Task.batch S key ⟨K, 0, w, T⟩).dealers
    · rw [if_pos c, if_pos (List.mem_toFinset.2 c)]; exact van_cat (n := (8, 16)) (van_cut (32, 0) _)
    · rw [if_neg c, if_neg (mt List.mem_toFinset.1 c)]; exact van_cat (n := (8, 16)) (van_zero (0, 0))

end MoulinHelped.ByteBlame.Road
