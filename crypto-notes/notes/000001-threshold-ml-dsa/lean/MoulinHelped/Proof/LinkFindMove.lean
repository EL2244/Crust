import MoulinHelped.Proof.LinkFindPlan
import MoulinHelped.Proof.LinkPlaceAll
open Common.Hop MoulinHelped.Fast MoulinHelped.Linking.Place
noncomputable section
namespace MoulinHelped.ByteBlame.Finding
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame.Road
open Common.Hop (val)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open scoped ENNReal
variable {G : Setup}

theorem goals (k : Kit G) (ok : k.Ok) (g x) : Place.Goal k g x := by
  open MoulinHelped.Linking.Place in
  cases x with
  | ora z => exact goal_after (y := .ora z) id (fun _ => (id_map _).symm) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | count =>
    exact goal_bare (y := .move .look) nofun (·.2) (fun _ => rfl)
      (fun z => leaves_mono (move_look z) fun _ q => .of_eq (by rw [q])) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | look => exact goal_after (y := .look) (·.2) (fun _ => rfl) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | start j t => exact goal_bare (y := .move (.start j t)) nofun id (fun _ => (id_map _).symm) (move_start j t) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | sign c ts msg => exact goal_after (y := .sign c ts msg) id (fun _ => (id_map _).symm) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | peek c r => exact goal_after (y := .peek c r) id (fun _ => (id_map _).symm) fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | fastSign l c ts msg => exact Link.goal_brief l c ts msg
  | step l r p =>
    cases h : l.runBelow with
    | inr e =>
      cases sh : l.fast
      · exact goal_next h sh
      · exact Link.goal_onward h sh
    | inl e =>
      by_cases n1 : l.n = 1
      · exact goal_first ok.1 h n1
      by_cases n2 : l.n = 2
      exacts [goal_second h n2, goal_later h n1 n2]
  | owed l => exact Link.goal_owed l
  | abort l => exact goal_stop l
  | audit l b => exact goal_audit l b
  | sec y free => exact goal_sec y free

theorem moved : Moved := fun G k ok g N α B P => by
  refine avg_mono _ fun x => ?_
  refine (Place.val_le_mix (fun τ : Flagged G × Ledger G => Place.Bad τ.1.1)
    (fun τ ν => ∃ ν₀, Place.Good τ.1.1 ν₀ ∧ ν = ν₀.map (·, τ.2)) ?_ ?_ ?_ ?_ _ _ (.pure _)
    ⟨_, Place.good_init x, (PMF.pure_map ..).symm⟩).trans_eq (avg_pure ..)
  · rintro (x | x) τ b r m
    · simp only [onMach, kept, hostW, hostM, fixed_map, PMF.mem_support_map_iff] at m
      obtain ⟨_, ⟨_, ⟨y, -, rfl⟩, rfl⟩, rfl⟩ := m
      exact b.imp (fun b => by simp [Watch.note, b]) fun b => by simp [Watch.note, b]
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact b
  · exact fun a τ b => if_neg fun u => b.elim u.2.1 u.2.2
  · rintro a τ _ ⟨_, ⟨-, s', μ, W', tw, rfl, -⟩, rfl⟩
    simp only [Key.avg_map, flag, show W'.misstep = τ.1.1.2.misstep by rw [tw], Key.avg_const]
    split_ifs with u v
    exacts [le_rfl, (v ⟨u.1, u.2.2⟩).elim, zero_le, le_rfl]
  · rintro (x | x) τ _ F F' ⟨_, ⟨i, s', μ, W', tw, rfl, c⟩, rfl⟩ h0 hF
    · simp only [onMach, onHalf, kept, hostW, hostM, hostH, Key.avg_map, fixed_map]
      exact goals k ok g x τ.1.1.2 τ.1.1.1.1 τ.1.1.1.2.1 s' μ τ.1.1.1.2.2 i c _ _
        (fun y σ' n => h0 _ _ (by_contra fun b => n (Place.fine b))) fun y z₁ t₁ lg₁ i₁ c₁ =>
          (hF y ((((z₁, t₁.1, lg₁), _), _), τ.2) _ ⟨_, ⟨i₁, _, _, _, tw.note (s' := s') x y, rfl, c₁⟩, rfl⟩).trans_eq (by simp only [Key.avg_map])
    · simp only [onMach, onHalf, kept, Key.avg_map]
      rw [avg_comm]
      refine avg_mono _ fun y => (hF y (τ.1, τ.2.note g N τ.1.1.1.1 τ.1.1.2.firsts (seen g τ.1.1.1.2.1) (τ.1.1.1.2.1.disclosed.map (·.1)) x y) _ ⟨_, ⟨i, s', μ, W', tw, rfl, c⟩, rfl⟩).trans_eq ?_
      have e1 : W'.firsts = τ.1.1.2.firsts := by rw [tw]
      have e2 : s'.disclosed = τ.1.1.1.2.1.disclosed := Place.Core.shown c
      have e3 : seen g s' = seen g τ.1.1.1.2.1 := funext₂ fun w y => congrArg (eval _) (Place.Core.ask c _)
      simp only [Key.avg_map, e1, e2, e3]
end MoulinHelped.ByteBlame.Finding
