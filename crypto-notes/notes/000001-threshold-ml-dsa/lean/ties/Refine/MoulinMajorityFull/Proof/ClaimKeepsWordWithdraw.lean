import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordReads
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTakeBack
import Refine.MoulinMajorityFull.Proof.RelayLayer
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup}

theorem put_twice (s : St G) (h : Party G) (p p' : Proc G) : (s.put h p).put h p' = s.put h p' := by
  simp [St.put, Function.update_idem]

theorem relay_withdraw (k : Kit G) (N : ℕ) (X : Tables) (s : St G) (d : Hosts G) (h : Party G) (p : Proc G)
    (hp : s.procs h = some p) (f : Fault) (c m : Bytes) (c₀ : ℕ) :
    WpD k X (St.ask k N s h (.withdraw c m) f c₀) d fun r d' =>
      (¬ (s.Passes k N h p (.withdraw c m) ∧ c₀ < 2 ^ 64) → r = (.word false, s) ∧ d' = d) ∧
      (s.Passes k N h p (.withdraw c m) ∧ c₀ < 2 ^ 64 →
        (¬ Formed' c → r = (.word false, s.put h { p with calls := p.calls + 1 }) ∧ d' = d) ∧
        (Formed' c → r = (.word true, s.put h (({ p with calls := p.calls + 1 } : Proc G).takeBack (· = formatted c m))) ∧
          d' = withdrawn d h (formatted c m))) := by
  have hx : (f.fails = true → ∀ d', Public.withdraw c m ≠ .start d' ∧ Public.withdraw c m ≠ .join d') :=
    fun _ _ => ⟨nofun, nofun⟩
  by_cases hpass : s.Passes k N h p (.withdraw c m) ∧ c₀ < 2 ^ 64
  · have h3 : St.Passes k N s h p (.withdraw c m) ∧ c₀ < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.withdraw c m ≠ .start d' ∧ Public.withdraw c m ≠ .join d') := ⟨hpass.1, hpass.2, hx⟩
    simp only [St.ask, hp, if_pos h3]
    rw [if_neg (fun e => e), wpD_map]
    simp only [Proc.word]
    split_ifs with hc
    · rw [wpD_bind]
      refine wpD_withdrawReads _ _ ?_
      rw [wpD_map, wpD_saying]
      simp only [OperatorCall.answer, wpR_modify]
      refine ⟨fun u => absurd hpass u, fun _ => ⟨fun u => absurd hc u, fun _ => ⟨?_, rfl⟩⟩⟩
      rw [put_twice]
    · rw [wpD_pure]
      refine ⟨fun u => absurd hpass u, fun _ => ⟨fun _ => ⟨?_, rfl⟩, fun u => absurd u hc⟩⟩
      rw [put_twice]
  · have h3 : ¬ (St.Passes k N s h p (.withdraw c m) ∧ c₀ < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.withdraw c m ≠ .start d' ∧ Public.withdraw c m ≠ .join d')) := fun u => hpass ⟨u.1, u.2.1⟩
    simp only [St.ask, hp, if_neg h3, wpD_pure]
    refine ⟨fun _ => ⟨?_, ?_⟩, fun u => absurd u hpass⟩ <;> first | trivial | rfl

theorem relay_unvouch (k : Kit G) (N : ℕ) (X : Tables) (s : St G) (d : Hosts G) (h : Party G) (p : Proc G)
    (hp : s.procs h = some p) (f : Fault) (rb : Bytes) (c₀ : ℕ) :
    WpD k X (St.ask k N s h (.withdrawVouch rb) f c₀) d fun r d' =>
      let y := List.ofFn (X.call (.hash (encode (label "holds" :: [rb]))))
      (¬ (s.Passes k N h p (.withdrawVouch rb) ∧ c₀ < 2 ^ 64) → r = (.word false, s) ∧ d' = d) ∧
      (s.Passes k N h p (.withdrawVouch rb) ∧ c₀ < 2 ^ 64 →
        r = (.word true, s.put h (({ p with calls := p.calls + 1 } : Proc G).takeBack (· = 255 :: y))) ∧
          d' = withdrawn d h (255 :: y)) := by
  by_cases hpass : s.Passes k N h p (.withdrawVouch rb) ∧ c₀ < 2 ^ 64
  · have h3 : St.Passes k N s h p (.withdrawVouch rb) ∧ c₀ < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.withdrawVouch rb ≠ .start d' ∧ Public.withdrawVouch rb ≠ .join d') :=
      ⟨hpass.1, hpass.2, fun _ _ => ⟨nofun, nofun⟩⟩
    simp only [St.ask, hp, if_pos h3]
    rw [if_neg (fun e => e), wpD_map]
    simp only [Proc.word]
    rw [wpD_bind, wpD_hashing, wpD_bind]
    refine wpD_withdrawReads _ _ ?_
    rw [wpD_bind, wpD_saying]
    simp only [OperatorCall.answer, wpR_modify, wpD_pure]
    refine ⟨fun u => absurd hpass u, fun _ => ⟨?_, rfl⟩⟩
    rw [put_twice]
  · have h3 : ¬ (St.Passes k N s h p (.withdrawVouch rb) ∧ c₀ < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.withdrawVouch rb ≠ .start d' ∧ Public.withdrawVouch rb ≠ .join d')) := fun u => hpass ⟨u.1, u.2.1⟩
    simp only [St.ask, hp, if_neg h3, wpD_pure]
    refine ⟨fun _ => ⟨?_, ?_⟩, fun u => absurd u hpass⟩ <;> first | trivial | rfl

theorem relay_withdrawVouches (k : Kit G) (N : ℕ) (X : Tables) (s : St G) (d : Hosts G) (h : Party G) (p : Proc G)
    (hp : s.procs h = some p) (f : Fault) (c₀ : ℕ) :
    WpD k X (St.ask k N s h .withdrawVouches f c₀) d fun r d' =>
      (¬ (s.Passes k N h p .withdrawVouches ∧ c₀ < 2 ^ 64) → r = (.word false, s) ∧ d' = d) ∧
      (s.Passes k N h p .withdrawVouches ∧ c₀ < 2 ^ 64 →
        r = (.word true, s.put h (({ p with calls := p.calls + 1 } : Proc G).takeBack fun m => m.take 1 = [255])) ∧
          d' = withdrawn d h [255]) := by
  by_cases hpass : s.Passes k N h p .withdrawVouches ∧ c₀ < 2 ^ 64
  · have h3 : St.Passes k N s h p .withdrawVouches ∧ c₀ < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.withdrawVouches ≠ .start d' ∧ Public.withdrawVouches ≠ .join d') :=
      ⟨hpass.1, hpass.2, fun _ _ => ⟨nofun, nofun⟩⟩
    simp only [St.ask, hp, if_pos h3]
    rw [if_neg (fun e => e), wpD_map]
    simp only [Proc.word]
    rw [wpD_map, wpD_saying]
    simp only [OperatorCall.answer, wpR_modify]
    refine ⟨fun u => absurd hpass u, fun _ => ⟨?_, by simp [withdrawn]⟩⟩
    rw [put_twice]
  · have h3 : ¬ (St.Passes k N s h p .withdrawVouches ∧ c₀ < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.withdrawVouches ≠ .start d' ∧ Public.withdrawVouches ≠ .join d')) :=
      fun u => hpass ⟨u.1, u.2.1⟩
    simp only [St.ask, hp, if_neg h3, wpD_pure]
    refine ⟨fun _ => ⟨?_, ?_⟩, fun u => absurd u hpass⟩ <;> first | trivial | rfl
end Refine.MoulinMajorityFull
