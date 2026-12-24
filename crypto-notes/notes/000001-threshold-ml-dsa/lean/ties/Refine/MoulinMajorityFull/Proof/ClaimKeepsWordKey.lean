import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordPath
import Refine.MoulinMajorityFull.Proof.PartyQ
import Refine.MoulinMajorityFull.Proof.RelayLayer
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ}
  {X : Tables} {pq : QParts B W}

theorem move_ask {w : World (partyQ (G := G) pq) X} {h : Party G} {q : SignerQ B W} (hq : w.proc h = some q) (x : Public)
    (f : Fault) (c : ℕ) (u : Fin 3 → Sixty) :
    World.move k N (partyQ pq) X u (.ask h x f c) w =
      if w.Passes k N h x ∧ x.lastCount c < 2 ^ 64 ∧ (f.fails = true → ∀ d, x ≠ .start d ∧ x ≠ .join d) then
        w.take h x (SignerQ.call pq X x ⟨u, f, w.disk h, c⟩ q) else (.word false, w) := by
  simp only [World.move, hq]; rfl

theorem lacks_enter (hst : Host) (b : Box) (a : Dig) : (hst.enter b).lacks a = ((b.disk a).isNone && !b.fault.taken) := by
  simp [Host.enter, Host.lacks, Box.faults]

def KeyPost (k : Kit G) (N : ℕ) (X : Tables) (s : St G) (d : Hosts G) (h : Party G) (p : Proc G) (f : Fault) (c : ℕ)
    (r : Shown × St G) (d' : Hosts G) : Prop :=
  let p1 : Proc G := { p with calls := p.calls + 1 }; let s1 := s.put h p1
  let y := List.ofFn (X.call (.hash (encode (label "cohort" :: [p.committee]))))
  (¬ (s.Passes k N h p .approveKey ∧ c < 2 ^ 64) → r = (.word false, s) ∧ d' = d) ∧
  (s.Passes k N h p .approveKey ∧ c < 2 ^ 64 →
    ((∃ e ∈ s1.committees, e.2.1 = p1.committee ∧ s1.Has h e.2.2) → r = (.word false, s1) ∧ d' = d) ∧
    (¬ (∃ e ∈ s1.committees, e.2.1 = p1.committee ∧ s1.Has h e.2.2) → f.taken = true → r = (.word false, s1.put h p1) ∧ d' = d) ∧
    (¬ (∃ e ∈ s1.committees, e.2.1 = p1.committee ∧ s1.Has h e.2.2) → f.taken = false →
      (Hosts.read k (d.saw [encode (label "cohort" :: [p.committee])]) h y = none →
        r = (.word true, s1.put h { p1 with keygens := p1.keygens + 1 }) ∧
        d' = (fun s : Hosts G => let kept := s.grants.filter fun g => ¬ (g.host = h ∧ g.r.name = [] ∧ g.new ≠ y)
          { s with grants := ⟨h, true, ⟨[], [], 0, 0, []⟩, y, True⟩ :: kept }) (d.saw [encode (label "cohort" :: [p.committee])])) ∧
      (Hosts.read k (d.saw [encode (label "cohort" :: [p.committee])]) h y ≠ none →
        r = (.word false, s1.put h p1) ∧ d' = d.saw [encode (label "cohort" :: [p.committee])])))

theorem relay_approveKey (s : St G) (d : Hosts G) (h : Party G) (p : Proc G) (hp : s.procs h = some p) (f : Fault) (c : ℕ) :
    WpD k X (St.ask k N s h .approveKey f c) d (KeyPost k N X s d h p f c) := by
  have hx : (f.fails = true → ∀ d', Public.approveKey ≠ .start d' ∧ Public.approveKey ≠ .join d') := fun _ _ => ⟨nofun, nofun⟩
  by_cases hpass : s.Passes k N h p .approveKey ∧ c < 2 ^ 64
  · have h3 : St.Passes k N s h p .approveKey ∧ c < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.approveKey ≠ .start d' ∧ Public.approveKey ≠ .join d') := ⟨hpass.1, hpass.2, hx⟩
    simp only [St.ask, hp, if_pos h3]
    split_ifs with hheld
    · rw [wpD_map, wpD_pure]
      exact ⟨fun u => absurd hpass u, fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun u => absurd hheld u, fun u => absurd hheld u⟩⟩
    · rw [wpD_map]
      cases hf : f.taken
      · simp only [Proc.word, hf, Proc.approveKey, Bool.false_eq_true, if_false]
        rw [wpD_bind, wpD_saying]
        simp only [OperatorCall.answer, wpR_bind, wpR_hashed, wpR_get, wpR_need, wpR_modify]
        refine ⟨fun hr => ?_, fun hr => ?_⟩
        · simp only [passing, Option.isSome_some, if_true, wpD_map, wpD_pure]
          refine ⟨fun u => absurd hpass u, fun _ => ⟨fun u => absurd u hheld, ?_, ?_⟩⟩
          · intro _ u; rw [hf] at u; cases u
          · intro _ _; exact ⟨fun _ => ⟨rfl, rfl⟩, fun u => absurd hr u⟩
        · simp only [passing, Option.isSome_none, Bool.false_eq_true, if_false, wpD_pure]
          refine ⟨fun u => absurd hpass u, fun _ => ⟨fun u => absurd u hheld, ?_, ?_⟩⟩
          · intro _ u; rw [hf] at u; cases u
          · intro _ _; exact ⟨fun u => absurd u hr, fun _ => ⟨rfl, rfl⟩⟩
      · simp only [Proc.word, hf, if_true, wpD_pure]
        exact ⟨fun u => absurd hpass u, fun _ => ⟨fun u => absurd u hheld, fun _ _ => ⟨rfl, rfl⟩, fun _ u => by rw [hf] at u; cases u⟩⟩
  · have h3 : ¬ (St.Passes k N s h p .approveKey ∧ c < 2 ^ 64 ∧
        (f.fails = true → ∀ d', Public.approveKey ≠ .start d' ∧ Public.approveKey ≠ .join d')) := fun u => hpass ⟨u.1, u.2.1⟩
    simp only [St.ask, hp, if_neg h3, wpD_pure]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun u => absurd u hpass⟩
end Refine.MoulinMajorityFull
