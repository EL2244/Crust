-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.HandWhole`.
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandPin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)}

def Root (C : Crowd G) (x : Vals) : Prop := ∃ S key ρ, C.t = .reshare S key ρ ∧ C.Rows ρ x ∧
  ¬ WholeAt G.point (C.t.receivers \ G.corrupt) (G.f ρ) (fun j => C.E j .keyMask) (C.tot .key) x
def Opened (s : State G) (C : Crowd G) : Prop := ∃ τ ∈ s.tags, C.Under τ.2.1 ∧ C.at τ.2.1 = 1
def Rooted (s : State G) (C : Crowd G) : Prop :=
  Opened s C ∧ ∀ τ ∈ s.tags, C.Under τ.2.1 → C.at τ.2.1 = 1 → Root C (C.rep τ.2.1 1).sum

theorem cut_keyStored (r : Vals) (o : OutputShares) : cut (2944, 1280) (keyStored r o) = keyStored r o := cut_cut ..
theorem agrees (hG : G.Ok) (W : Well w g s ds) (un : ∀ C ∈ w.crowds ds, ¬ Rooted s C) (n : ℕ) : ∀ x ∈ s.stored, x.2.1.runNo = n →
    ∃ C₀ ∈ w.crowds ds, (∃ ρ, C₀.t = .keygen ρ) ∧ C₀.of = x.2.1.keyNo ∧ ∃ i d, s.Reached C₀ i d ∧ 2 ≤ C₀.at d ∧
      s.Agrees x.2.1 (keyStored (C₀.rep d 1).sum C₀.tot) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn
  obtain ⟨C, hC, d, h⟩ := wrote W.tidy hx
  rcases h.how with ⟨m, -, k, -⟩ | ⟨S, k, ρ, m, n3, e, -⟩
  · obtain ⟨c, c0, hc⟩ := key_curve hG W hC m (C.rep d 1).sum
    refine ⟨C, hC, m, by rw [k]; rfl, x.1, d, h.reached, h.two, c, c0, fun j hj y hy => ?_⟩
    obtain ⟨d', h', e⟩ := wrote_same hG W.tidy hC h hy rfl
    rw [k] at hj ⊢
    rcases h'.how with ⟨-, -, -, sh⟩ | ⟨_, _, _, m', -⟩
    · exact (sh.trans (by rw [e])).trans (hc j ((make_old m).1 ▸ hj))
    · obtain ⟨_, m⟩ := m; cases m.symm.trans m'
  · obtain ⟨lt, -, held⟩ := holds_key W hC (.inr ⟨ρ, m⟩)
    obtain ⟨i, hi⟩ := honest_nonempty hG (crowd_facts W.tidy hC).1
    obtain ⟨C₀, h₀, m₀, of, i₀, d₀, r₀, two, ag⟩ := ih _ (hn ▸ h.no ▸ lt) _ (held i hi) rfl
    refine ⟨C₀, h₀, m₀, by rw [e]; exact of, i₀, d₀, r₀, two, ?_⟩
    have whole : WholeAt G.point (C.t.receivers \ G.corrupt) (G.f ρ) (fun j => C.E j .keyMask) (C.tot .key) (C.rep d 1).sum := by
      by_contra no
      refine un C hC ⟨opened_of hG W.tidy hC h.plain h.reached h.two, fun τ hτ u h1 => ?_⟩
      rw [sum_tagged W.tidy hC h.plain h.reached h.two ⟨τ, hτ, rfl, rfl⟩ u h1]
      exact ⟨S, k, ρ, m, (h.reached.rows S k ρ m n3).2, no⟩
    obtain ⟨c, c0, hc⟩ := whole
    rw [tot_key hG W hC (.inr ⟨ρ, m⟩) ag, cut_keyStored] at c0
    refine ⟨c, c0, fun j hj y hy => ?_⟩
    obtain ⟨d', h', e'⟩ := wrote_same hG W.tidy hC h hy rfl
    rw [e] at hj ⊢
    rcases h'.how with ⟨⟨_, m'⟩, -⟩ | ⟨_, _, _, -, -, -, sh⟩
    · cases m.symm.trans m'
    · exact (sh.trans (by rw [e']; rfl)).trans (hc j (by rw [m]; exact hj))
theorem unsplit (hG : G.Ok) (W : Well w g s ds) (un : ∀ C ∈ w.crowds ds, ¬ Rooted s C) : ¬ s.Split := by
  rintro ⟨of, no⟩
  by_cases ex : ∃ x ∈ s.stored, x.2.1.keyNo = of
  swap
  · exact no ⟨0, fun x hx e => absurd ⟨x, hx, e⟩ ex⟩
  obtain ⟨x, hx, e⟩ := ex
  obtain ⟨C, hC, m, o, i, d, r, two, -⟩ := agrees hG W un _ x hx rfl
  refine no ⟨keyStored (C.rep d 1).sum C.tot, fun y hy e' => ?_⟩
  obtain ⟨C', hC', m', o', i', d', r', two', ag⟩ := agrees hG W un _ y hy rfl
  obtain rfl := make_unique W.owes hC hC' m m' (o.trans (e.trans (e'.symm.trans o'.symm)))
  rwa [sum_eq hG W.tidy hC (by obtain ⟨_, m⟩ := m; simp [m]) r two r' two']
end MoulinMajority.Adaptive.Hand
