import Gyre.Reshare.Proof.LuckCount
import Gyre.Reshare.Proof.Luck
import Gyre.Reshare.Proof.Core
import Gyre.Reshare.Proof.Sum
import Gyre.Reshare.Proof.Locked
import Gyre.Engine.Proof.LuckQuantum
/-! # The bounds from the rule Search, and for quantum adversaries -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Quantum
open Gyre.Engine (Setup Coins gyre Opens roots_le gyreGood opens_of aside_beside askOnline)

theorem byRule_of (G : gyre.Good) (hG : Opens G) (hA : ToMiddleAll) : ByRule :=
  fun p H E 𝒜 NG N a e he ha rule => by
  have h1 : BelowOnline H E 𝒜 NG N e := (hA p gyre G H E 𝒜 NG N).trans (by
    simp only [middle_online H E _ N G hG]
    exact add_le_add_right (luckRule gyre H E 𝒜 he ha rule) _)
  refine ⟨h1, fun L hL => h1.trans (add_le_add_left ?_ _)⟩
  refine (sum_le_sum fun g _ => (Online.unforgeable H E N L _ (starts H E g N 𝒜) hL).1).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
theorem againstQuantum_of (h : ByRule) : AgainstQuantum := fun p H E A NG N a q d k caps ha => by
  have l := luck_nonneg p
  refine h p H E _ NG N a _ (by positivity) ha fun W X Z Y V Γ ε' R o m f => ?_
  refine (searchRule _ _ _ A _ 1 q d k caps 1 (p.T * a) (luck p) W X Z Y V Γ ε' R o m f).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (roots_le (by positivity) (by positivity)).trans_eq ?_
  push_cast; ring
/-- Both claims, once the simulation for each record is proved. -/
theorem quantum_of (hC : Carries) : ByRule ∧ AgainstQuantum :=
  have h := byRule_of gyreGood (opens_of gyreGood (.refl _) fun _ _ _ => rfl) (toMiddleAll hC invariant)
  ⟨h, againstQuantum_of h⟩
theorem tables : Tables := fun p Γ H E ω => by
  have one (Q σ : Type) (R : Q → Type) (hook : Hook p Q R σ) : Law.Pointwise hashes Sum.isRight 1 (answer Γ H E hook ω) :=
    fun x s hx => by
      obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
      exact ⟨.ask (.inr (.inl x)) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  exact ⟨one, fun s => (Lift.lift.1.2.2 _ _ _ _ _ _ _ s _ _ 1).2 ((Lift.lift.1.1 _ _ _).2 _) (one _ _ _ _)⟩
theorem online_run (H E) (g N : ℕ) {p : Setup} (𝒜 : Adversary p) (pk) :
    (onlineLayer H E g N).run (fun _ => 𝒜) pk = toOnline H E g N 𝒜 pk :=
  congrArg (Prog.draw (unif (Coins p))) (funext fun ω => aside_beside Ask.law
    (fun k : Online.Key × Coins p => answer gyre H E (planted gyre H E g N k.1.1.1 k.1.2 askOnline k.2) k.2) 𝒜 (pk, ω) _ (·.2))
theorem staysQuantum : StaysQuantum := fun p H E g N => by
  refine ⟨online_run H E g N, ?_⟩
  · intro J G β RG _ L' hz A q d h M caps sends
    let L := (onlineLayer (p := p) H E g N).comp L'
    have one : Law.Pointwise hashes (Sum.elim (fun _ => false) fun _ => true) 1 L.host := fun x s hx => by
      obtain ⟨x, rfl⟩ : ∃ y, x = .hash y := by cases x <;> first | exact ⟨_, rfl⟩ | cases hx
      exact ⟨.ask (.inr (.inl (.inl x))) fun r => .ret (List.ofFn r), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    obtain ⟨w, s'⟩ := (Lift.lift.2.2.2.2.2.1 _ _ _ _ _ _ _ _ A L hashes (fun _ => false) q d h _
      (Count.own_comp H E g N L' hz A.shadow sends)).1 1 caps one
    rw [Nat.one_mul] at w
    obtain ⟨b, s''⟩ := Lift.lift.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ (Classical.arbitrary β) w
    have s (j) := (s' j).trans ((s'' j).aside L.ν)
    refine ⟨b, fun j => ?_⟩
    rw [← Hop.run_comp]; exact s j
end Gyre.Reshare
