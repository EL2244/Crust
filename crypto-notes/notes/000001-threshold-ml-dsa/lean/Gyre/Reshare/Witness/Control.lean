import Gyre.Reshare.Witness.Armed
/-! # Control: a move to a committee over its bound gives the key away -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party View Members Plan Coins Suite Returns returns_pure)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {n : ℕ}

theorem gift_reply {s : State p} {n x M} (A : Acts s n x M) (h0 : x.halted = false) {v k old new}
    (hk : x.task.kind = .reshare old new) (hn : node Γ H E ω s (x.task, M) x.party x.view = (.tell v k, true)) :
    ∃ s', answer Γ H E realHook ω (.release n) (s, ()) = pure ((p.C ∩ new.members).toList.flatMap (slice v), s', ()) := by
  rw [answer_step A _ rfl trivial]
  simp only [step, hn, h0, Bool.false_eq_true, if_false, hk]
  exact ⟨_, rfl⟩
/-- The corrupt party alone, with threshold 1 and bound 0. -/
def lone : Committee (nine n) := ⟨{3}, fun _ => 1, 1, 0⟩
theorem lone_ok : (lone (n := n)).Ok :=
  ⟨show #({3} : Finset (Fin 9)) ≤ 5 by decide, le_rfl, le_rfl, Nat.zero_le _,
    fun _ hi _ hj _ => (mem_singleton.1 hi).trans (mem_singleton.1 hj).symm, fun _ _ => one_ne_zero⟩
/-- Control, for any good circuit and each key. The honest members of a fit committee hold a key, and run a resharing to
a committee that passes the checks of this game (the specification refuses a bound of 0) but is over its bound. The replies to the releases of two of them give the secret. -/
theorem unfit_gives (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) (k : KeyDraw) : ∃ (ω : Coins (nine 7244)) (s : State (nine 7244))
    (root : Name (nine 7244)) (reply : Party (nine 7244) → List Fq), Reached Γ H E ω s ∧ root.com = first ∧ root.Fit ∧
    lone.Ok (p := nine 7244) ∧ ¬ lone.Fit (p := nine 7244) ∧ root.key = (k.2.2, image (E k.2.2) k.key) ∧
    (∀ i ∈ ({0, 1} : Finset (Party (nine 7244))), ∃ n, ∃ x ∈ s.procs[n]?, x.party = i ∧ x.task.kind = .reshare root lone ∧
      ∃ s', answer Γ H E realHook ω (.release n) (s, ()) = pure (reply i, s', ())) ∧
    ∀ c : Fin (5 * 256), ∑ i ∈ ({0, 1} : Finset (Party (nine 7244))), first.weight {0, 1} i * (reply i).getD c 0 = modq k.key.1 c := by
  have h3 := honest_first (n := 7244)
  obtain ⟨d, -, -, hd⟩ := key_coins (H := H) (E := E) G first 7244 (roomy_first (n := 7244) le_rfl le_rfl) (by rw [h3]; decide) k
  obtain ⟨ω, hω⟩ := first_batch first (by rw [h3]; decide) d
  obtain ⟨s₀, root, h₀, n₀, e, hc, -, fit, z, -⟩ := hd ω hω
  obtain ⟨s, h, -, a, hsh⟩ := h₀.to_gift G lone 0 (hc ▸ roomy_first (Nat.zero_le _) le_rfl) lone_ok (by rw [n₀, hc, h3]; decide)
  set b := whole ω ⟨.reshare root lone, 0⟩ (listing root.com s₀.procs.length)
  refine ⟨ω, s, root, fun i => ((nine 7244).C ∩ (lone (n := 7244)).members).toList.flatMap (slice (((List.finRange 9).flatMap
      (gift (lone (n := 7244)) (keyPoly Γ H E ω root) (tapePoly ω b.sid b.D b.h))).map (eval (root.com.point i)))), h.reached, hc, fit first_fit,
    lone_ok, show ¬ #(({3} : Finset (Fin 9)) ∩ {3}) ≤ 0 by decide, e, fun i hi => ?_, fun c => ?_⟩
  · have hi' : i ∈ honest root.com := hc ▸ (show ({0, 1} : Finset (Fin 9)) ⊆ {0, 1, 2, 3} \ {3} by decide) hi
    obtain ⟨n, -, hn, -⟩ := a i hi'
    exact ⟨n, _, hn, rfl, rfl, gift_reply (k := .stop) ⟨hn, rfl⟩ rfl rfl
      ((node_is b G (h.keyed rfl) hi' (congrArg Prod.fst hsh)).trans (by rw [hsh]; rfl))⟩
  · rw [show (nine 7244).C ∩ (lone (n := 7244)).members = {3} from inter_self _, toList_singleton]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, slice_gift (p := nine 7244), show (lone (n := 7244)).f = 0 from rfl,
      range_zero, sum_empty, add_zero, hc]
    rw [Committee.sum_weight_eval first_ok (show ({0, 1} : Finset (Fin 9)) ⊆ {0, 1, 2, 3} by decide)
      ((h.low c).trans_lt (by rw [hc]; decide))]
    exact congrFun z c
end Gyre.Reshare.Witness
