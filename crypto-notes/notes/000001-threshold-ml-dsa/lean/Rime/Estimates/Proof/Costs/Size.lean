import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Shared.Games.Base.MeanRime
noncomputable section
namespace Rime.Estimates.Costs
open Classical Finset Shared.Games Shared.GamesRime Common
theorem parts_length (G : Setting) : (pieceSets G).length ≤ G.n.choose (G.t - 1) := by
  have nd : (pieceSets G).Nodup := by
    refine List.Pairwise.filterMap _ (fun m m' h C hC C' hC' e => ?_)
      (List.Pairwise.and_mem.1 (List.nodup_range (n := 2 ^ G.n)))
    obtain ⟨a, b, c⟩ := h
    dsimp only at hC hC'
    split_ifs at hC hC'
    cases hC; cases hC'
    refine c (Nat.eq_of_testBit_eq fun k => ?_)
    by_cases l : k < G.n
    · have := congrArg (fun s : PieceSet G => (⟨k, l⟩ : Party G) ∈ s.1) e
      simpa using this
    · have p := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 l)
      rw [Nat.testBit_lt_two_pow ((List.mem_range.1 a).trans_le p), Nat.testBit_lt_two_pow ((List.mem_range.1 b).trans_le p)]
  refine nd.length_le_card.trans (le_of_eq ?_)
  rw [Fintype.card_subtype, ← powerset_univ, ← powersetCard_eq_filter, card_powersetCard, card_univ, Fintype.card_fin]
section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}
theorem calls_unvia {c : Q' → Bool} {r : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, ∃ y, c y ∧ ∃ k, r x = .ask y k) {p : Prog Q R α}
    (e : Law.Calls c (p.via r) 0) : Law.Calls (fun _ => true) p 0 := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (e b hb)
  | ask x f ih =>
    obtain ⟨y, u, k, v⟩ := h x
    have : Law.Calls c ((r x).bind fun a => (f a).via r) 0 := e
    rw [v] at this
    exact absurd this.1 (by simp [u])
theorem calls_split {p : Prog Q R α} {f : α → Prog Q R β} (e : Law.Calls (fun _ => true) (p >>= f) 0) :
    Law.Calls (fun _ => true) p 0 ∧ ∃ a, Law.Calls (fun _ => true) (f a) 0 := by
  induction p with
  | ret a => exact ⟨trivial, a, e⟩
  | draw q k ih => exact ⟨fun b hb => (ih b (e b hb)).1, (ih _ (e _ q.support_nonempty.some_mem)).2⟩
  | ask x k ih => exact absurd e.1 (by simp)
theorem calls_part {n : ℕ} {f : Fin n → Prog Q R α} (e : Law.Calls (fun _ => true) (each n f) 0) (k : Fin n) :
    Law.Calls (fun _ => true) (f k) 0 := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    obtain ⟨u, _, v⟩ := calls_split e
    exact k.cases u fun k => ih (calls_split v).1 k
theorem calls_member {ι : Type} {l : List ι} {f : ι → Prog Q R α} (e : Law.Calls (fun _ => true) (l.mapM f) 0) {i : ι} (h : i ∈ l) :
    Law.Calls (fun _ => true) (f i) 0 := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    rw [List.mapM_cons] at e
    obtain ⟨u, _, v⟩ := calls_split e
    exact (List.mem_cons.1 h).elim (· ▸ u) (ih (calls_split v).1)
end
end Rime.Estimates.Costs
