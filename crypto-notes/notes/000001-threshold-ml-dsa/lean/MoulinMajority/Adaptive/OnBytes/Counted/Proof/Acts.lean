import MoulinMajority.Adaptive.Counted.Proof.Steps
import MoulinMajority.Adaptive.Counted.Proof.Code.SimCall
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ActsBank
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ActsFall
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ActsReply
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Plan
/-! # The certificate of the steps below the relay -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Acts
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Steps (tolled sim_low credit_init credit_last)
open OnBytes.Code (actPort moveFee tally actPrice)
variable {G : Setup}

/-- A share of the price of a patch. -/
def share (π : ℕ) (φ : Fees) : ℕ := 2 ^ 57 + 2 ^ 55 + 2 ^ 5 + 2 ^ 20 * π + φ.sec
/-- The state after j moves, of which m have paid, with the credit c. -/
def held (β π : ℕ) (φ : Fees) (j c : ℕ) : Cost.Rep (Stand G) := fun z w => ∃ m ≤ j, ∃ n ≤ 4 * m, stand β n z w ∧ z.Tidy ∧ Few n z ∧ runMoves z.w ≤ m ∧
  c = purse (share π φ) (handFee π) (showFee π) (lastFee π) m n z
theorem tag_cases {β : ℕ} {x : Act G} {v : Val} (h : match x with | .move y => moveCall β y v | .fall j => v = code (10, j)) (o : ¬ x.isOra) :
    ∃ i < 2 ^ 4, v.fst = num i ∧ (i = 10 → ∃ j, x = .fall j) ∧ (i = 4 → x = .move .look) ∧ (i = 5 → x = .move (.online .look)) ∧
      (i ≠ 10 → i ≠ 4 → i ≠ 5 → ∃ y, x = .move y ∧ Spoken y) := by
  match x, o, h with
  | .fall j, _, h => exact ⟨10, by decide, h ▸ rfl, fun _ => ⟨_, rfl⟩, nofun, nofun, fun e => absurd rfl e⟩
  | .move .look, _, h => exact ⟨4, by decide, h ▸ rfl, nofun, fun _ => rfl, nofun, fun _ e => absurd rfl e⟩
  | .move (.online .look), _, h => exact ⟨5, by decide, h ▸ rfl, nofun, nofun, fun _ => rfl, fun _ _ e => absurd rfl e⟩
  | .move (.online (.ora _)), o, _ => exact absurd rfl o
  | .move (.abort _), _, h => exact ⟨3, by decide, h.1, nofun, nofun, nofun, fun _ _ _ => ⟨_, rfl, trivial⟩⟩
  | .move (.start ..), _, ⟨_, h, _⟩ | .move (.reply ..), _, ⟨_, _, _, h, _⟩ | .move (.online (.next ..)), _, ⟨_, _, _, h, _⟩
  | .move (.online (.sign ..)), _, ⟨_, _, _, h, _⟩ => subst h; exact ⟨_, by simp, rfl, nofun, nofun, nofun, fun _ _ _ => ⟨_, rfl, trivial⟩⟩
theorem shown_le {b b' : ℕ} (e : b ≤ b') {y : Option (Shown G)} {w} (h : maybe (OnBytes.Code.shown b) y w) : maybe (OnBytes.Code.shown b') y w := by
  cases y; exacts [h, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.trans e⟩]

/-- The steps are programs at the stated prices. -/
theorem _root_.MoulinMajority.Adaptive.OnBytes.Code.actCert (a : Aided (G := G) ⟨⟩) (m : Moves (G := G) ⟨⟩) (p : Patches (G := G) ⟨⟩) (w : Without (G := G) ⟨⟩)
    (e : Ending (G := G) ⟨⟩) : OnBytes.Code.ActCert (G := G) := by
  intro all
  obtain ⟨C, hC, a⟩ := a
  obtain ⟨M, m, hM⟩ := m C
  obtain ⟨F, f, hF⟩ := falls _ p w
  obtain ⟨W, w, hW⟩ := watch_made G
  obtain ⟨L, e, hL⟩ := e all
  let is (i : ℕ) : Code := ap .eq (.comp .fst .fst) (.num i)
  refine ⟨⟨.pair (.num 0) (.num 0), .comp (.comp .ask .id) .fst, .ite (is 10) (.comp F (.pair (.comp .snd .fst) .snd))
    (.ite (is 4) (.pair (.comp (placeCode 0) (.comp (placeCode 0) (.comp (placeCode 0) .snd))) .snd) (.ite (is 5) (.pair (.comp W .snd) .snd) M)), L⟩, ?_,
    fun E β π l δ _ φ N u hN => ⟨held β π (tolled φ), ?_, ?_, ?_, ?_⟩⟩
  · simp only [is, Reduction.size, Code.size, placeCode, Nat.size_zero, show Nat.size 10 = 4 by decide +kernel, show Nat.size 4 = 3 by decide +kernel,
      show Nat.size 5 = 3 by decide +kernel]; omega
  · exact fun _ _ _ => .ret ⟨trivial, _, ⟨0, le_rfl, 0, le_rfl, init_held β, Stand.tidy_init, ⟨le_rfl, le_rfl⟩, le_rfl, rfl⟩, by
      simp [purse, credit_init]⟩
  · rintro j - x v z t c hx ⟨_, ⟨⟩, hc, -⟩ -
    obtain ⟨y, rfl⟩ : ∃ y, x = .move (.online (.ora y)) := by
      rcases x with (_ | _ | _ | _ | _ | _ | _ | _) | _ <;> first | exact ⟨_, rfl⟩ | cases hx
    refine sim_low ((ex_up ((Simulator.ex_ora (φ := tolled φ) hc).after (c' := .fst) rfl)).out.left (·, z) fun r s g q => ⟨⟨q.1, trivial⟩, rfl, ?_⟩)
    have := l.large.2.1; have := q.2
    simp only [actPort, port, moveFee, Price.at, big, tolled] at *; omega
  · rintro j hj x v z t c hx ⟨_, ⟨⟩, hc, -⟩ ⟨i, hi, n, hn, hz, hT, hf, hr, rfl⟩
    obtain ⟨tag, h₀, h, h₁, h₂, h₃, h₄⟩ := tag_cases hc hx
    have : Ev E (pair v t) tag (sized 5) (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨h, h ▸ size_le_of_lt h₀⟩, le_rfl⟩
    have T₁ := (inferInstance : Ev E (pair v t) (tag = 10) _ _ _).le (n := 32) (by rw [wd_eq]; decide +kernel)
    have T₂ := (inferInstance : Ev E (pair v t) (tag = 4) _ _ _).le (n := 32) (by rw [wd_eq]; decide +kernel)
    have T₃ := (inferInstance : Ev E (pair v t) (tag = 5) _ _ _).le (n := 32) (by rw [wd_eq]; decide +kernel)
    have same : held β π (tolled φ) (j + 1) _ z t := ⟨i, by omega, n, hn, hz, hT, hf, hr, rfl⟩
    refine sim_low (Sim.test T₁ (fun _ _ g => ?_) fun _ _ g => Sim.test T₂ (fun _ _ g' => ?_) fun _ _ g' => Sim.test T₃ (fun _ _ g'' => ?_) fun _ _ g'' => ?_)
    · obtain ⟨j', rfl⟩ := h₁ g
      obtain rfl : v = code (10, j') := hc
      refine (((f E β π δ (tolled φ) n z j' t (by omega) hT hz).after (c' := .pair (.comp .snd .fst) .snd) (v := pair (code (10, j')) t) rfl).out.leaves
        (purse_fall (share π (tolled φ)) (handFee π) (showFee π) (lastFee π) hT hf hr hz.2.1.1.2 j')).left _ ?_
      rintro y s g ⟨⟨⟨q₁, q₂⟩, q₃⟩, q₄, q₅, q₆, q₇⟩
      refine ⟨shown_le (Nat.mul_le_mul_left _ (by omega)) q₁, _, ⟨i + 1, by omega, n, by omega, q₂, q₄, q₅, q₆, rfl⟩, ?_⟩
      have := List.sum_le_sum (l := Stored.due z.w.committed (G.committee j')) (f := fun x => patchFee π (tolled φ) + 2 ^ 10 + visits z j' x * handFee π)
        (g := fun x => 32 * share π (tolled φ) + visits z j' x * handFee π) fun _ _ => by simp only [patchFee, share]; omega
      have : share π (tolled φ) + 258 * showFee π + lastFee π + 64 ≤ actPrice.at π φ := by
        simp only [share, showFee, lastFee, tolled, Price.at]; omega
      simp only [fallFee, actPort, port] at q₃ q₇ ⊢
      split_ifs at q₃ q₇ <;> omega
    · obtain rfl := h₂ g'
      have := hz.1.1.2.1
      exact .ret ⟨⟨(congrArg (cnt z.w.runs.length) hz.1.2.1.1).mpr (cnt_of (by omega)), Nat.mul_le_mul_left _ (show z.w.runs.length ≤ _ by omega)⟩, _, same, by
        simp only [actPort, port, moveFee, Price.at]; omega⟩
    · obtain rfl := h₃ g''
      obtain ⟨s, _, e', ⟨_, _, rfl, q, rfl⟩, _⟩ := ((evAfter (w E β n z t (by omega) hz) (c' := .snd) (v := pair v t) rfl).two
        (ev_snd (r := Code.same t) (x := ()) rfl)).out
      rw [e']
      exact .ret ⟨⟨q, Nat.mul_le_mul_left _ ((List.length_map _).trans_le (hz.2.1.1.1.trans (by omega)))⟩, _, same, by
        simp only [actPort, port, moveFee, Price.at]; omega⟩
    · obtain ⟨y, rfl, hy⟩ := h₄ g g' g''
      refine ((m E β π δ _ _ _ z (@aids G (Bad.of z.fallen)) _ (@a E β π l δ (tolled φ) (Bad.of z.fallen)) n y v t (by omega) hc hx hf hz).out.leaves
        ((reply_leaves hz hy).and (purse_move (share π (tolled φ)) (handFee π) (showFee π) (lastFee π) hT hf hr y))).left _ ?_
      rintro r s g ⟨⟨⟨q₁, q₂⟩, q₃⟩, q₄, q₅, q₆, q₇, q₈⟩
      have e : (∀ b r, tally b y r) ∧ ∀ ψ, moveFee ψ y = ψ.move := by
        rcases y with _ | _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨fun _ _ => trivial, fun _ => rfl⟩ | cases hy
      refine ⟨⟨q₄ _ q₁, e.1 ..⟩, _, ⟨i + 1, by omega, n + 4, by omega, q₂, q₅, q₆, q₇, rfl⟩, ?_⟩
      have := l.large.2.1
      simp only [actPort, port, e.2]
      simp only [moveFee', aidCounts, tolled, big, handFee, showFee, lastFee, share, Price.at] at *
      omega
  · rintro j hj o w z t c ho ⟨i, hi, n, hn, hz, -, -, -, rfl⟩
    refine sim_low ((e E β π δ (tolled φ) n z o w t (by omega) ho hz).out.mono fun y w g q => ⟨q.1, ?_⟩)
    have := credit_last (32 * share π (tolled φ)) (handFee π) (showFee π) (lastFee π) (min i G.maxRuns) 0 n z
    have := q.2
    simp only [tolled, Price.at, purse] at *
    omega
end MoulinMajority.Adaptive.Code.Acts
