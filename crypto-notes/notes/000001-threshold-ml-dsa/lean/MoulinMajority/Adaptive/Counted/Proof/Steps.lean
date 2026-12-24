import MoulinMajority.Adaptive.Counted.Proof.Plan
import MoulinMajority.Adaptive.Counted.Proof.Code.GameOwn
import Cost.Proof.Stock.Host
/-! # The certificate of the steps -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

namespace Steps
theorem credit_init (P H S L R U : ℕ) : credit P H S L R U 0 (Stand.init : Stand G) = U / 2 * P + R * (257 * S + L) := by
  simp [credit, banked, cashed, Stand.init, GameState.init]
/-- The credit pays for the last pass over runs and openings. -/
theorem credit_last (P H S L R U n : ℕ) (z : Stand G) : (z.w.runs.length + z.opened.length) * L ≤ credit P H S L R U n z := by
  have := List.card_nsmul_le_sum (z.w.runs.map fun a => (if a.transcript.past = [] then 256 * S else 0) +
    (if a.party ∈ z.fallen then 0 else S) + L) L fun x h => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 h; omega
  rw [List.length_map, smul_eq_mul] at this
  rw [credit, Nat.add_mul]; omega
/-- The fees with the charge for passing a call down. -/
def tolled (φ : Fees) : Fees := ⟨φ.move + 70, φ.show + 70, φ.sec + 70, φ.ora + 70⟩
theorem sim_low {E δ β φ} {α γ : Type} {P : α → γ → ℕ → Prop} {p : Stored.Over G α} {m : Cost.Run γ} (h : Sim δ (notePort β (tolled φ)) P p m) :
    Sim δ (atop E (notePort β φ)) P (Stored.low p) m := by
  induction h with
  | ret h => exact .ret h
  | @ask P x u _ _ hc _ ih =>
    have e : (atop E (notePort β φ)).fee (.inl x) = (notePort β (tolled φ)).fee x := by
      cases x <;> simp only [ontoPort, notePort, boxPort, MoulinMajority.Counted.Programs.port, tolled]; split_ifs <;> rfl
    exact Sim.ask (J := atop E (notePort β φ)) (x := Sum.inl x) (by cases x <;> exact hc) fun r w hr => e ▸ ih r w (by cases x <;> exact hr)
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem reply_le {β f f' n n' : ℕ} (e : n ≤ n') {x : Counted.Call G} {y w} (h : (callPort β f (replyBits β n)).reply x y w) :
    (callPort β f' (replyBits β n')).reply x y w := by
  cases x <;> first | exact ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ e))⟩ | exact h
/-- The tag 8 marks a fall. -/
theorem tag_cases {x : Counted.Call G} (h : ¬ x.isOra) : ∃ i < 2 ^ 4, (code x).fst = num i ∧ (i = 8 → ∃ j, x = .fall j) ∧
    (i ≠ 8 → ∃ y, x.act = .move y ∧ ¬ y.isOra) := by
  cases x <;> first
    | exact absurd rfl h | exact ⟨8, by decide, rfl, fun _ => ⟨_, rfl⟩, fun e => absurd rfl e⟩
    | exact ⟨_, by simp, rfl, nofun, fun _ => ⟨_, rfl, nofun⟩⟩
theorem ex_leaves {Q α : Type} {R : Q → Type} {E δ v c n} {J : Port Q R} {p : Prog Q R α} {r : Cost.Rep α} {T : α → Prop}
    (h : Cost.Ex E δ J v p r c n) (h' : Leaves T p) : Cost.Ex E δ J v p (fun a w => r a w ∧ T a) c n :=
  ⟨(h.out.leaves h').mono fun _ _ _ g => ⟨⟨g.1.1, g.2⟩, g.1.2⟩⟩
theorem leaves_snd {Q α γ σ : Type} {R : Q → Type} {T : α × σ → Prop} (f : α → γ) {p : Prog Q R (α × σ)} (h : Leaves T p) :
    Leaves (fun y => ∃ r, T (r, y.2)) ((fun r => (f r.1, r.2)) <$> p) :=
  Ladder.leaves_bind (f := fun r => .ret (f r.1, r.2)) (G := fun y => ∃ r, T (r, y.2)) (fun y q => ⟨y.1, q⟩) h
/-- The state after j moves, with the credit c. -/
def held (β π : ℕ) (φ : Fees) (N j c : ℕ) : Cost.Rep (Stand G) := fun z w => ∃ n ≤ 4 * j, stand β n z w ∧ z.Tidy ∧ Few n z ∧ runMoves z.w ≤ j ∧
  c = credit (patchFee π φ + 2 ^ 10) (handFee π) (showFee π) (lastFee π) (min N G.maxRuns) (min (N / 16) G.maxRuns) n z
end Steps
open Steps

/-- The steps are programs at the stated prices. -/
theorem stepsCert (a : Aided k) (m : Moves k) (f : Falls k) (e : Ending k) (p : Parses k) (s : Shows k) (b : Banks (G := G)) : StepsCert k := by
  intro all
  obtain ⟨C, hC, a⟩ := a
  obtain ⟨M, m, hM⟩ := m C
  obtain ⟨F, f, hF⟩ := f
  obtain ⟨L, e, hL⟩ := e all
  obtain ⟨⟨P, p, hP⟩, -⟩ := p
  obtain ⟨S, s, hS⟩ := s
  refine ⟨⟨.pair (.num 0) (.num 0), .id, .ite (ap .eq (.comp .fst .fst) (.num 8)) (.comp F (.pair (.comp .snd .fst) .snd))
    (.comp (.pair (.comp S (three (.comp .fst .fst) (.comp .fst .snd) (.comp .snd .fst))) (.comp .snd .snd))
      (.pair .id (.comp M (.pair (.comp P .fst) .snd)))), L⟩, ?_, fun E β π l δ _ φ N u hN => ⟨held β π (tolled φ) N, ?_, ?_, ?_, ?_⟩⟩
  · simp only [Reduction.size, Code.size, Nat.size_zero, show Nat.size 8 = 4 by decide +kernel]; omega
  · refine fun _ _ _ => .ret ⟨trivial, _, ⟨0, le_rfl, init_held β, Stand.tidy_init, ⟨le_rfl, le_rfl⟩, le_rfl, rfl⟩, ?_⟩
    have := Nat.mul_le_mul_left (min N G.maxRuns) (show 257 * showFee π + lastFee π ≤ runPrice.at π φ by
      simp only [showFee, lastFee, Price.at]; omega)
    have := (Nat.mul_le_mul_left (min (N / 16) G.maxRuns / 2) (show patchFee π (tolled φ) + 2 ^ 10 ≤ 2 * patchPrice.at π φ by
      simp only [patchFee, tolled, Price.at]; omega)).trans ((mul_assoc ..).symm.trans_le (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)))
    simp only [credit_init, prepaid, Nat.size_zero]; omega
  · exact fun _ _ _ _ _ _ _ hx hc => absurd hx hc.2.1
  · rintro j hj x v z t c hx ⟨⟨⟩, -, ht⟩ ⟨n, hn, hz, hT, hf, hr, rfl⟩
    have B := b (patchFee π (tolled φ) + 2 ^ 10) (handFee π) (showFee π) (lastFee π) N n z hT hf (by omega) hz.2.1.1.2
    obtain ⟨tag, h₀, h, h₁, h₂⟩ := tag_cases hx
    have : Ev E (pair (code x) t) tag (sized 5) (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨h, h ▸ size_le_of_lt h₀⟩, le_rfl⟩
    have T := (inferInstance : Ev E (pair (code x) t) (tag = 8) _ _ _).le (n := 32) (by rw [wd_eq]; decide +kernel)
    refine sim_low (Sim.test T (fun i hi g => ?_) fun i hi g => ?_)
    · obtain ⟨j', rfl⟩ := h₁ g
      refine (((f E β π δ (tolled φ) n z j' t (by omega) hT hz).after (c' := .pair (.comp .snd .fst) .snd) rfl).out.leaves
        (leaves_snd _ (B.2 j'))).mono ?_
      rintro y w g ⟨⟨⟨q₁, q₂⟩, q₃⟩, _, q₄, q₅, q₆, q₇⟩
      refine ⟨reply_le (x := .fall j') (f := 0) (by omega) q₁, _, ⟨n, by omega, q₂, q₄, q₅, q₆.le.trans (by omega), rfl⟩, ?_⟩
      have : showFee π + 64 ≤ stepPrice.at π φ := by simp only [showFee, Price.at]; omega
      simp only [fallFee, callPort] at q₃ q₇ ⊢
      omega
    · obtain ⟨y, ey, hy⟩ := h₂ g
      have s := fun r wr => s E β π n z x r wr t (by omega) hx ht hz
      have P₁ := exUse2 (v := pair (code x) t) (evAfter (p E β π x y ey hx ht) (c' := .fst) rfl) (r' := same t) (y := ()) (c' := .snd) ⟨_, _, rfl, rfl, le_rfl⟩
        fun _ _ q q' => q' ▸ m E β π δ _ _ _ z (@aids G (Bad.of z.fallen)) _ (@a E β π l δ (tolled φ) (Bad.of z.fallen)) n y _ t (by omega) q hy hf hz
      generalize x.shown (Stored.begun z) = show' at s ⊢
      generalize x.act = act at *
      subst ey
      refine Sim.next (ex_leaves P₁ (B.1 y)) ?_
      rintro r w i' g' ⟨⟨q₁, q₂⟩, q₃, q₄, q₅, q₆⟩ q₇
      obtain ⟨w', i'', e', q₈, q₉⟩ := (evAfter (s r.1 w.fst q₁) (v := pair (pair (code x) t) w)
        (c' := three (.comp .fst .fst) (.comp .fst .snd) (.comp .snd .fst)) rfl).out
      rw [run, e']
      refine .ret ⟨reply_le (by omega) q₈, _, ⟨n + 4, by omega, q₂, q₃, q₄, q₅.trans (by omega), rfl⟩, ?_⟩
      have := l.large.2.1
      simp only [moveFee', aidCounts, tolled, big, handFee, showFee, lastFee, callPort, Price.at, Nat.size_zero] at q₆ q₇ q₉ ⊢
      omega
  · rintro j hj o w z t c ho ⟨n, hn, hz, -, -, -, rfl⟩
    refine sim_low ((e E β π δ (tolled φ) n z o w t (by omega) ho hz).out.mono fun y w g q => ⟨q.1, ?_⟩)
    have := credit_last (patchFee π (tolled φ) + 2 ^ 10) (handFee π) (showFee π) (lastFee π) (min N G.maxRuns) (min (N / 16) G.maxRuns) n z
    have := q.2
    simp only [tolled, Price.at] at *
    omega
end MoulinMajority.Adaptive.Code
