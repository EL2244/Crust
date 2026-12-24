import MoulinHelped.Adaptive.Counted.Proof.PlanSteps
import MoulinHelped.Adaptive.Counted.Proof.Code.GameOwn
import Cost.Proof.Stock.Host
/-! # The certificate of the steps -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

namespace Steps
/-- The empty tree holds the first state. -/
theorem standing_init (β) : standing (G := G) β 0 (Stand.init, .init) (num 0) :=
  ⟨init_held β, keyedBy.zero fun _ _ => ⟨vals_zero, vals_zero, fun _ _ => (get_zero _).symm ▸ vals_zero, fun _ => get_zero _⟩,
    fun _ => (get_zero _).symm ▸ keep_zero, fun _ => (get_zero _).symm ▸ ⟨⟨rfl, by decide⟩, rfl, by decide⟩, fun _ _ _ => rfl⟩
theorem linked_home {β n w} {z : Stand G} (h : stand β n z w) (j : Party G) : ∀ d ∈ Stored.linked z.links j, d.task.committee = G.committee j := fun d m => by
  obtain ⟨_, g⟩ := many_mem (h.2.2.2.2.2 j) d (List.mem_reverse.2 m)
  obtain ⟨y, e, rfl⟩ := List.mem_map.1 m
  exact (mem_filter.1 (g.1.2.1.1 (signers_sub _ (of_decide_eq_true (List.mem_filter.1 e).2)))).2.symm
theorem credit_init (P H S K Q T R U : ℕ) (m) : credit P H S K Q T R U 0 (Stand.init : Stand G) m = U / 2 * P + R * (256 * S + T) := by
  simp [credit, banked, cashed, heardRuns, Stand.init, GameState.init]
/-- The fees with the charge for passing a call down. -/
def tolled (φ : Fees) : Fees := ⟨φ.move + 70, φ.show + 70, φ.sec + 70, φ.ora + 70⟩
theorem sim_low {E δ β φ} {α γ : Type} {P : α → γ → ℕ → Prop} {p : Stored.Over G α} {m : Cost.Run γ} (h : Sim δ (notePort β (tolled φ)) P p m) :
    Sim δ (atop E (notePort β φ)) P (Stored.low p) m := by
  induction h with
  | ret h => exact .ret h
  | @ask P x u _ _ hc _ ih =>
    have e : (atop E (notePort β φ)).fee (.inl x) = (notePort β (tolled φ)).fee x := by
      cases x <;> simp only [ontoPort, notePort, boxPort, MoulinHelped.Counted.Programs.port, tolled]; split_ifs <;> rfl
    exact Sim.ask (J := atop E (notePort β φ)) (x := Sum.inl x) (by cases x <;> exact hc) fun r w hr => e ▸ ih r w (by cases x <;> exact hr)
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
theorem reply_le {β f f' n n' : ℕ} (e : n ≤ n') {x : Counted.Call G} {y w} (h : (callPort β f (replyBits β n)).reply x y w) :
    (callPort β f' (replyBits β n')).reply x y w := by
  cases x <;> first | exact ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ e))⟩ | exact h
/-- The tag 8 marks a fall. -/
theorem tag_cases {x : Counted.Call G} (h : ¬ x.isOra) : ∃ i < 2 ^ 5, (code x).fst = num i ∧ (i = 8 → ∃ j, x = .fall j) ∧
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
/-- The tags 28 and 29 mark the moves that play a round of four. -/
theorem move_cases {β w} {x : Move G} (h : moveCall β x w) (o : ¬ x.isOra) : ∃ i < 2 ^ 5, w.fst = num i ∧ (i = 28 ∨ i = 29 ↔ InFour x) := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first
    | exact absurd rfl o | exact ⟨3, by decide, h.1, by simp [InFour]⟩ | (obtain rfl := h; exact ⟨_, by decide, rfl, by simp [InFour]⟩)
    | (obtain ⟨_, rfl, -⟩ := h; exact ⟨_, by decide, rfl, by simp [InFour]⟩) | (obtain ⟨_, _, rfl, -⟩ := h; exact ⟨_, by decide, rfl, by simp [InFour]⟩)
    | (obtain ⟨_, _, _, rfl, -⟩ := h; exact ⟨_, by decide, rfl, by simp [InFour]⟩) | (obtain ⟨_, _, _, _, rfl, -⟩ := h; exact ⟨_, by decide, rfl, by simp [InFour]⟩)
theorem answer_move {x : Move G} (h : ¬ InFour x) (z : Stand G × Stored.Side G) :
    Stored.answer (.move x) z = letI := Bad.of z.1.fallen
      (fun r => (r.1, r.2, z.2)) <$> z.1.move Stored.hooks (Stored.around (Stored.session z.1.w x)) Stored.noRounds x := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact absurd rfl h
/-- The answer to a move of any kind. -/
theorem answers (a : Aided k) (m : Moves k) (s : Shorts k) : Made (7 * 2 ^ 30) fun c => ∀ E β π [Lends E G k β π] δ φ n (x : Move G) z wx wz, n < 2 ^ 298 →
    moveCall β x wx → ¬ x.isOra → Few n z.1 → standing β n z wz → Cost.Ex E δ (notePort β φ) (pair wx wz) (Stored.answer (.move x) z)
      (Cost.both (heard β n (z.1.w, z.1.s) x) (standing β (n + 4))) c
      ((if InFour x then shortFee β π φ else restFee π (aidCounts β π φ) + if z.1.Draws x then 2 ^ 31 + φ.show else 0) + 128) := by
  obtain ⟨C, hC, a⟩ := a
  obtain ⟨M, m, hM⟩ := m C
  obtain ⟨S, s, hS⟩ := s
  refine ⟨.ite (.ite (ap .eq (.comp .fst .fst) (.num 28)) (.num 1) (ap .eq (.comp .fst .fst) (.num 29))) S
    (.comp (.pair (.comp .fst .snd) (.pair (.comp .snd .snd) (.comp .snd (.comp .snd .fst)))) (.pair .id (.comp M (.pair .fst (.comp .fst .snd))))),
    fun E β π l δ φ n x z wx wz hn hx o hf hz => ?_, ?_⟩
  · obtain ⟨tag, h₀, h, h₁⟩ := move_cases hx o
    have : Ev E (pair wx wz) tag (sized 6) (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨h, h ▸ size_le_of_lt h₀⟩, le_rfl⟩
    have T := (inferInstance : Ev E (pair wx wz) (tag = 28 ∨ tag = 29) _ _ _).le (n := 100) (by simp only [wd_eq]; decide +kernel)
    refine ⟨Sim.test T (fun i hi g => ?_) fun i hi g => ?_⟩
    · obtain ⟨y, rfl⟩ : ∃ y, x = .online y := by have := h₁.1 g; cases x <;> first | exact ⟨_, rfl⟩ | cases this
      exact (s E β π δ φ n y z wx wz hn (by have := h₁.1 g; cases y <;> first | rfl | cases this) hx hz).out.mono
        fun _ _ _ q => ⟨q.1, by have := q.2; rw [if_pos (h₁.1 g)]; simp only; omega⟩
    · rw [answer_move (mt h₁.2 g), if_neg (mt h₁.2 g)]
      refine (((m E β π δ _ _ _ z.1 (@aids G (Bad.of z.1.fallen)) _ (@a E β π l δ φ (Bad.of z.1.fallen)) n x wx wz.fst hn hx o (mt h₁.2 g) hf hz.1).after
        (v := pair wx wz) (c' := .pair .fst (.comp .fst .snd)) rfl).mapThrough' (n' := 13) fun r => ⟨_, _, rfl, ⟨r.ok.1, r.ok.2, hz.2⟩, le_rfl⟩).out.mono
        fun _ _ _ q => ⟨q.1, by have := q.2; simp only [aidCounts] at *; omega⟩
  · simp only [Code.size, Nat.size_one, show Nat.size 28 = 5 by decide +kernel, show Nat.size 29 = 5 by decide +kernel]; omega
/-- The price of a move covers its answer, the credit that it adds, and the reading and writing of words. -/
theorem price_le {β π : ℕ} (φ : Fees) (h : β ≤ π) (p : Prop) [Decidable p] : (if p then shortFee β π (tolled φ) + (63 * (showFee π + (padFee π + 2 ^ 10)) +
    shutFee π (tolled φ)) else restFee π (aidCounts β π (tolled φ))) + (63 * handFee π + 7 * showFee π) + (3 * 2 ^ 44 + 2 ^ 10 + 16 * π) ≤
    stepPrice.at π φ := by
  simp only [restFee, aidCounts, shortFee, roundFee, padFee, shutFee, closeFee, tolled, big, handFee, showFee, Price.at]
  split_ifs <;> omega
/-- The credit at the fees of the programs. -/
abbrev saved (π : ℕ) (φ : Fees) (N n : ℕ) : Stand G → Stored.Side G → ℕ := credit (patchFee π φ + 2 ^ 10) (handFee π) (showFee π)
  (padFee π + 2 ^ 10) (shutFee π φ) (2 ^ 31 + φ.show) (min (N / 2) G.maxRuns) (min (N / 16) G.maxRuns) n
/-- The state after j moves, with the credit c. -/
def held (β π : ℕ) (φ : Fees) (N j c : ℕ) : Cost.Rep (Stand G × Stored.Side G) := fun z w => ∃ n ≤ 4 * j, standing β n z w ∧
  (z.1.Tidy ∧ Few n z.1 ∧ Named z.1 z.2) ∧ runMoves z.1.w ≤ j ∧ c = saved π φ N n z.1 z.2
end Steps
open Steps

/-- The steps are programs at the stated prices. -/
theorem stepsCert (a : Aided k) (m : Moves k) (r : Shorts k) (f : Falls k) (e : Ending k) (p : Parses k) (s : Shows k) (b : Banks (G := G)) :
    StepsCert k := by
  intro all
  obtain ⟨M, m, hM⟩ := answers k a m r
  obtain ⟨F, f, hF⟩ := f
  obtain ⟨L, e, hL⟩ := e all
  obtain ⟨⟨P, p, hP⟩, -⟩ := p
  obtain ⟨S, s, hS⟩ := s
  refine ⟨⟨.pair (.num 0) (.num 0), .id, .ite (ap .eq (.comp .fst .fst) (.num 8)) (.comp F (.pair (.comp .snd .fst) .snd))
    (.comp (.pair (.comp S (three (.comp .fst .fst) (.comp .fst .snd) (.comp .fst (.comp .snd .fst)))) (.comp .snd .snd))
      (.pair .id (.comp M (.pair (.comp P .fst) .snd)))), .comp L (.pair .fst (.comp .fst .snd))⟩, ?_,
    fun E β π l δ _ φ N u hN => ⟨held β π (tolled φ) N, ?_, ?_, ?_, ?_⟩⟩
  · simp only [Reduction.size, Code.size, Nat.size_zero, show Nat.size 8 = 4 by decide +kernel]; omega
  · refine fun _ _ _ => .ret ⟨trivial, _, ⟨0, le_rfl, standing_init β, ⟨Stand.tidy_init, ⟨le_rfl, le_rfl, le_rfl, le_rfl, List.nodup_nil⟩, nofun⟩, le_rfl, rfl⟩, ?_⟩
    have := Nat.mul_le_mul_left (min (N / 2) G.maxRuns) (show 256 * showFee π + (2 ^ 31 + (tolled φ).show) ≤ runPrice.at π φ by
      simp only [showFee, tolled, Price.at]; omega)
    have := (Nat.mul_le_mul_left (min (N / 16) G.maxRuns / 2) (show patchFee π (tolled φ) + 2 ^ 10 ≤ 2 * patchPrice.at π φ by
      simp only [patchFee, tolled, Price.at]; omega)).trans ((mul_assoc ..).symm.trans_le (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)))
    simp only [credit_init, prepaid, Nat.size_zero]; omega
  · exact fun _ _ _ _ _ _ _ hx hc => absurd hx hc.2.1
  · rintro j hj x v z t c hx ⟨⟨⟩, -, ht⟩ ⟨n, hn, hz, ⟨hT, hf, hs⟩, hr, rfl⟩
    have B := b (patchFee π (tolled φ) + 2 ^ 10) (handFee π) (showFee π) (padFee π + 2 ^ 10) (shutFee π (tolled φ))
      (2 ^ 31 + (tolled φ).show) N n z.1 z.2 hT hf hs (by omega) hz.1.2.1.1.2 (linked_home hz.1)
    obtain ⟨tag, h₀, h, h₁, h₂⟩ := tag_cases hx
    have : Ev E (pair (code x) t) tag (sized 6) (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨h, h ▸ size_le_of_lt h₀⟩, le_rfl⟩
    have T := (inferInstance : Ev E (pair (code x) t) (tag = 8) _ _ _).le (n := 32) (by rw [wd_eq]; decide +kernel)
    refine sim_low (Sim.test T (fun i hi g => ?_) fun i hi g => ?_)
    · obtain ⟨j', rfl⟩ := h₁ g
      refine (((f E β π δ (tolled φ) n z j' t (by omega) hT hf hz).after (c' := .pair (.comp .snd .fst) .snd) rfl).out.leaves
        (leaves_snd _ (B.2 j'))).mono ?_
      rintro y w g ⟨⟨⟨q₁, q₂⟩, q₃⟩, _, q₄, q₅, q₆⟩
      refine ⟨reply_le (x := .fall j') (f := 0) (by omega) q₁, _, ⟨n, by omega, q₂, q₄, q₅.le.trans (by omega), rfl⟩, ?_⟩
      have : showFee π + 64 ≤ stepPrice.at π φ := by simp only [showFee, Price.at]; omega
      change _ + owed _ _ _ _ _ z j' ≤ _ at q₆
      simp only [callPort, saved] at q₃ q₆ ⊢
      omega
    · obtain ⟨y, ey, hy⟩ := h₂ g
      have s := fun r wr => s E β π n z.1 x r wr t.fst (by omega) hx ht hz.1
      have P₁ := exUse2 (v := pair (code x) t) (evAfter (p E β π x y ey hx ht) (c' := .fst) rfl) (r' := same t) (y := ()) (c' := .snd) ⟨_, _, rfl, rfl, le_rfl⟩
        fun _ _ q q' => q' ▸ m E β π δ (tolled φ) n y z _ t (by omega) q hy hf hz
      generalize x.shown (Stored.begun z.1) = show' at s ⊢
      generalize x.act = act at *
      subst ey
      refine Sim.next (ex_leaves P₁ (B.1 y)) ?_
      rintro r w i' g' ⟨⟨q₁, q₂⟩, q₃, q₅, q₆⟩ q₇
      obtain ⟨w', i'', e', q₈, q₉⟩ := (evAfter (s r.1 w.fst q₁) (v := pair (pair (code x) t) w)
        (c' := three (.comp .fst .fst) (.comp .fst .snd) (.comp .fst (.comp .snd .fst))) rfl).out
      rw [run, e']
      refine .ret ⟨reply_le (by omega) q₈, _, ⟨n + 4, by omega, q₂, q₃, q₅.trans (by omega), rfl⟩, ?_⟩
      have := price_le φ l.large.2.1 (InFour y)
      simp only [callPort, saved, Nat.size_zero] at q₆ q₇ q₉ ⊢
      split_ifs at this q₆ q₇ <;> omega
  · rintro j hj o w z t c ho ⟨n, hn, hz, -, -, rfl⟩
    refine sim_low (((e E β π δ (tolled φ) n z.1 o w t.fst (by omega) ho hz.1).after (v := pair w t) (c' := .pair .fst (.comp .fst .snd)) rfl).out.mono
      fun y w g q => ⟨q.1, ?_⟩)
    have := q.2
    simp only [tolled, Price.at] at *
    omega
end MoulinHelped.Adaptive.Code
