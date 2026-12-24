import Common.Channels.Quantum.Proof.PassCounts
import Common.Channels.Quantum.Proof.Named
/-! # The gains pass through the game over a world -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Common.Hop
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  {Q κ : Type} {R : Q → Type} {m : Meets Γ Q R κ} {o : Q → Bool} {t b : ℕ}
  (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) (ν : (x : O) → PMF (RO x)) (k₀ : κ) (n : ℕ)

theorem privO_free (p : Prog O RO β) : (privO p : Prog (Q ⊕ O) (Two R RO) β).Calls (onBelow o) 0 :=
  Prog.Calls.via (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
/-- A step under the cap runs the game's answer and counts, and a step past the cap is refused. -/
theorem chanHost_step (i j y) (u : Outer P × WSt Γ κ × ℕ) : chanHost m M C n (.step i j y) u = if u.2.2 < n then
    (fun r => (r.1.1, r.1.2, r.2, u.2.2 + 1)) <$> (outer (· ∈ C) M (.step i j y) u.1).serve (inner m (· ∈ C)) u.2.1
    else pure (none, u) := by
  simp only [chanHost, outerCap]
  split_ifs
  · rw [serve_map, Functor.map_map]
  · rfl
/-- Any other move runs the game's answer. -/
theorem chanHost_other (x : Move (Real P Γ)) (st : ∀ i j y, x ≠ .step i j y) (u : Outer P × WSt Γ κ × ℕ) : chanHost m M C n x u =
    (fun r => (r.1.1, r.1.2, r.2, u.2.2)) <$> (outer (· ∈ C) M x u.1).serve (inner m (· ∈ C)) u.2.1 := by
  cases x
  case step => exact absurd rfl (st _ _ _)
  all_goals simp only [chanHost, outerCap]; rw [serve_map, Functor.map_map]
/-- A move costs the world's price for each unit of its weight, and a step past the cap costs nothing. -/
theorem chanHost_calls (h : m.Costs o t) (acts : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b) (x u) :
    (chanHost m M C n x u).Calls (onBelow o) (t * moveCost (ρ.N + 1 * b) 1 x) := by
  have go (x) : ((outer (· ∈ C) M x u.1).serve (inner m (· ∈ C)) u.2.1).Calls (onBelow o) (t * moveCost (ρ.N + 1 * b) 1 x) :=
    calls_serve_spent (inner_calls h _) (outer_spent (c := weight) (fun _ => rfl) (fun _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun _ y => by cases y <;> simp [weight, isG]) acts _ M x u.1) _
  by_cases st : ∃ i j y, x = .step i j y
  · obtain ⟨i, j, y, rfl⟩ := st
    rw [chanHost_step]
    split_ifs
    exacts [(go _).map, trivial]
  · rw [chanHost_other M C n x fun i j y e => st ⟨i, j, y, e⟩]
    exact (go _).map
theorem spends_leaves {c : Q → Bool} {p : Prog Q R β} {T : β → Prop} {U : β → ℕ → Prop} {k l : ℕ} (hp : p.Calls c k)
    (hl : Leaves T p) (le : k ≤ l) (hU : ∀ a j, T a → l - k ≤ j → U a j) : Law.Spends c p l U := by
  induction p generalizing k l with
  | ret a => exact hU a l hl (Nat.sub_le ..)
  | draw d f ih => exact fun x _ => ih x (hp x) (hl x) le hU
  | ask x f ih => exact ⟨hp.1.trans le, fun r => ih r (hp.2 r) (hl r) (Nat.sub_le_sub_right le _) fun a j ta hj =>
      hU a j ta (by have := hp.1; omega)⟩
/-- The game's own calls of the box: `b + N` for each step that is left under the cap. -/
theorem chan_mine (h : m.Costs o 1) (acts : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b)
    (p : Prog (Move (Real P Γ)) Move.Reply α) (u l) (hl : (n - u.2.2) * (b + ρ.N) ≤ l) :
    (chanLayer m M C win ν k₀ n).Mine quantumMove (onBelow o) p u l := by
  induction p generalizing u l with
  | ret a => exact Law.calls_mono (privO_free _).map.law (Nat.zero_le _)
  | draw d f ih => exact fun x _ => ih x u l hl
  | ask x f ih =>
    rw [Layer.Mine]
    split_ifs with hx
    · exact fun r => ih r u l hl
    have cost := chanHost_calls M C n h acts x u
    by_cases st : x matches .step ..
    · obtain ⟨i, j, y, rfl⟩ : ∃ i j y, x = .step i j y := by cases x <;> simp_all
      by_cases c : u.2.2 < n
      · have e : (n - u.2.2) * (b + ρ.N) = (n - (u.2.2 + 1)) * (b + ρ.N) + (b + ρ.N) := by
          rw [← Nat.succ_mul]; congr 1; omega
        simp only [moveCost] at cost
        refine spends_leaves (T := fun r => r.2.2.2 = u.2.2 + 1) cost ?_ (by omega) fun r j hr hj => ih _ _ _ (by rw [hr]; omega)
        have e' : (chanLayer m M C win ν k₀ n).host (.step i j y) u = _ := (chanHost_step (m := m) M C n i j y u).trans (if_pos c)
        rw [e']
        exact leaves_map _ fun _ => rfl
      · have e : (chanLayer m M C win ν k₀ n).host (.step i j y) u = pure (none, u) :=
          (chanHost_step (m := m) M C n i j y u).trans (if_neg c)
        rw [e]
        exact ih _ u l hl
    · have z : moveCost (ρ.N + 1 * b) 1 x = 0 := by
        rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> first | rfl | exact absurd rfl hx | exact absurd rfl st
      rw [z] at cost
      refine spends_leaves (T := fun r => r.2.2.2 = u.2.2) cost ?_ (Nat.zero_le _) fun r j hr hj => ih _ _ _ (by rw [hr]; omega)
      have e : (chanLayer m M C win ν k₀ n).host x u = _ :=
        chanHost_other (m := m) M C n x (fun i j y e => by subst e; exact st rfl) u
      rw [e]
      exact leaves_map _ fun _ => rfl
theorem chan_own (h : m.Costs o 1) (acts : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b) (A : Adversary (Real P Γ) α) :
    (chanLayer m M C win ν k₀ n).Own quantumMove (onBelow o) A (gameCalls ρ n b) := fun _ =>
  spends_leaves (T := fun y => y.2.2.2 = 0) (privO_free _).map (leaves_map _ fun _ => rfl) (Nat.zero_le _) fun y j hy hj =>
    chan_mine M C win ν k₀ n h acts _ _ _ (by rw [hy]; exact hj)
/-- The world reads `G` by a value or by one marked call. -/
def Meets.Once (m : Meets Γ Q R κ) (o : Q → Bool) : Prop :=
  ∀ k x, (∃ y, m.get k x = .ret y) ∨ ∃ (q : Q) (f : R q → Γ.Com), o q ∧ m.get k x = .ask q fun r => .ret (f r)
/-- A quantum move is one private call, one call of the box, or a value. -/
theorem chan_profile (get : m.Once o) :
    (chanLayer m M C win ν k₀ n).Profile quantumMove o (max · 1) := fun x u hx => by
  revert x
  refine quantumMove_cases (fun y => ⟨.ask (.inr y) .ret, rfl, fun _ => ⟨le_max_right .., fun _ => trivial⟩⟩) fun c a j r => ?_
  have e : (chanLayer m M C win ν k₀ n).host (.ideal c (.inr (.G a j r))) u = _ :=
    chanHost_other (m := m) M C n _ (fun _ _ _ e => by cases e) u
  rw [e]
  simp only [outer]
  split_ifs with hc
  · simp only [Prog.serve, inner, coreW, if_pos hc, WSt.run, wserve]
    rcases get u.2.1.k (a, j, r) with ⟨y, e⟩ | ⟨q, f, hq, e⟩ <;> rw [e]
    · exact ⟨.ret (some y), rfl, fun _ => trivial⟩
    · exact ⟨.ask (.inl q) fun r => .ret (some (f r)), rfl, fun _ => ⟨hq, le_max_left .., fun _ => trivial⟩⟩
  · exact ⟨.ret none, rfl, fun _ => trivial⟩
theorem chan_nonempty : Nonempty (chanLayer m M C win ν k₀ n).σ := by
  have go {γ : Type} (p : Prog O RO γ) : Nonempty γ := by
    induction p with
    | ret a => exact ⟨a⟩
    | draw d f ih => exact ih d.support_nonempty.some
    | ask x f ih => exact ih (ν x).support_nonempty.some
  obtain ⟨r⟩ := go P.setup
  exact ⟨⟨⟨r.1, []⟩, r.2.1, r.2.2⟩, .init k₀, 0⟩
theorem chan_bounds (h : m.Costs o 1) (get : m.Once o)
    (acts : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b) {A : Adversary (Real P Γ) α} {v : Gains}
    (hv : v.Bounds quantumMove A) : (v.under (max · 1) (gameCalls ρ n b)).Bounds o ((chanLayer m M C win ν k₀ n).run A) :=
  (passes _ _ _ _ _ _ _ _ _ _ _ _ (chan_profile M C win ν k₀ n get)).1 (chan_nonempty ..) A v _ (chan_own M C win ν k₀ n h acts A) hv
/-- A kind of call that the world never makes is never made. -/
theorem chan_never (h : m.Costs o 0) (acts : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b) (A : Adversary (Real P Γ) α) :
    ((chanLayer m M C win ν k₀ n).run A ()).Calls o 0 := by
  refine .map (Prog.Calls.serve (o := onBelow o) (k := 1) (m := 0) (fun y T => ?_) ?_ _)
  · rcases y with y | z
    · exact (Prog.Calls.call y).map.mono (one_mul _).ge
    · simp only [keeps]
      split
      exacts [trivial, fun _ => trivial]
  · refine (privO_free _).map.bind_le (b := 0) (fun y => ?_) le_rfl
    exact (Prog.Calls.serve (k := 0) (fun x u => (chanHost_calls M C n h acts x u).mono (by simp)) (.none _ 0) _).bind_le
      (fun _ => (privO_free _).map) le_rfl
/-- The pair of a context and party is kept or drawn, with no call of the box. -/
theorem pair_free (k : FSt Γ) (h : ρ.Cx × τ.Id) : (k.pair h).Calls (fun _ => true) 0 := by
  simp only [FSt.pair]
  split
  exacts [trivial, fun _ => trivial]
theorem meetsF_costs : (meetsF (Γ := Γ)).Costs (fun _ => true) 1 := by
  refine ⟨fun k x => ?_, fun _ _ k => (pair_free k _).map.mono zero_le_one, fun _ _ _ k => ?_⟩
  · simp only [meetsF]
    split
    · split_ifs
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
    · exact ⟨le_rfl, fun _ => trivial⟩
  · refine (pair_free k _).bind_le (b := 0) (fun r => ?_) zero_le_one
    split
    exacts [trivial, fun _ => trivial]
theorem meetsF_once : (meetsF (Γ := Γ)).Once fun _ => true := fun k x => by
  simp only [meetsF]
  split
  · split_ifs
    exacts [.inl ⟨_, rfl⟩, .inr ⟨x, id, trivial, rfl⟩]
  · exact .inr ⟨x, id, trivial, rfl⟩
theorem passing_holds : Passing τ O α RO ρ := fun P Γ M C win ν A u n b hv acts => by
  refine ⟨chan_bounds M C win ν _ n ?_ ?_ acts hv, chan_bounds M C win ν _ n meetsF_costs meetsF_once acts hv,
    (chan_never M C win ν _ n ?_ acts _).law⟩
  · exact ⟨fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => ⟨zero_le_one, fun _ => trivial⟩,
      fun _ _ _ _ => ⟨zero_le_one, fun _ => trivial⟩⟩
  · exact fun _ x => .inr ⟨.ask x, id, rfl, rfl⟩
  · exact ⟨fun _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩
end Common.Channels.Quantum
