import RobustTools.Witness.CommitsBase
/-! Commit and reveal at work: an honest tally passes, and four controls. -/
noncomputable section
namespace RobustTools.Witness
open Finset Function Classical Common Committing Proof.Commit Commit
open scoped ENNReal

namespace Commit
/-- Salts of 256 bits. -/
abbrev salted := toy (Fin 256 → Bool)
variable {Salt : Type} [Fintype Salt] [Nonempty Salt]
/-- Some salt. -/
def any : Salt := Classical.arbitrary _
/-- A root that no call has given. -/
def junk : (toy Salt).Dg := fun _ => false
/-- The state with the seats of the two honest holders. -/
def seats (x₀ x₁ : Option (toy Salt).Seat) (t : Prop) : (toy Salt).State := ⟨fun _ => ![x₀, x₁, none], fun _ => t, fun _ => False⟩
/-- A seat after its commit. -/
abbrev sat (a : (toy Salt).Frame) (m : (toy Salt).Entry) (σ : Salt) : (toy Salt).Seat := ⟨a, m, σ, none, False, False, False⟩
variable {x₀ x₁ : Option (toy Salt).Seat} {t : Prop} {x : (toy Salt).Seat} {h : (toy Salt).Hash → (toy Salt).Dg} {α : Type}

theorem put_zero : (seats x₀ x₁ t).put () 0 x = seats (some x) x₁ t :=
  congrArg (State.mk · _ _) (funext₂ fun _ l => by fin_cases l <;> simp [seats])
theorem put_one : (seats x₀ x₁ t).put () 1 x = seats x₀ (some x) t :=
  congrArg (State.mk · _ _) (funext₂ fun _ l => by fin_cases l <;> simp [seats])
theorem others_zero {a : (toy Salt).Frame} (e : a.P = univ) : (seats x₀ x₁ t).Others () a.P 0 ↔ x₁ ≠ none := by
  simp [State.Others, e, seats, Fin.forall_fin_succ]
theorem others_one {a : (toy Salt).Frame} (e : a.P = univ) : (seats x₀ x₁ t).Others () a.P 1 ↔ x₀ ≠ none := by
  simp [State.Others, e, seats, Fin.forall_fin_succ]

theorem sealed_eq (j a y d) : sealed (seats x₀ x₁ t) () j a y d = (seats x₀ x₁ ((seats x₀ x₁ t).Others () a.P j ∧ y.Tight a.rings)).put () j
    (sat a (y.entry a.rings ((seats x₀ x₁ t).Others () a.P j) ((seats x₀ x₁ t).total () a.P j) d.1) d.2) :=
  by simp only [Proof.Commit.sealed, seats, show ∀ (i : DecidableEq Unit) (f : Unit → Prop) p, @update _ _ i f () p = fun _ => p from
    fun _ _ _ => funext fun _ => update_self ..]
/-- A host that commits as the steps do. -/
def Commits (host : Host (toy Salt)) : Prop := ∀ κ j a y s, host (.commit κ j a y) s = steps False (.commit κ j a y) s
/-- Both honest senders commit with the goal `y`. -/
theorem always_both {host : Host (toy Salt)} (e : Commits host) {y : (toy Salt).Goal} (ok : y.Ok)
    {k : Option (toy Salt).Dg → Option (toy Salt).Dg → Caller (toy Salt) α} {P}
    (next : ∀ m₀ σ₀ m₁ σ₁, (∃ u, m₁ = y.entry univ True m₀ u) →
      Always h ((k (some (h (.commit () 0 m₀ σ₀))) (some (h (.commit () 1 m₁ σ₁)))).serve host
        (seats (some (sat whole m₀ σ₀)) (some (sat whole m₁ σ₁)) (y.Tight univ))) P) :
    Always h ((act (.commit () 0 whole y) >>= fun h₀ => act (.commit () 1 whole y) >>= k h₀).serve host (.start _)) P := by
  have s₀ : State.start (toy Salt) = seats none none False := congrArg (State.mk · _ _) (funext₂ fun _ l => by fin_cases l <;> rfl)
  have e₀ (m u : (toy Salt).Entry) : y.entry univ False m u = u := funext fun _ => by simp [Goal.entry]
  have t₁ (x : (toy Salt).Seat) : (seats (some x) none False).total () univ 1 = x.m := by
    rw [State.total, sum_eq_single_of_mem 0 (by simp) fun l hl ne => by fin_cases l <;> simp at hl ne]; simp [seats]
  rw [s₀]
  refine always_act (e .. ▸ always_commit (by simp [State.Open, State.Split, seats, ok, Fin.forall_fin_succ]) fun d₀ => ?_)
  simp only [sealed_eq, point, put_zero, others_zero (a := whole) rfl, ne_eq, not_true, e₀, false_and]
  refine always_act (e .. ▸ always_commit (by simp [State.Open, State.Split, seats, ok, Fin.forall_fin_succ]) fun d₁ => ?_)
  simp only [sealed_eq, point, put_one, others_one (a := whole) rfl, ne_eq, reduceCtorEq, not_false_eq_true, true_and, t₁]
  exact next _ _ _ _ ⟨_, rfl⟩

/-- The corrupt holder hashes its entry `m`, and the caller forms the root with the commitments `h₀` and `h₁`. -/
def rooted (h₀ h₁ : Option (toy Salt).Dg) (m : (toy Salt).Entry) (k : (toy Salt).Dg → Caller (toy Salt) α) : Caller (toy Salt) α :=
  act (.hash (.commit () 2 m any)) >>= fun h₂ => act (.hash (.root () ![h₀, h₁, some h₂])) >>= k
theorem gives {a : (toy Salt).Frame} (e : a.P = univ) (E : Fin 3 → (toy Salt).Entry × Salt) (z : ∀ c ∈ a.rings, (E 0).1 c + (E 1).1 c + (E 2).1 c = 0) :
    Gives h () a (h (.root () ![some (h (.commit () 0 (E 0).1 (E 0).2)), some (h (.commit () 1 (E 1).1 (E 1).2)),
      some (h (.commit () 2 (E 2).1 (E 2).2))])) E :=
  ⟨congrArg (fun hs => h (.root () hs)) (funext fun l => by fin_cases l <;> simp [e]), by simpa only [e, Fin.sum_univ_three] using z⟩
theorem fixing_ok : (fixing (Salt := Salt)).Ok := by simp [Goal.Ok]
theorem loose_ok : (loose (Salt := Salt)).Ok := by simp [Goal.Ok]
theorem fixing_entry (m u : (toy Salt).Entry) : fixing.entry univ True m u = -m := funext fun _ => by simp [Goal.entry, pick_bot]

/-- Both honest senders commit with a fixed sum, all reveal under one root, and both test the true list. -/
def honest : Caller (toy Salt) Prop :=
  act (.commit () 0 whole fixing) >>= fun h₀ => act (.commit () 1 whole fixing) >>= fun h₁ => rooted h₀ h₁ 0 fun ρ =>
  act (.root () 0 ρ) >>= fun r₀ => act (.root () 1 ρ) >>= fun r₁ =>
  let E := ![r₀.getD (0, any), r₁.getD (0, any), (0, any)]
  act (.list () 0 E) >>= fun p₀ => act (.list () 1 E) >>= fun p₁ => pure (p₀ = some True ∧ p₁ = some True)

theorem honest_always (b : Prop) (h) : Always h ((honest (Salt := Salt)).serve (steps b) (.start _)) fun r => ind r.1 = 1 := by
  refine always_both (host := steps b) (fun _ _ _ _ _ => rfl) fixing_ok fun m₀ σ₀ m₁ σ₁ ⟨u, e₁⟩ => ?_
  obtain rfl : m₁ = -m₀ := e₁.trans (fixing_entry ..)
  refine always_act (always_hash (always_act (always_hash (always_act (always_pure ?_)))))
  rw [reveal_yes rfl (by simp), put_zero]
  refine always_act (always_pure ?_)
  rw [reveal_yes rfl (by simp), put_one]
  refine always_list b rfl rfl rfl ⟨id, id⟩ ?_
  rw [put_zero]
  refine always_list b rfl rfl rfl ⟨id, id⟩ (always_pure (ind_pos ?_))
  have g := gives (h := h) (a := whole) rfl ![(m₀, σ₀), (-m₀, σ₁), (0, any)] (by simp)
  have own {i : DecidableEq (Fin 3)} (j : Fin 3) {ρ} {E : Fin 3 → (toy Salt).Entry × Salt} (g : Gives h () whole ρ E) :
      Gives h () whole ρ (@update _ _ i E j (E j)) := by
    rwa [update_eq_self]
  refine ⟨congrArg some (eq_true ⟨own 0 g, fun _ => ?_⟩), congrArg some (eq_true ⟨own 1 g, fun _ => ?_⟩)⟩ <;>
    simp [State.May, State.Others, seats, Goal.Tight, Fin.forall_fin_succ]

/-- Only the first honest sender reveals. The caller puts minus its entry in the place of the second one, with the salt `any`. -/
def early : Caller (toy Salt) Prop :=
  act (.commit () 0 whole fixing) >>= fun h₀ => act (.commit () 1 whole fixing) >>= fun h₁ => rooted h₀ h₁ 0 fun ρ =>
  act (.root () 0 ρ) >>= fun r₀ => act (.list () 0 ![(0, any), (-(r₀.getD (0, any)).1, any), (0, any)]) >>= fun p => pure (p = some True)

theorem early_always (b : Prop) (h) : Always h ((early (Salt := Unit)).serve (steps b) (.start _)) fun r => ind r.1 = ind (¬ b) := by
  refine always_both (host := steps b) (fun _ _ _ _ _ => rfl) fixing_ok fun m₀ σ₀ m₁ σ₁ ⟨u, e₁⟩ => ?_
  obtain rfl : m₁ = -m₀ := e₁.trans (fixing_entry ..)
  refine always_act (always_hash (always_act (always_hash (always_act (always_pure ?_)))))
  rw [reveal_yes rfl (by simp), put_zero]
  refine always_list b rfl rfl rfl ⟨id, id⟩ (always_pure (ind_congr ?_))
  have g := gives (h := h) (a := whole) rfl ![(m₀, σ₀), (-m₀, any), (0, any)] (by simp)
  have e (i : DecidableEq (Fin 3)) : @update _ _ i ![(0, any), (-m₀, any), (0, any)] 0 (m₀, σ₀) = ![(m₀, σ₀), (-m₀, any), ((0 : (toy Unit).Entry), (any : Unit))] := by
    obtain rfl : i = instDecidableEqFin 3 := Subsingleton.elim _ _
    exact funext fun l => by fin_cases l <;> simp
  simp only [Option.getD_some, e, Option.some.injEq, eq_iff_iff, iff_true]
  refine (and_iff_right ?_).trans ?_
  · exact g
  · simp [State.May, seats, Fin.forall_fin_succ]

/-- A control: the list is tested for its sum alone, as if there were no commitments. -/
def unbound (strict : Prop) : Host (toy Salt)
  | .list κ j E, s => pure (match s.seat κ j with
    | some x => (some ((∀ c ∈ x.frame.rings, ∑ l ∈ x.frame.P, (update E j (x.m, x.salt) l).1 c = 0) ∧ (strict → s.May κ x)), s)
    | none => (none, s))
  | x, s => steps strict x s
/-- A control: a party takes a further root after its reveal. -/
def twice (strict : Prop) : Host (toy Salt)
  | .root κ j ρ, s => pure (match s.seat κ j with
    | some x => (some (x.m, x.salt), s.put κ j { x with root := some ρ, full := s.Others κ x.frame.P j })
    | none => (none, s))
  | x, s => steps strict x s
/-- The honest sum is uniform. Both reveal, and then the corrupt holder picks its entry, forms a root and gives it with the list. -/
def last : Caller (toy Salt) Prop :=
  act (.commit () 0 whole loose) >>= fun h₀ => act (.commit () 1 whole loose) >>= fun h₁ =>
  act (.root () 0 junk) >>= fun r₀ => act (.root () 1 junk) >>= fun r₁ =>
  let m := -((r₀.getD (0, any)).1 + (r₁.getD (0, any)).1)
  rooted h₀ h₁ m fun ρ => act (.root () 0 ρ) >>= fun _ =>
  act (.list () 0 ![(0, any), r₁.getD (0, any), (m, any)]) >>= fun p => pure (p = some True)

theorem unbound_always (b : Prop) (h) : Always h ((last (Salt := Salt)).serve (unbound b) (.start _)) fun r => ind r.1 = ind (¬ b) := by
  refine always_both (host := unbound b) (fun _ _ _ _ _ => rfl) loose_ok fun m₀ σ₀ m₁ σ₁ ⟨u, e₁⟩ => ?_
  refine always_act (always_pure ?_)
  rw [reveal_yes rfl (by simp), put_zero]
  refine always_act (always_pure ?_)
  rw [reveal_yes rfl (by simp), put_one]
  refine always_act (always_hash (always_act (always_hash (always_act (always_pure ?_)))))
  rw [reveal_no (by simp [seats])]
  refine always_act (always_pure (always_pure (ind_congr ?_)))
  simp [seats, State.May, Goal.Tight, Fin.sum_univ_three]

theorem twice_root {b ρ j} {s : (toy Salt).State} (hx : s.seat () j = some x) : twice b (.root () j ρ) s =
    pure (some (x.m, x.salt), s.put () j { x with root := some ρ, full := s.Others () x.frame.P j }) := by simp only [twice, hx]
theorem twice_always (b : Prop) (h) : Always h ((last (Salt := Salt)).serve (twice b) (.start _)) fun r => ind r.1 = ind (¬ b) := by
  refine always_both (host := twice b) (fun _ _ _ _ _ => rfl) loose_ok fun m₀ σ₀ m₁ σ₁ _ => always_act ?_
  rw [twice_root rfl, put_zero]
  refine always_pure (always_act ?_)
  rw [twice_root rfl, put_one]
  refine always_pure (always_act (always_hash (always_act (always_hash (always_act ?_)))))
  rw [twice_root rfl, put_zero]
  refine always_pure ?_
  refine always_list b rfl rfl rfl ⟨id, id⟩ (always_pure (ind_congr ?_))
  have g := gives (h := h) (a := whole) rfl ![(m₀, σ₀), (m₁, σ₁), (-(m₀ + m₁), any)] (by simp)
  have e (i : DecidableEq (Fin 3)) : @update _ _ i ![(0, any), (m₁, σ₁), (-(m₀ + m₁), any)] 0 (m₀, σ₀) = ![(m₀, σ₀), (m₁, σ₁), (-(m₀ + m₁), (any : Salt))] := by
    obtain rfl : i = instDecidableEqFin 3 := Subsingleton.elim _ _
    exact funext fun l => by fin_cases l <;> simp
  simp only [Option.getD_some, e, Option.some.injEq, eq_iff_iff, iff_true]
  refine (and_iff_right ?_).trans ?_
  · exact g
  · simp [State.May, seats, Goal.Tight]

/-- A control: a commit makes none of its tests, so it needs no ring in use. -/
def ringless (strict : Prop) : Host (toy Salt)
  | .commit κ j a y, s => s.draw κ j a y
  | x, s => steps strict x s
/-- All three holders send, in no ring. -/
abbrev bare : (toy Salt).Frame := ⟨univ, ∅, ()⟩
/-- Only the first honest sender commits, and the caller makes the commitment of the second one itself. -/
def alone : Caller (toy Salt) Prop :=
  act (.commit () 0 bare loose) >>= fun h₀ => act (.hash (.commit () 1 0 any)) >>= fun h₁ => rooted h₀ (some h₁) 0 fun ρ =>
  act (.root () 0 ρ) >>= fun _ => act (.list () 0 fun _ => (0, any)) >>= fun p => pure (p = some True)

theorem ringless_always (b : Prop) (h) : Always h ((alone (Salt := Salt)).serve (ringless b) (.start _)) fun r => ind r.1 = ind (¬ b) := by
  rw [show State.start (toy Salt) = seats none none False from congrArg (State.mk · _ _) (funext₂ fun _ l => by fin_cases l <;> rfl)]
  refine always_act (always_draw fun d => ?_)
  rw [sealed_eq, put_zero, point]
  generalize Goal.entry _ _ _ _ _ = m
  refine always_act (always_hash (always_act (always_hash (always_act (always_hash (always_act (always_pure ?_)))))))
  rw [reveal_yes rfl (by simp), put_zero]
  refine always_list b rfl rfl rfl ⟨id, id⟩ (always_pure (ind_congr ?_))
  have g := gives (h := h) (a := bare) rfl ![(m, d.2), (0, any), (0, any)] (by simp)
  have e (i : DecidableEq (Fin 3)) : @update _ _ i (fun _ => (0, any)) 0 (m, d.2) = ![(m, d.2), (0, any), ((0 : (toy Salt).Entry), (any : Salt))] := by
    obtain rfl : i = instDecidableEqFin 3 := Subsingleton.elim _ _
    exact funext fun l => by fin_cases l <;> simp
  simp only [e, Option.some.injEq, eq_iff_iff, iff_true]
  refine (and_iff_right ?_).trans ?_
  · exact g
  · simp [State.May, State.Others, seats, Fin.forall_fin_succ]

theorem card_bits (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
/-- The claim of `Commits` on passes, for other steps. -/
def Holds (host : Prop → Host salted) : Prop := ∀ (A : Caller salted Prop) (n : Counts), n.Bound A →
  chance (host False) A ≤ chance (host True) A + salted.bound n
theorem fails {host : Prop → Host salted} {A : Caller salted Prop} (hA : (⟨2, 1, 2, 3, 1⟩ : Counts).Bound A)
    (e : ∀ b h, Always h (A.serve (host b) (.start _)) fun r => ind r.1 = ind (¬ b)) : ¬ Holds host := fun k => by
  have := k A _ hA
  rw [mean_of_always (e False), mean_of_always (e True)] at this
  simp only [not_false_eq_true, ind_true, not_true_eq_false, ind_false, zero_add] at this
  refine absurd (small 3 5 18 (by omega) (by omega) (by omega)) (not_lt.2 (this.trans (le_of_eq ?_)))
  rw [bound, show salted.tries ⟨2, 1, 2, 3, 1⟩ = 5 by simp [tries], show salted.all ⟨2, 1, 2, 3, 1⟩ = 18 by simp [Committing.all, tries],
    card_bits, card_bits]
end Commit

/-- **An honest tally passes.** With two honest senders and a corrupt one, sums of 256 bits and salts of 256 bits, both honest senders
pass with chance one, in the steps and in the steps where a party that may not pass fails. -/
theorem tallyPasses (strict : Prop) : chance (steps strict) (honest (Salt := Fin 256 → Bool)) = 1 := mean_of_always (honest_always strict)

/-- The steps themselves meet the claim on passes. -/
theorem stepsHold : Holds steps := fun A n hA => Proof.commits _ salted _ A n hA ind ind_le_one

/-- **Control: the commitment.** If a list is tested for its sum alone, a cheater that picks its entry last passes on a uniform sum. -/
theorem unboundFails : ¬ Holds unbound := fails (by simp [Counts.Bound, last, rooted, act, call, Prog.bind_eq, Prog.bind, Prog.Calls, Prog.pure_eq])
  unbound_always

/-- **Control: one root.** If a party takes a second root after its reveal, a cheater passes on a uniform sum. -/
theorem twiceFails : ¬ Holds twice := fails (by simp [Counts.Bound, last, rooted, act, call, Prog.bind_eq, Prog.bind, Prog.Calls, Prog.pure_eq])
  twice_always

/-- **Control: the tests of a commit.** Without them the bound fails. In the proof a party passes with no ring in use, though another
honest sender has not committed. -/
theorem ringlessFails : ¬ Holds ringless := fails (by simp [Counts.Bound, alone, rooted, act, call, Prog.bind_eq, Prog.bind, Prog.Calls, Prog.pure_eq])
  ringless_always

/-- **Control: the salt.** With one salt, a party passes with chance one before the other honest sender has revealed, and never in the
strict steps, while the terms for roots and for digests stay under one. So the term for salts cannot be dropped. -/
theorem saltNeeded : let n : Counts := ⟨1, 1, 2, 1, 1⟩
    n.Bound (early (Salt := Unit)) ∧ chance (steps False) (early (Salt := Unit)) = 1 ∧ chance (steps True) (early (Salt := Unit)) = 0 ∧
    (n.roots : ℝ≥0∞) / (toy Unit).least + (toy Unit).all n ^ 2 / Fintype.card (toy Unit).Dg < 1 := by
  refine ⟨by simp [Counts.Bound, early, rooted, act, call, Prog.bind_eq, Prog.bind, Prog.Calls, Prog.pure_eq],
    (mean_of_always (early_always False)).trans (by simp), (mean_of_always (early_always True)).trans (by simp), ?_⟩
  rw [show (toy Unit).all ⟨1, 1, 2, 1, 1⟩ = 15 by simp [Committing.all, tries], card_bits]
  exact lt_of_le_of_lt (add_le_add_left le_self_add _) (small 1 0 15 (by omega) (by omega) (by omega))

end RobustTools.Witness
