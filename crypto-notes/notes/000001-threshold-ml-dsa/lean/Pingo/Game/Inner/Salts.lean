import Pingo.Game.Inner.Secrets.Salted
import Pingo.Game.Inner.Secrets.Lift
import Pingo.Game.Inner.Ledger.Legal

/-! # Pingo: salts are drawn at Prove

A salt is read by a guess and by the one proof of its attempt. Until that proof it is uniform beside the run. -/
noncomputable section
namespace Pingo.Game.Secrets
open Classical Finset Function
open Common Coin Relation Ledger
open scoped ENNReal
variable {Γ : Family}

def saltStep (l : Ledger Γ) (o : Att Γ → Option Salt) : (Σ x : Inner Γ, x.Ans) → Att Γ → Option Salt
  | ⟨.leaf pid b k j, _⟩ => update o (pid, b, k, j) none
  | ⟨.prove ct k j, a⟩ => a.elim o fun a => (l.place ct).elim o fun y => update o (y.1, y.2.1, k, j) (some a.1)
  | _ => o
/-- The salts that proofs have shown. -/
def shownSalt : Ledger Γ → Att Γ → Option Salt
  | [] => fun _ => none
  | e :: l => saltStep l (shownSalt l) e
def _root_.Pingo.Game.St.salted (v : Att Γ → Salt) (s : St Γ) : St Γ := { s with toTruth := Secrets.salted v s.toTruth }
def saltPut (l : Ledger Γ) (v : Att Γ → Salt) (s : St Γ) : St Γ := s.salted (fill (shownSalt l) v)

variable {C : Finset (Party Γ)} {l : Ledger Γ}
theorem shown_proved (h : Legal C l) {pid b k j u} (e : shownSalt l (pid, b, k, j) = some u) :
    ∃ ct L y, l.place ct = some (pid, b, L) ∧ l.proved ct j = some (k, y) := by
  induction h with
  | nil => cases e
  | @cons l x T p a hl al ih =>
    have old : shownSalt l (pid, b, k, j) = some u → ∃ ct L y, Ledger.place (⟨x, a⟩ :: l) ct = some (pid, b, L) ∧
        Ledger.proved (⟨x, a⟩ :: l) ct j = some (k, y) := fun e =>
      let ⟨ct, L, y, c, d⟩ := ih e; ⟨ct, L, y, al.place c, al.proved d⟩
    cases x
    case leaf p' b' k' j' =>
      by_cases q : (pid, b, k, j) = (p', b', k', j')
      · cases q; cases (update_self ..).symm.trans e
      · exact old ((update_of_ne q ..).symm.trans e)
    case prove ct k' j' =>
      obtain ⟨-, -, y, c, -⟩ := id al
      cases a with
      | none => exact old e
      | some a =>
        simp only [shownSalt, saltStep, Option.elim_some, Option.mem_def.1 c] at e
        by_cases q : (pid, b, k, j) = (y.1, y.2.1, k', j')
        · cases q; exact ⟨ct, y.2.2, a, al.place c, by rw [proved_hit, if_pos rfl]⟩
        · exact old ((update_of_ne q ..).symm.trans e)
    all_goals exact old e
/-- A signer binds one content to a block. -/
theorem bind_once (h : Legal C l) {ct ct' j y} (m : l.Has (.bind ct j)) (m' : l.Has (.bind ct' j)) (e : l.place ct = some y)
    (e' : l.place ct' = some y) : ct = ct' := by
  have key : ∀ {c c'} {l₀ : Ledger Γ} {T p}, l.place c = some y → l.place c' = some y → l₀ <:+ l → Legal C l₀ →
      l₀.Allows C T p (.bind c j) → ⟨.bind c' j, ()⟩ ∉ l₀ := by
    intro c c' l₀ T p e e' s h₀ ⟨z, a, _, n⟩ m
    obtain ⟨l₁, _, _, s₁, -, z', a', -⟩ := h₀.of_mem m
    have a₁ := h₀.place_later ((List.suffix_cons ..).trans s₁) a'
    cases (h.place_later s a).symm.trans e
    cases (h.place_later s a₁).symm.trans e'
    exact n c' a₁ ⟨_, m⟩
  obtain ⟨⟨⟩, m⟩ := m; obtain ⟨⟨⟩, m'⟩ := m'
  rcases h.two m m' with q | ⟨l₀, T, p, s, h₀, a, n⟩ | ⟨l₀, T, p, s, h₀, a, n⟩
  · cases q; rfl
  · exact (key e e' s h₀ a n).elim
  · exact (key e' e s h₀ a n).elim
theorem shown_prove (h : Legal C l) {T p ct k j pid b L} (al : l.Allows C T p (.prove ct k j)) (e : l.place ct = some (pid, b, L)) :
    shownSalt l (pid, b, k, j) = none := by
  rcases q : shownSalt l (pid, b, k, j) with _ | u
  · rfl
  obtain ⟨ct', L', y, c, d⟩ := shown_proved h q
  cases (place_layout c).symm.trans (place_layout (y := (pid, b, L)) e)
  obtain ⟨l₀, _, _, s, -, -, n, -⟩ := h.of_mem (proved_mem d)
  cases bind_once h al.2.1 (n.mono ((List.suffix_cons ..).trans s)) e c
  exact (al.1 k ⟨_, proved_mem d⟩).elim

variable (C) (key : KeyOnly.Public) (part : Parts Γ) (l)
theorem stage_one (x : Inner Γ) (s : St Γ) : stage C key part 1 l x s = base C key part l x s := by cases x <;> rfl
theorem stage_two {x : Inner Γ} (hx : Saltless x ∨ ∃ p b k j, x = .leaf p b k j) (s : St Γ) :
    stage C key part 2 l x s = base C key part l x s := by
  cases x <;> first | rfl | simp [Saltless] at hx
theorem base_salted {x : Inner Γ} (hx : Saltless x) (v : Att Γ → Salt) (s : St Γ) :
    base C key part l x (s.salted v) = (fun r => (r.1, r.2.salted v)) <$> base C key part l x s := by
  unfold base; rw [Functor.map_map]
  exact (congrArg _ (truth_salted C key part l v x hx { s.toTruth with tapes := (layoutFor l x).elim s.tapes (s.at C) })).trans
    (Functor.map_map _ _ _)
theorem base_prove {ct : Dig} {pid b L} (e : l.place ct = some (pid, b, L)) (k : Serial) (j : Place Γ) (v : Att Γ → Salt) (s : St Γ) :
    base C key part l (.prove ct k j) (s.salted v) =
      (fun r => (r.1.map fun y => (v (pid, b, k, j), y.2), r.2.salted v)) <$> base C key part l (.prove ct k j) s := by
  unfold base; rw [Functor.map_map]
  exact (congrArg _ (truth_prove C key part l v e k j
    { s.toTruth with tapes := (layoutFor l (.prove ct k j)).elim s.tapes (s.at C) })).trans (Functor.map_map _ _ _)
theorem writes_salt : Writes C (saltPut (Γ := Γ)) (Legal C) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, .nil, fun _ _ _ _ a h u => .cons a h u,
    fun T E G => congrArg _ (funext fun H => mean_const _ (G { tapes := T, fair := E, hid := H }))⟩

theorem salts_at (D : Outer Γ (Bytes × Sig)) {g : ℕ} (hD : Law.Calls guesses D g) :
    runAt 1 C key part D ≤ runAt 2 C key part D + g * (2 ^ 256)⁻¹ := by
  refine runAt_le_lazy (writes_salt C) (by decide) (fun l s t x h al F one => ?_) hD
  simp only [stage_one, Nat.reduceAdd]
  by_cases hx : Saltless x
  · have : ∀ a, shownSalt (⟨x, a⟩ :: l) = shownSalt l := fun a => by cases x <;> first | rfl | exact hx.elim
    simp only [this, stage_two C l key part (.inl hx), saltPut, base_salted C l key part hx, mean_lawWith_map]
    rw [mean_comm]; exact le_self_add
  cases x <;> try exact (hx trivial).elim
  case leaf pid b k j =>
    refine le_trans (le_of_eq ?_) le_self_add
    rw [stage_two C l key part (.inr ⟨_, _, _, _, rfl⟩)]
    simp only [base, truth, map_bind, map_pure, mean_lawWith_sample_seq, mean_lawWith_pure]
    rw [mean_comm]
    refine congrArg _ (funext fun a => ?_)
    have := fill_fresh (shownSalt l) (pid, b, k, j) fun w => F (((),
      { s with toTruth := (salted w s.toTruth).put pid b k j { leaf := a.1, salt := w (pid, b, k, j), held := a.2 } }), t)
    simp only [update_self, put_salted] at this
    refine this.trans ((mean_const _ _).symm.trans (congrArg _ (funext fun u => congrArg _ (funext fun v => ?_))))
    rw [← salted_put _ _ pid b k j { leaf := a.1, salt := u, held := a.2 }]; rfl
  case prove ct k j =>
    refine le_trans (le_of_eq ?_) le_self_add
    obtain ⟨-, -, ⟨pid, b, L⟩, e, -⟩ := id al
    have : stage C key part 2 l (.prove ct k j) s = sample (unif Salt) >>= fun salt =>
      (fun r => (r.1.map fun y => (salt, y.2), r.2)) <$> base C key part l (.prove ct k j) s := rfl
    simp only [this, saltPut, base_prove C l key part e, mean_lawWith_map, mean_lawWith_sample_seq]
    rw [mean_comm, mean_comm (unif Salt)]
    refine congrArg _ (funext fun ⟨⟨a, s'⟩, t'⟩ => ?_)
    cases a with
    | none => exact (mean_const _ _).symm
    | some a =>
      simp only [shownSalt, saltStep, Option.map_some, Option.elim_some, Option.mem_def.1 e]
      exact fill_read (shown_prove h al e) fun u w => F ((some (u, a.2), s'.salted w), t')
  case tryLeaf pid b k i salt =>
    have : stage C key part 2 l (.tryLeaf pid b k i salt) s = pure ((), s) := rfl
    simp only [this, base, truth, map_pure, mean_lawWith_pure]
    refine (mean_le_add_bad _ (g' := fun v => F (((), saltPut l v s), t)) (fun _ => one _) (B := fun v => ∃ L ∈ l.layout pid, ∃ j,
      L.S j = i ∧ (∃ a ∈ (saltPut l v s).att pid b k j, a.salt = salt) ∧
        ¬ ∃ ct y, l.place ct = some (pid, b, L) ∧ l.proved ct j = some (k, y)) fun v _ n => ?_).trans (add_le_add le_rfl ?_)
    · simp only [Truth.flag, eq_false n, or_false]; exact le_rfl
    by_cases q : ∃ L ∈ l.layout pid, ∃ j, L.S j = i ∧ ¬ ∃ ct y, l.place ct = some (pid, b, L) ∧ l.proved ct j = some (k, y)
    · obtain ⟨L, e, j, c, n⟩ := q
      have o : shownSalt l (pid, b, k, j) = none := Option.eq_none_iff_forall_ne_some.2 fun u q => by
        obtain ⟨ct, L', y, c', d⟩ := shown_proved h q
        obtain rfl : L' = L := Option.some.inj ((place_layout c').symm.trans e)
        exact n ⟨ct, y, c', d⟩
      refine (mean_ind_mono _ (E' := fun v => fill (shownSalt l) v (pid, b, k, j) = salt) ?_).trans ?_
      · rintro v - ⟨L', e', j', c', ⟨a, m, rfl⟩, -⟩
        cases e.symm.trans e'; cases L.S.injective (c.trans c'.symm)
        obtain ⟨a', -, rfl⟩ := Option.map_eq_some_iff.1 m; rfl
      · rw [fill_guess o, card_salt]; simp [guesses]
    · exact ((mean_ind_eq_zero _ _).2 fun v _ ⟨L, e, j, c, _, n⟩ => q ⟨L, e, j, c, n⟩).le.trans zero_le
theorem _root_.Pingo.Game.salts : Salts := Step.of_at (fun _ _ => by positivity) fun Γ C key part D N g _ c => by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  exact salts_at C key part D c.1
end Pingo.Game.Secrets
