import Ogive.Proof.Three.MarksHop
/-! # At most 3 Q_a Releases: each list spends its first attempt -/
noncomputable section
namespace Ogive.Three.Proof.MarksStep
open Classical Function Common Three.Front
variable {Γ : Setting} {v : Way} {β β' : Books Γ} {e e' : Extra Γ}

/-- The place of the party and the number of the first attempt of its list. -/
def firstKey (β : Books Γ) (y : Γ.Party × Hash) : Fin 3 × ℕ :=
  ((β.lists y).bind fun l => l.places[0]?.map fun x => (if h : ∃ p, l.more.S p = y.1 then h.choose else 0, β.base x.pid + x.j)).getD 0
theorem first_facts (t : Tidy v β e) {i d l} (h : β.lists (i, d) = some l) : ∃ (x : Attempt) (P : Pool Γ) (p : Fin 3), l.more.places[0]? = some (x.pid, x.j) ∧ β.pools x.pid = some P ∧
    P.S = l.more.S ∧ x.j < P.J ∧ l.more.S p = i ∧ firstKey β (i, d) = (p, β.base x.pid + x.j) := by
  obtain ⟨P, -, sits, -, hS, -, len, -, same, -, held⟩ := t.lists.lists _ _ _ h
  obtain ⟨x, hx⟩ : ∃ x, l.places[0]? = some x := ⟨_, List.getElem?_eq_getElem len⟩
  obtain ⟨⟨a, o, w, P₁, s, -, oa, -, p1, lt, eq⟩, P₂, p2, s2⟩ := held x (List.mem_of_getElem? hx)
  obtain ⟨z, -, sn, -⟩ := t.blocks.opens _ _ _ _ oa
  obtain ⟨P₃, p3, -, -, -, le, -⟩ := t.blocks.sent _ _ _ _ _ sn
  obtain rfl : P₂ = P₃ := Option.some.inj (Eq.trans (Eq.symm p2) p3)
  have ex : ∃ p, l.more.S p = i := hS ▸ sits.2
  have j : x.j = a + s := congrArg Attempt.j eq
  exact ⟨x, P₂, ex.choose, by rw [← same, List.getElem?_map, hx]; rfl, p2, s2.trans hS.symm, by omega, ex.choose_spec, by simp [firstKey, h, hx, ex]⟩
theorem lists_le (t : Tidy v β e) (o : Once β e) : {y | (β.lists y).isSome}.ncard ≤ 3 * Γ.Qa := by
  have card : ((Finset.univ ×ˢ Finset.range β.tosses : Finset (Fin 3 × ℕ)) : Set (Fin 3 × ℕ)).ncard = 3 * β.tosses := by
    rw [Set.ncard_coe_finset]; simp
  refine (Set.ncard_le_ncard_of_injOn (firstKey β) ?_ ?_ (Finset.finite_toSet _)).trans (card.trans_le (Nat.mul_le_mul_left _ t.blocks.cap))
  · rintro ⟨i, d⟩ h
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨x, P, p, -, hP, -, lt, -, key⟩ := first_facts t hl
    have := (t.blocks.pools _ _ hP).2.2
    rw [key]; simp; omega
  · rintro ⟨i, d⟩ h ⟨i', d'⟩ h' eq
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.1 h'
    obtain ⟨x, P, p, f, hP, hS, lt, hp, key⟩ := first_facts t hl
    obtain ⟨x', P', p', f', hP', hS', lt', hp', key'⟩ := first_facts t hl'
    rw [key, key', Prod.mk.injEq] at eq
    have pid : x.pid = x'.pid := by
      by_contra c
      have := t.blocks.bases _ _ _ _ hP hP' c; omega
    rw [← pid] at hP' eq f'
    obtain rfl : P = P' := Option.some.inj (hP.symm.trans hP')
    have j : x'.j = x.j := by omega
    obtain rfl : i = i' := by rw [← hp, ← hp', ← hS, ← hS', eq.1]
    rw [j] at f'
    by_cases c : d = d'
    · rw [c]
    · rcases o.twice i _ d d' l l' 0 0 c hl hl' f f' with q | q <;> exact absurd q.2.2 (Nat.not_lt_zero _)
theorem finite_pairs (s : Set (Γ.Party × Hash)) : s.Finite := Set.toFinite s
/-- The Releases are no more than the lists with a Release. -/
def Given (β : Books Γ) (e : Extra Γ) : Prop := e.gives ≤ {y | (β.gave y).isSome}.ncard
theorem Given.next {a x₀ x r} (h : Given β e) (p : Pre β e x) (n : Next v a x₀ β e x r β' e') (fine : e'.Fine) : Given β' e' := by
  have give {i d₁ n told} {β' : Books Γ} {e' : Extra Γ} (p : Pre β e (.release i d₁ n told)) {y} (g : β'.gave = update β.gave (i, d₁) (some y))
      (c : e'.gives = e.gives + 1) : Given β' e' := by
    have : {z | (β'.gave z).isSome} = insert (i, d₁) {z | (β.gave z).isSome} := by
      ext z; by_cases q : z = (i, d₁)
      · subst q; simp [g]
      · simp [g, q]
    unfold Given
    rw [this, Set.ncard_insert_of_notMem (by simp [p.2.1]) (finite_pairs _), c]
    exact Nat.succ_le_succ h
  have still {β' : Books Γ} {e' : Extra Γ} (g : β'.gave = β.gave) (c : e'.gives = e.gives) : Given β' e' := by unfold Given; rw [g, c]; exact h
  cases n with
  | dead d => exact absurd fine d
  | releaseDigest => exact give p rfl rfl
  | releaseName => exact give p rfl rfl
  | releaseLast => exact give p rfl rfl
  | releaseEvent => exact give p rfl rfl
  | _ => exact still rfl rfl
theorem few_of (h : Given β e) (t : Tidy v β e) (o : Once β e) {x : Op Γ} (p : Pre β e x) : Few e x := by
  cases x with
  | release i d₁ n told =>
    refine lt_of_le_of_lt h (lt_of_lt_of_le (Set.ncard_lt_ncard ⟨fun y hy => ?_, fun s => ?_⟩ (finite_pairs _)) (lists_le t o))
    · by_contra c
      have := (t.lists.empty y (by simpa using c)).2.1
      simp [this] at hy
    · have := s (show (i, d₁) ∈ {y | (β.lists y).isSome} from p.1)
      simp [p.2.1] at this
  | _ => trivial
theorem _root_.Ogive.Three.Proof.fews (td : Tidies) : Fews := fun Γ B =>
  (hop_next (v := plain 1) (l := 2) td le_rfl Given (Nat.zero_le _) (fun _ _ _ _ _ _ _ _ j _ _ p n f => j.next p n f)
    (fun _ _ _ j t o => ⟨fun k => ⟨fun _ => k.1 le_rfl, fun _ => few_of j t o (k.1 le_rfl), fun c => absurd c (by decide)⟩,
      fun k => ⟨fun _ => k.1 (by decide), fun c => absurd c (by decide), fun c => absurd c (by decide)⟩⟩) B).le
end Ogive.Three.Proof.MarksStep
