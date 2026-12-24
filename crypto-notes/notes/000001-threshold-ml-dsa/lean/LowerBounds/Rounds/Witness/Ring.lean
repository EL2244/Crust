import LowerBounds.Rounds.Witness.SameHop
/-! # Three parties with three keys

Each pair of the three parties owns one key, and the point `w` names the key that party `w` does not own. Party `a` assembles
a certificate at `a + 2` from its own hash value and the echo that party `a + 1` sent one tick before. So each party
queries two points in a step. A certificate forms in the same hop whichever party falls silent. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle
variable (M Y : Type)

def ring : Network 3 Unit Unit (Option (Y × Fin 3 × Y)) Y M (Fin 3) Y Y (Fin 3 × Y) where
  G := ⊤
  connected := SimpleGraph.connected_top
  coord := 0
  key _ := ()
  init _ _ := none
  fmt _ := ⟨id, fun c z => if z.2 = c then some z.1 else none⟩
  step _ h _ box := .ask () (h + 1) fun y₁ => .ask () (h + 2) fun y₂ =>
    .ret ((box (h + 1)).map fun e => (y₂, h + 2, e), fun _ => some y₁)
  out s := s

/-- All parties but `w` own the key at `w`. -/
def pairs (_ : Unit) (w : Fin 3) : Finset (Fin 3) := univ.erase w

theorem three : ∀ a h : Fin 3, a + 1 ≠ a ∧ a + 1 + 1 ≠ a ∧ a + 1 + 2 = a ∧ a + 1 + 1 + 1 = a ∧ a + 1 + 1 = a + 2 ∧
    (h ≠ a + 2 → h = a ∨ h = a + 1) := by decide

variable {M Y}
theorem ring_tr (μ : M) (R : Fin 3 → Y) (A) (st) (h : Fin 3) : ∀ r,
    (((ring M Y).upTo μ A st r).tr R).countP (·.2 = h) ≤ 2 * r ∧ (((ring M Y).upTo μ A st r).tr R).length ≤ 6 * r
  | 0 => ⟨le_rfl, Nat.zero_le _⟩
  | r + 1 => by
    have ih := ring_tr μ R A st h r
    have sub := Network.flatten_sublist (f := (ring M Y).asks μ R A st r) (g := fun g => [(g + 1, g), (g + 2, g)])
      fun g => by
        unfold Network.asks; split_ifs
        · exact List.Sublist.refl _
        · simp
    have c1 := sub.countP_le (p := fun e => decide (e.2 = h))
    have c2 := sub.length_le
    have e1 : (List.ofFn fun g : Fin 3 => [(g + 1, g), (g + 2, g)]).flatten.countP (fun e => decide (e.2 = h)) = 2 := by
      clear c1 ih; revert h; decide
    have e2 : (List.ofFn fun g : Fin 3 => [(g + 1, g), (g + 2, g)]).flatten.length = 6 := by decide
    rw [Network.tr_succ, List.countP_append, List.length_append]
    exact ⟨by omega, by omega⟩

theorem ring_wakes (μ : M) (R : Fin 3 → Y) {A : ℕ → Fin 3 → Prop} (h0 : A 0 0) (h : Fin 3) :
    ∀ r, (ring M Y).wakes ((ring M Y).cfg μ R A (fun _ => none) (r + 1)) h
  | 0 => by
    have w0 : (ring M Y).wakes ((ring M Y).cfg μ R A (fun _ => none) 0) 0 := Or.inl rfl
    rw [Network.cfg_succ]
    by_cases e : h = 0
    · exact Or.inl (e ▸ w0)
    · refine Or.inr ⟨0, ?_⟩
      simp only [Network.inbox, Network.turn, if_pos (And.intro h0 w0)]
      simp [ring, Ne.symm e, Tree.run]
  | r + 1 => by rw [Network.cfg_succ]; exact Or.inl (ring_wakes μ R h0 h r)

/-- The output of a party that is not silent: a certificate at `a + 2`, unless party `a + 1` is silent. -/
theorem ring_out (μ : M) (R : Fin 3 → Y) {B₀ B₁ : Finset (Fin 3)} {a : Fin 3} (h0 : a ∉ B₀) (h1 : a ∉ B₁) :
    ((ring M Y).hop μ () B₀ B₁ a).run R =
      if a + 1 ∈ B₀ ∪ B₁ then none else some (R (a + 2), a + 2, R (a + 2)) := by
  set A : ℕ → Fin 3 → Prop := fun r h => Speaks B₀ B₁ r h ∧ (r ≤ 2 ∨ h = a)
  have w := ring_wakes μ R (A := A) (by simp [A, Speaks])
  have ne : a + 1 ≠ a := (three a a).1
  rw [Network.hop, Tree.run_map]
  change ((ring M Y).cfg μ R A (fun _ => none) 4).st a = _
  rw [Network.cfg_succ]
  simp only [Network.turn, if_pos (And.intro (show A 3 a by simp [A, Speaks, h0, h1]) (w a 2))]
  change Option.map _ ((ring M Y).inbox ((ring M Y).cfg μ R A (fun _ => none) 3) a (a + 1)) = _
  rw [Network.inbox, if_pos (by simpa [ring] using ne), Network.cfg_succ]
  simp only [Network.turn]
  by_cases e : a + 1 ∈ B₀ ∪ B₁
  · rw [if_pos e, if_neg fun h => by have := h.1.1; simp [Speaks] at this e; tauto]; rfl
  · rw [if_neg e, if_pos ⟨by simpa [A, Speaks] using e, w _ 1⟩]
    simp [ring, Tree.run, add_assoc]

/-- What party `h` sends, and what others hold from it, is the true value at its point. -/
theorem ring_sound (μ : M) (R : Fin 3 → Y) (A) (h : Fin 3) : ∀ r, Sound (· = h) R
    (fun x => (∀ b y, x.sent h b = some y → y = R (h + 1)) ∧
      ∀ a s, x.st a = some s → s.2.1 = a + 2 ∧ (a + 1 = h → s.2.2 = R (h + 1))) ((ring M Y).upTo μ A (fun _ => none) r)
  | 0 => ⟨by simp, by simp⟩
  | r + 1 => (ring_sound μ R A h r).bind fun x hx => by
    unfold Network.tick Oracle.Tree.map
    refine Sound.bind (fun o ho => ?_) (Sound.all (Φ := fun a o => (a = h → ∀ b y, o.2 b = some y → y = R (h + 1)) ∧
      ∀ s, o.1 = some s → s.2.1 = a + 2 ∧ (a + 1 = h → s.2.2 = R (h + 1))) fun a => ?_)
    · exact ⟨(ho h).1 rfl, fun a => (ho a).2⟩
    split_ifs
    · have key : ∀ (y : Y) (s : Y × Fin 3 × Y), (((ring M Y).inbox x a (a + 1)).map fun e => (y, a + 2, e)) = some s →
          s.2.1 = a + 2 ∧ (a + 1 = h → s.2.2 = R (h + 1)) := by
        intro y s hs
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hs
        refine ⟨rfl, fun c => ?_⟩
        simp only [Network.inbox, c] at he
        split_ifs at he
        exact hx.1 a e he
      exact ⟨⟨⟨fun c b y e => c ▸ (Option.some.inj e).symm, key _⟩, fun c _ => ⟨fun e => absurd e c, key _⟩⟩,
        fun c _ => ⟨⟨fun e => absurd e c, key _⟩, fun _ _ => ⟨fun e => absurd e c, key _⟩⟩⟩
    · exact ⟨by simp, hx.2 a⟩

variable [Fintype Y] [Inhabited Y]
/-- **A certificate that survives each silent party.** Each party makes at most six queries up to tick 2. Each key needs
both owners: the omitted-query forgers win with summed chance at most 25 over the number of hash values. Every split
with one silent party or none leaves a certificate at a point that the other owner queries, and no certificate forms
under a key with a silent owner. So the premises of `SameHop`, `EverySplit`, `SameHopLast` with `ε = 0`, `EverySilent` and
`EverySilentSharp` hold at `n = 3` and `f = 1`. -/
theorem ring_survives (μ : M) : (ring M Y).Busiest μ 6 ∧
    (∀ ω R B₀ B₁ a, (((ring M Y).hop μ ω B₀ B₁ a).tr R).length ≤ 24) ∧
    (∀ B₀ B₁ a h, a ≠ h → (ring M Y).bypass pairs μ 24 B₀ B₁ a h ≤ 25 / Fintype.card Y) ∧
    (∀ R B₀ B₁, (B₀ ∪ B₁).card ≤ 1 → ∃ a w, (ring M Y).Forms pairs 1 μ B₀ B₁ () R a w ∧
      ∀ h ∈ pairs () w, h ≠ a → (w, h) ∈ ((ring M Y).hop μ () B₀ B₁ a).tr R) ∧
    ∀ R B₀ B₁ a w, (ring M Y).Forms pairs 1 μ B₀ B₁ () R a w → Disjoint (pairs () w) (B₀ ∪ B₁) := by
  refine ⟨fun _ R _ h => (ring_tr μ R _ _ h 3).1, fun _ R _ _ _ => ?_, fun B₀ B₁ a h hne => ?_, fun R B₀ B₁ hB => ?_,
    fun R B₀ B₁ a w ⟨h0, h1, ⟨z, ho, hc⟩, _⟩ => ?_⟩
  · rw [Network.hop, Tree.tr_map]; exact (ring_tr μ R _ _ 0 4).2
  · refine (sum_le_sum (g := fun _ => (1 : ℝ) / Fintype.card Y) fun t _ => ?_).trans (le_of_eq (by simp; ring))
    have hg := agree (Fin 3) Y fun _ : Unit => a + 2
    refine le_trans (le_of_eq (pr_inst _ _ _)) (le_trans (pr_mono ?_) (le_of_eq ((pr_inst _ _ _).trans hg)))
    rintro ⟨_, R, R'⟩ ⟨w, z, h1, h2⟩
    have s := Sound.redirect (Φ := fun o : Option (Y × Fin 3 × Y) =>
      ∀ s, o = some s → s.2.1 = a + 2 ∧ (a + 1 = h → s.2.2 = R (h + 1))) R' t
      (P := (ring M Y).hop μ () B₀ B₁ a) ((ring_sound μ R _ h 4).bind fun x hx => hx.2 a) _ h1
    have h3 : z.2 = R' w ∧ z.1 = w ∧ h ≠ w := by
      by_cases hz : z.2 = R' w
      · have : z.1 = w ∧ ¬h = z.1 := by simpa [Format.owned, ring, pairs, hz, Option.filter, and_comm] using h2
        exact ⟨hz, this.1, this.1 ▸ this.2⟩
      · simp [Format.owned, ring, hz] at h2
    obtain ⟨h3, h4, h5⟩ := h3
    obtain rfl : a + 2 = w := s.1.symm.trans h4
    obtain rfl : h = a + 1 := ((three a h).2.2.2.2.2 h5).resolve_left hne.symm
    have h6 := (s.2 rfl).symm.trans h3
    rwa [(three a a).2.2.2.2.1] at h6
  · obtain ⟨b, hb⟩ := card_le_one_iff_subset_singleton.1 hB
    have out : ∀ c, c ≠ b → c ∉ B₀ ∪ B₁ := fun c hc hm => hc (mem_singleton.1 (hb hm))
    have a0 := out (b + 1) (three b b).1
    have p0 := out (b + 1 + 1) (three b b).2.1
    rw [mem_union, not_or] at a0
    have e : b + 1 + 2 = b := (three b b).2.2.1
    refine ⟨b + 1, b, ⟨a0.1, a0.2, ⟨(b, R b), ?_, by simp [ring]⟩, by simp [pairs]⟩, fun h hh hne => ?_⟩
    · rw [ring_out μ R a0.1 a0.2, if_neg p0, e]
    · obtain rfl : h = b + 1 + 1 := ((three (b + 1) h).2.2.2.2.2 (e.symm ▸ (mem_erase.1 hh).1)).resolve_left hne
      rw [Network.hop, Tree.tr_map, Network.mem_tr]
      refine ⟨2, by norm_num, ?_⟩
      rw [Network.asks, if_pos ⟨by simpa [Speaks] using p0, ring_wakes μ R (by simp [Speaks]) _ 1⟩]
      simp [ring, Tree.tr, (three b b).2.2.2.1]
  · rw [ring_out μ R h0 h1] at ho
    split_ifs at ho with e
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
    obtain rfl : a + 2 = w := by simp only [ring] at hc; split_ifs at hc; exact Option.some.inj hc
    refine disjoint_left.2 fun h hh hm => ?_
    rcases (three a h).2.2.2.2.2 (mem_erase.1 hh).1 with rfl | rfl
    · exact (mem_union.1 hm).elim h0 h1
    · exact e hm

end LowerBounds.Rounds.Witness
