import Seed.Proof.CapsulesBridge
/-! # With a uniform key the reduction raises its flag by a guess alone

A second table answers each read of H(key; ·) under the uniform key u. The game on it does not read u, and it gives the
answers of the reduction's game until a call holds u or another capsule's key equals it. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Caps
open Classical Finset Common Hide
open scoped ENNReal
variable {F S U V P K Y Sd Cn EK DK C α : Type} [Field F] {p : Setup F S U V P} (kem : Kem Sd Cn EK DK C K)
variable (c : S × F × F)

/-- The draws, the uniform key and the second table. -/
abbrev Third (p : Setup F S U V P) (K Y Sd Cn : Type) := (p.RDraws K Y Sd Cn × K) × (S → V → F → F → K)
/-- Trades the entries of H(key; ·) at u, inside the committee, for the second table. -/
def trade3 (y : Third p K Y Sd Cn) : Third p K Y Sd Cn :=
  ((({ y.1.1.1 with
        key := fun s v j h κ => if Inside p s j h ∧ κ = y.1.2 then y.2 s v j h else y.1.1.1.key s v j h κ },
      y.1.1.2), y.1.2),
    fun s v j h => if Inside p s j h then y.1.1.1.key s v j h y.1.2 else y.2 s v j h)

theorem trade3_trade3 (y : Third p K Y Sd Cn) : trade3 (trade3 y) = y := by
  obtain ⟨⟨⟨ω, t⟩, u⟩, k⟩ := y
  refine Prod.ext (Prod.ext (Prod.ext (congrArg (fun f => ({ ω with key := f } : p.Draws K Y)) ?_) rfl) rfl) ?_
  · funext s v j h κ
    simp only [trade3]
    split_ifs with a b
    · rw [a.2]
    · exact (b a.1).elim
    · rfl
  · funext s v j h
    simp only [trade3]
    split_ifs with a b
    · rfl
    · exact (b ⟨a, trivial⟩).elim
    · rfl

/-- The honest values read the second table at c. -/
def second (r : p.RDraws K Y Sd Cn) (k : S → V → F → F → K) : p.Draws K Y :=
  { withKey kem c r (cap p kem r.2 c.1 c.2.1 c.2.2).2 with
    key := fun s v j h κ => if (s, j, h) = c then k s v j h else r.1.key s v j h κ }
/-- The answers of the game that does not read u. -/
def blindReply (r : p.RDraws K Y Sd Cn) (k : S → V → F → F → K) (σ : p.RState K C) : (x : p.RCall K C) → x.Reply Y Sd Cn EK
  | .game (.vote s v j) => fun h => (σ.1.deal s).bind fun D => (σ.2 s).bind fun X =>
      if (s, v, j) ∈ σ.1.votes ∧ h ∈ places D (shape (K := K) X) j then
        some (match (if h ≠ 0 ∧ h ∈ X.forged then X.capsule j h else none) with
          | some ct => if p.party s j = p.party c.1 c.2.1 ∧ ct = (cap p kem r.2 c.1 c.2.1 c.2.2).1 then k s v j h
              else r.1.key s v j h (dec kem r.2 (p.party s j) ct)
          | none => trueKey (second kem c r k) s v j h) else none
  | .game (.hashKey s v j h κ) => r.1.key s v j h κ
  | .game (.fix ..) => none
  | .game y => reply σ.1 false (second kem c r k) y
  | .fix s X => reply σ.1 false (second kem c r k) (.fix s (shape X))
  | .capsule s j h => (cap p kem r.2 s j h).1
  | .kemSeed a => if a ∈ σ.1.corrupt ∧ a ≠ p.party c.1 c.2.1 then some (r.2.1 a) else none
  | .publicKey a => (kem.keygen (r.2.1 a)).1
  | .coins s j h => if h ∈ σ.1.exposed s ∧ (s, j, h) ≠ c then some (r.2.2 s j h) else none

/-- u is the key of an honest or a forged capsule inside the committee. -/
def Clash (t : Seeds F S P Sd Cn) (σ : p.RState K C) (u : K) : Prop := ∃ s j h, Inside p s j h ∧
  (u = (cap p kem t s j h).2 ∨ ∃ X ∈ σ.2 s, ∃ ct ∈ X.capsule j h, dec kem t (p.party s j) ct = u)
/-- The call holds u. -/
def Holds (u : K) : p.RCall K C → Prop
  | .game (.hashKey _ _ _ _ κ) => κ = u
  | _ => False

theorem blind_eq (h0 : ∀ s, 0 ∉ p.committee s) (hc : Inside p c.1 c.2.1 c.2.2) (y : Third p K Y Sd Cn)
    (xs : List (p.RCall K C)) (x : p.RCall K C) (h1 : ¬ Clash kem y.1.1.2 (rafter xs) y.1.2) (h2 : ¬ Holds y.1.2 x)
    (h3 : ¬ Known (rafter xs).1 (.capsule c.1 c.2.1 c.2.2)) :
    wReply kem c (trade3 y).1.1 y.1.2 (rafter xs) x = blindReply kem c y.1.1 y.2 (rafter xs) x := by
  obtain ⟨⟨r, u⟩, k⟩ := y
  have tk : ∀ s v j h, h = 0 ∨ Inside p s j h →
      trueKey (withKey kem c (trade3 ((r, u), k)).1.1 u) s v j h = trueKey (second kem c r k) s v j h := by
    rintro s v j h (rfl | hi)
    · have a : ¬ Inside p s j 0 := fun b => h0 s b.2
      have b : (s, j, (0 : F)) ≠ c := fun e => a (by subst e; exact hc)
      simp only [trueKey, Setup.name, if_true, withKey, second, trade3, a, b, false_and, if_false]
    · have a : h ≠ 0 := fun e => h0 s (e ▸ hi.2)
      simp only [trueKey, Setup.name, a, if_false, withKey, second, trade3, hi, true_and]
      by_cases e : (s, j, h) = c
      · simp only [e, if_true]
      · have : (cap p kem r.2 s j h).2 ≠ u := fun b => h1 ⟨s, j, h, hi, .inl b.symm⟩
        simp only [e, if_false, this]
  have near : Near (second kem c r k) (withKey kem c (trade3 ((r, u), k)).1.1 u) :=
    ⟨fun s v i => by unfold truePad; rw [tk s v i 0 (.inl rfl)]; rfl,
      fun s v j h hi => by unfold truePad; rw [tk s v j h (.inr hi)]; rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases x with
  | game w =>
    cases w with
    | hashKey s v j h κ => exact if_neg fun a => h2 a.2
    | hashPad => rfl
    | fix => rfl
    | secret n =>
      simp only [wReply, blindReply, reply]
      split_ifs with hk
      · cases n with
        | own => rfl
        | capsule s j h =>
          have : (s, j, h) ≠ c := fun e => h3 (by subst e; exact hk)
          simp only [withKey, second, this, if_false]; rfl
      · rfl
    | vote s v j =>
      funext h
      simp only [wReply, blindReply, vote0]
      refine Option.bind_congr fun D _ => Option.bind_congr fun X hX => ?_
      split_ifs with hv hf
      all_goals first | rfl | skip
      all_goals
        have hi : h = 0 ∨ Inside p s j h := or_iff_not_imp_left.2 fun a => ⟨(rinv kem r.2 xs).votes s v j hv.1,
          (rinv kem r.2 xs).fix s (trFix kem r.2 s X) (by show ((rafter xs).2 s).map _ = _; rw [hX]; rfl) (by
            have := hv.2; unfold places at this; split_ifs at this
            · exact absurd (mem_singleton.1 this) a
            · exact this)⟩
        congr 1
        unfold derived0
      · rw [if_pos hf]
        cases hct : X.capsule j h with
        | none => exact tk s v j h hi
        | some ct =>
          have hi := hi.resolve_left hf.1
          simp only [decWith, withKey, trade3, hi, true_and]
          by_cases e : p.party s j = p.party c.1 c.2.1 ∧ ct = (cap p kem r.2 c.1 c.2.1 c.2.2).1
          · simp only [if_pos e, if_true]
          · have : dec kem r.2 (p.party s j) ct ≠ u := fun b => h1 ⟨s, j, h, hi, .inr ⟨X, hX, ct, hct, b⟩⟩
            simp only [if_neg e, this, if_false]
      · rw [if_neg hf]; exact tk s v j h hi
    | corrupt => rfl
    | erase => rfl
    | _ => simp only [wReply, blindReply]; exact near.reply _ false (by trivial)
  | fix s X => exact near.reply _ false (y := .fix s (shape X)) trivial
  | _ => rfl

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y]
  [Nonempty Y] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]

variable (p) in
/-- The capsules inside the committees. -/
def insides : Finset (S × F × F) := univ.filter fun c => c.2.1 ∈ p.committee c.1 ∧ c.2.2 ∈ p.committee c.1
theorem card_insides {N : ℕ} (hN : ∀ s, #(p.committee s) ≤ N) : #(insides p) ≤ Fintype.card S * N ^ 2 := by
  have : insides p ⊆ univ.biUnion fun s => (p.committee s ×ˢ p.committee s).image (s, ·) := fun c hc =>
    mem_biUnion.2 ⟨c.1, mem_univ _, mem_image.2 ⟨c.2, mem_product.2 (mem_filter.1 hc).2, rfl⟩⟩
  refine (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ fun s _ => card_image_le.trans ?_)
  rw [card_product, sq]; exact Nat.mul_le_mul (hN s) (hN s)

theorem random_le {N : ℕ} (h0 : ∀ s, 0 ∉ p.committee s) (hN : ∀ s, #(p.committee s) ≤ N)
    (hc : Inside p c.1 c.2.1 c.2.2) (𝒜 : p.RAdversary K Y Sd Cn EK C α) (n : ℕ)
    (hn : 𝒜.Calls (· matches .game (.hashKey ..) | .game (.hashPad ..)) n) :
    raised kem c false 𝒜 ≤ (n + 2 * Fintype.card S * N ^ 2) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  set ε := (Fintype.card K : ℝ≥0∞)⁻¹
  let rep : Tree.Rep (Third p K Y Sd Cn) (p.RCall K C) (RCall.Reply Y Sd Cn EK) :=
    fun y xs x => blindReply kem c y.1.1 y.2 (rafter (x :: xs)) x
  have hop : raised kem c false 𝒜 ≤ Tree.prob rep 𝒜 fun _ y xs =>
      Clash kem y.1.1.2 (rafter xs) y.1.2 ∨ ∃ x ys, x :: ys <:+ xs ∧ Holds y.1.2 x := by
    rw [raised, ← Tree.prob_comp (.refl (Third p K Y Sd Cn))]
    refine Tree.prob_le_of_equiv (Function.Involutive.toPerm trade3 trade3_trade3) _ rep 𝒜
      (fun z xs => Flag kem c z.1.1.2 (held kem c false z.1) xs) _ fun z => ?_
    obtain ⟨y, rfl⟩ := (Function.Involutive.toPerm trade3 trade3_trade3).surjective z
    rw [show Function.Involutive.toPerm trade3 trade3_trade3 (Function.Involutive.toPerm trade3 trade3_trade3 y) = y from
      trade3_trade3 y]
    refine Tree.val_couple _ (rep y) (Flag kem c y.1.1.2 y.1.2) _ (fun xs => ¬ Flag kem c y.1.1.2 y.1.2 xs)
      (fun _ a b => (a b).elim) (fun xs x hl => ?_) 𝒜 [] (by simp [Flag])
    by_cases h1 : Clash kem y.1.1.2 (rafter (x :: xs)) y.1.2
    · obtain ⟨s, j, h, hi, a⟩ := h1
      exact .inr (.inl fun zs hz => .inl ⟨s, j, h, hi, a.imp_right fun ⟨X, hX, b⟩ => ⟨X, (rafter_keeps hz).2 s X hX, b⟩⟩)
    by_cases h2 : Holds y.1.2 x
    · exact .inr (.inl fun zs hz => .inr ⟨x, xs, hz, h2⟩)
    have hl' : ¬ Flag kem c y.1.1.2 y.1.2 (x :: xs) := by
      rw [flag_cons]
      rintro (a | ⟨-, a⟩)
      · exact hl a
      · cases x with
        | game w =>
          cases w with
          | hashKey => exact h2 a.2
          | vote s v j =>
            obtain ⟨e, X, hX, -, ct, h3, -, -, h4⟩ := a
            cases e
            exact h1 ⟨_, _, _, hc, .inr ⟨X, hX, ct, h3, h4⟩⟩
          | _ => exact a
        | _ => exact a
    by_cases h3 : Known (rafter (x :: xs)).1 (.capsule c.1 c.2.1 c.2.2)
    · refine .inr (.inr fun zs hz ⟨w, ys, a, b⟩ => ?_)
      rcases suffix_cases a hz with g | g
      · exact hl' ⟨w, ys, g, b⟩
      · exact b.1 ((rafter_keeps (g.trans (List.suffix_cons w ys))).1.known h3)
    · exact .inl ⟨hl', blind_eq kem c h0 hc y (x :: xs) x h1 h2 h3⟩
  have shut : ∀ xs A, Tree.Whole rep xs A → ∀ y ∈ A, ∀ g : K, ((y.1.1, g), y.2) ∈ A :=
    fun xs A hA y hy g => hA y hy _ fun _ _ _ => rfl
  refine hop.trans ((Tree.hits_le rep (fun y _ x => Holds y.1.2 x) (fun y xs => Clash kem y.1.1.2 (rafter xs) y.1.2)
    (fun _ => 2 * Fintype.card S * N ^ 2 * ε) (· matches .game (.hashKey ..) | .game (.hashPad ..)) ε
    (fun xs x A hA => ?_) (fun xs A hA => ?_) 𝒜 n hn).trans_eq (by ring))
  · rw [add_mul, add_comm]
    gcongr
    by_cases hx : ∃ s v j h κ, x = .game (.hashKey s v j h κ)
    · obtain ⟨s, v, j, h, κ, rfl⟩ := hx
      show _ ≤ ((1 : ℕ) : ℝ≥0∞) * ε * _
      rw [Nat.cast_one, one_mul]
      refine le_of_eq_of_le (by congr) (card_eq_le (fun y : Third p K Y Sd Cn => y.1.2) (fun y g => ((y.1.1, g), y.2))
        (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) A (shut xs A hA) κ)
    · rw [filter_false_of_mem fun y _ a => hx (by
        cases x with
        | game w => cases w <;> first | exact ⟨_, _, _, _, _, rfl⟩ | exact a.elim
        | _ => exact a.elim)]
      simp
  · let B (y : Third p K Y Sd Cn) : Finset K := (insides p).image (fun a => (cap p kem y.1.1.2 a.1 a.2.1 a.2.2).2) ∪
      (insides p).image fun a => ((((rafter xs).2 a.1).bind fun X => X.capsule a.2.1 a.2.2).map
        (dec kem y.1.1.2 (p.party a.1 a.2.1))).getD (cap p kem y.1.1.2 a.1 a.2.1 a.2.2).2
    have h := Tree.card_meets_le (fun y : Third p K Y Sd Cn => y.1.2) (fun y g => ((y.1.1, g), y.2))
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) A (shut xs A hA) B (fun _ _ _ => rfl)
      (2 * Fintype.card S * N ^ 2) fun y _ => (card_union_le _ _).trans ((add_le_add
        (card_image_le.trans (card_insides hN)) (card_image_le.trans (card_insides hN))).trans_eq (by ring))
    have k0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl k0) (.inl (ENNReal.natCast_ne_top _))]
    refine le_trans ?_ (h.trans_eq (by push_cast; rfl))
    gcongr with y hy
    rintro ⟨s, j, h, hi, a | ⟨X, hX, ct, h1, h2⟩⟩
    · exact mem_union_left _ (mem_image.2 ⟨(s, j, h), mem_filter.2 ⟨mem_univ _, hi⟩, a.symm⟩)
    · refine mem_union_right _ (mem_image.2 ⟨(s, j, h), mem_filter.2 ⟨mem_univ _, hi⟩, ?_⟩)
      simp only [show (rafter xs).2 s = some X from hX, Option.bind_some, show X.capsule j h = some ct from h1,
        Option.map_some, Option.getD_some, h2]
end Seed.Setup.Caps
