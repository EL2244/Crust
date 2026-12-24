import Seed.Proof.CapsulesHost
/-! # The first early call is a guess or raises a reduction's flag -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Caps
open Classical Finset Common Hide
open scoped ENNReal
variable {F S U V P K Y Sd Cn EK DK C α : Type} [Field F] {p : Setup F S U V P} (kem : Kem Sd Cn EK DK C K)

/-- The first early call meets the key of the capsule c while c is hidden. -/
def First (c : S × F × F) (zt : Om p K Y Sd Cn) (xs : List (p.RCall K C)) : Prop := ∃ x ys, x :: ys <:+ xs ∧
  NoEarlyB (lift kem zt.2 zt.1) (trs kem zt.2 ys) ∧ ¬ Known (rafter (x :: ys)).1 (.capsule c.1 c.2.1 c.2.2) ∧
    Meets kem c zt.2 (cap p kem zt.2 c.1 c.2.1 c.2.2).2 (rafter (x :: ys)) x

theorem early_split (h0 : ∀ s, 0 ∉ p.committee s) (zt : Om p K Y Sd Cn) (xs : List (p.RCall K C))
    (h : ¬ NoEarlyB (lift kem zt.2 zt.1) (trs kem zt.2 xs)) :
    (∃ x ys, x :: ys <:+ xs ∧ GuessR kem zt ys x) ∨ ∃ c : S × F × F, Inside p c.1 c.2.1 c.2.2 ∧ First kem c zt xs := by
  obtain ⟨z, t⟩ := zt
  induction xs with
  | nil => exact (h fun y ys hs => by simp [trs] at hs).elim
  | cons x xs ih =>
    by_cases hn : NoEarlyB (lift kem t z) (trs kem t xs)
    swap
    · rcases ih hn with ⟨y, ys, hs, a⟩ | ⟨c, hc, y, ys, hs, a⟩
      · exact .inl ⟨y, ys, hs.trans (List.suffix_cons x xs), a⟩
      · exact .inr ⟨c, hc, y, ys, hs.trans (List.suffix_cons x xs), a⟩
    have key : ∃ y, tr kem t x = some y ∧ EarlyV (lift kem t z) (lower kem t (rafter (x :: xs))) y := by
      cases hx : tr kem t x with
      | none => exact (h (by rwa [trs, List.filterMap_cons_none hx])).elim
      | some y =>
        have e : trs kem t (x :: xs) = y :: trs kem t xs := List.filterMap_cons_some hx
        refine ⟨y, rfl, by_contra fun a => h fun y' ys' hs => ?_⟩
        rw [e] at hs
        rcases List.suffix_cons_iff.1 hs with e' | hs
        · cases e'; rwa [← e, (after_trs kem t _).1]
        · exact hn y' ys' hs
    obtain ⟨y, hy, he⟩ := key
    have nm : ∀ s j k, Inside p s j k → p.name s j k = .capsule s j k := fun s j k hi =>
      if_neg fun e : k = 0 => h0 s (e ▸ hi.2)
    cases x with
    | game w =>
      cases w with
      | hashKey s v j k κ =>
        cases hy
        obtain ⟨h1, h2⟩ := he
        rw [known_lower] at h1
        by_cases hi : Inside p s j k
        · rw [nm s j k hi] at h1 h2
          exact .inr ⟨(s, j, k), hi, _, xs, List.suffix_rfl, hn, h1, rfl, h2.trans (if_pos hi)⟩
        · refine .inl ⟨_, xs, List.suffix_rfl, h1, hi, h2.trans ?_⟩
          unfold Setup.name
          split_ifs
          · rfl
          · exact if_neg hi
      | hashPad s v j k κ => cases hy; exact .inl ⟨_, xs, List.suffix_rfl, he⟩
      | vote s v j =>
        cases hy
        obtain ⟨hv, X', hX', k, hk, -, hf, h1, h2⟩ := he
        have hi : Inside p s j k := ⟨(rinv kem t _).votes s v j hv, (rinv kem t _).fix s X' hX' hk⟩
        obtain ⟨X, hX, rfl⟩ := Option.map_eq_some_iff.1 (show (((rafter _).2 s).map (trFix kem t s)) = some X' from hX')
        rw [known_lower, nm s j k hi] at h1
        rw [nm s j k hi] at h2
        obtain ⟨ct, h3, h4⟩ := Option.bind_eq_some_iff.1 (show trCap p kem t s j k (X.capsule j k) = _ from h2)
        split_ifs at h4 with h5
        refine .inr ⟨(s, j, k), hi, _, xs, List.suffix_rfl, hn, h1, rfl, X, hX, hf, ct, h3, h5,
          ⟨k, mem_inter.2 ⟨hk, hf⟩, h3⟩, (Option.some.inj h4).trans (if_pos hi)⟩
      | fix => cases hy
      | _ => cases hy; exact he.elim
    | fix s X => cases hy; exact he.elim
    | _ => cases hy

theorem suffix_cases {Q : Type} {x y : Q} {xs ys zs : List Q} (h : y :: ys <:+ zs) (h' : x :: xs <:+ zs) :
    y :: ys <:+ x :: xs ∨ x :: xs <:+ ys :=
  (List.suffix_or_suffix_of_suffix h h').elim .inl fun a =>
    (List.suffix_cons_iff.1 a).elim (fun e => .inl (e ▸ List.suffix_rfl)) .inr

/-- With c's own key, while c is hidden and decapsulates, the reduction's game is the second world. -/
theorem wReply_real {c : S × F × F} (r : p.RDraws K Y Sd Cn) (hc : Inside p c.1 c.2.1 c.2.2) (hn : NoFail p kem r.2)
    {σ : p.RState K C} (hi : Inv (lower kem r.2 σ)) (hk : ¬ Known σ.1 (.capsule c.1 c.2.1 c.2.2)) (x : p.RCall K C) :
    wReply kem c r (cap p kem r.2 c.1 c.2.1 c.2.2).2 σ x = rReply (kem := kem) false r σ x := by
  have hf := hn _ _ _ hc
  have e1 : withKey kem c r (cap p kem r.2 c.1 c.2.1 c.2.2).2 = realize p kem r := by
    refine congrArg (fun f => ({ r.1 with secret := f } : p.Draws K Y)) (funext fun n => ?_)
    cases n with
    | own => rfl
    | capsule s j h =>
      dsimp only
      split_ifs with e
      · subst e; rfl
      · rfl
  have e2 : decWith p kem c r.2 (cap p kem r.2 c.1 c.2.1 c.2.2).2 = dec kem r.2 := by
    funext a ct
    unfold decWith
    split_ifs with e
    · rw [e.1, e.2]; exact hf.symm
    · rfl
  cases x with
  | game y => cases y <;> simp only [wReply, rReply, e1, e2, vote_faithful kem r hn hi]
  | fix => simp only [wReply, rReply, e1]
  | capsule => rfl
  | kemSeed a =>
    simp only [wReply, rReply]
    exact if_congr ⟨fun b => b.1, fun b => ⟨b, fun e => hk (.inl (e ▸ b))⟩⟩ rfl rfl
  | publicKey => rfl
  | coins s j h =>
    simp only [wReply, rReply]
    exact if_congr ⟨fun b => b.1, fun b => ⟨b, fun e => hk (.inr (by subst e; exact b))⟩⟩ rfl rfl

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y]
  [Nonempty Y] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]

/-- The second keys and pads. -/
abbrev Second (p : Setup F S U V P) (K : Type) := (S → V → F → F → K) × (S → (v : V) → F → F → p.Pair v)
instance : Fintype (Second p K) :=
  @Fintype.ofFinite _ (.of_surjective (fun z : More p K K => (z.key, z.pad)) fun y => ⟨⟨choice inferInstance, y.1, y.2⟩, rfl⟩)
instance : Nonempty (Second p K) := ⟨(fun _ _ _ _ => choice ‹_›, fun _ _ _ _ => 0)⟩
def apart : Om p K Y Sd Cn ≃ p.RDraws K Y Sd Cn × Second p K where
  toFun zt := ((zt.1.ω, zt.2), zt.1.key, zt.1.pad)
  invFun y := (⟨y.1.1, y.2.1, y.2.2⟩, y.1.2)

theorem first_le (h0 : ∀ s, 0 ∉ p.committee s) {c : S × F × F} (hc : Inside p c.1 c.2.1 c.2.2)
    (𝒜 : p.RAdversary K Y Sd Cn EK C α) :
    Tree.prob (idealR kem) 𝒜 (fun _ zt xs => NoFail p kem zt.2 ∧ First kem c zt xs) ≤ raised kem c true 𝒜 := by
  let Φ : Om p K Y Sd Cn ≃ Om p K Y Sd Cn :=
    .ofBijective _ (Finite.injective_iff_bijective.1 (Phi_injective (C := C) kem h0 false []))
  let e : Om p K Y Sd Cn × K ≃ (p.RDraws K Y Sd Cn × K) × Second p K :=
    ((Φ.trans apart).prodCongr (.refl K)).trans
      ⟨fun y => ((y.1.1, y.2), y.1.2), fun y => ((y.1.1, y.2), y.1.2), fun _ => rfl, fun _ => rfl⟩
  rw [← Tree.prob_comp (.refl (Om p K Y Sd Cn × K)), raised,
    ← Tree.prob_comp (.refl ((p.RDraws K Y Sd Cn × K) × Second p K))]
  refine Tree.prob_le_of_equiv e _ _ 𝒜 (fun z xs => NoFail p kem z.1.2 ∧ First kem c z.1 xs)
    (fun z xs => Flag kem c z.1.1.2 (held kem c true z.1) xs) fun ⟨zt, u⟩ => ?_
  have flag : ∀ {xs}, First kem c zt xs → Flag kem c zt.2 (cap p kem zt.2 c.1 c.2.1 c.2.2).2 xs :=
    fun ⟨x, ys, a, _, b⟩ => ⟨x, ys, a, b⟩
  by_cases hf : NoFail p kem zt.2
  swap
  · simp only [hf, false_and, if_false, Tree.val_const, zero_le]
  refine Tree.val_couple (idealR kem zt) _ (fun xs => NoFail p kem zt.2 ∧ First kem c zt xs)
    (Flag kem c zt.2 (cap p kem zt.2 c.1 c.2.1 c.2.2).2) (fun _ => True) (fun _ _ h => flag h.2) (fun xs x _ => ?_)
    𝒜 [] trivial
  by_cases h1 : Flag kem c zt.2 (cap p kem zt.2 c.1 c.2.1 c.2.2).2 (x :: xs)
  · obtain ⟨y, ys, a, b⟩ := h1
    exact .inr (.inl fun zs hz => ⟨y, ys, a.trans hz, b⟩)
  by_cases h2 : ¬ Known (rafter (x :: xs)).1 (.capsule c.1 c.2.1 c.2.2) ∧
      NoEarlyB (lift kem zt.2 zt.1) (trs kem zt.2 (x :: xs))
  · refine .inl ⟨trivial, ?_⟩
    rw [← Phi_follows kem h0 false (x :: xs) zt ⟨hf, h2.2, nofun⟩ x xs List.suffix_rfl]
    exact (wReply_real kem ((Phi kem false [] zt).1.ω, zt.2) hc hf (rinv kem zt.2 _) h2.1 x).symm
  · refine .inr (.inr fun zs hz ⟨_, y, ys, a, b, d⟩ => ?_)
    rcases suffix_cases a hz with g | g
    · exact h1 ⟨y, ys, g, d⟩
    · exact h2 ⟨fun k => d.1 ((rafter_keeps (g.trans (List.suffix_cons y ys))).1.known k),
        fun w ws hw => b w ws (hw.trans (trs_suffix kem zt.2 g))⟩
end Seed.Setup.Caps
