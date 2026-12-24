import Ogive.Proof.Three.NamesMeet
/-! # Lemma 3 (b, e): labels meet exactly at a Release on the first pass -/
noncomputable section
namespace Ogive.Three.Proof.Naming
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {G : (z : Ora .three Γ) → z.Ans} {A : Mat} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {v : Way}
  {st : Γ.Party × Hash → List (Scored Γ)} {cl : Hash → List (Closed Γ)} {k : (Γ.Party → Pair) × Vec 6 Fq} {i : Γ.Party} {d : Hash}
  {l : Listed (Ask .three Γ)} {P : Pool Γ}
variable (T : Tidy v β e) (D : TidyDigests β e) (V : Valued G A x₀ β e st) (hk : β.key = some k) (h : β.at i d = some (l, P))
  (W : Shut G A x₀ β e cl fun _ _ => False) {y : Gave Γ} {z : Dig Γ} {c₀ : Told Γ × ℕ × Hash} (hy : β.gave (i, d) = some y) (hz : (e.digs (i, d)).getLast? = some z)
  (hc : e.lbs (i, d) = some c₀) {β' : Books Γ} (s₁ : β'.stages = st) (s₂ : β'.closed = cl)
  (s₃ : ∀ x, (β'.gave x).map (fun y => (y.n, y.told)) = (β.gave x).map fun y => (y.n, y.told))

theorem last_index {α : Type} {a : List α} {x : α} (h : a.getLast? = some x) : ∃ t, a.length = t + 1 ∧ a[t]? = some x := by
  have : a ≠ [] := by rintro rfl; simp at h
  have ln : a.length = a.length - 1 + 1 := by have := List.length_pos_iff.2 this; omega
  exact ⟨_, ln, (last_get ln).symm.trans h⟩
include T D h hy hz in
theorem call_fits : 1 ≤ y.n ∧ y.n ≤ z.places.length ∧ z.places.length ≤ 64 := by
  obtain ⟨t, ln, ht⟩ := last_index hz
  obtain ⟨s, hs, a, b, -⟩ := T.lists.gave _ y hy
  rw [Option.mem_def, last_get ((D.length _).symm.trans ln)] at hs
  rw [(D.dig _ t s z hs ht).2.2.1]; exact ⟨a, b, places_le T (at_some h).1 hs⟩
include T D V hk h W hy hz hc s₁ s₂ s₃
theorem releases_of_last (M : ∀ q, P.S q ≠ Γ.u → (e.lbs (P.S q, d)).map (·.2.2) = some c₀.2.2) : ∃ c, β'.Releases P.S d y.n c := by
  obtain ⟨S, seat, hon, -, -⟩ := at_facts T h
  obtain ⟨t, ln, ht⟩ := last_index hz
  have all (q) (hq : P.S q ≠ Γ.u) : e.lbs (P.S q, d) = some c₀ ∧ e.digs (P.S q, d) = e.digs (i, d) := by
    obtain ⟨c, h₁, h₂⟩ := Option.map_eq_some_iff.1 (M q hq)
    obtain ⟨-, a, rfl⟩ := D.labels _ _ _ _ h₁ hc h₂; exact ⟨h₁, a⟩
  have lt := W.met i d l P t z.d h (fun q hq => by rw [(all q hq).2, ht]; rfl) id
  have ln' : (cl d).length = t + 1 := by
    by_contra c
    obtain ⟨z', h', -⟩ := W.closed k i d l P (t + 1) _ hk h (List.getElem?_eq_getElem (by omega))
    have := (List.getElem?_eq_some_iff.1 (h' P.p (seat ▸ hon))).1
    rw [seat] at this; omega
  obtain ⟨c, hc'⟩ : ∃ c, (cl d)[t]? = some c := ⟨_, List.getElem?_eq_getElem lt⟩
  obtain ⟨z', h', sh⟩ := W.closed k i d l P t c hk h hc'
  obtain rfl : z' = z := by have := h' P.p (seat ▸ hon); rw [seat, ht] at this; exact (Option.some.inj this).symm
  have one (q) (hq : P.S q ≠ Γ.u) : ∃ y', β.gave (P.S q, d) = some y' ∧ y'.n = y.n ∧
      c₀.1 = claimOf G A P l.pid k.1 x₀ z'.kit z'.places q y'.told (claimed y.n) y.n := by
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 ((D.label _).1 (by rw [(all q hq).1]; rfl))
    have h₂ := at_other T h (listed_of_dig T (h' q hq))
    have n : y'.n = y.n := (D.call _ y' c₀ _ _ hy' (all q hq).1 h₂).1.symm.trans (D.call _ y c₀ _ _ hy hc h).1
    exact ⟨y', hy', n, n ▸ (V.label k _ d l _ y' z' c₀ hk h₂ hy' ((all q hq).2 ▸ hz) (all q hq).1).1⟩
  have two (q) (hq : P.S q ≠ Γ.u) : (∃ y', β.gave (P.S q, d) = some y' ∧ y'.n = y.n ∧ y'.told = trueO G A P l.pid k.1 x₀ z'.kit z'.places (q + 1)) ∧
      Truthful (trueBit G A P l.pid k.1 x₀ z'.kit z'.places) (claimed y.n) y.n := by
    obtain ⟨q', ne, hq'⟩ := other_honest S q
    obtain ⟨y₁, a₁, n₁, c₁⟩ := one q hq; obtain ⟨y₂, -, -, c₂⟩ := one q' hq'
    have := claimOf_inj G A P l.pid k.1 x₀ z'.kit z'.places ne.symm (c₁.symm.trans c₂)
    exact ⟨⟨y₁, a₁, n₁, this.1⟩, this.2⟩
  obtain ⟨f₁, f₂, f₃⟩ := call_fits T D h hy hz
  refine ⟨c, by rw [s₂, last_get ln', hc'], by rw [sh.2.1]; exact (truthful_claimed f₁ f₂ f₃).1 (two P.p (seat ▸ hon)).2, fun q hq => ⟨?_, ?_⟩⟩
  · rw [s₁, s₂, st_length T V hk, ← D.length, (all q hq).2, ln, ln']
  · obtain ⟨y', a, n, tl⟩ := (two q hq).1
    have := s₃ (P.S q, d); rw [a] at this
    obtain ⟨y'', b, e₁⟩ := Option.map_eq_some_iff.1 this
    exact ⟨y'', b, (Prod.mk.inj e₁).1.trans n, by rw [(Prod.mk.inj e₁).2, tl, sh.1]⟩
theorem last_of_releases {c : Closed Γ} (R : β'.Releases P.S d y.n c) : (∀ q, P.S q ≠ Γ.u → (e.lbs (P.S q, d)).map (·.2.2) = some c₀.2.2) ∧
    c.st.places = z.places ∧ (Γ.u ∈ univ.image P.S → G (pt (.call (G (pt (claimAt P c (claimed y.n) y.n))) y.n)) = c₀.2.2) := by
  obtain ⟨S, seat, hon, -, -⟩ := at_facts T h
  obtain ⟨lst, fst, R⟩ := R
  rw [s₂] at lst
  obtain ⟨t, ln, ht⟩ := last_index lst
  obtain ⟨z', h', sh⟩ := W.closed k i d l P t c hk h ht
  have last (q) (hq : P.S q ≠ Γ.u) : (e.digs (P.S q, d)).getLast? = some z' := by
    have := (R q hq).1; rw [s₁, s₂, st_length T V hk, ← D.length, ln] at this
    rw [last_get this, h' q hq]
  obtain rfl : z' = z := by have := last P.p (seat ▸ hon); rw [seat, hz] at this; exact (Option.some.inj this).symm
  obtain ⟨f₁, f₂, f₃⟩ := call_fits T D h hy hz
  have tr := (truthful_claimed f₁ f₂ f₃).2 (sh.2.1.symm.trans fst)
  have one (q) (hq : P.S q ≠ Γ.u) : (e.lbs (P.S q, d)).map (·.2.2) = some (G (pt (.call (G (pt (.claim z'.d (trueO G A P l.pid k.1 x₀ z'.kit z'.places) y.n (claimed y.n)
      (truePc G A P l.pid k.1 x₀ z'.kit z'.places y.n)))) y.n))) := by
    obtain ⟨y'', b, n, tl⟩ := (R q hq).2
    have := s₃ (P.S q, d); rw [Option.mem_def.1 b] at this
    obtain ⟨y', a, e₁⟩ := Option.map_eq_some_iff.1 this.symm
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 ((D.label _).2 (by rw [a]; rfl))
    obtain ⟨v₁, v₂⟩ := V.label k _ d l _ y' z' c' hk (at_other T h (listed_of_dig T (h' q hq))) a (last q hq) hc'
    rw [(Prod.mk.inj e₁).1, (Prod.mk.inj e₁).2, n, tl, sh.1] at v₁
    rw [(Prod.mk.inj e₁).1, n, v₁.trans (claimOf_true G A P l.pid k.1 x₀ z'.kit z'.places q tr)] at v₂
    rw [hc', Option.map_some, v₂]
  have own := one P.p (seat ▸ hon)
  rw [seat, hc, Option.map_some, Option.some.injEq] at own
  refine ⟨fun q hq => own ▸ one q hq, by rw [sh.1], fun hu => ?_⟩
  obtain ⟨w, -, hw⟩ := mem_image.1 hu
  have : c = ⟨z'.d, ⟨z'.places, z'.kit, trueO G A P l.pid k.1 x₀ z'.kit z'.places⟩, c.first⟩ := by rw [← sh.1, ← sh.2.2 hu]
  rw [own, this]
  exact congrArg (fun x : Hash => G (pt (.call x y.n))) (claimAt_val G A P l.pid k.1 x₀ z'.kit z'.places S hw P.p z'.d c.first f₂ tr)
end Ogive.Three.Proof.Naming
