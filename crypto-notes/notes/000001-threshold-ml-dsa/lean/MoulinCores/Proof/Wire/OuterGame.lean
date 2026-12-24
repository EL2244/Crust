import MoulinCores.Proof.Wire.Outer

/-! # The whole game beside the real board, and the counts of calls -/
noncomputable section
namespace MoulinCores.Wire.Outer
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} {α β : Type} (C C' : Finset p.Party) (N : Counts)

theorem hashes_served (h : Host R) (c : P α) (B : Board R) :
    (c.via fun z => post (R := R) (.inl z)).serve (hostOf h) B = (·, B) <$> c.via hashWith := by
  rw [serve_via, ← serve_still]
  exact congrArg (fun g => Prog.serve g c B) (funext₂ fun z B => serve_call ..)
theorem hashes_kept (c : P α) (T) : (c.via (hashWith (R := R))).serve (keeps Table.law) T = (·, T) <$> c := by
  rw [serve_via]
  conv_rhs => rw [← via_self c, ← serve_still]
  exact congrArg (fun g => Prog.serve g c T) (funext₂ fun z B => serve_call ..)
theorem aside_then (c : With (R := R) Bytes (fun _ => Out) α) (g : α → P β) :
    aside Table.law (c >>= fun a => (g a).via hashWith) = aside Table.law c >>= g := by
  simp only [aside, serve_seq, hashes_kept, _root_.map_bind, bind_map_left, Functor.map_map, id_map']
/-- The last test of the game. -/
def verdictOn (key : Key) (r : (Bytes × Sig) × State (R := R)) : P Prop :=
  (fun b => b ∧ r.2.1.book.key ≠ none ∧ r.1.1 ∉ r.2.1.book.signed) <$> accepts call 55 key.pub.pk r.1.1 r.1.2
theorem game_eq (A : Player R (Bytes × Sig)) : game C C' N A = sample (ideal Stock.key) >>= fun key =>
    aside Table.law (A.serve (wireHost C C' N key) ({}, {}, 0)) >>= verdictOn key := by
  rw [game]
  refine congrArg _ (funext fun key => congrArg₂ _ (congrArg (fun g => aside Table.law (Prog.serve g A _)) (funext₂ ?_)) (funext fun r => ?_))
  · rintro (x | x) s <;> rfl
  · rw [verdictOn, ← bind_pure_comp]
theorem outer_eq (A : Player R (Bytes × Sig)) : outer C N A = sample (ideal Stock.key) >>= fun key =>
    A.serve (outerHost C N key) ({}, {}, 0) >>= fun r => (verdictOn key r).via fun z => post (.inl z) := by
  rw [outer]
  refine congrArg _ (funext fun key => congrArg₂ _ (congrArg (fun g => Prog.serve g A _) (funext₂ ?_)) (funext fun r => ?_))
  · rintro (x | x) s <;> rfl
  · rw [verdictOn, via_map, via_accepts', ← bind_pure_comp]; simp only [via_call]
theorem run_outer (h : Host R) (A : Player R (Bytes × Sig)) : run h (outer C N A) = sample (ideal Stock.key) >>= fun key =>
    aside Table.law (Prod.fst <$> (A.serve (outerHost C N key) ({}, {}, 0)).serve (hostOf h) {}) >>= verdictOn key := by
  rw [run_eq, outer_eq]
  simp only [← aside_then]
  simp only [aside, serve_seq, serve_sample, serve_map, hashes_served, _root_.map_bind, bind_map_left, Functor.map_map]

theorem game_same (ok : p.Ok) (hC : #C ≤ p.f) (A : Player R (Bytes × Sig)) : (run (realBoard C C') (outer C N A)).Same (game C C' N A) := by
  rw [run_outer, game_eq]
  refine Prog.Same.right _ fun key => Prog.Same.left (Prog.Same.map (Prog.Same.serve ?_ _ _) _) _
  rw [serve_serve_pair, Functor.map_map]
  exact serve_abs_inv Prod.fst (Tied C N key) (step_real C' ok hC) A (({}, {}, 0), {}) ⟨Kept.first ok hC, Matches.first, fun _ => rfl⟩

/-! ## Counts -/
theorem costs_early {Q : Type} {Y : Q → Type} {c : Q → ℕ} {g : Bytes → Prog Q Y Out} (hg : ∀ z, Costs c (g z) 0) (key : Key) (d : Code p α)
    (V : Vault p) : Costs c (d.serve (early g key) V) 0 := by
  refine Costs.serve (c := fun _ => 0) ?_ (Costs.zero d 0) V
  rintro (z | z) V
  · exact (hg z).map
  · exact Costs.ite (Costs.sample _ _) trivial
/-- The caller makes a call of `Hash` for each such call of the adversary, and at most one message for each other call. -/
theorem costs_outer {c : Bytes ⊕ Post R → ℕ} {c' : Bytes ⊕ Move R → ℕ} (h₀ : ∀ z, c (.inl z) = 0) (h₁ : ∀ a x, c (.inr (.fix a x)) = 0)
    (h₂ : ∀ z, c (.inr (.hash z)) ≤ c' (.inr (.hash z))) (h₃ : ∀ j l J x a b, c (.inr (.send j l J)) ≤ c' (.inr (.call x a b)))
    {A : Player R (Bytes × Sig)} {n} (hA : Costs c' A n) : Costs c (outer C N A) n := by
  have hz (z) : Costs c (post (R := R) (.inl z)) 0 := Costs.call (h₀ z).le
  rw [outer_eq]
  refine (Costs.sample _ 0).bind (fun key => Costs.bind (Costs.serve ?_ hA _)
    (fun r => Costs.via (c := fun _ => 0) hz (Costs.zero _ 0)) (b := 0) le_rfl) (by omega)
  rintro (z | z | ⟨x, named, marks⟩) ⟨W, V, y⟩
  · exact (hz z).map.le (Nat.zero_le _)
  · exact (Costs.call (h₂ z)).map
  · rw [outerHost, outerMove_call]
    refine Costs.ite ((costs_early hz key _ V).bind (fun o => Costs.bind (a := 0) ?_ (fun _ => ?_) (zero_add _).le) (zero_add _).le) trivial
    · cases rounds x o.1.1 with
      | none => trivial
      | some a => exact Costs.call (h₁ ..).le
    · rcases target o.1.2 _ with _ | ⟨⟨j, l⟩, r⟩
      · trivial
      · exact (Costs.call (h₃ ..)).map

theorem _root_.MoulinCores.Wire.stepOuter : StepOuter := fun _ _ C C' N A ok hC => by
  refine ⟨?_, fun h h' m hA => ⟨costs_iff.1 (costs_outer C N ?_ ?_ ?_ ?_ (costs_iff.2 hA.2.1)),
    costs_iff.1 (costs_outer C N ?_ ?_ ?_ ?_ (costs_iff.2 hA.2.2))⟩⟩
  · rw [← World.rom_pr, ← World.rom_pr]; exact ((game_same C C' N ok hC A).pr _).ge
  all_goals intros; first | rfl | exact Nat.zero_le _

/-! ## The translator -/
theorem costs_aside {Q : Type} {Y : Q → Type} {c : Q → ℕ} {d : With (R := R) Q Y α} {n}
    (h : Costs (Sum.elim c fun _ => 0) d n) : Costs c (aside Table.law d) n := by
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | z) T
  · exact (Costs.call le_rfl).map
  · simp only [keeps]; split
    · trivial
    · exact (Costs.sample _ _).map
section
variable {Q : Type} {Y : Q → Type} {c : Q → ℕ}
theorem costs_look (z : Table R) : Costs (Sum.elim c fun _ => 0) (look (A := Y) z) 0 := Costs.call le_rfl
theorem costs_fake (σ : Setting R) (M j l) : Costs (Sum.elim c fun _ => 0) (fake (A := Y) C C' σ M j l) 0 := by
  refine Costs.bind (a := 0) (b := 0) ?_ (fun sχ => (Costs.sample _ 0).bind (b := 0) (fun u => ?_) le_rfl) le_rfl
  · cases l with
    | release a v => exact (costs_look _).bind (fun _ => (costs_look _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
    | _ => trivial
  · have cv (m) : Costs (Sum.elim c fun _ => 0) (cover (A := Y) C' σ sχ.1 j l m) 0 := by
      cases l with
      | release a v =>
        simp only [cover]; split
        · exact (costs_look _).bind (fun _ => (costs_look _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
        · trivial
      | _ => trivial
    exact Costs.ite trivial ((cv _).bind (fun _ => Costs.pure _ 0) le_rfl)
end
/-- A move costs one call of the game, four calls of `H`, and one more call of the game. -/
theorem costs_relay {c : Bytes ⊕ Call p → ℕ} {u w : ℕ} (hu : ∀ z, c (.inl z) ≤ u) (hw : ∀ x, c (.inr x) ≤ w) (x named marks) (s : Desk R × Notes R) :
    Costs (Sum.elim c fun _ => 0) (relay C C' N (.call x named marks) s) (4 * u + 2 * w) := by
  obtain ⟨W, M⟩ := s
  rw [relay]
  refine Costs.ite (Costs.bind (a := w) (b := 4 * u + w) (Costs.call (hw x)) (fun r' => Costs.bind (a := u * 4) (b := w) ?_ (fun o => ?_) (by omega))
    (by omega)) trivial
  · refine Costs.via ?_ ((step_hashes C N x W.book).times u)
    rintro (z | z)
    · exact Costs.call (by simpa using hu z)
    · trivial
  · obtain ⟨r, B⟩ := o
    dsimp only
    split
    · next j l req _ =>
      refine (costs_fake C C' _ _ j l).bind (b := w) (fun o => ?_) (by omega)
      cases l with
      | release a v => exact Costs.ite (Costs.bind (a := w) (b := 0) (Costs.map (Costs.call (hw _))) (fun _ => trivial) le_rfl) trivial
      | _ => trivial
    · trivial
theorem costs_translate {c : Bytes ⊕ Call p → ℕ} {u w : ℕ} (hu : ∀ z, c (.inl z) ≤ u) (hw : ∀ x, c (.inr x) ≤ w) {c' : Bytes ⊕ Move R → ℕ}
    (h₁ : ∀ z, u ≤ c' (.inl z)) (h₂ : ∀ x a b, 4 * u + 2 * w ≤ c' (.inr (.call x a b))) {A : Player R α} {n} (hA : Costs c' A n) :
    Costs c (translate C C' N A) n := by
  refine Costs.map (costs_aside (Costs.serve ?_ hA _))
  rintro (z | z | ⟨x, named, marks⟩) s
  · exact Costs.map (Costs.call ((hu z).trans (h₁ z)))
  · refine Costs.ite (Costs.map ?_) trivial
    cases s.2.set z with
    | none => exact (costs_look _).le (Nat.zero_le _)
    | some v => trivial
  · exact (costs_relay C C' N hu hw x named marks s).le (h₂ ..)

theorem _root_.MoulinCores.Wire.translatorCalls : TranslatorCalls := fun _ _ C C' N _ A h h' m hA => by
  refine ⟨costs_iff.1 (costs_translate C C' N (u := 1) (w := 0) (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_
      ((costs_iff.2 hA.1).add ((costs_iff.2 hA.2.2).times 4))),
    costs_iff.1 (costs_translate C C' N (u := 0) (w := 1) (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_ ((costs_iff.2 hA.2.2).times 2))⟩
  all_goals intros; simp

end MoulinCores.Wire.Outer
