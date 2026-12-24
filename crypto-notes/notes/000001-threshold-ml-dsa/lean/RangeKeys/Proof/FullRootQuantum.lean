import RangeKeys.Proof.FullRootRelays
import RangeKeys.Proof.FullQuantum
/-! # The reductions under a root as quantum programs -/
noncomputable section
namespace RangeKeys.FullRoot
open Common Common.Hop NilasRoot RangeKeys.Root Classical Finset Function
variable {G : Setting} {X : Full.Dealing G} {Q I' α' T : Type} {R : Q → Type}

theorem small_fin {β : Type} [Fintype β] {M : ℕ} (h : Fintype.card β ≤ M) : Nonempty (β ↪ Fin M) :=
  Function.Embedding.nonempty_of_card_le (by simpa using h)
theorem small_join {h Z₀ root holds} {kinds₀ : List Type} (u : Uniform Z₀.ν kinds₀) :
    Hop.Small Sum.isLeft (Two (under G X h Z₀ root holds).all.V (under G X h Z₀ root holds).game.R) := by
  obtain ⟨M₀, s₀⟩ := Widen.small_of_uniform u
  refine ⟨Fintype.card Out + Fintype.card (Dig × Cover G) + Fintype.card (X.Bits × Op) + M₀, ?_⟩
  rintro ((z | z | z | z) | x) hx
  · exact small_fin (β := Out) (by omega)
  · obtain ⟨e⟩ := s₀ z rfl
    exact ⟨e.trans (Fin.castLEEmb (by omega))⟩
  · exact small_fin (β := Dig × Cover G) (by omega)
  · exact small_fin (β := X.Bits × Op) (by omega)
  · exact nomatch hx
variable {E : Fin G.f ↪ Party G} {w : ℕ}
theorem under_of [Nonempty α'] (hG : G.Fit E w) {h Z₀ root holds} {kinds₀ : List Type} {w₀ : ℕ} (u : Uniform Z₀.ν kinds₀)
    (hr : root.toChallenger.Works false (fun z => true || z.isLeft) w₀) {o' : Q → Bool} {F : RangeKeys.Adversary G → I' → Prog Q R α'}
    {fits : T → Prop} {Z : Type} {V : Z → Type} {ans : T → (x : RangeKeys.Move G) → Prog (Q ⊕ Z) (Two R V) x.Reply} {k n c : ℕ}
    (hP : Solver.Prepared o' F fits ans k n c) :
    SolvesUnder (X := X) E h Z₀ root holds o' F fits kinds₀ k ((w₀ + G.D * w) * k + 8 * n) c := by
  obtain ⟨σ, ν, first, host, last, data, rfl, hR⟩ := hP
  obtain ⟨J, f, hh⟩ := hr
  simp only [within_iff] at f hh
  let Y := under G X h Z₀ root holds
  have ha (i x c m) : Ends false (fun _ => true) (approves (Y := Y) i x c m) (G.D * w) fun _ => True := by
    unfold approves; split_ifs
    · refine Ends.bind (b := 0) ((ends_of_all (calls_onH ?_) (NilasRoot.leaves_true _)).weak) ?_
      · exact .bind (b := 0) (.each fun _ => hG.calls.2.2 ..) fun _ => .pure _ 0
      · rintro (_ | f) - <;> trivial
    · trivial
  have r1 := (Full.relays (X := X) E).comp hR
  have r2 := translate_relays.comp r1
  have r3 := (toLeaf_relays (Y := Y) (fun o _ => o.2) u ha f hh).comp r2
  have red := r3.reduction (small_join u)
  rw [show kinds₀ ++ ([] ++ ([X.Bits × Op] ++ Solver.kinds G)) = kinds₀ ++ (X.Bits × Op) :: Solver.kinds G by simp,
    show (w₀ + G.D * w) * k + (1 + 1) * (0 * k + (1 + 1) * (0 * k + (1 + 1) * n)) = (w₀ + G.D * w) * k + 8 * n by ring] at red
  have e : (fun A => Layer.run ⟨σ, _, _, ν, first, host, last⟩ (Full.toBase E (asFull ((toLeaf Y Prod.fst fun o _ => o.2).run A)))) =
      ((toLeaf Y Prod.fst fun o _ => o.2).comp ((translate G X).comp ((Full.relay E X).comp ⟨σ, _, _, ν, first, host, last⟩))).run := by
    funext A
    rw [Hop.composes, Hop.composes, Hop.composes, translate_run, Full.toBase_relay]
  exact ⟨((toLeaf Y Prod.fst fun o _ => o.2).comp ((translate G X).comp ((Full.relay E X).comp ⟨σ, _, _, ν, first, host, last⟩))),
    _, _, fun t : (toLeaf Y Prod.fst fun o _ => o.2).σ × Unit × Full.Shown G X × T => t.2.2.2, _, e ▸ red⟩
theorem solvers : Solvers := fun _ _ _ _ _ _ _ _ _ _ W m hG u hr =>
  ⟨fun _ i => under_of hG u hr (Solver.prepared_euf hG i), under_of hG u hr (Solver.prepared_msis hG m), fun τ =>
    ⟨under_of hG u hr (Solver.prepared_key hG W m τ), under_of hG u hr (Solver.prepared_sis hG W m τ)⟩⟩
end RangeKeys.FullRoot
