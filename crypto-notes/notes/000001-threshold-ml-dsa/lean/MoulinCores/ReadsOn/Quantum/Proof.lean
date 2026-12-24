import MoulinCores.ReadsOn.Quantum.Statement
import MoulinCores.Proof.Many
import Fips204.ReadsOn.Parts.Proof
noncomputable section
namespace MoulinCores.ReadsOn.Quantum
open Common Common.KeyOnly Common.Hop Classical _root_.ReadsOn
open Common.KeyOnly.ReadsOn (serve_const lazy_decide)
open _root_.ReadsOn.Parts (quantum_of)

/-- The step under one key, for moves with at most w calls on states that meet Inv. -/
theorem under_key {X σ : Type} {R : X → Type} {start : σ} {whole : Key → (x : X) → σ → P (R x × σ)} {New : σ → Bytes → Prop}
    {A : Prog (Bytes ⊕ X) (Two (fun _ => Out) R) (Bytes × Sig)} {v : Gains} {m w : ℕ} {G : P Prop}
    (host : Key → (x : Bytes ⊕ X) → σ → P (Two (fun _ => Out) R x × σ)) (reads : ∀ k z s, host k (.inl z) s = (·, s) <$> call z)
    (moves : ∀ k x s, host k (.inr x) s = whole k x s)
    (e : G = do
      let key ← sample (ideal Stock.key); let r ← A.serve (host key) start
      pure ((← accepts call 55 key.pub.pk r.1.1 r.1.2) ∧ New r.2 r.1.1))
    (Inv : σ → Prop) (i : Inv start) (hw : 4 ≤ w)
    (kept : ∀ k x s, Inv s → Costs (fun _ => 1) (whole k x s) w ∧ Leaves (Inv ·.2) (whole k x s))
    (b : v.Bounds Sum.isLeft fun _ : Unit => A) (sends : Sends Sum.isLeft (fun _ : Unit => A) m) :
    (underKey start whole New).chance (fun _ => A) = Pr G ∧
      WithinGames (underKey start whole New) alone Sum.isLeft (fun _ => A) (Pr G + max 0 (v.search 1 (w * (m + 2)) (1 / 2 ^ 425))) := by
  have same : (underKey start whole New).chance (fun _ => A) = Pr G := by
    rw [underKey, chance_on]
    refine .trans (congrArg (fun h => (lazy _ (Hop.play _ h _ _) _ true).toReal) (funext₂ fun x u =>
      (?_ : _ = (fun r => (r.1, u.1, r.2)) <$> host u.1 x u.2))) ?_
    · cases x
      · rw [reads]; rfl
      · rw [moves]
    rw [e, Pr, Ladder.law_eq_lazy, ← lazy_decide]
    congr 3
    simp only [Hop.play, _root_.map_bind, bind_map_left, serve_const host, bind_pure_comp, Functor.map_map]
    congr!
  refine ⟨same, within_gains (Γ := underKey start whole New) alone (fun x s hx => ?_) b
    ((owns _ _ _ _ _ _ _ _ (underKey start whole New) Sum.isLeft _ _ m sends).1 (fun s => Inv s.2) w ⟨fun _ _ _ => i, fun x s hx hs => ?_, fun o s _ => ?_⟩) same.le⟩
  · cases x with
    | inl y => exact ⟨.ask (.inr y) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    | inr c => cases hx
  · cases x with
    | inl y => exact absurd rfl hx
    | inr c => exact spends_lowered (Law.spends_map.2 (spends_of (costs_iff.1 (kept s.1 c s.2 hs).1) (kept s.1 c s.2 hs).2))
  · exact calls_lowered (Law.calls_map.2 ((Prog.Calls.accepts (k := 1) .call_one 55 _ _ _).mono (by omega)).law)

theorem step : Step := fun _ C N A _ _ b s => under_key (oneHost C N) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (game_whole C N A) (fun _ => True) trivial le_rfl
  (fun k x t _ => ⟨costs_whole C N k x t, Hop.leaves_true _⟩) b s
theorem numbers_of (u : QuantumNumbers) : Numbers := fun p C N F q d h m W a a₁ a₂ a₃ a₄ c s a₅ a₆ a₇ a₈ =>
  quantum_of (step p C N (F.shadow ()) _ m ((meets _ _ _ _ Sum.isLeft).2 F q d h c) s).2 (u p C N F q d h m W a a₁ a₂ a₃ a₄ c s a₅ a₆ a₇ a₈)
theorem ends_of (u : QuantumEnds) : Ends := fun p C N F q d h m W D E a₁ a₂ a₃ a₄ c s a₅ a₆ a₇ a₈ a₉ e =>
  quantum_of (step p C N (F.shadow ()) _ m ((meets _ _ _ _ Sum.isLeft).2 F q d h c) s).2 (u p C N F q d h m W D E a₁ a₂ a₃ a₄ c s a₅ a₆ a₇ a₈ a₉ e)
end MoulinCores.ReadsOn.Quantum
