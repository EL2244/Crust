import Refine.Flat.Proof.Steps
/-! # Loops against steps, with the range at any place of the state -/
namespace Refine.Flat
open Aeneas Aeneas.Std Result ControlFlow Rust

variable {α' ε τ σ A O B β S P : Type} {Rep' : τ → σ → Prop → Prop} {res' : β → core.result.Result α' ε} {rd' : β → τ}
  {R' : β → α' → B → Prop}

/-- A loop on 0..n whose turn i stands for the step a, whose value o moves the state y to next i y o. run i is what is
left before turn i, and pack lays out the range and the rest of the state. -/
theorem steps_packed (pack : Span → S → P) (span : P → Span) (hp : ∀ it st, span (pack it st) = it)
    (body : P → Result (ControlFlow P β)) (n : Usize) (a : Soft σ O) (next : ℕ → A → O → A) (run : ℕ → A → Soft σ B)
    (I : S → A → σ → Prop → Prop) (hrun : ∀ i < n.val, ∀ y, run i y = a >>= fun o => run (i + 1) (next i y o))
    (hs : ∀ (i : Usize) it it' st y s m, i.val < n.val → nextOf it = ok (some i, it') → I st y s m →
      body (pack it st) ⦃ r => (∃ st' o s' m', r = cont (pack it' st') ∧ a s = some (o, s', m') ∧
        I st' (next i y o) s' (m ∨ m')) ∨ ∃ o e, r = done o ∧ res' o = .Err e ∧ a s = none ⦄)
    (hd : ∀ it it' st y s m, nextOf it = ok (none, it') → I st y s m →
      body (pack it st) ⦃ r => ∃ o, r = done o ∧ Agrees Rep' m (R' o) (res' o) (rd' o) (run n.val y s) ⦄)
    {st : S} {y : A} {s : σ} {m : Prop} (h0 : I st y s m) :
    loop body (pack ⟨0#usize, n⟩ st) ⦃ o => Agrees Rep' m (R' o) (res' o) (rd' o) (run 0 y s) ⦄ := by
  refine loop.spec_decr_nat (fun x => n.val - (span x).start.val) (fun x => ∃ it st' y' s' m', x = pack it st' ∧ it.end = n ∧
    it.start.val ≤ n.val ∧ I st' y' s' m' ∧ ∀ o, Agrees Rep' m' (R' o) (res' o) (rd' o) (run it.start.val y' s') →
      Agrees Rep' m (R' o) (res' o) (rd' o) (run 0 y s)) _ _ _ ?_ ⟨_, st, y, s, m, rfl, rfl, Nat.zero_le _, h0, fun _ => id⟩
  rintro _ ⟨it, st', y', s', m', rfl, h1, h2, h3, h4⟩
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    have hi : it.start.val < n.val := ‹_›
    refine WP.spec_mono (hs _ it it' st' y' s' m' hi e h3) ?_
    rintro _ (⟨st'', o, s'', m'', rfl, e3, h5⟩ | ⟨o, err, rfl, e3, e4⟩)
    · refine ⟨⟨it', st'', _, s'', _, rfl, e2, by omega, h5, fun o' h => h4 o' ?_⟩, by simp only [hp]; omega⟩
      rw [hrun _ hi]
      exact Agrees.after e3 (e1 ▸ h)
    · exact h4 o (by rw [hrun _ hi, e3]; exact Agrees.err.2 (Soft.bind_none e4 _))
  · obtain ⟨rfl, -⟩ := e1
    refine WP.spec_mono (hd it it' st' y' s' m' e h3) ?_
    rintro _ ⟨o, rfl, h⟩
    exact h4 o (by rwa [show it.start.val = n.val by omega])

end Refine.Flat
