import Refine.GlazeLevers.Marked
import Refine.GlazeLevers.Witness.Signer
/-! # Witness: a hosted load owes a write, is written, and serves a call -/
noncomputable section
namespace Refine.GlazeLevers.Marked
open Aeneas Aeneas.Std Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite)
open Aeneas.Std.WP
open Glaze (Words64)
open Sign

theorem taken (l : Loaded) (ps f) : (l.mark ps f).2.written (l.mark ps f).1 = (.ok (), { (l.mark ps f).2 with owed := false }) := by
  rw [GlazeSamples.Loaded.written, if_pos ⟨rfl, rfl, rfl⟩]
theorem hosted [Ext] (w : Words64) {L l} (hL : IsLoaded L l) : ∃ m L D l, Hosted m L D ∧ IsLoaded L l ∧ ¬ l.owed := by
  have laws := (GlazeSamples.Main.stored.1 w).1
  obtain ⟨⟨W, L₁⟩, -, hW, h₁⟩ := spec_imp_exists (laws.mark (Slice.new _) (Slice.new _) hL (fun _ h => by cases h) rfl)
  obtain ⟨⟨x, L₂⟩, e, q, h₂⟩ := spec_imp_exists (laws.written h₁ hW)
  rw [taken] at q h₂
  have o : (l.mark (nats (Slice.new Usize).val) ((Slice.new U64).val.map (·.val ≠ 0))).2.owed := rfl
  generalize (l.mark _ _).2 = l₁ at h₁ h₂ o
  obtain rfl : x = .Ok () := by
    rcases x with _ | _
    · rfl
    · cases q
  exact ⟨_, L₂, _, _, .write (.owing (D := []) h₁ o rfl) e, h₂, nofun⟩
theorem used [Ext] (w : Words64) {g A Φ K} (P : GlazeLasting.Sign.Premises g A Φ K) {L l} (hL : IsLoaded L l) : ∃ r L', Used L l r L' := by
  have S := Main.signed w g A Φ K P
  obtain ⟨s, -, I⟩ := spec_imp_exists S.1
  have on : GlazeLevers.Sign.Signer.On ⟨none, none⟩ (GlazeJoined.keyOf g A K) l := fun _ h => by cases h
  have h := (S.2 s _ I).2.2 L l hL on .end trivial
  simp only [GlazeLevers.Sign.Ask.call', GlazeLevers.Sign.Signer.step] at h
  obtain ⟨⟨y, s', L'⟩, run, -⟩ := Sign.Marked.gives h
  exact ⟨y, L', g, A, Φ, K, s, _, s', .end, P, I, hL, on, trivial, run⟩
theorem reached (w : Words64) : ∃ (_ : Ext) (m : ℕ) (L : _) (D : _) (l : Loaded), Hosted m L D ∧ IsLoaded L l ∧ ¬ l.owed ∧ ∃ r L', Used L l r L' := by
  obtain ⟨met, rows⟩ := Sign.met w
  obtain ⟨r, hr, hf, hn⟩ := rows 201 (by simp)
  obtain ⟨X, g, A, Φ, K, -, -, -, L, l, -, -, -, -, -, -, P, -, -, hL, -⟩ := met r hr hf
  obtain ⟨m, L', D, l', a, b, c⟩ := hosted w hL
  exact ⟨X, m, L', D, l', a, b, c, used w P b⟩

end Refine.GlazeLevers.Marked
