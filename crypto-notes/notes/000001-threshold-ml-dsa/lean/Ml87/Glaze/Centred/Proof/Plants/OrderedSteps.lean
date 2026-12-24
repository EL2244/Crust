import Ml87.Glaze.Centred.Proof.Plants.OrderedLate
-- A copy of `Glaze.Centred.Proof.Plants.OrderedSteps` at the constants of ML-DSA-87.
/-! # Calls in order: the rounds of a party -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {n : Numbers} {Qr : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ}
variable {L : Lists Γ} {g : Top π D test} {P : Party Γ.ρ → Run π Γ.ρ → Prop} {s : State π D R R₀} {i : Party Γ.ρ} {run : ℕ} {r : Run π Γ.ρ} {f : Folder}

variable (test C U n Qr z u X i run) in
abbrev Acts {α : Type} (p : Lead π Γ α) := Runs (V := Act.Ans) (fun o => joint (D := D) (R := R) test C U n Qr 0 5 z u X (.act i run o))
  (fun o => joint test C U n Qr 1 5 z u X (.act i run o)) (Sound C) p
theorem ok_via {p : Lead π Γ α} {G} (h : Acts test C U n Qr z u X i run p s G) : Ok test C U n Qr z u X (p.via fun o => call (R := Inner.Ans) (.act i run o)) s G := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => exact ⟨h.1, fun r hr e => ih r.1 (h.2 r hr e)⟩
theorem acts {x : Act π Γ} {G} (h : Ok test C U n Qr z u X (call (R := Inner.Ans) (.act i run x)) s G) : Acts test C U n Qr z u X i run (act x) s G := h
/-- One public read for each party. -/
theorem acts_reads (h : Mid C L g P s) (hi : i ∉ C) {y : Party Γ.ρ → Lead π Γ Dig} {p : Party Γ.ρ → Ora₅ π Γ.ρ}
    (one : ∀ l s, Mid C L g P s → Acts test C U n Qr z u X i run (y l) s fun a s' => Mid C L g P s' ∧ Stays s s' ∧ digestAt s'.2.1.2 (p l) = some a) :
    Acts test C U n Qr z u X i run (each _ y) s fun d s' => Mid C L g P s' ∧ (∀ l, digestAt s'.2.1.2 (p l) = some (d l)) ∧ Stays s s' :=
  Runs.each (I := fun _ s => Mid C L g P s) (G := fun l a s => digestAt s.2.1.2 (p l) = some a) (K := Stays) (fun _ _ _ => .trans) .refl
    (fun l a s s' k e => by generalize p l = q at e ⊢; cases q <;> first | exact k.2 _ _ e | cases e) (fun l s h => (one l s h).mono fun _ _ k => ⟨k.1, k.2.2, k.2.1⟩) h
variable (C g P i r f) in
/-- The end of a round. -/
def Ended (y : Said₅ π Γ × Option (Run π Γ.ρ) × Folder) (s : State π D R R₀) : Prop :=
  (∃ L, Mid C L g P s ∧ ∀ r' ∈ y.2.1, Held L s.1 i r' ∧ r'.cm = r.cm) ∧ y.2.2.loaded = f.loaded ∧ ∀ o, y.1 ≠ .inner o
theorem ended (h : Mid C L g P s) : Ended C g P i r f (.quiet, none, f) s := ⟨⟨L, h, by simp⟩, rfl, by simp⟩
variable (h : Mid C L g P s) (hi : i ∉ C) (held : Held L s.1 i r) (apart : ∀ r', P i r' → r'.cm ≠ r.cm)
include h hi held apart
theorem acts_two (cms ps) : Acts test C U n Qr z u X i run (forward i r f (.two cms ps)) s (Ended C g P i r f) := by
  simp only [forward]; split
  swap; · exact ended h
  next e =>
  refine (acts (ok_take h hi _ _)).seq fun ok s₁ ⟨h₁, k₁, _⟩ => ?_
  split
  swap; · exact ended h₁
  refine (acts (ok_read h₁ hi _)).seq fun sid s₂ ⟨h₂, k₂, v⟩ => ?_
  have held := held.calm (k₁.trans k₂).1.toCalm
  refine (acts (ok_greet (r := { r with round := 3, cms, sid }) h₂ hi held.tossed (held.two e.1) e.2 v apart rfl)).seq fun _ _ k => (acts k).seq fun _ _ k => ?_
  exact ⟨⟨L, k.1, by rintro _ ⟨⟩; exact ⟨k.2, rfl⟩⟩, rfl, by simp⟩
theorem acts_three (coins same) : Acts test C U n Qr z u X i run (forward i r f (.three coins same)) s (Ended C g P i r f) := by
  simp only [forward]; split
  swap; · exact ended h
  next e =>
  refine (acts_reads (p := fun l => .coin l (coins l)) h hi fun l s h => acts (ok_read h hi _)).seq fun d s₁ ⟨h₁, v₁, k₁⟩ => ?_
  refine (acts (ok_meet h₁ hi ((held.calm k₁.1.toCalm).three e).1 _)).seq fun ok s₂ ⟨h₂, k₂, met⟩ => ?_
  split
  swap; · exact ended h₂
  next c =>
  refine (acts (ok_read h₂ hi _)).seq fun ⟨rho, salt⟩ s₃ ⟨h₃, k₃, v₃⟩ => (acts (ok_read h₃ hi _)).seq fun A s₄ ⟨h₄, k₄, v₄⟩ => ?_
  obtain ⟨o, ⟨y, hy, cms⟩, new⟩ := (held.calm (k₁.trans (k₂.trans (k₃.trans k₄))).1.toCalm).three e
  refine (acts (ok_draw (r := { r with round := 4, salt, a := (rho, A) }) h₄ hi apart o ((k₃.trans k₄).1.met (met c.2)) new hy cms
    (fun l => (k₂.trans (k₃.trans k₄)).2 _ _ (c.1 l ▸ v₁ l)) (k₄.2 _ _ v₃) v₄)).seq fun ok s₅ ⟨h₅, mine, un, _, ps⟩ => ?_
  split
  swap; · exact ended h₅
  next c =>
  refine (acts (ok_commit (r := { r with round := 4, salt, a := (rho, A) }) h₅ hi apart mine (ps c) un)).seq fun com s₆ ⟨h₆, mine, md, ch, sh, told⟩ => ?_
  refine (Runs.each (I := fun k s => Mid C L g P s ∧ Calm s₆.1 s.1 ∧ ∀ l : Party Γ.ρ, (r.sid, i, l) ∈ s.1.told → l.val < k) (G := fun _ _ _ => True) (K := fun _ _ => True)
    (fun _ _ _ _ _ => trivial) (fun _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun l s ⟨h, k, t⟩ => ?_) ⟨h₆, (Idle.refl _).toCalm, fun l a => (told l a).elim⟩).seq
    fun _ s₇ ⟨⟨h₇, k, _⟩, _⟩ => ?_
  swap
  · split
    · next a =>
      refine (acts (ok_agree (r := { r with round := 4, salt, a := (rho, A) }) h hi (by simpa only [Mach.Mine, k.owner, k.seed] using mine) (by simp [k.made, md]) (ne_of_mem_erase a) fun b => lt_irrefl _ (t l b))).mono
        fun _ s' ⟨h', k', t'⟩ => ⟨⟨h', k.trans k', fun j b => ?_⟩, trivial, trivial⟩
      rcases t' ▸ b with b | b
      · cases b; omega
      · exact (t j b).trans (Nat.lt_succ_self _)
    · exact ⟨⟨h, k, fun j b => (t j b).trans (Nat.lt_succ_self _)⟩, trivial, trivial⟩
  · refine ⟨⟨L, h₇, ?_⟩, rfl, by simp⟩
    rintro _ ⟨⟩
    exact ⟨Held.calm ⟨tossed_of (s := s₆) h₆.neat mine.1, by simp, by simp, fun _ => ⟨mine, md, ch, sh⟩, by simp⟩ k, rfl⟩
theorem acts_four (coms a) : Acts test C U n Qr z u X i run (forward i r f (.four coms a)) s (Ended C g P i r f) := by
  simp only [forward]; split
  swap; · exact ended h
  next e =>
  obtain ⟨mine, md, ch, sh⟩ := held.four e
  refine (acts (ok_check h hi apart mine (by simp [md]) ch _)).seq fun ok s₁ ⟨h₁, mine, m₁, s₁', all⟩ => ?_
  split
  swap; · exact ended h₁
  next c =>
  refine (acts (ok_open (r := { r with round := 5, coms }) h₁ hi apart mine (m₁ ▸ md) c.1 (s₁' ▸ sh) (m₁ ▸ all c.2) rfl)).seq fun _ _ k => ?_
  exact ⟨⟨_, k.1, by rintro _ ⟨⟩; exact ⟨k.2, rfl⟩⟩, rfl, by simp⟩
theorem acts_five (ops) : Acts test C U n Qr z u X i run (forward i r f (.five ops)) s (Ended C g P i r f) := by
  simp only [forward]; split
  swap; · exact ended h
  next e =>
  refine (acts_reads (p := fun l => .commit r.sid l (ops l)) h hi fun l s h => acts (ok_read h hi _)).seq fun d s₁ ⟨h₁, v₁, k₁⟩ => ?_
  split
  swap; · exact ended h₁
  next v t out =>
  obtain ⟨c, out⟩ : (∀ l, d l = r.coms l) ∧ outcome r.a.2 ops = some (v, t) := by split at out <;> simp_all
  refine (acts (ok_read h₁ hi _)).seq fun lst s₂ ⟨h₂, k₂, v₂⟩ => (acts (ok_read h₂ hi _)).seq fun kid s₃ ⟨h₃, k₃, v₃⟩ => ?_
  refine (acts (ok_store h₃ hi apart (held.calm (k₁.trans (k₂.trans k₃)).1.toCalm) e (fun l => (k₂.trans k₃).2 _ _ (c l ▸ v₁ l)) out (k₃.2 _ _ v₂) v₃)).seq
    fun _ s₄ ⟨h₄, sg⟩ => (acts (ok_sign h₄ hi sg)).seq fun _ _ k => ⟨⟨L, k, by simp⟩, rfl, by simp⟩
theorem acts_forward (y) : Acts test C U n Qr z u X i run (forward i r f y) s (Ended C g P i r f) := by
  cases y
  exacts [acts_two h hi held apart .., acts_three h hi held apart .., acts_four h hi held apart .., acts_five h hi held apart .., ended h, ended h]

end Glaze.Game.Generated.Plants.Order
