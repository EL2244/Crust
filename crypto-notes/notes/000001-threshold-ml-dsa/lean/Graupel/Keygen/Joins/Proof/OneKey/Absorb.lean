import Graupel.Keygen.Joins.Proof.OneKey.Steps
/-! # A call of the exchange becomes one move at most -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey
open Classical Function Common Common.Channels Whole MoulinUnaided _root_.Graupel.Keygen.Joins
open MoulinUnaided.Joined (serve_calls)
open Links.Join (asks Fewer)

section
variable {Q β : Type} {R : Q → Type} {c c' : Q → Bool} {p : Prog Q R β} {m d : ℕ}
theorem calls_or (a : Law.Calls c p m) (b : p.Calls c' d) : Law.Calls (fun x => c x || c' x) p (m + d) := by
  induction p generalizing m d with
  | ret _ => trivial
  | draw _ _ ih => exact fun v h => ih v (a v h) (b v)
  | ask x k ih =>
    have a₁ := a.1; have b₁ := b.1
    have e : (c x).toNat ≤ (c x || c' x).toNat ∧ (c' x).toNat ≤ (c x || c' x).toNat ∧ (c x || c' x).toNat ≤ (c x).toNat + (c' x).toNat := by
      cases c x <;> cases c' x <;> decide
    exact ⟨by dsimp only; omega, fun r => Law.calls_mono (ih r (a.2 r) (b.2 r)) (by dsimp only; omega)⟩
theorem toNat_le {a b : Bool} (h : a → b) : a.toNat ≤ b.toNat := by revert h; cases a <;> cases b <;> simp
end
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α K₀ P : Type} {κ : Capsule K₀}
  {σ : Slots} {F : Opener κ σ P J.late.Hist α} {Q : ℕ} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) {H : K₀ → P × Fin σ.U × κ.CT → Key} (A : Adversary loads F Q H)
omit [Fintype K₀] [Inhabited K₀] in
theorem fewer_absorbed {o : Own.Ask J loads (real F H) Q (Crossed.Asks J.plan κ σ (Sender J κ)) → Bool}
    {o' : Own.Ask J loads (ideal F party G H) Q (Crossed.Side J.plan) → Bool}
    (pub : ∀ z, o' (.inl (.inl (.base (.inl (.pub z))))) → o (.inl (.inl (.base (.inl (.pub z))))))
    (name : ∀ z, o' (.inl (.inl (.base (.inl (.name z))))) → o (.inl (.inl (.base (.inl (.name z))))))
    (within : ∀ s z, o' (.inl (.inl (.base (.inl (.within s (.inr z)))))) → o (.inl (.inl (.base (.inl (.within s (.inr z)))))))
    (later : ∀ z, o' (.inl (.inl (.base (.inl (.later (.inl z)))))) → o (.inl (.inl (.base (.inl (.later z))))))
    (inner : ∀ z, o' (.inl (.inl (.base (.inr z)))) → o (.inl (.inl (.base (.inr z)))))
    (start : ∀ j z, o' (.inl (.inl (.start j z))) → o (.inl (.inl (.start j z))))
    (begin : ∀ j z, o' (.inl (.inl (.begin j z))) → o (.inl (.inl (.begin j z))))
    (reply : ∀ a b c d e, o' (.inl (.inl (.reply a b c d e))) → o (.inl (.inl (.reply a b c d e))))
    (pass : ∀ a b c, o' (.inl (.inl (.pass a b c))) → o (.inl (.inl (.pass a b c))))
    (hash : ∀ z, o' (.inl (.inl (.G z))) → o (.inl (.inl (.G z))))
    (key : ∀ a b c d, o' (.inl (.inl (.key a b c d))) → o (.inl (.inl (.key a b c d))))
    (small : ∀ z, o' (.inl (.inr z)) → o (.inl (.inr z)))
    (more : ∀ y z, o' (.inl (.inl (.base (.inl (.later (.inr y)))))) → o (.inr z)) (cut : ∀ s, o' (.inr s) = false) (y) :
    Fewer o o' (A y) (absorbed party G A y) := by
  refine .serve ?_ _ _
  rintro (((((z | z | ⟨s, z | z | z | z⟩ | z) | z) | ⟨j, z⟩ | ⟨j, z⟩ | ⟨a, b, c, d, e⟩ | ⟨a, b, c⟩ | z | ⟨a, b, c, d⟩) | z) | (z | ⟨s, a, u, c⟩)) t
  · exact asks (pub _)
  · exact asks (name _)
  · trivial
  · exact asks (within _ _)
  · exact asks (within _ _)
  · exact asks (within _ _)
  · exact asks (later _)
  · exact asks (inner _)
  · exact asks (start _ _)
  · exact asks (begin _ _)
  · exact asks (reply _ _ _ _ _)
  · exact asks (pass _ _ _)
  · exact asks (hash _)
  · exact asks (key _ _ _ _)
  · exact asks (small _)
  · exact asks (more _ _)
  · refine .ite ⟨toNat_le (more (.send a) (.inr (s, a, u, c))), fun r => ?_⟩ trivial
    exact Prog.Calls.map (.ite ⟨(congrArg Bool.toNat (cut s)).trans_le (Nat.zero_le _), fun _ => trivial⟩ trivial)
omit [AddCommGroup Key] in
theorem absorbs : Absorbs := fun T N C R J loads α K₀ P κ σ F Q L n _ _ _ party G H A qH q₂ M m q₁ d b e => by
  refine ⟨fun y => (fewer_absorbed party G A ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ y _).2 (b.oracles y),
    fun y => (fewer_absorbed party G A ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ y _).2 (b.vows y),
    fun y => (fewer_absorbed party G A ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ y _).2 (calls_or (b.moves y) (e y)),
    fun y => (fewer_absorbed party G A ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ y _).1 (b.messages y),
    fun y => (fewer_absorbed party G A ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ y _).1 (b.hashes y), b.tosses⟩
  all_goals first
    | exact fun _ => rfl
    | exact fun _ _ _ => rfl
    | exact fun _ => id
    | (intro _ _ h; cases h; done)
    | exact fun _ _ => id
    | exact fun _ _ _ => id
    | exact fun _ _ _ _ => id
    | exact fun _ _ _ _ _ => id
    | exact fun _ h => (Bool.or_false _).trans h
    | (rintro (_ | _) <;> exact id)
    | (rintro _ (_ | _ | _) <;> exact id)
end Graupel.Keygen.Links.Joins.OneKey
