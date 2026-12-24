import Common.Channels.Statement.Keys
/-! # The compiled scheme on exchanged keys

Here the key of an honest pair comes from the two encapsulations of `Statement/Keys`, on ciphertexts that the network
delivered as they were sent. The adversary sees all public keys and ciphertexts, and may learn the half of a key that a host
derives from any ciphertext for a corrupt peer. A handle that names no slot keeps an ideal key, so the claim
speaks of exchanged keys only for the handles that `slot` maps, and this map is fixed before the game. It adds one term of IND-CCA and one failure of decapsulation
for each slot, two for each pair of a session, and one term for the PRF of the exchange under a key for each slot.

*Left out:* the step from changed ciphertexts to a failed echo (`PairKeys` shows that the keys are then independent), and
keys for later sessions that the PRF derives from a session's key. -/
noncomputable section
namespace Common.Channels
open Classical Function Suite Common.Threshold
variable {O K₀ X α : Type} {RO : O → Type} (κ : Capsule K₀) (σ : Slots)

/-- What anyone may ask about the exchange: the public keys, a ciphertext, or a half for a corrupt peer. -/
inductive Public (X : Type) | keys | send (s : Fin σ.n) | half (j : Fin σ.U) (c : κ.CT) (x : X)
abbrev Public.Ans (Y : Type) : Public κ σ X → Type | .keys => Fin σ.U → κ.EK | .send _ => κ.CT | .half .. => Y
variable {κ σ} {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} [AddCommGroup Γ.K]
  (F₀ : K₀ → Half κ σ X → Γ.K) (slot : Γ.Handle → Option (Fin σ.n))
abbrev OpenGame (O : Type) (RO : O → Type) (κ : Capsule K₀) (σ : Slots) (X : Type) (Γ : Suite ρ) :=
  Prog ((O ⊕ Public κ σ X) ⊕ Γ.Handle × Γ.Input) (Two (Two RO (Public.Ans κ σ Γ.K)) fun _ => Γ.Stream) Prop
/-- A stream of an honest pair is `Γ.F` under the key that the sender of the slot derives. -/
def onExchange (ek : Fin σ.U → κ.EK) : (y : (O ⊕ Public κ σ X) ⊕ Γ.Handle × Γ.Input) → (Γ.Handle → Option Γ.K) →
    Prog (O ⊕ Exchange κ σ X) (Two RO (Exchange.Ans κ σ Γ.K))
      (Two (Two RO (Public.Ans κ σ Γ.K)) (fun _ => Γ.Stream) y × (Γ.Handle → Option Γ.K))
  | .inl (.inl y), T => .ask (.inl y) fun r => .ret (r, T)
  | .inl (.inr .keys), T => pure (ek, T)
  | .inl (.inr (.send s)), T => .ask (.inr (.send s)) fun r => .ret (r, T)
  | .inl (.inr (.half j c x)), T => .ask (.inr (.half j c x)) fun r => .ret (r, T)
  | .inr y, T => match slot y.1 with
    | some s => .ask (.inr (.send (σ.back s))) fun c => .ask (.inr (.derive s c)) fun k => .ret (Γ.F k (Γ.hashed y.2), T)
    | none => (fun r => (Γ.F r.1 (Γ.hashed y.2), r.2)) <$> lookup T y.1
/-- The open game as the network of the exchange. -/
def exchanged (D : OpenGame O RO κ σ X Γ) : Network κ σ O RO X Γ.K := fun ek =>
  Prod.fst <$> D.serve (onExchange slot ek) fun _ => none
/-- The environment `E` beside the public side of the ideal exchange. -/
def besideKeys (E : Env O RO) : Env (O ⊕ Public κ σ X) (Two RO (Public.Ans κ σ Γ.K)) where
  σ := ((Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) × Origins κ σ X Γ.K × E.σ
  start := drawAll.bind fun w => E.start.map fun e => (w, fun _ => none, e)
  answer
    | .inl y, u => (E.answer y u.2.2).map fun r => (r.1, u.1, u.2.1, r.2)
    | .inr .keys, u => .pure (fun j => (u.1.1 j).1, u)
    | .inr (.send s), u => .pure ((u.1.2 s).1, u)
    | .inr (.half j c x), u => (lawWith E.answer (byOrigin F₀ (fun s => (u.1.2 s).1) (fun j => (u.1.1 j).2) (.inr (.half j c x)) u.2.1)
        u.2.2).map fun r => (r.1.1, u.1, r.1.2, r.2)
/-- **Real channels on exchanged keys realize the board.** Distinct handles name distinct pairs of slots. -/
def Exchanged : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O K₀ X α : Type) (RO : O → Type) [Fintype K₀] [Inhabited K₀]
  (κ : Capsule K₀) (σ : Slots) (ρ : Rounds τ.Id) (Γ : Suite ρ) [AddCommGroup Γ.K] (F₀ : K₀ → Half κ σ X → Γ.K)
  (slot : Γ.Handle → Option (Fin σ.n)) (P : Protocol τ (O ⊕ Public κ σ X) (Two RO (Public.Ans κ σ Γ.K)) ρ)
  (M : Model P.onBoard) (E : Env O RO) (C : Finset τ.Id) (win : LogGoal P α) (A : Adversary (Real P Γ) α) (n q b : ℕ)
  (v₀ : Γ.View), Budget P Γ A n q b →
  (∀ h h', ∀ s ∈ slot h, ∀ s' ∈ slot h', min s (σ.back s) = min s' (σ.back s') → h = h') →
  let D := openGame M C win A; let N := exchanged slot D; let E' := besideKeys F₀ E
  E.Pr (realKeys F₀ N) ≤ M.adv E' C win.onBoard (simulator b A) + prfMany E' Γ.F (toPrf D) +
    collision E' (fun v => pure (Γ.digest v)) (toCollision D v₀) + guesses Γ n q b +
    σ.n * κ.failure + ∑ m, κ.kem.cca E (toCca F₀ N m) + prfMany E F₀ (toPrfOfSlots F₀ N)
end Common.Channels
