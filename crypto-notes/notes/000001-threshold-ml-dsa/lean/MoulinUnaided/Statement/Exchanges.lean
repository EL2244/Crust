import MoulinUnaided.Statement.WireKeys
/-! # Unaided Moulin on real messages, with keys exchanged as the game goes

In `WireKeys` a map fixed before the game gives each key its encapsulations. Here the adversary starts each exchange. It names the
key, by its session and pair, and picks one unused encapsulation to each of the two parties. The key is the sum of the PRF
under each secret, on a context that names the key and the direction and holds both ciphertexts. A run in which an honest party needs a key
that was not exchanged counts as lost, since no party takes part in a session before its exchanges.

The encapsulations are laid out by host before the game, and the bound has a term for each of them, used or not. With `K` for
each of `U` hosts these are `U K` terms, where `K` bounds the keys that one host shares with honest peers. The solvers draw all of
them at the start. Each encapsulation costs one failure, one term of IND-CCA and one term for the PRF under one key. No claim gives
these terms in numbers, and `2^38` encapsulations cost up to 38 bits against the KEM and against the PRF. The terms for streams are those of `WireKeys`, which prints their price.

*Differences from the specification.* The context names the key by its session and pair, where the specification's context holds
the hash of the committee or of the task and no session. The keys of a stored share need encapsulations of their own, where the
specification derives them. The encapsulation keys of honest hosts are known to all from the start. These keys serve the rounds
over ideal preprocessing, and not the rounds of the engine.

*Left out*, beside what `Wire` lists: the step from changed ciphertexts to a failed echo, since both ciphertexts are delivered as
sent, and keys that the PRF derives from the key of an earlier session. Both parties hold the key that decapsulation gives. -/
noncomputable section
namespace MoulinUnaided.Exchanges
open Classical Common Common.Threshold Common.Channels Moulin Finset Function
open IdealSigner (Oracle)

/-! ## For any protocol -/
section
variable {τ : Types} [LinearOrder τ.Id] {O K₀ X α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  {κ : Capsule K₀} {σ : Slots}
/-- What the adversary may ask: the public side of the exchange, or the start of an exchange for a key on two slots. -/
abbrev Asks (κ : Capsule K₀) (σ : Slots) (X : Type) (Γ : Suite ρ) := Public κ σ X ⊕ Γ.Handle × Fin σ.n × Fin σ.n
abbrev Asks.Ans (κ : Capsule K₀) (σ : Slots) (X : Type) (Γ : Suite ρ) : Asks κ σ X Γ → Type := Two (Public.Ans κ σ Γ.K) fun _ => Unit
abbrev Starting (P : Protocol τ O RO ρ) (Γ : Suite ρ) (κ : Capsule K₀) (σ : Slots) (X α : Type) := τ.Pub × (τ.Id → Option (Real P Γ).State) →
  Prog (Move (Real P Γ) ⊕ Asks κ σ X Γ) (Two Move.Reply (Asks.Ans κ σ X Γ)) α
/-- The contexts of the PRF: one that names a corrupt sender, or a key of an honest pair with the direction and both ciphertexts. -/
abbrev Context (κ : Capsule K₀) (X : Type) (Γ : Suite ρ) := X ⊕ Γ.Handle × Bool × κ.CT × κ.CT
abbrev Calls (O : Type) (κ : Capsule K₀) (σ : Slots) (X : Type) (Γ : Suite ρ) := (O ⊕ Asks κ σ X Γ) ⊕ Γ.Handle × Γ.Input
abbrev Calls.Ans (RO : O → Type) (κ : Capsule K₀) (σ : Slots) (X : Type) (Γ : Suite ρ) : Calls O κ σ X Γ → Type :=
  Two (Two RO (Asks.Ans κ σ X Γ)) fun _ => Γ.Stream
/-- The real game, with the streams of honest pairs and the adversary's asks left open as calls. -/
def leftOpen (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) (A : Starting P Γ κ σ X α) :
    Prog (Calls O κ σ X Γ) (Calls.Ans RO κ σ X Γ) Prop :=
  (wired (ora := fun x => .ask (.inl (.inl x)) .ret) (src := ⟨Unit, (), fun h x _ => .ask (.inr (h, x)) fun y => .ret (y, ())⟩) M).game
    C win.onWire fun w => (A w).via fun
      | .inl x => carry x
      | .inr y => .ask (.oracle (.inl (.inr y))) .ret
/-- The slots of each key so far. -/
abbrev Taken (σ : Slots) (Γ : Suite ρ) := Γ.Handle → Option (Fin σ.n × Fin σ.n)
variable (party : Fin σ.U → τ.Id)
/-- The key has no slots yet, the slots go to the two parties of the key, and neither slot serves another key. -/
def Free (T : Taken σ Γ) (h : Γ.Handle) (s s' : Fin σ.n) : Prop := T h = none ∧ σ.host s ≠ σ.host s' ∧ party (σ.host s) = h.2.1 ∧
  party (σ.host s') = h.2.2 ∧ ∀ h', ∀ p ∈ T h', s ≠ p.1 ∧ s ≠ p.2 ∧ s' ≠ p.1 ∧ s' ≠ p.2
variable [AddCommGroup Γ.K]
/-- The answers from the exchange. The state holds the slots, and whether a key was missing. -/
def onStarts (ek : Fin σ.U → κ.EK) : (y : Calls O κ σ X Γ) → Taken σ Γ × Prop →
    Prog (O ⊕ Exchange κ σ (Context κ X Γ)) (Two RO (Exchange.Ans κ σ Γ.K)) (Calls.Ans RO κ σ X Γ y × Taken σ Γ × Prop)
  | .inl (.inl y), T => .ask (.inl y) fun r => .ret (r, T)
  | .inl (.inr (.inl .keys)), T => pure (ek, T)
  | .inl (.inr (.inl (.send s))), T => .ask (.inr (.send s)) fun r => .ret (r, T)
  | .inl (.inr (.inl (.half j c x))), T => .ask (.inr (.half j c (.inl x))) fun r => .ret (r, T)
  | .inl (.inr (.inr (h, s, s'))), T => pure ((), if Free party T.1 h s s' then update T.1 h (s, s') else T.1, T.2)
  | .inr (h, x), T => match T.1 h with
    | some (s, s') => .ask (.inr (.send s)) fun c => .ask (.inr (.send s')) fun c' =>
        .ask (.inr (.half (σ.host s) c (.inr (h, false, c, c')))) fun k => .ask (.inr (.half (σ.host s') c' (.inr (h, true, c, c')))) fun k' =>
          .ret (Γ.F (k + k') (Γ.hashed x), T)
    | none => pure (Γ.F 0 (Γ.hashed x), T.1, True)
/-- The open game as the network of the exchange. It wins only if no key was missing. -/
def started (D : Prog (Calls O κ σ X Γ) (Calls.Ans RO κ σ X Γ) Prop) : Network κ σ O RO (Context κ X Γ) Γ.K := fun ek =>
  (fun r => r.1 ∧ ¬ r.2.2) <$> D.serve (onStarts party ek) (fun _ => none, False)
variable [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (Context κ X Γ) → Γ.K)
/-- The public side of the ideal exchange on the drawn keys and ciphertexts `w`. -/
def publicSide {Q : Type} {R : Q → Type} (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) : (y : Asks κ σ X Γ) →
    Origins κ σ (Context κ X Γ) Γ.K → Prog Q R (Asks.Ans κ σ X Γ y × Origins κ σ (Context κ X Γ) Γ.K)
  | .inl .keys, T => pure (fun j => (w.1 j).1, T)
  | .inl (.send s), T => pure ((w.2 s).1, T)
  | .inl (.half j c x), T => byOrigin F₀ (fun s => (w.2 s).1) (fun j => (w.1 j).2) (.inr (.half j c (.inl x))) T
  | .inr _, T => pure ((), T)
def passing (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) : (y : Move (Real P Γ) ⊕ Asks κ σ X Γ) → Origins κ σ (Context κ X Γ) Γ.K →
    Prog (Move (Real P Γ)) Move.Reply (Two Move.Reply (Asks.Ans κ σ X Γ) y × Origins κ σ (Context κ X Γ) Γ.K)
  | .inl x, T => (·, T) <$> call x
  | .inr y, T => publicSide F₀ w y T
/-- The adversary against ideal pair keys that runs this public side itself and passes its moves on. -/
def alone (A : Starting P Γ κ σ X α) : Adversary (Real P Γ) α := fun w => do
  Prod.fst <$> (A w).serve (passing F₀ (← sample drawAll)) fun _ => none
end

/-! ## Claims -/
section
variable (f : Functions) (Q : Caps) (C : Finset ℕ) {K₀ X : Type} [Fintype K₀] [Inhabited K₀] [AddCommGroup (Octets 32)] {κ : Capsule K₀}
  {σ : Slots} (party : Fin σ.U → ℕ) (F₀ : K₀ → Half κ σ (Context (τ := τ) κ X (suite f)) → Octets 32)
  (A : Starting (protocol Q) (suite f) κ σ X (Forgery τ))
def network : Network κ σ Oracle Oracle.Answer (Context (τ := τ) κ X (suite f)) (Octets 32) := started (τ := τ) (Γ := suite f) party
  (leftOpen (model Q) C (onLog ((model Q).unanswered 4) (fun _ => .init, (.empty, 0), .init _)) A)
/-- The chance of a forgery on real messages under keys exchanged as the game goes, in the notion of `forgery`. -/
def forgeryOnKeys : ℝ := (Env.random Oracle.law).Pr (realKeys F₀ (network f Q C party A))
/-- What the exchange costs for each slot: a failure of decapsulation, IND-CCA of the KEM, and the PRF under one key. -/
def keyTerms : ℝ := let E := Env.random Oracle.law; let N := network f Q C party A
  σ.n * κ.failure + ∑ m, κ.kem.cca E (toCca F₀ N m) + oneKey E F₀ (toPrfOfSlots F₀ N) σ.n
end
/-- **A forger under exchanged keys gives one under ideal keys**, which makes the same moves. -/
def ToIdeal : Prop := ∀ f Q C (K₀ X : Type) [Fintype K₀] [Inhabited K₀] [AddCommGroup (Octets 32)] (κ : Capsule K₀) (σ : Slots) party F₀
  (A : Starting (protocol Q) (suite f) κ σ X (Forgery τ)), let B := alone (τ := τ) (Γ := suite f) F₀ A
  forgeryOnKeys f Q C party F₀ A ≤ wireForgery f Q C B + keyTerms f Q C party F₀ A ∧
  ∀ (o : Move (Real (protocol Q) (suite f)) → Bool) m, (∀ w, (A w).Calls (Sum.elim o fun _ => false) m) → ∀ w, (B w).Calls o m
/-- **And so solvers for ML-DSA-65's own problems**, for the KEM, for the PRF under one key and for the hash. The adversary makes
`s` steps, `n` calls of the oracles, `M` steps and calls of the preprocessing, and `2^180` calls of the hash of commitments at most. -/
def Secure : Prop := ∀ f Q C (K₀ X : Type) [Fintype K₀] [Inhabited K₀] [AddCommGroup (Octets 32)] (κ : Capsule K₀) (σ : Slots) party F₀
  (A : Starting (protocol Q) (suite f) κ σ X (Forgery τ)) α s n M, Q.names = 1 → IdealSigner.Range Q.signer α → s ≤ 2 ^ 72 →
  (∀ w, (A w).Calls (· matches .inl (.step ..)) s) → (∀ w, (A w).Calls (· matches .inl (.ideal _ (.inr (.G ..)))) (2 ^ 180)) →
  (∀ w, (A w).Calls (Sum.elim (realMoves (τ := τ) (fun _ => true) false fun _ => false) fun _ => false) n) →
  (∀ w, (A w).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) true fun _ => true) fun _ => false) M) → n + 2790 * M ≤ 2 ^ 256 →
  let A' := alone (τ := τ) (Γ := suite f) F₀ A; let B := reduction Q C (simulator 2 A')
  let extra := Q.extra n (5 * M) + wireTerms f Q C A' s + keyTerms f Q C party F₀ A
  forgeryOnKeys f Q C party F₀ A ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + extra ∧
  forgeryOnKeys f Q C party F₀ A ≤ IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + hashed n (5 * M) / 2 ^ 512) + extra
/-- The same, given the bound on the ideal signer. -/
def Composes : Prop := IdealSigner.Classical → Secure
end MoulinUnaided.Exchanges
