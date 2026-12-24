import MoulinUnaided.Requests.Tries.Witness
import MoulinUnaided.Tries.Second.Statement
/-! # A request with a list signs under the key of a second try

Three parties at `T = 2`, of which party 2 is corrupt, as in `Requests/Witness`. The relay runs a key generation on the engine past its final check and drops it. It then runs
a second one, opens its key, runs a batch on the stored shares of that key and has a request with a list signed. The forger stops after the second key and bets that `t₁ = 0`.
Each try has keys of its own, from two encapsulations. With two tries the chances are positive along one path, which shows that each step can run in turn and nothing on how
often. With one try the same forger never wins. On the path the key, the matrix and the nonces are 0 and the hash is constant. Not played: later rounds of the first try, and two keys
that are both made. -/
noncomputable section
namespace MoulinUnaided.Requests.Tries.Second
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open MoulinUnaided.Lists (τ')
open OneKey (AtCaps)
open OneKey.Played (G₃ trio limits made loaded mine)
open MoulinUnaided.Requests.Played (caps crew request Moves Net resource inEngine need keygen load sign bet)
open Active.Tries.Second (twice)
open EngineWire.Played (nonces)
open Moulin.Engine (Crs Piece)

variable (T : Tools G₃) (num : EngineWire.Name G₃ → ℕ → Piece → ℕ) {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
/-- The number codes the name, and it cites the seed `a`. -/
def Codes : Prop := ∀ s a d, T.name (num s a d) = s ∧ num s a d % 3 = a % 3
/-- A key generation on the engine, whose honest runs have the numbers from `o`. It gives the number and what party 2 holds. -/
def attempt (s : Crs G₃) (o : ℕ) : Net T (ℕ × Fetched) := do
  let sid := num (made, nonces made o) (o / 2 + 1)
  let (passed, k, d, _) ← OptionT.lift ((EngineWire.Played.session T.wider made o s (rules 6) 21 fun d => (⟨sid d, keyOf 0 0, 0, 0⟩ : Entry)).via inEngine)
  need passed
  pure (sid d, mine s (k 2))
/-- Two tries on the engine, and the rounds that open the second key. -/
def opening : Net T (Key × ℕ × Crs G₃) := do
  let s ← OptionT.mk (resource (.inl .crs))
  let _ ← attempt T num s 0
  let (sid, me) ← attempt T num s 2
  pure (← keygen sid me, sid, s)
/-- Then a batch on the engine, its load, and one request with the list `l`. -/
def signing (msg : Bytes) (l : List Slot) (a : Slot) (x : Key × ℕ × Crs G₃) : Net T (Key × ℕ) := do
  let (key, old, s) := x
  let sid := num (loaded old, nonces (loaded old) 4) 0
  let (passed, _, d, told) ← OptionT.lift ((EngineWire.Played.session T.wider (loaded old) 4 s (rules 6) ((Layout.kindOf (loaded old)).last + 4)
    fun d => (⟨sid d, key, 0, 0⟩ : Entry)).via inEngine)
  need passed
  let pub := pubOf (loaded old) (Layout.unlisted (← need told))
  load key old (sid d)
  sign key (sid d) (pub a) msg l a
  pure (key, sid d)
def relay (msg : Bytes) (l : List Slot) (a : Slot) : Moves T (Session τ' × Request τ') :=
  (fun r => let x := r.getD (keyOf 0 0, 0); (⟨⟨x.1, crew⟩, 0, 3⟩, request x.1 x.2 msg l)) <$> (opening T num >>= signing T num msg l a).run
def forger (msg : Bytes) : Moves T (Forgery τ') := do bet T ((← (opening T num).run).elim (keyOf 0 0) (·.1)) msg
variable {T}
/-- The same move under the limits `twice`, with six runs on the engine. -/
def recast : (x : Move (Real (closed caps T limits 4) T.suite)) → Prog (Move (Real (closed caps T twice 6) T.suite) ⊕ Crossed.Asks (plan T) κ σ X)
    (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) x.Reply
  | .oracle z => .ask (.inl (.oracle z)) .ret
  | .step i k x => .ask (.inl (.step i k x)) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.inl (.ideal c x)) .ret
/-- For the try with runs from `o`, party 0 encapsulates in slot `a` and party 1 in slot `b`, and each gets the ciphertext of the other. -/
def hand (o : ℕ) (a b : Fin σ.n) : Prog (Move (Real (closed caps T twice 6) T.suite) ⊕ Crossed.Asks (plan T) κ σ X)
    (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) Unit :=
  let s : (plan T).S := ((made, nonces made o), 0, 1)
  .ask (.inr (.inl (.send a))) fun c => .ask (.inr (.inl (.send b))) fun c' => .ask (.inr (.inr ((s, false), a, σ.host b, c'))) fun _ =>
    .ask (.inr (.inr ((s, true), b, σ.host a, c))) .ret
def handing (a b a' b' : Fin σ.n) (p : Moves T α) : Player caps T twice 6 κ σ X α := fun _ => do hand 0 a b; hand 2 a' b'; p.via recast
/-- The coordinator notes a valid signature on the request, and each signer has taken this request in its run 2. -/
def taken : Goal (heard 2 caps T twice 6).onBoard (Session τ' × Request τ') := fun x g => do
  pure ((← (board 2 caps T twice 6).delivered x g) ∧ ∀ i ∈ x.2.signers, g.log.Started i 2 (.sign x.2) ∧ g.log.Noted i 2 (.release []))

/-- **With two tries a request with a list signs under the second key, and the forger wins under it**, on any four encapsulations between parties 0 and 1, if the KEM
fails with a chance below a quarter. -/
def Passes : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b a' b', Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → party (σ.host a') = 1 → party (σ.host b') = 0 → a ≠ a' → b ≠ b' → κ.failure < 1 / 4 →
  (∀ l : List Slot, l.Nodup → (∀ c ∈ l, c.1 = 0) → ∀ c ∈ l, 0 < chance party F₀ Ψ taken (handing a b a' b' (relay T num msg l c))) ∧
    0 < forgery 2 party F₀ Ψ (handing a b a' b' (forger T num msg))
/-- **Control.** With one try the second session is not handed over, no party makes a key, and the same forger never wins. -/
def Loses : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b a' b', Codes T num →
  forgery 1 party F₀ Ψ (handing a b a' b' (forger T num msg)) = 0
/-- **The forger meets the premises** of the claims and of the figure that speak of no advantage. The relay keeps the same counts. -/
def Meets : Prop := trio.Ok {2} ∧ IdealSigner.Range caps.signer 4096 ∧ AtCaps caps trio twice 6 0 256 1024 0 ∧
  (∃ T num, Codes T num ∧ Nonempty (Storing T)) ∧
  (∃ (κ : Capsule (Octets 32)) (σ : Slots) (party : Fin σ.U → Fin 3) (a b a' b' : Fin σ.n), Injective party ∧ party (σ.host a) = 1 ∧ party (σ.host b) = 0 ∧
    party (σ.host a') = 1 ∧ party (σ.host b') = 0 ∧ a ≠ a' ∧ b ≠ b' ∧ σ.n ≤ 2 ^ 38 ∧ κ.failure ≤ 1 / 2 ^ 174 ∧ Crossed.Spread κ (1 / 2 ^ 240)) ∧
  ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) (a b a' b' : Fin σ.n),
    Bounded (handing (κ := κ) (X := X) a b a' b' (forger T num msg)) 8 64 256 1024 1024 4 ∧
    ∀ l c, Bounded (handing (κ := κ) (X := X) a b a' b' (relay T num msg l c)) 8 64 256 1024 1024 4
end MoulinUnaided.Requests.Tries.Second
