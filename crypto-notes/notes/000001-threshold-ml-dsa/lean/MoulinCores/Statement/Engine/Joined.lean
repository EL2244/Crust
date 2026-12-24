import MoulinCores.Statement.Engine.Numbers
import MoulinCores.Statement.Joined

/-! # Serac on the engine, with the chains and the masked values of key generation

The game of `Engine/Game`, where signers draw their noise by a sampler and the adversary first gets the masked values `e`, `D₁` and `D₂` that key
generation opens (`opened`), and none of its other replies.

**Against Theorem 3** of proofs/serac-keys.md, for one key of the second kind. The bound holds `ε_eng` with three of the six rings in `ε_call`, `κ`, `exp Λ_n` at the cap of
`2^67` attempts, and of `ε_open` the weights, wraps and locks, which stand under the two factors here. It leaves out the program of key generation
with its shares and its spoil, `ε_keys`, digests and salts after the message, `n_key`, a matrix from ExpandA and finite draws in the forger. The bytes
of the sampler are uniform and unseen. The limits in `Engine/Translator` stay, but for exact noise. -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (ν : Vec 5 Short → PMF Pair) (N : Counts)
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)
/-- `turn`, where a signer with the share `a` draws its noise from `ν a`. -/
def turnWith (key : Key) : (x : F.Turn Z) → F.Home C C' → Code F Q A (x.Reply β B × F.Home C C')
  | .start j (.inl o), s => if j ∈ p.signers o.crew then
      match s.join N C j o with
      | none => pure (none, s)
      | some s' => do
        let n := s.number o; let r := s'.desk.book.requests[n]?.getD (s.request o)
        let y ← sample (each F.most fun a => if o.Has .attempts a then ν (s.share j (p.signers o.crew) (r.nonce a)) else pure 0)
        match ← port (E.start j (.inl o) fun a => image key.1.2 (y a)) with
        | none => pure (none, s)
        | some b => pure (some b, { s with
            toFront := s', noise := fun a => if h : a.1 = n ∧ a.2 < F.most then update (s.noise a) j (modq (y ⟨a.2, h.2⟩).1) else s.noise a })
    else (·, s) <$> port (E.start j (.inl o) 0)
  | x, s => turn N E key x s
/-- `play` with the sampler and the opened values. -/
def playShown (P : Opened → F.Player Z β B (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
  let ((msg, σ), s) ← (P w).serve (σ := F.Home C C') (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => turnWith ν N E key x s) {}
  pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)
/-- The chance of a forgery with all batches and all steps after the message on messages. -/
def onMessagesShown (X : F.Rules C C') (P : Opened → F.MailPlayer C C' (Bytes × Sig)) : ℝ :=
  (real X.profile).Pr (playShown ν N (F.mailPorts C C') P)
/-- The adversary of the game on ideal steps. It runs `P` once. -/
def joinedAdversary (X : F.Rules C C') (P : Opened → F.MailPlayer C C' (Bytes × Sig)) : Adversary p (Bytes × Sig) :=
  Wire.translate C C'.1 N (Wire.moving roundings (feigning fun w => translate N X (through X (P w))))
end Frame
open Frame

/-- **The engine, the key, the chains and the messages.** With exact noise, an adversary that ignores the opened values wins as often as in
`onMessages`. With noise from chains, the bound is the engine's error plus `joinedBound`, and at the sizes and caps of `NumbersOnEngine` the engine's error
is at most `3 · 2^-124` beside `2^-124` under the factors. The floor of `2^-101` at `2^65` tests stays. The forger calls the hash at most `h + 4m + 12m'` times. -/
def JoinedOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts),
  (∀ P, onMessagesShown (p.noise · 0) N X (fun _ => P) = onMessages N X P) ∧
  ∀ (d : Chains) (P : Opened → F.MailPlayer C C' (Bytes × Sig)) (h h' h'' m : ℕ) (a : ℝ), d.Serve p N → (∀ w, MailCalls (P w) h h' h'' m) →
    let m' := F.perMove * m; let y := endTerm C N (joinedAdversary N X P) (h + 4 * m + 4 * m') (2 * m')
    (∀ (k b : ℕ) (ε : ℝ), Joined X k → F.rings.Ok ε → (∀ w, Names (P w) b) → onMessagesShown d.draw N X P ≤
      bound X.profile { hashes := h'', steps := m, salts := m, tests := m, names := b } k 1 + joinedBound p N a ((h' + m') * ε) y) ∧
    (∀ l, Joined X (Common.q ^ 11) → (F.setting C C').Sized l → l = 256 ∨ l = 260 → 2 ^ 256 ≤ residues F.short.check.Λ →
      2 ^ 256 ≤ residues F.long.check.Λ → F.rings.Ok (bits 252) → (∀ w, Names (P w) (2 ^ 62)) → Capped X h'' m → h' + m' ≤ 2 ^ 128 →
      onMessagesShown d.draw N X P ≤ 3 * bits 124 + joinedBound p N a (bits 124) y) ∧
    ∀ k, Law.Calls (fun _ => true) (forger N C (joinedAdversary N X P) k) (h + 4 * m + 12 * m')

end MoulinCores.Run
