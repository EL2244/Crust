import Common.Channels.Statement
/-! # Pair keys from two encapsulations

Two parties make a key for a session by one encapsulation each way. Each adds the PRF of both secrets on a context that
holds both ciphertexts, and the input of the PRF also names pair, session and direction. The network may deliver any ciphertext, and may pass an honest ciphertext off as that of a
corrupt party. The claim: the key that an honest party derives for an honest peer looks like a random function of its
*origin*, the pair and session with both ciphertexts. So two honest parties hold one hidden uniform key if the network
delivered both ciphertexts, and independent ones otherwise, which the first echo of the session then shows.

A *slot* is one encapsulation from an honest host to an honest host in one session. Keys and ciphertexts are drawn at the
start, which leaves their law unchanged, since the scheme calls no oracle. The slots and their hosts are fixed before the game, and the bound counts all slots,
used or not. The program `D` stands for the network, the corrupt
parties and every use of the keys. *Left out:* the input checks of the scheme, corruption during the game, and inputs that name no session, as those of unaided Moulin (`Witness.crossed_sessions`). -/
noncomputable section
namespace Common.Channels
open Classical Function Suite

/-- A key encapsulation mechanism on fixed functions, such as ML-KEM. -/
structure Capsule (K : Type) : Type 1 where
  (EK DK CT : Type) (keygen : PMF (EK × DK)) (encaps : EK → PMF (CT × K)) (decaps : DK → CT → K)
variable {O Q K Y X : Type} {RO : O → Type} {R : Q → Type} (κ : Capsule K)
def Capsule.kem : Kem O RO K :=
  ⟨κ.EK, κ.DK, κ.CT, sample κ.keygen, fun e => sample (κ.encaps e), fun d c => pure (κ.decaps d c)⟩
/-- The probability that decapsulation returns another secret. -/
def Capsule.failure : ℝ := (do let k ← κ.keygen; let c ← κ.encaps k.1; pure (κ.decaps k.2 c.1 ≠ c.2) : PMF Prop) True |>.toReal
/-- `U` honest hosts and `n` slots. Slot `s` goes to `host s`, and `back s` is the slot in the other direction. -/
structure Slots where
  (U n : ℕ) (host : Fin n → Fin U) (back : Fin n → Fin n) (back_back : ∀ s, back (back s) = s) (back_ne : ∀ s, back s ≠ s)
variable (σ : Slots)
/-- Show the ciphertext of a slot; let the sender of slot `s` derive its key, on the ciphertext `c` that reached it; or let
host `j` decapsulate `c` for a corrupt peer, named with the context in `x`, and show that half of the key. -/
inductive Exchange (X : Type) | send (s : Fin σ.n) | derive (s : Fin σ.n) (c : κ.CT) | half (j : Fin σ.U) (c : κ.CT) (x : X)
abbrev Exchange.Ans (Y : Type) : Exchange κ σ X → Type | .send _ => κ.CT | _ => Y
/-- The input of the PRF: a slot with the context, or what names a corrupt sender. -/
abbrev Half (X : Type) := Fin σ.n × κ.CT × κ.CT ⊕ X
abbrev Network (O : Type) (RO : O → Type) (X Y : Type) :=
  (Fin σ.U → κ.EK) → Prog (O ⊕ Exchange κ σ X) (Two RO (Exchange.Ans κ σ Y)) Prop
variable {κ σ} [AddCommGroup Y] (F : K → Half κ σ X → Y) (ct : Fin σ.n → κ.CT)
/-- Both ciphertexts, that of the lesser slot first. -/
def context (s : Fin σ.n) (c : κ.CT) : κ.CT × κ.CT := if s < σ.back s then (ct s, c) else (c, ct s)
/-- The answers, where `mine` gives the PRF under the secret of a slot and `theirs j c t` that under the secret that host
`j` gets from `c`, which should be the ciphertext of slot `t`. -/
def exchange (ora : (y : O) → Prog Q R (RO y)) (mine : Fin σ.n → Half κ σ X → Prog Q R Y)
    (theirs : Fin σ.U → κ.CT → Option (Fin σ.n) → Half κ σ X → Prog Q R Y) :
    (y : O ⊕ Exchange κ σ X) → Prog Q R (Two RO (Exchange.Ans κ σ Y) y)
  | .inl y => ora y
  | .inr (.send s) => pure (ct s)
  | .inr (.derive s c) => do let t := σ.back s; let x := context ct s c
                             pure ((← mine s (.inl (s, x))) + (← theirs (σ.host t) c t (.inl (t, x))))
  | .inr (.half j c x) => theirs j c none (.inr x)
/-- The hosts' keys, and the ciphertext and secret of each slot. -/
def drawAll : PMF ((Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K)) := do
  let keys ← each σ.U fun _ => κ.keygen
  pure (keys, ← each σ.n fun s => κ.encaps (keys (σ.host s)).1)
variable (D : Network κ σ O RO X Y)
/-- **The real exchange.** -/
def realKeys : Prog O RO Prop := do
  let (keys, cap) ← sample drawAll
  (D fun j => (keys j).1).via (exchange (fun s => (cap s).1) call (fun s x => pure (F (cap s).2 x))
    fun j c _ x => pure (F (κ.decaps (keys j).2 c) x))
/-- The slot to host `j` whose ciphertext is `c`: the expected one if it fits, and else any. -/
def slotOf (j : Fin σ.U) (c : κ.CT) (t : Option (Fin σ.n)) : Option (Fin σ.n) :=
  if ∃ s ∈ t, ct s = c then t else if h : ∃ s, σ.host s = j ∧ ct s = c then some h.choose else none
/-- The second half, where an honest ciphertext is never decapsulated. -/
def spared (mine : Fin σ.n → Half κ σ X → Prog Q R Y) (dec : Fin σ.U → κ.CT → Prog Q R K) (j : Fin σ.U) (c : κ.CT)
    (t : Option (Fin σ.n)) (x : Half κ σ X) : Prog Q R Y :=
  (slotOf ct j c t).elim ((F · x) <$> dec j c) (mine · x)
variable [Fintype Y] [Fintype K] [Inhabited K]
/-- A table of keys by origin, and one for the halves under honest ciphertexts that a corrupt peer claims. -/
abbrev Origins (κ : Capsule K) (σ : Slots) (X Y : Type) := (Fin σ.n × κ.CT × κ.CT) ⊕ (Fin σ.n × X) → Option Y
def byOrigin (dk : Fin σ.U → κ.DK) : (y : O ⊕ Exchange κ σ X) → Origins κ σ X Y →
    Prog O RO (Two RO (Exchange.Ans κ σ Y) y × Origins κ σ X Y)
  | .inl y, T => (·, T) <$> call y
  | .inr (.send s), T => pure (ct s, T)
  | .inr (.derive s c), T => lookup T (.inl (min s (σ.back s), context ct s c))
  | .inr (.half j c x), T => (slotOf ct j c none).elim (pure (F (κ.decaps (dk j) c) (.inr x), T)) fun s => lookup T (.inr (s, x))
/-- **The ideal exchange.** -/
def idealKeys : Prog O RO Prop := do
  let (keys, cap) ← sample drawAll
  Prod.fst <$> (D fun j => (keys j).1).serve (byOrigin F (fun s => (cap s).1) fun j => (keys j).2) fun _ => none
/-- The solver for slot `m`. The challenge key is that of `host m`. Earlier slots have uniform secrets. -/
def toCca (m : Fin σ.n) (w : κ.EK × κ.CT × K) : Prog (O ⊕ κ.CT) (Two RO fun _ => Option K) Prop := do
  let keys ← sample (each σ.U fun _ => κ.keygen)
  let ek := update (fun j => (keys j).1) (σ.host m) w.1
  let cap ← sample (each σ.n fun s => κ.encaps (ek (σ.host s))); let u ← sample (unif (Fin σ.n → K))
  let ct := update (fun s => (cap s).1) m w.2.1
  let mine (s) (x) := pure (F (if s < m then u s else if s = m then w.2.2 else (cap s).2) x)
  (D ek).via (exchange ct (fun y => .ask (.inl y) .ret) mine (spared F ct mine fun j c =>
    if j = σ.host m then .ask (.inr c) fun r => .ret (r.getD default) else pure (κ.decaps (keys j).2 c)))
/-- The solver against the PRF, with one key for each slot. -/
def toPrfOfSlots : Prog (O ⊕ Fin σ.n × Half κ σ X) (Two RO fun _ => Y) Prop := do
  let (keys, cap) ← sample drawAll
  let mine (s) (x) := .ask (.inr (s, x)) .ret
  (D fun j => (keys j).1).via (exchange (fun s => (cap s).1) (fun y => .ask (.inl y) .ret) mine
    (spared F (fun s => (cap s).1) mine fun j c => pure (κ.decaps (keys j).2 c)))
/-- **Pair keys.** One term of IND-CCA and one failure of decapsulation for each slot, and the PRF under many keys. -/
def PairKeys : Prop := ∀ (O K Y X : Type) (RO : O → Type) [AddCommGroup Y] [Fintype Y] [Fintype K] [Inhabited K]
  (κ : Capsule K) (σ : Slots) (E : Env O RO) (F : K → Half κ σ X → Y) (D : Network κ σ O RO X Y),
  E.Pr (realKeys F D) ≤ E.Pr (idealKeys F D) + σ.n * κ.failure + ∑ m, κ.kem.cca E (toCca F D m) +
    prfMany E F (toPrfOfSlots F D)
end Common.Channels
