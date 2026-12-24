import MoulinUnaided.Statement.Active
/-! # Encapsulations counted by use

The games of `Crossed` and `Active`, with another price for the keys. As there, a *host* holds one KEM key, a *slot* is an encapsulation to a host that
is laid out before the game, and a *side* is one of the two parties of a session. There the bound has one term of IND-CCA for each slot,
so the layout must be small, and a run is lost when the slots to a host are spent. Here the terms for the PRF count the calls `t` to the
exchange, and the KEM costs one term of IND-CCA for many users and challenges (Bellare, Boldyreva and Micali, 2000). So the layout may be
larger than the calls can spend (`Unspent`). The challenger draws all keys and ciphertexts at the start, which changes nothing, since the
KEM calls no oracle. It shows a ciphertext when it is asked, and it refuses to decapsulate only what it has shown.

*The term for the KEM is an assumption of its own.* IND-CCA embeds in the game (`AtOne`), and the game is stronger even at one shown ciphertext,
since a solver may choose among the keys. From IND-CCA under one key the claims give one term for each slot laid out, and no better number
(`OneTerm`, `FromOne`). Known searches grow with the keys and with the ciphertexts shown under one key, and not with slots that nobody has seen.
That is a reading and no claim. With `2^180` evaluations on seeds of 32 bytes a search gains `2^-76` for each key, or for each ciphertext to one key.

*Prices*, at `2^29` keys and `2^-76` for each advantage under one key (`Sizes`).
- At `t = 2^38`, which serves `2^22` sessions of 256 parties, the PRF costs `2^-36`. On a layout of `2^38` slots to each host, IND-CCA under one key gives
  the KEM `2^67` terms, or `2^-9`, where `Active` has `2^-38` on a schedule that is known ahead. By the estimates that `Active` quotes this is `2^-5.4` in
  core-SVP (`2^-5.6` for the lattice problem alone, 67 + 180 - 252.6, beside the `2^-9` of the search) and above 1 in gates. The searches gain `2^-38` on
  ciphertexts, since one key shows `2^38` at most, and `2^-47` on keys.
- At `t = 2^71`, which is above 255 calls for each run within the caps, the PRF costs `2^-3`. IND-CCA under one key gives more than `2^15`, which says
  nothing, and the search on ciphertexts gains `2^-14`.
- The terms of the PRF pass `2^-68` from `t = 64`.

*Limits.* No step of the protocol caps the calls to the exchange, so `t` is a count of the adversary like the others. `Unspent` counts hand-overs
and not runs. That a run needs one hand-over for each peer is read from the specification, and no claim links the two. A read with
no key still loses the run. Failures and equal ciphertexts still count slots. At the caps they cost `2^-80.7` and `2^-87`, against `2^-134`
and `2^-164` in `Active`, so the premise on failures has under 13 bits of room, and the guess on secrets under 19. The other solvers still
draw the whole layout, up to about `2^91` encapsulations. All else is as `Active` lists it. -/
noncomputable section
namespace MoulinUnaided.InUse
open Classical Common Common.Channels Finset Function
open KeyChain (Plan Context)
open Crossed (Reader Side Free toSession toStored faults terms Spread Makes)
variable {O K₀ K X Y Z : Type} {RO : O → Type} (κ : Capsule K₀) (σ : Slots)

/-! ## IND-CCA under many keys and ciphertexts -/
/-- A solver calls the oracles, asks for the ciphertext of a slot with its secret, or lets a host decapsulate a ciphertext. -/
abbrev Ans (RO : O → Type) : O ⊕ Fin σ.n ⊕ Fin σ.U × κ.CT → Type := Two RO (Two (fun _ => κ.CT × K₀) fun _ => Option K₀)
abbrev Solver (O : Type) (RO : O → Type) := Prog (O ⊕ Fin σ.n ⊕ Fin σ.U × κ.CT) (Ans κ σ RO)
variable {κ σ}
/-- The challenger shows the secrets `sec`. It keeps the slots that it has shown, and refuses their ciphertexts at their hosts. -/
def challenger (dk : Fin σ.U → κ.DK) (ct : Fin σ.n → κ.CT) (sec : Fin σ.n → K₀) :
    (y : O ⊕ Fin σ.n ⊕ Fin σ.U × κ.CT) → Set (Fin σ.n) → Prog O RO (Ans κ σ RO y × Set (Fin σ.n))
  | .inl y, S => .ask y fun r => .ret (r, S)
  | .inr (.inl a), S => pure ((ct a, sec a), insert a S)
  | .inr (.inr (j, c)), S => pure (if ∃ a ∈ S, σ.host a = j ∧ ct a = c then none else some (κ.decaps (dk j) c), S)
/-- Tell the encapsulated secrets from uniform ones. -/
def ccaMany [Fintype K₀] [Inhabited K₀] (E : Env O RO) (B : (Fin σ.U → κ.EK) → Solver κ σ O RO Prop) : ℝ :=
  let game (real : Bool) := E.Pr do
    let (keys, cap) ← sample (drawAll (κ := κ) (σ := σ)); let u ← sample (unif (Fin σ.n → K₀))
    Prod.fst <$> (B fun j => (keys j).1).serve (challenger (fun j => (keys j).2) (fun a => (cap a).1) fun a => if real then (cap a).2 else u a) ∅
  game true - game false

/-! ## The solver -/
/-- The slots that were shown, and the secrets that were found for a host and a ciphertext. -/
abbrev Known (κ : Capsule K₀) (σ : Slots) := (Fin σ.n → Option (κ.CT × K₀)) × (Fin σ.U × κ.CT → Option K₀)
/-- The secret of a shown slot to host `j` with the ciphertext `c`. -/
def shownAt (T : Fin σ.n → Option (κ.CT × K₀)) (j : Fin σ.U) (c : κ.CT) : Option K₀ :=
  if h : ∃ a, σ.host a = j ∧ (T a).map (·.1) = some c then (T h.choose).map (·.2) else none
variable [AddCommGroup K] [Inhabited K₀]
/-- Runs the exchange on the challenge. The network of `Crossed` never calls `derive`. -/
def showing (F : K₀ → Half κ σ X → K) : (y : O ⊕ Exchange κ σ X) → Known κ σ → Solver κ σ O RO (Two RO (Exchange.Ans κ σ K) y × Known κ σ)
  | .inl y, T => .ask (.inl y) fun r => .ret (r, T)
  | .inr (.send a), T => .ask (.inr (.inl a)) fun r => .ret (r.1, update T.1 a (some r), T.2)
  | .inr (.derive ..), T => pure (0, T)
  | .inr (.half j c x), T => (fun k => (F k (.inr x), T.1, update T.2 (j, c) (some k))) <$>
      ((T.2 (j, c)).or (shownAt T.1 j c)).elim (.ask (.inr (.inr (j, c))) fun r => .ret (r.getD default)) pure
def toCcaMany (F : K₀ → Half κ σ X → K) (N : Network κ σ O RO X K) (ek : Fin σ.U → κ.EK) : Solver κ σ O RO Prop :=
  Prod.fst <$> (N ek).serve (showing F) (fun _ => none, fun _ => none)

/-! ## Claims on any program that reads streams -/
variable {π : Plan} [Inhabited Y] [Fintype K] [Fintype Y] [Fintype K₀] (party : Fin σ.U → π.Id) (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K)
  (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X) (D : Reader π κ σ O RO Z K Y)
/-- The call reads a ciphertext, or it makes a host decapsulate one. A hand-over also makes the side encapsulate, so a solver shows `2 t` ciphertexts. -/
def shows : Crossed.Asks π κ σ Z → Bool | .inl (.send _) => true | _ => false
def opens : Crossed.Asks π κ σ Z → Bool | .inl (.half ..) | .inr _ => true | _ => false
/-- The call hands a ciphertext to a side that is to use a slot to host `j`. -/
def toward (j : Fin σ.U) : Crossed.Asks π κ σ Z → Bool | .inr (_, a, _) => σ.host a = j | _ => false
/-- The program makes `t` calls of each kind at most. -/
def Uses (D : Reader π κ σ O RO Z K Y) (t : ℕ) : Prop := D.Calls (Sum.elim (Sum.elim (fun _ => false) shows) fun _ => false) t ∧
  D.Calls (Sum.elim (Sum.elim (fun _ => false) opens) fun _ => false) t
/-- At most `c` slots go to one host. -/
def Laid (σ : Slots) (c : ℕ) : Prop := ∀ j, #{a | σ.host a = j} ≤ c
/-- **The terms of IND-CCA are one term under many keys**, but for failures and for copies of ciphertexts that were not shown. -/
def OneTerm : Prop := Crossed.Always fun _ _ _ _ _ _ _ _ κ σ party _ _ _ _ _ _ F₀ F hashed D E => ∀ t c γ, Uses D t → Laid σ c → Spread κ γ →
  let N := Crossed.network party F hashed D
  |∑ a, κ.kem.cca E (toCca F₀ N a) - ccaMany E (toCcaMany F₀ N)| ≤ 2 * (σ.n * κ.failure + 2 * t * c * γ)
/-- **From IND-CCA under one key**, at `ε` for each solver of `Crossed`, the term is at most one `ε` for each slot that the layout may hold. -/
def FromOne : Prop := Crossed.Always fun _ _ _ _ _ _ _ _ κ σ party _ _ _ _ _ _ F₀ F hashed D E => ∀ t c γ ε, Uses D t → Laid σ c → Spread κ γ → 0 ≤ ε →
  let N := Crossed.network party F hashed D
  (∀ a, κ.kem.cca E (toCca F₀ N a) ≤ ε) → ccaMany E (toCcaMany F₀ N) ≤ σ.U * c * ε + 2 * (σ.n * κ.failure + 2 * t * c * γ)
/-- The solver against the KEM calls the oracles `k` times and asks for `2 t` ciphertexts and `2 t` decapsulations. The solvers against the PRF under one
key call the oracles `k` times, and their challenge `t + 2 r`, `r` and `r` times. All are upper bounds. -/
def Makers (k r t : ℕ) : Prop := let N := Crossed.network party F hashed D
  (∀ ek, let B := toCcaMany F₀ N ek
    B.Calls Sum.isLeft k ∧ B.Calls (· matches .inr (.inl _)) (2 * t) ∧ B.Calls (· matches .inr (.inr _)) (2 * t)) ∧
  ∀ m, Makes (toOneKey F₀ m (toPrfOfSlots F₀ N)) k (t + 2 * r) ∧ Makes (toOneKey F m (toSession party F₀ F hashed D)) k r ∧
    Makes (toOneKey F m (toStored party F₀ hashed D)) k r
/-- **The solvers are counted**, for a program that calls the oracles `k` times and reads `r` streams. -/
def Counted : Prop := Crossed.Always fun _ _ _ _ _ _ _ _ _ _ party _ _ _ _ _ _ F₀ F hashed D _ => ∀ t k r, Uses D t →
  D.Calls (· matches .inl (.inl _)) k → D.Calls Sum.isRight r → Makers party F₀ F hashed D k r t
/-- **The keys of the PRF are counted by use.** -/
def Keys : Prop := Crossed.Always fun _ _ _ _ _ _ _ _ κ _ party _ _ _ _ _ _ F₀ F hashed D E => ∀ t, Uses D t → let N := Crossed.network party F hashed D
  terms party F₀ F hashed D E = ∑ a, κ.kem.cca E (toCca F₀ N a) + oneKey E F₀ (toPrfOfSlots F₀ N) (2 * t) +
    oneKey E F (toSession party F₀ F hashed D) t + oneKey E F (toStored party F₀ hashed D) t
/-- The solver against the KEM gains `ε` at most, and each solver against the PRF under one key gains `ε'` at most. -/
def Hard (E : Env O RO) (ε ε' : ℝ) : Prop := let N := Crossed.network party F hashed D
  ccaMany E (toCcaMany F₀ N) ≤ ε ∧ ∀ m, prf E (fun k x => pure (F₀ k x)) (toOneKey F₀ m (toPrfOfSlots F₀ N)) ≤ ε' ∧
    prf E (fun k x => pure (F k x)) (toOneKey F m (toSession party F₀ F hashed D)) ≤ ε' ∧
    prf E (fun k x => pure (F k x)) (toOneKey F m (toStored party F₀ hashed D)) ≤ ε'
/-- **So the keys cost `ε + 4 t ε'`**, five failures for each slot, and the chance of equal or copied ciphertexts. -/
def Priced : Prop := Crossed.Always fun _ _ _ _ _ _ _ _ κ σ party _ _ _ _ _ _ F₀ F hashed D E => ∀ t c γ ε ε', Uses D t → Laid σ c → Spread κ γ →
  Hard party F₀ F hashed D E ε ε' → faults κ σ + terms party F₀ F hashed D E ≤ ε + 4 * t * ε' + 5 * σ.n * κ.failure + (σ.n + 4 * t) * c * γ
/-- **A large layout is not spent.** After `e` hand-overs toward host `j`, with more than `e` slots to `j`, each side with no key and this peer finds a free slot.
A first part of a program is a program too, so `t` slots to each host serve `t` calls. -/
def Unspent : Prop := Crossed.Always fun _ _ _ _ _ _ _ _ _ σ party _ _ _ _ _ _ _ _ _ D _ => ∀ j e,
  D.Calls (Sum.elim (Sum.elim (fun _ => false) (toward j)) fun _ => false) e → e < #{a | σ.host a = j} →
  Leaves (fun r => ∀ s u, r.2.1 s = none → party u = s.owner → party j = s.peer.owner → j ≠ u → ∃ a, Free party r.2.1 s a u)
    (D.serve (Crossed.gate party) (fun _ => none, False))
/-- **IND-CCA embeds in the game.** A solver on a slot that is fixed before the keys keeps its advantage. -/
def AtOne : Prop := ∀ (O K₀ : Type) (RO : O → Type) (κ : Capsule K₀) (σ : Slots) [Fintype K₀] [Inhabited K₀] (E : Env O RO) (a : Fin σ.n)
  (B : κ.EK × κ.CT × K₀ → Prog (O ⊕ κ.CT) (Two RO fun _ => Option K₀) Prop),
  ccaMany E (fun ek => .ask (.inr (.inl a)) fun r => (B (ek (σ.host a), r)).via fun
    | .inl y => .ask (.inl y) .ret | .inr c => .ask (.inr (.inr (σ.host a, c))) .ret) = κ.kem.cca E B

/-! ## The claim on unaided Moulin -/
open Common.Threshold Moulin MoulinUnaided.Joined MoulinUnaided.Active OneKey in
/-- **The game calls the exchange only as the adversary does**, so `Unspent` holds for it on the adversary's counts, and the solvers of `Figure` are counted. -/
def Solvers : Prop := Active.Always fun Q _ _ _ T L n _ _ _ _ _ _ _ party F₀ Ψ A k s m _ _ _ =>
  let D := Active.game ((Active.board Q T L n).unanswered 4) A
  (∀ o e, (∀ x, (A x).Calls (Sum.elim (fun _ => false) o) e) → D.Calls (Sum.elim (Sum.elim (fun _ => false) o) fun _ => false) e) ∧
  ∀ t, (∀ x, (A x).Calls (Sum.elim (fun _ => false) shows) t) → (∀ x, (A x).Calls (Sum.elim (fun _ => false) opens) t) →
    Makers party F₀ Ψ.prf (flat T) D (k + 39 * s + 5) (1280 * (s + m)) t
open Common.Threshold Moulin MoulinUnaided.Joined MoulinUnaided.Active OneKey in
/-- **In numbers**, at the caps of `OneKey.Figure` and the premises of `Active.Figure` on the KEM.
- The layout has up to `2^62 + 2^55` slots to each host, as many as there are runs.
- The adversary reads `t` ciphertexts and makes parties decapsulate `t`, at most.
- `ε` bounds the solver under many keys and `ε'` each solver against the PRF under one key, at the calls of `Solvers`.
- `lattices` sums `2^93` advantages at most. -/
def Figure : Prop := Active.Always fun Q Z C R T L n _ _ κ σ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ t ε ε', Z.Ok C → Injective party →
  AtCaps Q Z L n k m w p → Laid σ (2 ^ 62 + 2 ^ 55) → t ≤ 2 ^ 71 → (∀ x, (A x).Calls (Sum.elim (fun _ => false) shows) t) →
  (∀ x, (A x).Calls (Sum.elim (fun _ => false) opens) t) → κ.failure ≤ 1 / 2 ^ 174 → Spread κ (1 / 2 ^ 240) →
  Hard party F₀ Ψ.prf (flat T) (Active.game ((Active.board Q T L n).unanswered 4) A) (.random IdealSigner.Oracle.law) ε ε' →
  let D := reduction Q C (Active.reduce party F₀ A)
  let rest := ε + 4 * t * ε' + Active.lattices party F₀ A + Active.collisions party F₀ A + 1 / 2 ^ 68
  let ν := EngineWire.naming L (Z.setup C R); 32 * ν.N.n + 2 * n * ((univ \ ν.N.C).card + 3) ≤ 2 ^ 93 ∧
  Active.forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
  Active.forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
/-- **The arithmetic of the prices and limits above.** -/
def Sizes : Prop := let ε : ℝ := 2 ^ 180 / 2 ^ 256; let c : ℝ := 2 ^ 62 + 2 ^ 55; let n := 2 ^ 29 * c
  (2 ^ 22 * (256 * 255 : ℝ) ≤ 2 ^ 38 ∧ 4 * 2 ^ 38 * ε = 1 / 2 ^ 36 ∧ 2 ^ 29 * 2 ^ 38 * ε = 1 / 2 ^ 9 ∧ 2 ^ 38 * ε = 1 / 2 ^ 38 ∧ 2 ^ 29 * ε = 1 / 2 ^ 47) ∧
  (255 * c ≤ 2 ^ 71 ∧ 4 * 2 ^ 71 * ε = 1 / 2 ^ 3 ∧ 2 ^ 15 < n * ε ∧ 1 / 2 ^ 14 < c * ε ∧ 4 * 64 * ε = 1 / 2 ^ 68) ∧
  1 / 2 ^ 81 < 5 * n / 2 ^ 174 ∧ 5 * n / 2 ^ 174 < 1 / 2 ^ 80 ∧ 1 / 2 ^ 68 < 5 * n / 2 ^ 161 ∧
  1 / 2 ^ 87 < (n + 4 * 2 ^ 71) * c / 2 ^ 240 ∧ (n + 4 * 2 ^ 71) * c / 2 ^ 240 < 1 / 2 ^ 86 ∧ 1 / 2 ^ 68 < n * c / 2 ^ 221
end MoulinUnaided.InUse
