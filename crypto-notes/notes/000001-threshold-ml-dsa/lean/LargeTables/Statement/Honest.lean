import LargeTables.Statement.Signers
import MoulinTables.Statement.Honest

/-! # Frazil for large groups: honest parties sign

A bound on forgers also holds for a protocol that never signs. This file states when this one does. A coordinator makes a stock of k attempts, 2k kits and
two coins, and relays true replies. It serves a first list on all attempts, asks for bodies in any counts, and has the signers reclaim after a pass. A
second list, with another set of signers and new kits, takes the attempts after this position. With no chain the stock is one attempt. The run ends after a list with no
result, so no claim covers the new list that follows a refused verdict (about 0.42 of attempts).

The corrupt parties follow the steps. Their noise enters through e and w*. Nothing is claimed for parties that deviate or stay away. The claims are for each
fixed function in place of the hash. No claim gives the chance that the stock verifier accepts, which also rests on the count of hints and so on the ranking
of offsets. PassRate is the only chance here, and no claim carries it to messages. A profile in bounds may have noise so wide that it hardly ever signs. -/
noncomputable section
namespace LargeTables
open Common Common.KeyOnly Function Classical
open Finset hiding image
open MoulinTables (Name Plus Position Sums KeyTest Admitted Fit committed digitError firstRank cut)
open MoulinCores (Chal commitment Valid)
open Moulin (Digits)
variable {p : Profile}

variable (p) in
/-- The values that the run leaves open. help is the sum of the noises of the corrupt parties, and terms holds all terms of a place of w but the
last one, which pads make uniform. A plan gives the count of bodies in each request of step 3. -/
structure Choices where
  (stock digits : ℕ) (signers signers' : Finset p.Party) (plan plan' : List ℕ) (points : Name → Split p) (help : Name → Pair) (terms : Name → List (Vec 6 Fq))

section Coordinator
def ask (x : Call p) : Adversary p x.Reply := call (R := Two (fun _ => Out) Call.Reply) (.inr x)
def hashed (x : Bytes) : Adversary p Out := call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)
variable (C : Finset p.Party) (v : Choices p)
def Choices.commit (A : Mat) (a : Name) (s : Sums) : Digits := committed v.digits A s.1 (v.terms a ++ [s.2 - (v.terms a).sum])
/-- The stock: items, passes, Commit and w*. It gives the sums of each attempt. -/
def stock (k : Public) : Adversary p (List Sums) := do
  let all (x : p.Party → Call p) : Adversary p Unit := Cᶜ.toList.forM fun j => do let _ ← ask (x j)
  [0, 1].forM fun n => do ask (.coin n); all (.hold · (.coin n))
  (List.range (2 * v.stock)).forM fun κ => do ask (.kit κ); all (.hold · (.kit κ))
  (List.range v.stock).mapM fun a => do
    ask (.nonce a); all (.hold · (.attempt a))
    let s := (← ask (.commit a (v.points a))).getD 0 + (modq (v.help a).1, modq (v.help a).2)
    all (.take · a (v.commit k.1.2 a s)); pure s
/-- Asks for up to n positions from i on, and stops at a pass. -/
def asks (coin : Name) : ℕ → ℕ → Adversary p (Option (ℕ × Vec 5 Fq))
  | 0, _ => pure none
  | n + 1, i => do match ← ask (.ask coin) with | some (some z) => pure (some (i, z)) | _ => asks coin n (i + 1)
/-- The requests of step 3, from position i on. The result holds the position that passed, with μ + c s₁. -/
def releases (S : List p.Party) (coin : Name) (D : List Long) : List ℕ → ℕ → Adversary p (Option (ℕ × Vec 5 Fq))
  | [], _ => pure none
  | count :: plan, i => do
    S.forM fun j => do let _ ← ask (.release j coin D count)
    match ← asks coin count i with | some x => pure (some x) | none => releases S coin D plan (i + count)
/-- What a list gives: the position that passed, the assembled signature, and the same if Verify accepts it. -/
structure Result where (position : ℕ) (made : Sig) (sig : Option Sig)
/-- One list, from List to the showing. -/
def serveList (k : Public) (sums : List Sums) (l : Listing p) (plan : List ℕ) : Adversary p (Option Result) := do
  let S := (l.signers \ C).toList
  let toss := ((← S.mapM fun j => ask (.list j l)).getLastD none).join.getD default
  let D := (((← S.mapM fun j => ask (.number j l.coin toss)).getLastD none).bind (·.2)).getD []
  let some (i, z) ← releases S l.coin D plan 0 | pure none
  S.forM fun j => ask (.reclaim j l.coin i)
  let some x := l.positions[i]? | pure none
  let y ← ask (.plus toss l i); let mu ← digest hashed k.pk l.msg
  let h ← each 16 fun j => challengeOf hashed mu (p.base.candidate k.1.2 x.commit y j)
  let some j := firstRank fun j => (h j).2 | pure none
  let σ := p.base.assemble k x y j (h j).1 (h j).2 (sums.getD x.attempt 0).1 z
  pure (some ⟨i, σ, if ← accepts hashed 55 k.pk l.msg σ then some σ else none⟩)
/-- The list with the coin n on the attempts from i on, each with a kit of its own. -/
def Choices.listing (A : Mat) (sums : List Sums) (S : Finset p.Party) (msg : Bytes) (n i : ℕ) : Listing p :=
  ⟨S, msg, n, (List.range' i (v.stock - i)).map fun a => ⟨a, v.commit A a (sums.getD a 0), n * v.stock + a⟩⟩
/-- The sums, and the results of both lists. -/
structure Outcome where (sums : List Sums := []) (first second : Option Result := none)
/-- The part of the coordinator after the stock. The plan of the second list is cut to its length. -/
def afterStock (k : Public) (sums : List Sums) (msg msg' : Bytes) : Adversary p Outcome := do
  let some r ← serveList C k sums (v.listing k.1.2 sums v.signers msg 0 0) v.plan | pure { sums }
  let l := v.listing k.1.2 sums v.signers' msg' 1 (r.position + 1)
  pure ⟨sums, r, ← serveList C k sums l (cut l.positions.length v.plan')⟩
def coordinate (msg msg' : Bytes) : Adversary p Outcome := do
  let some k ← ask .key | pure {}
  afterStock C v k (← stock C v k) msg msg'
end Coordinator

/-! ## The true values of a position -/
section Values
variable (H : Bytes → Out) (key : Key) (V : Vault p) (T : p.Toss × Listing p × ℕ → Option Plus) (l : Listing p)
/-- The hash at the candidate of rank j, and its challenge. -/
def hashAt (x : Position) (y : Plus) (j : Fin 16) : Bytes := commitment H key.pub.pk l.msg (p.base.candidate key.1.2 x.commit y j)
def chalAt (x : Position) (y : Plus) (j : Fin 16) : Chal := sampleInBall (H (hashAt H key l x y j))
/-- The verdict on the true number. -/
def Vault.Passes (x : Position) (c : Chal) : Prop := (V.kits x.kit).Passes (index (statistic key.2 (V.nonces x.attempt) c + (V.kits x.kit).mask))
/-- Position i is x, its shift under the true coin is y in the table T of H₊, and its first admitted challenge has the rank j. -/
def Picks (i : ℕ) (x : Position) (y : Plus) (j : Fin 16) : Prop :=
  l.positions[i]? = some x ∧ T (V.coins l.coin, l, i) = some y ∧ firstRank (chalAt H key l x y) = some j
/-- Each position has an admitted challenge. Else the signers close the list. -/
def AllPicked : Prop := ∀ i < l.positions.length, ∃ x y j, Picks H key V T l i x y j
/-- The tests of the format on true values: z is short, c t₀ - c s₂ - y' stays under γ₂ with the error err, and at most 55 hints are set. -/
def Formed (err : ℕ) (x : Position) (c : Chal) (s : Sums) (σ : Sig) : Prop := size (centred σ.z) < 524288 - 196 ∧
  size (centred (modq (scale c (low key.pub.2) - scale c key.2.2) - (s.2 - key.1.2.app (V.masks x.attempt)))) + err < 261888 ∧ weight σ.h ≤ 55
/-- The signature of the true values. -/
def sigAt (x : Position) (y : Plus) (j : Fin 16) (s : Sums) : Sig := let c := chalAt H key l x y j
  p.base.assemble key.pub x y j (hashAt H key l x y j) c s.1 (V.masks x.attempt + modq (scale c key.2.1))
/-- All positions before i are refused, and position i passes with x, y and j. -/
def FirstPass (i : ℕ) (x : Position) (y : Plus) (j : Fin 16) : Prop :=
  (∀ i' < i, ∀ x y j, Picks H key V T l i' x y j → ¬ V.Passes key x (chalAt H key l x y j)) ∧
    Picks H key V T l i x y j ∧ V.Passes key x (chalAt H key l x y j)
/-- The message is signed, and the shift of each position under the true coin was drawn. If a position has no pick, or no position passes, the list gives no
result. If all positions have a pick, it stops at the first pass, and gives the signature of the true values if the format holds. -/
def Serves (err : ℕ) (sums : List Sums) (signed : List Bytes) (r : Option Result) : Prop := l.msg ∈ signed ∧
  (∀ i < l.positions.length, T (V.coins l.coin, l, i) ≠ none) ∧
  ((AllPicked H key V T l → ∀ i x y j, Picks H key V T l i x y j → ¬ V.Passes key x (chalAt H key l x y j)) → r = none) ∧
  (AllPicked H key V T l → ∀ i x y j, FirstPass H key V T l i x y j → ∃ o ∈ r, o.position = i ∧
    let s := sums.getD x.attempt 0; let σ := sigAt H key V l x y j s
    o.made = σ ∧ (Formed key V err x (chalAt H key l x y j) s σ → o.sig = some σ ∧ Valid H key.pub.pk l.msg σ))
/-- All tests of Serves hold at the position where the list stopped, and the list gave the signature. -/
def Met (err : ℕ) (sums : List Sums) (o : Result) : Prop := AllPicked H key V T l ∧ ∃ x y j, FirstPass H key V T l o.position x y j ∧
  let s := sums.getD x.attempt 0; let σ := sigAt H key V l x y j s
  Formed key V err x (chalAt H key l x y j) s σ ∧ o.sig = some σ ∧ Valid H key.pub.pk l.msg σ
variable (v : Choices p) (msg msg' : Bytes) (o : Outcome)
/-- The first list serves. After a pass before the last position, so does the second list, on freed attempts. -/
def BothServe (signed : List Bytes) : Prop := let err := digitError v.digits p.T₂
  Serves H key V T (v.listing key.1.2 o.sums v.signers msg 0 0) err o.sums signed o.first ∧ ∀ x ∈ o.first, x.position + 1 < v.stock →
    Serves H key V T (v.listing key.1.2 o.sums v.signers' msg' 1 (x.position + 1)) err o.sums signed o.second
/-- The first list signs at position i. If a position is left, the second list signs too. -/
def BothSign (i : ℕ) : Prop := let err := digitError v.digits p.T₂
  ∃ x ∈ o.first, x.position = i ∧ Met H key V T (v.listing key.1.2 o.sums v.signers msg 0 0) err o.sums x ∧ (i + 1 < v.stock →
    ∃ x' ∈ o.second, Met H key V T (v.listing key.1.2 o.sums v.signers' msg' 1 (i + 1)) err o.sums x')
end Values

variable (C : Finset p.Party) (Q : ℕ) (v : Choices p)
/-- The premises of a run: a profile in bounds, at most f corrupt parties, two sets of T holders, a stock within the longest list and the cap, a plan that
asks for all bodies, shares with their sums, T₂ terms for each place, and a key that passes its test. -/
def Runs (key : Key) : Prop := p.Ok ∧ #C ≤ p.f ∧ #v.signers = p.T ∧ #v.signers' = p.T ∧ 1 ≤ v.stock ∧ v.stock ≤ p.most ∧ v.stock ≤ Q ∧
  v.plan.sum = v.stock ∧ (∀ a, (v.points a).Sums C a ∧ (v.terms a).length + 1 = p.T₂) ∧ KeyTest key.2
/-- The premises under which one point passes all tests: Moulin's ranking, a digit error of at most 40,000 (35,812 at 67 of 100), a short key, and a hash whose challenges at
w₁ = 0 are admitted. -/
def Easy (H : Bytes → Out) (key : Key) (msg msg' : Bytes) : Prop := p.rank = Moulin.ranked ∧ digitError v.digits p.T₂ ≤ 40000 ∧
  size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ ∀ m ∈ [msg, msg'], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))
/-- The run under a key, with the function H as the hash. -/
def honestRun (H : Bytes → Out) (key : Key) (msg msg' : Bytes) : PMF ((Outcome × Book p) × Vault p) :=
  fixed H ((around C Q (coordinate C v msg msg')).serve (keeper key) {})

/-- **Lists sign.** -/
def SignsWhen : Prop := ∀ (p : Profile) (C : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes),
  Runs C Q v key → ∀ r ∈ (honestRun C Q v H key msg msg').support, BothServe H key r.2 r.2.shifts v msg msg' r.1.1 r.1.2.signed
/-- **All tests can pass together,** at each position. One point shows this, so the claim carries no rate. -/
def MaySign : Prop := ∀ (p : Profile) (C : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes) (i : ℕ),
  Runs C Q v key → Easy v H key msg msg' → i < v.stock →
  ∃ r ∈ (honestRun C Q v H key msg msg').support, BothSign H key r.2 r.2.shifts v msg msg' r.1.1 i
/-- **The verdict passes often.** For a short key that passes its test and a fit challenge, a new nonce and a new kit pass with a chance of at least 0.57. -/
def PassRate : Prop := ∀ (p : Profile) (key : Key) (c : Chal), size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2 → Fit c → ENNReal.ofReal 0.57 ≤
  (do let V ← Vault.answer key (.nonce 0) ({} : Vault p); let V ← Vault.answer key (.kit 0) V.2
      pure V.2 : PMF (Vault p)).toOuterMeasure {V | V.Passes key ⟨0, 0, 0⟩ c}

end LargeTables
