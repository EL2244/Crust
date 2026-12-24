import MoulinTables.Statement.Two.Game
import MoulinTables.Statement.Honest

/-! # Frazil in two rounds: honest parties sign

The run is that of three rounds (`Honest`), with Answer in place of Mask and Release. A coordinator makes a stock of `k` attempts and two coins, and
relays true replies. It serves a first list on all attempts, in any schedule of requests, asks in order, and has the signers reclaim after a pass. A
second list, with another set of signers, takes the attempts after this position.

The corrupt parties follow the steps. Their noise enters through `e` and `w*`, and with no corrupt party it is zero. Nothing is claimed for parties that
deviate or stay away. The claims are for each fixed function in place of the hash. -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Function Classical
open Finset hiding image
open MoulinCores (Chal commitment Valid)
open Moulin (Digits)
variable {p : Profile}

variable (p) in
/-- The values that the run leaves open, as in three rounds. A plan gives the number of positions in each request after List. -/
structure Choices where
  (stock digits : ℕ) (signers signers' : Finset p.Party) (plan : List ℕ) (pieces : Name → Fin p.seeds → Piece p.row p.seeds)
  (points : Name → Split p) (help : Name → Pair) (terms : Name → List (Vec 6 Fq))

section Coordinator
def ask (x : Call p) : Adversary p x.Reply := call (R := Two (fun _ => Out) Call.Reply) (.inr x)
def hashed (x : Bytes) : Adversary p Out := call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)
variable (C : Finset p.Party) (v : Choices p)
def Choices.commit (A : Mat) (a : Name) (s : Sums) : Digits := committed v.digits A s.1 (v.terms a ++ [s.2 - (v.terms a).sum])
/-- The stock: items, passes, Commit and `w*`. It gives the sums of each attempt. -/
def stock (k : Public) : Adversary p (List Sums) := do
  let all (x : p.Party → Call p) : Adversary p Unit := (p.preparers \ C).toList.forM fun j => do let _ ← ask (x j)
  [0, 1].forM fun n => do ask (.coin n); all (.hold · (.coin n))
  (List.range v.stock).mapM fun a => do
    let _ ← ask (.attempt a (v.pieces a)); all (.hold · (.attempt a))
    let s := (← ask (.commit a (v.points a))).getD 0 + (modq (v.help a).1, modq (v.help a).2)
    all (.take · a (v.commit k.1.2 a s)); pure s
/-- Asks for up to `n` positions from `i` on, and stops at a pass. -/
def asks (coin : Name) : ℕ → ℕ → Adversary p (Option (ℕ × Vec 5 Fq))
  | 0, _ => pure none
  | n + 1, i => do match ← ask (.ask coin) with | some (_, some z) => pure (some (i, z)) | _ => asks coin n (i + 1)
/-- The requests after List, from position `i` on. The result holds the position that passed, with `μ + c s₁`. -/
def rounds (S : List p.Party) (coin : Name) (toss : Toss) : List ℕ → ℕ → Adversary p (Option (ℕ × Vec 5 Fq))
  | [], _ => pure none
  | more :: plan, i => do
    let _ ← S.mapM fun j => ask (.step j coin toss more)
    match ← asks coin more i with
    | some x => pure (some x)
    | none => rounds S coin toss plan (i + more)
/-- What a list gives: the position that passed, the assembled signature, and the same if Verify accepts it. -/
structure Result where (position : ℕ) (made : Sig) (sig : Option Sig)
/-- One list, from List to Reclaim. -/
def serveList (k : Public) (sums : List Sums) (l : Listing p) (plan : List ℕ) : Adversary p (Option Result) := do
  let S := (l.signers \ C).toList
  let toss := ((← S.mapM fun j => ask (.list j l)).getLastD none).join.getD 0
  let some (i, z) ← rounds S l.coin toss plan 0 | pure none
  S.forM fun j => ask (.reclaim j l.coin i)
  let some x := l.positions[i]? | pure none
  let y ← ask (.plus toss l i); let mu ← digest hashed k.pk l.msg
  let h ← each 16 fun j => challengeOf hashed mu (p.candidate k.1.2 x.commit y j)
  let some j := firstRank fun j => (h j).2 | pure none
  let σ := p.assemble k x y j (h j).1 (h j).2 (sums.getD x.attempt 0).1 z
  pure (some ⟨i, σ, if ← accepts hashed 55 k.pk l.msg σ then some σ else none⟩)
/-- The list on the attempts from `i` on. -/
def Choices.from (A : Mat) (sums : List Sums) (S : Finset p.Party) (msg : Bytes) (coin i : ℕ) : Listing p :=
  ⟨S, msg, coin, (List.range' i (v.stock - i)).map fun a => ⟨a, v.commit A a (sums.getD a 0), a⟩⟩
/-- The sums, and the results of both lists. -/
structure Outcome where (sums : List Sums := []) (first second : Option Result := none)
/-- The coordinator. The second list is served in one request. -/
def coordinate (msg msg' : Bytes) : Adversary p Outcome := do
  let some k ← ask .key | pure {}
  let sums ← stock C v k
  let some r ← serveList C k sums (v.from k.1.2 sums v.signers msg 0 0) v.plan | pure { sums }
  pure ⟨sums, r, ← serveList C k sums (v.from k.1.2 sums v.signers' msg' 1 (r.position + 1)) [v.stock - (r.position + 1)]⟩
end Coordinator

/-! ## The true values of a position -/
/-- The masks `μ`, the coins and the shifts, held as in three rounds. Picks, signatures and the tests of the format read these alone. -/
def Vault.masks (V : Vault p) : MoulinTables.Vault p.toProfile :=
  { nonces := fun a => ⟨⟨0, 0⟩, 0, 0, (V.attempts a).mask⟩, coins := V.coins, shifts := V.shifts }
/-- The verdict on the true value. -/
def Vault.Passes (V : Vault p) (x : Position) (c : Chal) : Prop :=
  (V.attempts x.attempt).Passes (arc p.row p.digit ((V.attempts x.attempt).value c))
/-- The message is signed. Let each position whose shift was drawn have an admitted challenge, and let all positions before `i` be refused. Then position
`i` has a pick. If it passes, the list stops there, and gives the signature of the true values if the format holds. -/
def Serves (H : Bytes → Out) (key : Key) (V : Vault p) (l : Listing p) (err : ℕ) (sums : List Sums) (B : Book p) (r : Option Result) : Prop :=
  let W := V.masks
  l.msg ∈ B.signed ∧ (AllPicked H key W l → ∀ i < l.positions.length,
    (∀ i' < i, ∀ x y j, Picked H key W l i' x y j → ¬ V.Passes x (chalAt H key l x y j)) → ∃ x y j, Picked H key W l i x y j ∧
      (V.Passes x (chalAt H key l x y j) → ∃ o ∈ r, o.position = i ∧ let s := sums.getD x.attempt 0; let σ := sigAt H key W l x y j s
        o.made = σ ∧ (Formed key W err x (chalAt H key l x y j) s σ → o.sig = some σ ∧ Valid H key.pub.pk l.msg σ)))
/-- All tests of `Serves` hold at the position where the list stopped, and the list gave the signature. -/
def Met (H : Bytes → Out) (key : Key) (V : Vault p) (l : Listing p) (err : ℕ) (sums : List Sums) (o : Result) : Prop := let W := V.masks
  AllPicked H key W l ∧ (∀ i < o.position, ∀ x y j, Picked H key W l i x y j → ¬ V.Passes x (chalAt H key l x y j)) ∧
  ∃ x y j, Picked H key W l o.position x y j ∧ let s := sums.getD x.attempt 0; let σ := sigAt H key W l x y j s
    V.Passes x (chalAt H key l x y j) ∧ Formed key W err x (chalAt H key l x y j) s σ ∧ o.sig = some σ ∧ Valid H key.pub.pk l.msg σ

variable (C C' : Finset p.Party) (Q : ℕ) (v : Choices p)
/-- The premises of a run: a profile in bounds, at most `f` corrupt parties, two sets of `T` preparers, 1 to 16 attempts under the cap, a plan that covers all
positions, points whose units sum to 1, `T₂` terms for each place, and a key that passes its test. -/
def Runs (key : Key) : Prop := p.Ok ∧ #C ≤ p.f ∧ (∀ S ∈ [v.signers, v.signers'], S ⊆ p.preparers ∧ #S = p.T) ∧ 1 ≤ v.stock ∧ v.stock ≤ 16 ∧
  v.stock ≤ Q ∧ v.plan.sum = v.stock ∧ (∀ a, (v.points a).Sums C a ∧ (v.terms a).length + 1 = p.T₂) ∧ KeyTest key.2
/-- The run under a key, with the function `H` as the hash. -/
def honestRun (H : Bytes → Out) (key : Key) (msg msg' : Bytes) : PMF ((Outcome × Book p) × Vault p) :=
  fixed H ((around C C' Q (coordinate C v msg msg')).serve (keeper key) {})

/-- **Lists sign.** The first list serves as `Serves` says. After a pass before the last position, so does the second list, on reclaimed attempts, if no
position of the first list lacked a pick. -/
def SignsWhen : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes),
  Runs C Q v key → ∀ r ∈ (honestRun C C' Q v H key msg msg').support, let o := r.1.1; let err := digitError v.digits p.T₂
    Serves H key r.2 (v.from key.1.2 o.sums v.signers msg 0 0) err o.sums r.1.2 o.first ∧ ∀ x ∈ o.first, x.position + 1 < v.stock →
      AllPicked H key r.2.masks (v.from key.1.2 o.sums v.signers msg 0 0) →
      Serves H key r.2 (v.from key.1.2 o.sums v.signers' msg' 1 (x.position + 1)) err o.sums r.1.2 o.second
/-- **All tests can pass together.** With Moulin's ranking, 11 or more digits, at most 25 terms, a short key and a hash whose challenges at `w₁ = 0` are admitted,
and for each position `i` before the last one, some end of the run has the first list refuse up to `i` and sign there, and the second list sign too. One
point shows this, so the claim carries no rate. -/
def MaySign : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes) (i : ℕ),
  Runs C Q v key → p.rank = Moulin.ranked → 11 ≤ v.digits → p.T₂ ≤ 25 → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 →
  (∀ m ∈ [msg, msg'], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))) → i + 1 < v.stock →
  ∃ r ∈ (honestRun C C' Q v H key msg msg').support, let o := r.1.1; let err := digitError v.digits p.T₂
    ∃ x ∈ o.first, ∃ x' ∈ o.second, x.position = i ∧ Met H key r.2 (v.from key.1.2 o.sums v.signers msg 0 0) err o.sums x ∧
      Met H key r.2 (v.from key.1.2 o.sums v.signers' msg' 1 (i + 1)) err o.sums x'
/-- **The verdict passes often.** For a short key that passes its test, a fit challenge and any named pieces, a new attempt passes with a chance of at
least `exp(-Λ - ω₀)` times 0.99, which is over one third on all rows. -/
def PassRate : Prop := ∀ (p : Profile) (key : Key) (c : Chal) (known : Fin p.seeds → Piece p.row p.seeds),
  p.Ok → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2 → Fit c → let least := 0.99 * Real.exp (-p.row.level - widest p.row p.seeds p.digit)
  1 / 3 ≤ least ∧ .ofReal least ≤ (Prod.snd <$> Vault.answer key (.attempt 0 known) ({} : Vault p)).toOuterMeasure {V | V.Passes ⟨0, 0, 0⟩ c}

end MoulinTables.Two
