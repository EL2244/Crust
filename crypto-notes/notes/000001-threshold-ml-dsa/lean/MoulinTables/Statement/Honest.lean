import MoulinTables.Statement.Signers
import MoulinTables.Statement.Test
import MoulinCores.Statement.Honest

/-! # Frazil in three rounds: honest parties sign

A bound on forgers also holds for a protocol that never signs. This file states when this one does. A coordinator makes a stock of `k` attempts, `2k`
kits and two coins, and relays true replies. It serves a first list on all attempts, in any schedule of Masks and Releases, asks in order, and has the
signers reclaim after a pass. A second list, with another set of signers, takes the attempts after this position, their kits that were not masked and
new kits for the others.

The corrupt parties follow the steps. Their noise enters through `e` and `w*`, and their points are added by the ideal steps. With no corrupt party
this noise is zero. Nothing is claimed for parties that deviate or stay away. The claims are for each fixed function in place of the hash.

No claim gives the chance that the stock verifier accepts. The claims here put no cap on widths, bases or moves, so they hold also for profiles
that sign almost never. `Rate` caps these and bounds the chance of all tests but the count of hints, which rests on the ranking. A plan may hold empty
requests, which the book refuses, where proofs/frazil.md closes the list. With 17 terms the format needs 9 or more digits. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Function Classical
open Finset hiding image
open MoulinCores (Chal bits signature commitment Valid)
open Moulin (Digits)
variable {p : Profile}

/-- `w* = rd(⌊q (J + T₂/2)/2^r⌉ + A e)`, where `J` sums the top `r` digits of the terms `d`. -/
def committed (r : ℕ) (A : Mat) (e : Vec 5 Fq) (d : List (Vec 6 Fq)) : Digits := Moulin.phase fun i =>
  ((q * (2 * (d.map fun x => 2 ^ r * (x i).val / q).sum + d.length) + 2 ^ r) / 2 ^ (r + 1) : ℕ) + A.app e i
/-- A bound on the error that the digits of `T` terms and four roundings leave in `w`. -/
def digitError (r T : ℕ) : ℕ := q * T / 2 ^ (r + 1) + 1030
/-- The offset number `k`, `(X^k, X^⌊k/512⌋, 0, 0, 0)`. -/
def offset (k : Fin 8192) : Vec 5 Fq := rot (k.val : ZMod 512) (Pi.single 0 1) + rot (k.val / 512 : ℕ) (Pi.single 256 1)
/-- The rank of the first admitted challenge among 16. -/
def firstRank (c : Fin 16 → Chal) : Option (Fin 16) := (List.finRange 16).find? fun j => decide (Admitted (c j))
/-- The number of the offset of rank `j`. -/
def Profile.chosen (p : Profile) (A : Mat) (w : Digits) (y : Plus) (j : Fin 16) : Fin 8192 := p.rank A (w + Moulin.phase (A.app (modq y.int))) j

variable (p) in
/-- The values that the run leaves open. `help` is the sum of the noises of the corrupt parties, and `terms` holds all terms of a place of `w` but the
last one, which pads make uniform. A plan gives the number of further positions in each request after List. -/
structure Choices where
  (stock digits : ℕ) (signers signers' : Finset p.Party) (plan plan' : List ℕ)
  (cover : Name → Fin p.seeds → Fin 256 → Short) (pool : Name → Fin p.seeds → Fp) (points : Name → Split p)
  (help : Name → Pair) (terms : Name → List (Vec 6 Fq))

section Coordinator
def ask (x : Call p) : Adversary p x.Reply := call (R := Two (fun _ => Out) Call.Reply) (.inr x)
def hashed (x : Bytes) : Adversary p Out := call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)
variable (C : Finset p.Party) (v : Choices p)
/-- The sums `e` and `∑ d_j` of an attempt, over all members of the panels. -/
abbrev Sums := Vec 5 Fq × Vec 6 Fq
def Choices.commit (A : Mat) (a : Name) (s : Sums) : Digits := committed v.digits A s.1 (v.terms a ++ [s.2 - (v.terms a).sum])
/-- The stock: items, passes, Commit and `w*`. It gives the sums of each attempt. -/
def stock (k : Public) : Adversary p (List Sums) := do
  let all (x : p.Party → Call p) : Adversary p Unit := (p.preparers \ C).toList.forM fun j => do let _ ← ask (x j)
  [0, 1].forM fun n => do ask (.coin n); all (.hold · (.coin n))
  (List.range (2 * v.stock)).forM fun κ => do let _ ← ask (.kit κ (v.pool κ)); all (.hold · (.kit κ))
  (List.range v.stock).mapM fun a => do
    let _ ← ask (.nonce a (v.cover a)); all (.hold · (.attempt a))
    let s := (← ask (.commit a (v.points a))).getD 0 + (modq (v.help a).1, modq (v.help a).2)
    all (.take · a (v.commit k.1.2 a s)); pure s
/-- Asks for up to `n` positions from `i` on, and stops at a pass. -/
def asks (coin : Name) : ℕ → ℕ → Adversary p (Option (ℕ × Vec 5 Fq))
  | 0, _ => pure none
  | n + 1, i => do match ← ask (.ask coin) with | some (some z) => pure (some (i, z)) | _ => asks coin n (i + 1)
/-- The requests after List. Each one releases the positions of the last Mask, from `i` on, and masks further ones. The result holds the position
that passed, with `μ + c s₁` and the number of masked positions. -/
def rounds (S : List p.Party) (coin : Name) (toss : Toss) : List ℕ → List Fp → ℕ → Adversary p (Option (ℕ × Vec 5 Fq × ℕ))
  | [], _, _ => pure none
  | more :: plan, D, i => do
    let r ← S.mapM fun j => ask (.step j coin toss D more)
    match ← asks coin D.length i with
    | some x => pure (some (x.1, x.2, i + D.length + more))
    | none => rounds S coin toss plan ((r.getLastD none).join.getD []) (i + D.length)
/-- The signature at a position, from the shift `y⁺`, the rank `j`, its hash and challenge, the sum `e` and the released value. -/
def Profile.assemble (p : Profile) (k : Public) (x : Position) (y : Plus) (j : Fin 16) (ct : Bytes) (c : Chal) (e z : Vec 5 Fq) : Sig :=
  signature k ct c (p.candidate k.1.2 x.commit y j) (z + e + modq y.int + offset (p.chosen k.1.2 x.commit y j))
/-- What a list gives: the position that passed, the number of masked positions, the assembled signature, and the same if Verify accepts it. -/
structure Result where (position masked : ℕ) (made : Sig) (sig : Option Sig)
/-- One list, from List to Reclaim. -/
def serveList (k : Public) (sums : List Sums) (l : Listing p) (plan : List ℕ) : Adversary p (Option Result) := do
  let S := (l.signers \ C).toList
  let toss := ((← S.mapM fun j => ask (.list j l)).getLastD none).join.getD 0
  let some (i, z, masked) ← rounds S l.coin toss (plan ++ [0]) [] 0 | pure none
  S.forM fun j => ask (.reclaim j l.coin i)
  let some x := l.positions[i]? | pure none
  let y ← ask (.plus toss l i); let mu ← digest hashed k.pk l.msg
  let h ← each 16 fun j => challengeOf hashed mu (p.candidate k.1.2 x.commit y j)
  let some j := firstRank fun j => (h j).2 | pure none
  let σ := p.assemble k x y j (h j).1 (h j).2 (sums.getD x.attempt 0).1 z
  pure (some ⟨i, masked, σ, if ← accepts hashed 55 k.pk l.msg σ then some σ else none⟩)
/-- The first list, on all attempts. -/
def Choices.first (A : Mat) (sums : List Sums) (msg : Bytes) : Listing p :=
  ⟨v.signers, msg, 0, (List.range v.stock).map fun a => ⟨a, v.commit A a (sums.getD a 0), a⟩⟩
/-- The second list, on the attempts after the pass. -/
def Choices.second (A : Mat) (sums : List Sums) (r : Result) (msg : Bytes) : Listing p :=
  ⟨v.signers', msg, 1, (List.range' (r.position + 1) (v.stock - (r.position + 1))).map fun a =>
    ⟨a, v.commit A a (sums.getD a 0), if a < r.masked then v.stock + a else a⟩⟩
/-- The sums, and the results of both lists. -/
structure Outcome where (sums : List Sums := []) (first second : Option Result := none)
/-- A plan cut to `n` positions, with one more request for those that it leaves. -/
def cut : ℕ → List ℕ → List ℕ
  | n, [] => [n]
  | n, a :: plan => min a n :: cut (n - a) plan
/-- The coordinator. The plan of the second list is cut to its length. -/
def coordinate (msg msg' : Bytes) : Adversary p Outcome := do
  let some k ← ask .key | pure {}
  let sums ← stock C v k
  let some r ← serveList C k sums (v.first k.1.2 sums msg) v.plan | pure { sums }
  let l := v.second k.1.2 sums r msg'
  pure ⟨sums, r, ← serveList C k sums l (cut l.positions.length v.plan')⟩
end Coordinator

/-! ## The true values of a position -/
section Values
variable (H : Bytes → Out) (key : Key) (V : Vault p) (l : Listing p)
/-- The shift of position `i` under the true coin, if it was drawn. -/
def Vault.shift (i : ℕ) : Option Plus := V.shifts (V.coins l.coin, l, i)
/-- The hash at the candidate of rank `j`. -/
def hashAt (x : Position) (y : Plus) (j : Fin 16) : Bytes := commitment H key.pub.pk l.msg (p.candidate key.1.2 x.commit y j)
def chalAt (x : Position) (y : Plus) (j : Fin 16) : Chal := sampleInBall (H (hashAt H key l x y j))
/-- The verdict on the true number. -/
def Vault.Passes (x : Position) (c : Chal) : Prop :=
  (V.kits x.kit).Passes .three (index p.seeds (statistic key.2 (V.nonces x.attempt) c + (V.kits x.kit).mask))
/-- Position `i` is `x`, its shift is `y`, and its first admitted challenge has the rank `j`. -/
def Picked (i : ℕ) (x : Position) (y : Plus) (j : Fin 16) : Prop :=
  l.positions[i]? = some x ∧ V.shift l i = some y ∧ firstRank (chalAt H key l x y) = some j
/-- Each position whose shift was drawn has an admitted challenge. Else the signers close the list. -/
def AllPicked : Prop := ∀ i y, V.shift l i = some y → ∃ x j, Picked H key V l i x y j
/-- The tests of the format on true values: `z` is short, `c t₀ - c s₂ - y'` stays under `γ₂` with the error `err`, and at most 55 hints are set. -/
def Formed (err : ℕ) (x : Position) (c : Chal) (s : Sums) (σ : Sig) : Prop := size (centred σ.z) < 524288 - 196 ∧
  size (centred (modq (scale c (low key.pub.2) - scale c key.2.2) - (s.2 - key.1.2.app (V.nonces x.attempt).mask))) + err < 261888 ∧ weight σ.h ≤ 55
/-- The signature of the true values. -/
def sigAt (x : Position) (y : Plus) (j : Fin 16) (s : Sums) : Sig := let c := chalAt H key l x y j
  p.assemble key.pub x y j (hashAt H key l x y j) c s.1 ((V.nonces x.attempt).mask + modq (scale c key.2.1))
/-- The message is signed. Let each position whose shift was drawn have an admitted challenge, and let all positions before `i` be refused. Then position
`i` has a pick. If it passes, the list stops there, and gives the signature of the true values if the format holds. -/
def Serves (err : ℕ) (sums : List Sums) (B : Book p) (r : Option Result) : Prop := l.msg ∈ B.signed ∧
  (AllPicked H key V l → ∀ i < l.positions.length,
    (∀ i' < i, ∀ x y j, Picked H key V l i' x y j → ¬ V.Passes key x (chalAt H key l x y j)) → ∃ x y j, Picked H key V l i x y j ∧
      (V.Passes key x (chalAt H key l x y j) → ∃ o ∈ r, o.position = i ∧ let s := sums.getD x.attempt 0; let σ := sigAt H key V l x y j s
        o.made = σ ∧ (Formed key V err x (chalAt H key l x y j) s σ → o.sig = some σ ∧ Valid H key.pub.pk l.msg σ)))
/-- All tests of `Serves` hold at the position where the list stopped, and the list gave the signature. -/
def Met (err : ℕ) (sums : List Sums) (o : Result) : Prop := AllPicked H key V l ∧
  (∀ i < o.position, ∀ x y j, Picked H key V l i x y j → ¬ V.Passes key x (chalAt H key l x y j)) ∧ ∃ x y j, Picked H key V l o.position x y j ∧
    let s := sums.getD x.attempt 0; let σ := sigAt H key V l x y j s
    V.Passes key x (chalAt H key l x y j) ∧ Formed key V err x (chalAt H key l x y j) s σ ∧ o.sig = some σ ∧ Valid H key.pub.pk l.msg σ
end Values

/-- **The format.** If `w*` is formed from terms with the true sum, the tests on true values make the stock verifier accept. -/
def Completes : Prop := ∀ (p : Profile) (H : Bytes → Out) (key : Key) (V : Vault p) (l : Listing p) (x : Position) (y : Plus) (j : Fin 16) (s : Sums)
  (r : ℕ) (d : List (Vec 6 Fq)), d.sum = s.2 → x.commit = committed r key.1.2 s.1 d →
  Formed key V (digitError r d.length) x (chalAt H key l x y j) s (sigAt H key V l x y j s) → Valid H key.pub.pk l.msg (sigAt H key V l x y j s)

variable (C C' : Finset p.Party) (Q : ℕ) (v : Choices p)
/-- The premises of a run: a profile in bounds, at most `f` corrupt parties, two sets of `T` preparers, 1 to 16 attempts under the cap, a plan that masks all
positions, points whose units sum to 1, `T₂` terms for each place, and a key that passes its test. -/
def Runs (key : Key) : Prop := p.Ok ∧ #C ≤ p.f ∧ (∀ S ∈ [v.signers, v.signers'], S ⊆ p.preparers ∧ #S = p.T) ∧ 1 ≤ v.stock ∧ v.stock ≤ 16 ∧
  v.stock ≤ Q ∧ v.plan.sum = v.stock ∧ (∀ a, (v.points a).Sums C a ∧ (v.terms a).length + 1 = p.T₂) ∧ KeyTest key.2
/-- The run under a key, with the function `H` as the hash. -/
def honestRun (H : Bytes → Out) (key : Key) (msg msg' : Bytes) : PMF ((Outcome × Book p) × Vault p) :=
  fixed H ((around C C' Q (coordinate C v msg msg')).serve (keeper key) {})

/-- **Lists sign.** The first list serves as `Serves` says. After a pass before the last position, with a pick at each position, so does
the second list, on reclaimed items. -/
def SignsWhen : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes),
  Runs C Q v key → ∀ r ∈ (honestRun C C' Q v H key msg msg').support, let o := r.1.1; let err := digitError v.digits p.T₂
    Serves H key r.2 (v.first key.1.2 o.sums msg) err o.sums r.1.2 o.first ∧ ∀ x ∈ o.first, x.position + 1 < v.stock →
      AllPicked H key r.2 (v.first key.1.2 o.sums msg) →
      Serves H key r.2 (v.second key.1.2 o.sums x msg') err o.sums r.1.2 o.second
/-- **All tests can pass together.** With Moulin's ranking, 11 or more digits, at most 25 terms, a short key and a hash whose challenges at `w₁ = 0` are admitted,
and for each position `i` before the last one, some end of the run has the first list refuse up to `i` and sign there, and the second list sign too. One
point shows this, so the claim carries no rate. -/
def MaySign : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes) (i : ℕ),
  Runs C Q v key → p.rank = Moulin.ranked → 11 ≤ v.digits → p.T₂ ≤ 25 → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 →
  (∀ m ∈ [msg, msg'], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))) → i + 1 < v.stock →
  ∃ r ∈ (honestRun C C' Q v H key msg msg').support, let o := r.1.1; let err := digitError v.digits p.T₂
    ∃ x ∈ o.first, ∃ x' ∈ o.second, x.position = i ∧ Met H key r.2 (v.first key.1.2 o.sums msg) err o.sums x ∧
      Met H key r.2 (v.second key.1.2 o.sums x msg') err o.sums x'
/-- **The verdict passes often.** For a short key that passes its test, a fit challenge and any named pieces, a new nonce and a new kit pass with
a chance of at least 0.56. -/
def PassRate : Prop := ∀ (p : Profile) (key : Key) (c : Chal) (known : Fin p.seeds → Fin 256 → Short) (pool : Fin p.seeds → Fp),
  p.Ok → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2 → Fit c → ENNReal.ofReal 0.56 ≤
    (do let V ← Vault.answer key (.nonce 0 known) ({} : Vault p); let V ← Vault.answer key (.kit 0 pool) V.2
        pure V.2 : PMF (Vault p)).toOuterMeasure {V | V.Passes key ⟨0, 0, 0⟩ c}

end MoulinTables
