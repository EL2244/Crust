import OutsideTables.Statement.Signers

/-! # Frazil for outside signers: honest parties sign

A bound on forgers also holds for a protocol that never signs. This file states that this one can sign. An honest coordinator has one batch made for a set `S`, with
`stock` attempts, twice as many kits and two coins. It serves a first list of all attempts, shows the release, and serves a second list on the freed attempts,
with new kits in place of the masked ones. Corrupt parties follow the steps, and the coordinator adds the noise of corrupt makers. The code for a list is written
once (`serve`), over five actions (`Hands`). This file runs them on the ideal steps, and `Wire/Honest` on messages.

The claims are for each fixed function in place of the hash, and each end of the run. `SignsWhen` says what a list gives on the true values, and `MaySign` that all tests
can pass together. One point shows the second claim, so it gives no rate. Widths, moves of the centres and the noise of corrupt makers have no cap, so the claims also
hold for profiles that almost never sign. Open always comes with Mask, Respond comes after a pass, and a list holds items of one batch. So the pipeline, Respond with
each Answer and lists that mix batches, which Table 2 prices, have no honest run here. -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal signature commitment Valid)
open MoulinTables (Name Position Plus Split Short Fp Result firstRank committed digitError offset chalAt hashAt statistic index KeyTest Admitted)
open Moulin (Digits)

/-- The values that the run leaves open. Before the Answer at position `i` of a list, the positions below `lead i` are masked and opened too. The known pieces of `r` and
`r̂` and the noise of corrupt makers go by the index of the item. -/
structure Choices (p : Profile) where
  (stock digits : ℕ) (signers : Finset p.Holder) (lead lead' : ℕ → ℕ)
  (cover : ℕ → Fin p.seeds → Fin 256 → Short) (pool : ℕ → Fin p.seeds → Fp) (help : ℕ → p.Helper → Pair)
variable {p : Profile}
/-- A list with its seeds and its end. -/
structure Served (p : Profile) where (list : Listing p) (seeds : Seeds p) (result : Option Result)
/-- The terms `d_a` of each attempt, by index, and both lists. -/
structure Outcome (p : Profile) where (terms : ℕ → List (Vec 6 Fq) := fun _ => []) (first second : Option (Served p) := none)
/-- The actions of the coordinator on a list: calls of `H` and `H₊`, step 1 with its reply, steps 2 and 3, and steps 4 to 6, which give `Z` at a pass. -/
structure Hands (p : Profile) (Q : Type) (A : Q → Type) (τ : Type) where
  hash : Bytes → Prog Q A Out
  plus : Seeds p → Listing p → ℕ → Prog Q A Plus
  list : Listing p → Prog Q A (Seeds p)
  ahead : Listing p → ℕ → Pick → Prog Q A τ
  test : Listing p → ℕ → Pick → τ → Prog Q A (Option (Vec 5 Fq))

namespace Choices
variable (v : Choices p) (C : Finset p.Helper)
/-- The request. Each signer draws its first salt. -/
def order : Order p := ⟨v.signers, v.stock, 2 * v.stock, 2, fun _ => 1⟩
/-- The noise of the corrupt makers of the attempt `n`. -/
def helped (n : Name) : Pair := ∑ a ∈ p.narrow n ∩ C, v.help n.unpair.2 a
def first (w : ℕ → Digits) (s : Sealed p) (msg : Bytes) : Listing p :=
  ⟨v.signers, msg, nameOf 0 0, s.2 0, (List.range v.stock).map fun i => ⟨nameOf 0 i, w i, nameOf 0 i⟩⟩
def second (w : ℕ → Digits) (s : Sealed p) (x : Result) (msg : Bytes) : Listing p :=
  ⟨v.signers, msg, nameOf 0 1, s.2 1, (List.range' (x.position + 1) (v.stock - (x.position + 1))).map fun i =>
    ⟨nameOf 0 i, w i, nameOf 0 (if i < x.masked then v.stock + i else i)⟩⟩
end Choices

namespace Hands
variable {Q τ : Type} {A : Q → Type} (h : Hands p Q A τ) (k : Public) (help : Name → Pair) (l : Listing p) (e : Seeds p)
/-- Pick, as the coordinator runs it, and then Mask and Open. It stops where no challenge is admitted. -/
def prepare (i : ℕ) : Prog Q A (Option (Plus × Pick × τ)) := do
  let w := (l.at i).commit; let y ← h.plus e l i; let mu ← digest h.hash k.pk l.msg
  let c ← each 16 fun t => challengeOf h.hash mu (p.helpers.candidate k.1.2 w y t)
  (firstRank fun t => (c t).2).elim (pure none) fun t => let π : Pick := ⟨(c t).1, p.helpers.chosen k.1.2 w y t, (c t).2⟩
    (fun x => some (y, π, x)) <$> h.ahead l i π
/-- Prepares `n` more positions. -/
def fill : ℕ → List (Plus × Pick × τ) → Prog Q A (Option (List (Plus × Pick × τ)))
  | 0, held => pure (some held)
  | n + 1, held => do (← h.prepare k l e held.length).elim (pure none) fun x => fill n (held ++ [x])
/-- The positions from `i` on, up to the first pass. Then it forms `z = Z + y⁺ + o` and the hint, and outputs the signature if Verify accepts it. -/
def rounds (lead : ℕ → ℕ) : ℕ → ℕ → List (Plus × Pick × τ) → Prog Q A (Option Result)
  | 0, _, _ => pure none
  | n + 1, i, held => do
    let some held ← h.fill k l e (min l.positions.length (max (i + 1) (lead i)) - held.length) held | pure none
    let some (y, π, x) := held[i]? | pure none
    let some z ← h.test l i π x | rounds lead n (i + 1) held
    let a := l.at i
    let σ := signature k π.tilde π.chal (Moulin.bucket (Moulin.offsetBy k.1.2 (a.commit + Moulin.phase (k.1.2.app (modq y.int))) π.offset))
      (z + modq (help a.attempt).1 + modq y.int + offset π.offset)
    pure (some ⟨i, held.length, σ, if ← accepts h.hash 55 k.pk l.msg σ then some σ else none⟩)
def serve (lead : ℕ → ℕ) : Prog Q A (Served p) := do
  let e ← h.list l
  (⟨l, e, ·⟩) <$> h.rounds k help l e lead l.positions.length 0 []
/-- Both lists, from the terms and commitments of the batch. -/
def lists (v : Choices p) (C : Finset p.Helper) (terms : ℕ → List (Vec 6 Fq)) (s : Sealed p) (msg msg' : Bytes) : Prog Q A (Outcome p) := do
  let w (i : ℕ) := committed v.digits k.1.2 0 (terms i)
  let o ← h.serve k (v.helped C) (v.first w s msg) v.lead
  let some x := o.result | pure ⟨terms, some o, none⟩
  if x.position + 1 < v.stock then (⟨terms, some o, some ·⟩) <$> h.serve k (v.helped C) (v.second w s x msg') v.lead' else pure ⟨terms, some o, none⟩
end Hands

/-! ## On the ideal steps -/
section Ideal
variable (C : Finset p.Helper) (Cs : Finset p.Holder) (v : Choices p)
def ask (x : Call p) : Adversary p x.Reply := call (R := Two (fun _ => Out) Call.Reply) (.inr x)
/-- The call `x` at all honest signers, in order. -/
def everyone {β : Type} (S : Finset p.Holder) (x : p.Holder → Adversary p β) : Adversary p (List β) := (S \ Cs).toList.mapM x
/-- The actions. The last call of List shows the seeds, and the last call of Mask the number. -/
def idealHands : Hands p (Bytes ⊕ Call p) (Two (fun _ => Out) Call.Reply) Unit where
  hash x := call (R := Two (fun _ => Out) Call.Reply) (.inl x)
  plus e l i := ask (.plus e l i)
  list l := do
    let e := ((← everyone Cs l.signers fun j => ask (.list j l.coin l.msg (l.positions.map fun x => (x.attempt, x.kit)) (some 0))).getLastD none).join.getD 0
    let _ ← everyone Cs l.signers fun j => ask (.seeds j l.coin e)
    pure e
  ahead l i _ := do
    let d := ((← everyone Cs l.signers fun j => ask (.mask j l.coin i)).getLastD none).join.getD 0
    let _ ← everyone Cs l.signers fun j => ask (.open j l.coin i d)
  test l i _ _ := do
    let _ ← everyone Cs l.signers fun j => ask (.answer j l.coin i)
    let z := (← ask (.ask l.coin i)).join
    if z.isSome then let _ ← everyone Cs l.signers fun j => ask (.respond j l.coin i)
    let _ ← everyone Cs l.signers fun j => ask (.show j l.coin i z.isSome)
    pure z
/-- The whole run. The points of Commit and all terms `d_a` of an attempt but one are further choices. -/
def coordinate (points : ℕ → Split p.helpers) (some' : ℕ → List (Vec 6 Fq)) (msg msg' : Bytes) : Adversary p (Outcome p) := do
  let some k ← ask .key | pure {}
  let _ ← ask (.order 0 v.order)
  let _ ← everyone Cs v.signers fun j => do let _ ← ask (.draw j); ask (.join j 0)
  (List.range (2 * v.stock)).forM fun i => do let _ ← ask (.kit (nameOf 0 i) (v.pool i))
  let Ω ← (List.range v.stock).mapM fun i => do
    let _ ← ask (.nonce (nameOf 0 i) (v.cover i)); (·.getD 0) <$> ask (.commit (nameOf 0 i) (points i))
  let terms (i : ℕ) := some' i ++ [Ω.getD i 0 + image k.1.2 (v.helped C (nameOf 0 i)) - (some' i).sum]
  let _ ← everyone Cs v.signers fun j => ask (.take j 0 (fun i => committed v.digits k.1.2 0 (terms i)) 0)
  (idealHands Cs).lists k v C terms 0 msg msg'
end Ideal

/-! ## The true values -/
section Values
variable (H : Bytes → Out) (key : Key) (V : Vault p) (noise : Name → Vec 5 Fq × Vec 6 Fq) (err : ℕ) (o : Served p)
/-- Position `i` is `x`, its shift is `y`, and the candidate of rank `j` has the first admitted challenge. -/
def Picked (i : ℕ) (x : Position) (y : Plus) (j : Fin 16) : Prop :=
  o.list.positions[i]? = some x ∧ V.shifts (o.seeds, o.list, i) = some y ∧ firstRank (chalAt H key ⟨∅, o.list.msg, 0, []⟩ x y (p := p.helpers)) = some j
/-- Each position whose shift was drawn has an admitted challenge. -/
def AllPicked : Prop := ∀ i y, V.shifts (o.seeds, o.list, i) = some y → ∃ x j, Picked H key V o i x y j
/-- The challenge of rank `j`, and the signature on the true values, where `noise` holds `∑ y_a` and `∑ y'_a` over all makers. -/
def Served.chal (x : Position) (y : Plus) (j : Fin 16) : Chal := chalAt H key ⟨∅, o.list.msg, 0, []⟩ x y j (p := p.helpers)
def Served.sig (x : Position) (y : Plus) (j : Fin 16) : Sig := p.helpers.assemble key.pub x y j (hashAt H key ⟨∅, o.list.msg, 0, []⟩ x y j (p := p.helpers))
  (o.chal H key x y j) 0 ((noise x.attempt).1 + modq (scale (o.chal H key x y j) key.2.1))
/-- The tests of the format: `z` is short, `c t₀ - c s₂ - y'` and the error of the digits stay within half a bucket, and there are at most 55 hints. -/
def Formed (x : Position) (y : Plus) (j : Fin 16) : Prop := let c := o.chal H key x y j; let σ := o.sig H key noise x y j
  size (centred σ.z) < 524092 ∧ size (centred (modq (scale c (low key.pub.2) - scale c key.2.2) - (noise x.attempt).2)) + err < 261888 ∧ weight σ.h ≤ 55
/-- No position before `i` passes. -/
def RefusedBefore (i : ℕ) : Prop := ∀ i' < i, ∀ x y j, Picked H key V o i' x y j → ¬ V.items.Passes key x (o.chal H key x y j)
/-- **The list is served.** The message is signed. If all picks exist, the run reaches each position before which none passes. If that position passes, the list ends
there on the true values, and if they fit the format, it outputs a signature that the stock verifier accepts. -/
def Serves (B : Book p) : Prop := o.list.msg ∈ B.signed ∧ (AllPicked H key V o → ∀ i < o.list.positions.length, RefusedBefore H key V o i →
  ∃ x y j, Picked H key V o i x y j ∧ (V.items.Passes key x (o.chal H key x y j) → ∃ r ∈ o.result, r.position = i ∧ r.made = o.sig H key noise x y j ∧
    (Formed H key noise err o x y j → r.sig = some r.made ∧ Valid H key.pub.pk o.list.msg r.made)))
/-- All tests pass on a list that ends at position `i` with a valid signature. -/
def Met (i : ℕ) : Prop := AllPicked H key V o ∧ RefusedBefore H key V o i ∧ ∃ x y j, Picked H key V o i x y j ∧
  V.items.Passes key x (o.chal H key x y j) ∧ Formed H key noise err o x y j ∧ ∃ r ∈ o.result, r.position = i ∧
    r.sig = some (o.sig H key noise x y j) ∧ Valid H key.pub.pk o.list.msg (o.sig H key noise x y j)
end Values
/-- **Both lists are served.** The second one runs if the first one has released before its last position. -/
def BothServed (H : Bytes → Out) (key : Key) (V : Vault p) (noise : Name → Vec 5 Fq × Vec 6 Fq) (B : Book p) (v : Choices p) (msg msg' : Bytes)
    (o : Outcome p) : Prop := let err := digitError v.digits p.T₂
  ∃ a ∈ o.first, a.list.msg = msg ∧ a.list.positions.length = v.stock ∧ Serves H key V noise err a B ∧ ∀ x ∈ a.result, x.position + 1 < v.stock →
    ∃ b ∈ o.second, b.list.msg = msg' ∧ b.list.positions.length + x.position + 1 = v.stock ∧ Serves H key V noise err b B
/-- **All tests pass on both lists.** The first one is refused up to position `i`, and the second one signs at its first position. -/
def BothMet (H : Bytes → Out) (key : Key) (V : Vault p) (noise : Name → Vec 5 Fq × Vec 6 Fq) (v : Choices p) (i : ℕ) (o : Outcome p) : Prop :=
  ∃ a ∈ o.first, ∃ b ∈ o.second, Met H key V noise (digitError v.digits p.T₂) a i ∧ Met H key V noise (digitError v.digits p.T₂) b 0
/-- The premises on a run: a profile in bounds, the corrupt sets, a batch that fits, room under the cap, and a key that passes its test. -/
def Stands (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (v : Choices p) (key : Key) : Prop :=
  p.Ok ∧ #C ≤ p.h ∧ #Cs < p.T ∧ v.order.Fits ∧ 1 ≤ v.stock ∧ v.stock ≤ 16 ∧ v.stock ≤ Q ∧ KeyTest key.2
/-- The further premises of the claims that all tests can pass: the ranking of Pick in specs/moulin-signing.md, 11 or more digits, at most 25 makers, a short key, and a hash that admits the
challenge of the candidate 0. -/
def Tame (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes) : Prop := p.rank = Moulin.ranked ∧ 11 ≤ v.digits ∧ p.T₂ ≤ 25 ∧
  size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ ∀ m ∈ [msg, msg'], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))

/-- The true noise on the ideal steps: the vault keeps `∑ y_a`, and the terms sum to `A ∑ y_a + ∑ y'_a`. -/
def idealNoise (C : Finset p.Helper) (v : Choices p) (key : Key) (V : Vault p) (o : Outcome p) (n : Name) : Vec 5 Fq × Vec 6 Fq :=
  let y := V.noise n + modq (v.helped C n).1; (y, (o.terms n.unpair.2).sum - key.1.2.app y)
/-- The ends of the run under a key. -/
def honestRun (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (v : Choices p) (points : ℕ → Split p.helpers) (some' : ℕ → List (Vec 6 Fq))
    (H : Bytes → Out) (key : Key) (msg msg' : Bytes) : PMF ((Outcome p × Book p) × Vault p) :=
  fixed H ((around C Cs Q (coordinate C Cs v points some' msg msg')).serve (keeper key) {})
/-- **Lists sign on the ideal steps,** also on freed items. -/
def SignsWhen : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (v : Choices p) points some' (H : Bytes → Out) (key : Key)
  (msg msg' : Bytes), Stands C Cs Q v key → (∀ i, (points i).Sums C (nameOf 0 i) ∧ (some' i).length + 1 = p.T₂) →
  ∀ r ∈ (honestRun C Cs Q v points some' H key msg msg').support, BothServed H key r.2 (idealNoise C v key r.2 r.1.1) r.1.2 v msg msg' r.1.1
/-- **All tests can pass together,** for each position `i` before the last. -/
def MaySign : Prop := ∀ (p : Profile) (C : Finset p.Helper) (Cs : Finset p.Holder) (Q : ℕ) (v : Choices p) points some' (H : Bytes → Out) (key : Key)
  (msg msg' : Bytes) (i : ℕ), Stands C Cs Q v key → (∀ i, (points i).Sums C (nameOf 0 i) ∧ (some' i).length + 1 = p.T₂) → Tame v H key msg msg' →
  i + 1 < v.stock → ∃ r ∈ (honestRun C Cs Q v points some' H key msg msg').support, BothMet H key r.2 (idealNoise C v key r.2 r.1.1) v i r.1.1

end OutsideTables
