import Refine.GraupelKeygen.Statement.Reading
/-! # The tests of the code give those of Graupel.Keygen.Checks

The model has an upload, fixed before two coins, and tests on true openings. Here the upload is read from a run after round
25, the coins are the answers of two hashes, and the tests are those that the code makes on the replies to rounds 26, 28
and 29. That openings and lists are true for some values z and points x is a condition of the event, as in the model. No claim
ties z and x to the parties' shares. In section 5 of proofs/graupel-keygen.md the MAC check K6 pays for z and the coins, and the digest in the echo of round 30
for the lists. The calls are programmed to answer as the coins, so the bound says nothing of one fixed hash, and it counts no
retries. -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Finset Aeneas Aeneas.Std Result Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ)
open _root_.Graupel.Keygen.Checks (prime primeQ count Layout Upload Bits Weights Passes odds)

/-- The 54 groups and the tie, on the 222,784 secrets. -/
def groups : Layout where
  G := 55
  X := At.bits
  holds := holds
  boundSq b := boundSq b
  pick b r i := if i.val = 512 * b + r then 1 else if b.val = 54 ∧ i.val = 512 * 55 + r then 2 ^ 16 else 0
  key := ⟨fun j => ⟨At.ok + j, by have := j.2; simp only [At.ok, At.bits]; omega⟩, fun _ _ h => Fin.ext (by simpa using h)⟩
abbrev Coins' := Bits × Weights groups
/-- The number of claim k on the rows at prime l. -/
def onRows (l : Fin 34) (k : ℕ) : ℕ := ∑ i with i < l, count i + k

variable (U : Outside) (v : Public)
/-- The whole error of group b is ct b less the map lin b on the secrets before a and on Γ. -/
structure Errors where (ct : Fin 54 → Fin 61440 → ℤ) (lin : Fin At.a ⊕ Fin 128 → Fin 54 → Fin 61440 → ℤ)
/-- On the halves of this table, pull_back weighs these errors. No claim shows this, or Explains, for the crate's calls. -/
def Weighs (e : Errors) : Prop := ∀ l η α, let x := U.pull (prime l) η (upTo 72 (v.halves U (prime l))) α
  let sum (f : Fin 54 → Fin 61440 → ℤ) := ∑ b : Fin 54 with l ∈ holds b.castSucc, α b.castSucc * ∑ j, η j * f b j
  (∀ i, x.secrets i = -sum (e.lin (.inl i))) ∧ (∀ k, x.gamma k = -sum (e.lin (.inr k))) ∧ x.constant = sum e.ct
/-- A row of the main ring is additive in its error modulo each prime. The law Forms.main covers small errors alone, and this extends it. -/
def Adds : Prop := ∀ sk sk2 ok s γ c₁ (a b : ℕ → ℤ), ∀ n < 72, let r := shape n; ∀ i < r.primes.length, ∀ k < r.count,
  let row (e : ℕ → ℤ) : ZMod (r.primes.getD i 0) := (U.mainRow sk sk2 ok s γ r c₁ (upTo r.count e)).getD (r.count * i + k) 0
  row (a + b) + row 0 = row a + row b
/-- These are the errors of the table: on any values, it holds the rows on these values with the errors ct - lin. -/
def Explains (e : Errors) : Prop := Adds U ∧ ∀ ξ γ : ℕ → ℤ, ∃ g, v.limbs = (formAll U v.seed ξ γ v.rho g).dropLast ∧
  ∀ r < 72, ∀ k < (shape r).count, let b := Fin.ofNat 54 ((offset r + k) / 61440); let j := Fin.ofNat 61440 (offset r + k)
    g r k = e.ct b j - ∑ i, e.lin i b j * i.elim (fun i => ξ i.val) fun k => γ k.val
/-- The model's upload, for the true values z on the long row, the matrix A, and the points x i of the honest parties i in H. -/
def upload (e : Errors) (z : ℕ → Fp) (H : Finset ℕ) (x : ℕ → ℕ → ZQ) : Upload groups where
  secret i := (z i).valMinAbs
  centre k := rounded k * (z (At.a + k)).valMinAbs + if k = 0 then 116906 else 0
  u k := (z (At.gamma + k) - rounded k * z (At.a + k) - if k = 0 then 116906 else 0 : Fp)
  mask i := z (At.m + i)
  mask₂ r := z (At.m2 + r)
  mask₃ r := z (At.m3 + r)
  ct b := if h : b.val < 54 then e.ct ⟨b, h⟩ else 0
  lin b j i := if h : b.val < 54 then match i with
      | .inl i => if h' : i.val < At.a then e.lin (.inl ⟨i, h'⟩) ⟨b, h⟩ j else 0
      | .inr k => e.lin (.inr k) ⟨b, h⟩ j
    else match i with
      | .inl i => if i.val = At.a + j then weight j else 0
      | .inr k => if k.val = j then -2 ^ 24 else 0
  t := v.t
  A r i := if At.s ≤ i.val ∧ i.val < At.a then tPart U (Pi.single i.val 1) v.rho r else 0
  honest := H
  point _ i j := (x i j).val
  d j := v.opened (At.ok + j)
  digitMask l k j := z (At.n + firstDigit (onRows l k) + j)
  digitMaskT k j := z (At.n + firstDigit (182 + k) + j)
  digitMaskS l k j := z (At.n + firstDigit (188 + 10 * l + k) + j)
  maskPoint l k i := (x i (15360 + 10 * l + k)).val
/-- Under the coins of the run, the hashes answer as the model's coins c. -/
def Answers (c : Coins') : Prop := v.bits U = c.1 ∧
  (∀ l (k : Fin (count l)), (∀ b, l ∈ holds b → v.alpha U (onRows l k) l b = (c.2.1 l k).1 b) ∧ v.beta U (onRows l k) l = (c.2.1 l k).2) ∧
  (∀ (k : Fin 6) r, v.drawn U (182 + k) q r.val = c.2.2.1 k r) ∧
  ∀ (l : Fin 6) (k : Fin 10) j, v.drawn U (188 + 10 * l + k) (primeQ l) j.val = c.2.2.2 l k j

/-- **The tests.** On true openings and true lists of honest parties, K1 to K5 give the model's tests. -/
def Tests : Prop := groups.Fits ∧ ∀ U v e z H x c T N (forms : List Fp) y, Weighs U v e → Answers U v c → forms.length = 5390 →
  (∀ f, 2 ≤ f → f < 5390 → forms.getD f 0 = v.form U z 1 f) → (∀ i ∈ H, i ∈ Icc 1 N ∧ ∀ l, ∀ k < 10, y i l k = v.listed U (x i) l k) →
  v.K1 T → Public.Short T forms 2 (2 ^ 63) → Public.Short T forms 514 (2 ^ 69) → v.K4 U T (forms.drop 1026) →
  v.K5 U T N (forms.drop 1026) y → Passes T (upload U v e z H x) (fun _ => v.shown) c

/-! ## The bound, on the code's calls -/
/-- The party takes each reply in turn with no abort, and ends in a state under Q. -/
def Takes [Ext] {E : Type} (I : moulin_mpc.engine.Engine E) (c : moulin_mpc.crs.Crs) (Q : party.Party E → Prop) :
    party.Party E → List (Slice U8) → Prop
  | p, [] => Q p
  | p, y :: ys => ∃ m p', party.Party.round I p c y = ok (.Ok m, p') ∧ Takes I c Q p' ys
/-- The state of the specification after these replies. -/
def Late.after (O : Calls) : Late → List Bytes → Option Late
  | s, [] => some s
  | s, y :: ys => ((s.step O U y).toOption.bind (·.2)).bind (after O · ys)
/-- A party that awaits the reply to round 25, calls X c for each pair of coins, and five replies, which may read the coins. -/
structure Trial where
  (X : Coins' → Ext) (U : Coins' → Outside) (U₀ : Outside) (E : Type) (I : moulin_mpc.engine.Engine E) (crs : moulin_mpc.crs.Crs)
  (p : party.Party E) (s : late.Late) (st : Late) (e : Errors) (z : ℕ → Fp) (H : Finset ℕ) (x : ℕ → ℕ → ZQ)
  (y : Coins' → Fin 5 → Slice U8)
namespace Trial
variable (t : Trial)
def upload : Upload groups := GraupelKeygen.upload t.U₀ t.st.pub t.e t.z t.H t.x
/-- The calls are lawful, their matrix and errors do not change with the coins, and the reply to round 26 reads the first
coin alone. -/
def Fair : Prop := t.p.early = none ∧ t.p.late = some t.s ∧ t.st.round = 25 ∧
  (∀ c, @Lawful (t.X c) (t.U c) ∧ LateIs (t.U c) t.s t.st ∧ (t.U c).matrix = t.U₀.matrix ∧ Weighs (t.U c) t.st.pub t.e) ∧
  (∀ c c', c.1 = c'.1 → t.y c 1 = t.y c' 1) ∧ (∀ i ∈ t.H, i ∈ Icc 1 t.st.com.N) ∧ t.upload.Sized
/-- The party takes all five replies, where the calls answer as c, and openings and the lists of honest parties are true. -/
def Passes (c : Coins') : Prop := @Takes (t.X c) t.E t.I t.crs (fun _ => True) t.p (List.ofFn (t.y c)) ∧
  ∀ s', t.st.after (t.U c) (@calls (t.X c).toMoulinUnaided) (List.ofFn fun i => bytes (t.y c i).val) = some s' → Answers (t.U c) s'.pub c ∧
    (∀ f, 2 ≤ f → f < 5390 → s'.forms.getD f 0 = s'.pub.form (t.U c) t.z 1 f) ∧
    ∀ l ∈ land (ofAll 29) t.st.ch.parties t.st.ch.place (bytes (t.y c 4).val), ∀ i ∈ t.H, l.entry 1 (i - 1) =
      write (formsQ 10) (List.ofFn fun a : Fin 6 => upTo 10 fun k => (s'.pub.listed (t.U c) (t.x i) a k).val)
/-- The errors are the table's, T parties are honest, and the calls answer as any coins. -/
def Full : Prop := t.st.com.T ≤ #t.H ∧ ∀ c, Explains (t.U c) t.st.pub t.e ∧ ∀ v, Answers (t.U c) v c
end Trial
/-- **The bound.** A false upload passes with at most the chance of Graupel.Keygen.Checks.Sound. -/
def Carried : Prop := ∀ t : Trial, t.Fair → t.upload.False t.st.com.T →
  odds (unif Coins') t.Passes ≤ 2 ^ (-136.26 : ℝ) + 2 ^ (-133.88 : ℝ)
/-- **What is not false.** Where e names the table's errors, an upload that is not false has t = A s₁ + s₂, and its table holds
the rows on the secrets and Γ with errors that are short in each group. -/
def Reads : Prop := ∀ U v e z H x T, Explains U v e → let W := upload U v e z H x; ¬ W.False T →
  let ξ (i : ℕ) := (z i).valMinAbs
  v.t = tPart U ξ v.rho ∧ ∃ g, v.limbs = (formAll U v.seed ξ (fun k => W.values (.inr (.ofNat 128 k))) v.rho g).dropLast ∧
    ∀ b : Fin 54, 128 * Projection.normSq (groups.modulus b.castSucc) (fun j : Fin 61440 => let n : ℕ := 61440 * b + j
      ∑ r ∈ range 72 with offset r ≤ n ∧ n < offset r + (shape r).count, g r (n - offset r)) < T * boundSq b

/-! ## The premises can be met -/
/-- A fair and full trial has a false t, and in another the upload passes on all coins. No trial is shown in which a false t comes with
true openings. -/
def Able : Prop := Wide → (∃ t : Trial, t.Fair ∧ t.Full ∧ t.upload.t ≠ fun r => ∑ i, t.upload.A r i * t.upload.secret i) ∧
  ∃ t : Trial, t.Fair ∧ t.Full ∧ ∀ c, t.Passes c
/-- Under some lawful calls, whose ML-KEM makes and opens capsules, the reading starts a party. Each party of three, of which two
upload, takes eight replies once it has sent round 23, and then stores. No run of rounds 1 to 22 is shown. -/
def Reaches : Prop := Wide → ∃ (_ : Ext) (U : Outside), Lawful U ∧ (∀ k r, U.valid k → (U.enc k r).isSome) ∧
  (∀ s c, c.length = 1568 → (U.dec s c).isSome) ∧
  (∃ kem hk C y fresh, ∀ ε ω, ∃ r, Stage.start (ε := ε) (ω := ω) calls U True kem hk C [] y fresh = .ok r) ∧
  ∀ (E : Type) (I : moulin_mpc.engine.Engine E) crs, ∀ j < 3, ∃ (p : party.Party E) (s : late.Late) (st : Late) (ys : List (Slice U8)),
    p.early = none ∧ p.late = some s ∧ LateIs U s st ∧ st.round = 23 ∧ st.com.T = 2 ∧ st.com.N = 3 ∧ st.ch.place = j ∧ ys.length = 8 ∧
    Takes I crs (fun p => ∃ y z p', party.Party.round I p crs y = ok (.Ok (.Store z), p')) p ys
end Refine.GraupelKeygen
