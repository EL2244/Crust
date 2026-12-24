import Common.Hardness
import Quantum.Puncture.Statement
/-! # Tables in place of encapsulated keys, until a holder is corrupted

Honest parties use the secrets of a KEM only inside inputs of a random oracle. In the table game a call may name a secret
by a symbol, and a string counts as that secret only once its sender or receiver is corrupted. So the table game never
reads a hidden secret. The claims bound the gap between the two games by IND-CCA, for an adversary that corrupts at any
time and queries the oracle in superposition.

The player is the adversary together with all honest code, and in a protocol honest code alone names secrets. All key
pairs and encapsulations are drawn at the start, and the player gets all public keys and ciphertexts, which honest code
may keep back until it sends them. It may also open any other ciphertext. Both only help the player.

Limits. The hashes inside the KEM are fixed functions. The later step of a proof, which fixes an entry when its secret is
exposed, is not stated here. Gates and time are not counted. Each reduction compares each query with all secrets and
tests may in superposition, so may must be a short reversible test. It holds the table as a private random oracle, for
which a quantum-secure PRF serves, at one more term in each advantage. On a finite domain a function that is independent
on 2 q + N points serves too, where N counts all classical calls as in Counts, at 2 q + N products for each query.
For quantum players the advantages stand under a root and take the factor d. -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Function
variable {K G α : Type} {RG : G → Type}

/-- A KEM on coins, with receivers B, encapsulations E and ν places for secrets in an input of the oracle. may says which
encapsulations may stand in a place, given the public data and the rest x of the input. -/
structure Box (K : Type) where
  (Sd Cn EK DK CT B E X Y : Type) (ν : ℕ)
  [finSd : Fintype Sd] [neSd : Nonempty Sd] [finCn : Fintype Cn] [neCn : Nonempty Cn] [finB : Fintype B] [finE : Fintype E]
  [finY : Fintype Y] [neY : Nonempty Y]
  (gen : Sd → EK × DK) (enc : EK → Cn → CT × K) (dec : DK → CT → K) (dest : E → B)
  may : (B → EK) × (E → CT) → X → Fin ν → E → Prop
attribute [instance] Box.finSd Box.neSd Box.finCn Box.neCn Box.finB Box.finE Box.finY Box.neY
variable (M : Box K)
namespace Box
def kem (G : Type) (RG : G → Type) : Kem G RG K :=
  ⟨M.EK, M.DK, M.CT, M.gen <$> sample (unif M.Sd), fun ek => M.enc ek <$> sample (unif M.Cn), fun dk c => pure (M.dec dk c)⟩
/-- The chance that an honest encapsulation does not decapsulate to its secret. -/
def fails : ℝ := Textbook.pr (unif (M.Sd × M.Cn)) fun z =>
  M.dec (M.gen z.1).2 (M.enc (M.gen z.1).1 z.2).1 ≠ (M.enc (M.gen z.1).1 z.2).2
abbrev Public := (M.B → M.EK) × (M.E → M.CT)
abbrev Coins := (M.B → M.Sd) × (M.E → M.Cn)
/-- The public data, the secrets, all coins, and the exposed encapsulations. -/
structure State where
  (pub : M.Public) (key : M.E → K) (coins : M.Coins) (seen : Set M.E)
/-- The encapsulations under the keys ek, with none exposed. -/
def deal (ek : M.B → M.EK) (z : M.Coins) : M.State :=
  ⟨(ek, fun e => (M.enc (ek (M.dest e)) (z.2 e)).1), fun e => (M.enc (ek (M.dest e)) (z.2 e)).2, z, ∅⟩
/-- The sender's secret of e, the receiver's secret of e, or a string. -/
inductive Place | sent (e : M.E) | got (e : M.E) | str (k : K)
/-- hash queries the oracle. open gives the name of c if c is an honest ciphertext to b, and else the secret that b reads from c. sender and receiver corrupt
a party and give its coins. A leak of the secret of e alone is a call of sender, of which honest code passes on less.
other passes to the environment. -/
inductive Call (G : Type) | hash (p : Fin M.ν → M.Place) (x : M.X) | «open» (b : M.B) (c : M.CT) | sender (e : M.E)
  | receiver (b : M.B) | other (y : G)
abbrev Call.Reply (RG : G → Type) : M.Call G → Type
  | .hash .. => Option M.Y | .open .. => M.E ⊕ K | .sender _ => M.Cn | .receiver _ => M.Sd | .other y => RG y
abbrev Player (RG : G → Type) (α : Type) := Attacker M.Public (M.Call G) (Call.Reply M RG) α
variable {M}
def pickOne {E : Type} (P : E → Prop) : Option E := if h : ∃ e, P e then some h.choose else none
/-- Each named secret may stand in its place. Both games refuse other calls. -/
def State.Allows (s : M.State) (p : Fin M.ν → M.Place) (x : M.X) : Prop :=
  ∀ j e, p j = .sent e ∨ p j = .got e → M.may s.pub x j e
def State.value (s : M.State) : M.Place → K
  | .sent e => s.key e | .got e => M.dec (M.gen (s.coins.1 (M.dest e))).2 (s.pub.2 e) | .str k => k
def State.symbol (s : M.State) (x : M.X) (j : Fin M.ν) : M.Place → M.E ⊕ K
  | .sent e | .got e => .inl e
  | .str k => (pickOne fun e => e ∈ s.seen ∧ M.may s.pub x j e ∧ s.key e = k).elim (.inr k) .inl
/-- The point of the oracle in the real game, and the point of the table. -/
def State.point (s : M.State) (p : Fin M.ν → M.Place) (x : M.X) : (Fin M.ν → K) × M.X := (fun j => s.value (p j), x)
def State.entry (s : M.State) (p : Fin M.ν → M.Place) (x : M.X) : (Fin M.ν → M.E ⊕ K) × M.X := (fun j => s.symbol x j (p j), x)
variable {G' Z : Type} {R' : G' → Type}
/-- The box. pt gives the point that a query reads, dc decapsulates, and up passes a call on. -/
def host (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) (dc : M.B → M.CT → M.State → Prog (G' ⊕ Z) (Two R' fun _ => M.Y) K)
    (up : (y : G) → Prog (G' ⊕ Z) (Two R' fun _ => M.Y) (RG y)) :
    (c : M.Call G) → M.State → Prog (G' ⊕ Z) (Two R' fun _ => M.Y) (c.Reply M RG × M.State)
  | .hash p x, s => if s.Allows p x then .ask (.inr (pt s p x)) fun y => .ret (some y, s) else .ret (none, s)
  | .open b c, s => (pickOne fun e => M.dest e = b ∧ s.pub.2 e = c).elim ((fun k => (.inr k, s)) <$> dc b c s) fun e => .ret (.inl e, s)
  | .sender e, s => .ret (s.coins.2 e, { s with seen := insert e s.seen })
  | .receiver b, s => .ret (s.coins.1 b, { s with seen := s.seen ∪ {e | M.dest e = b} })
  | .other y, s => (·, s) <$> up y
def decaps (b : M.B) (c : M.CT) (s : M.State) : K := M.dec (M.gen (s.coins.1 b)).2 c
/-- The game with a random oracle on the points that pt gives. -/
def game (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) (α : Type) : Layer M.Public (Call.Reply M RG) α Unit RG α :=
  ⟨M.State, Z, fun _ => M.Y, fun _ => unif M.Y,
    fun _ => .draw (unif M.Coins) fun z => let s := M.deal (fun b => (M.gen (z.1 b)).1) z; .ret (s.pub, s),
    host pt (fun b c s => .ret (decaps b c s)) fun y => call (Sum.inl y), fun a _ => .ret a⟩
def chance (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) (E : Env G RG) (A : M.Player RG α) (P : α → Prop) : ℝ :=
  Textbook.pr (E.law ((game pt α).run A.shadow ())) P
/-- The calls that may be made in superposition. -/
def queried (a : G → Bool) : M.Call G → Bool | .hash .. => true | .other y => a y | _ => false
/-- The queries that hold a string. -/
def strings : M.Call G → Bool | .hash p _ => decide (∃ j k, p j = .str k) | _ => false

/-! ## The reduction for one encapsulation -/
/-- The call holds the hidden secret of e as a string, in a place where e may stand. -/
def State.Holds (s : M.State) (e : M.E) : M.Call G → Prop
  | .hash p x => e ∉ s.seen ∧ ∃ j, p j = .str (s.key e) ∧ M.may s.pub x j e
  | _ => False
/-- The call holds another hidden secret, or exposes e. -/
def State.Ends (s : M.State) (e : M.E) (c : M.Call G) : Prop :=
  (∃ e' ≠ e, s.Holds e' c) ∨ c = .sender e ∨ c = .receiver (M.dest e)
/-- The challenge stands at e and at its receiver. All else is made from the coins z. -/
def plant (e : M.E) (i : M.EK × M.CT × K) (z : M.Coins) : M.State :=
  let s := M.deal (update (fun b => (M.gen (z.1 b)).1) (M.dest e) i.1) z
  { s with pub := (s.pub.1, update s.pub.2 e i.2.1), key := update s.key e i.2.2 }
/-- No two encapsulations have one ciphertext, under any keys. -/
def Distinct (pub : M.Public) : Prop := ∀ e e', pub.2 e = pub.2 e' → e = e'
variable [Fintype K] [Nonempty K]
/-- The quantum program that plays the table game with the player's own registers and operations, and uses its oracle to
decapsulate for the receiver of e. It finds if another secret equals the challenge key, or if a call or a measured layer
holds it. It stops on equal ciphertexts, and where a call ends the run. -/
def solver (A : M.Player RG α) (e : M.E) : Attacker (M.EK × M.CT × K) ((G ⊕ M.CT) ⊕ (Fin M.ν → M.E ⊕ K) × M.X)
    (Two (Two RG fun _ => Option K) fun _ => M.Y) (Verdict α) :=
  ⟨A.S, A.start, fun i => .draw (unif M.Coins) fun z => let s := plant e i z
    if ∃ e' ≠ e, s.key e' = s.key e then .ret (.found false) else if ¬ Distinct s.pub then .ret .stopped else
    watch (host State.entry (fun b c s => if b = M.dest e then .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K))
        else .ret (decaps b c s)) fun y => call (Sum.inl (Sum.inl y)))
      (fun a _ => .ret a) (·.Holds e) (·.Ends e) (A.tree s.pub) s⟩
/-- Its advantage against the KEM, with the table as a private random oracle. It is signed: true key less uniform key. -/
def advantage (E : Env G RG) (A : M.Player RG α) (e : M.E) : ℝ := (M.kem G RG).cca E fun i =>
  (∃ b, · = Verdict.found b) <$> aside (fun _ => unif M.Y) ((solver A e).shadow i)

/-! ## The claims -/
/-- A claim on each player with q queries in d layers and h classical queries that hold a string, in an environment that
answers superposed calls from tables, such as further random oracles. A classical player is the case q = d = 0. -/
def Each (C : ∀ {K G α : Type} {RG : G → Type} [Fintype K] [Nonempty K] (M : Box K) (_ : Env G RG) (_ : M.Player RG α)
    (_ : G → Bool) (_ _ _ : ℕ), Prop) : Prop :=
  ∀ (K G α : Type) (RG : G → Type) [Fintype K] [Nonempty K] (M : Box K) E (A : M.Player RG α) a q d h,
    A.Meets strings (Law.Plain (queried a) · 1) q d h → Tabled E a → C M E A a q d h
/-- The chance that two encapsulations have one ciphertext. The bounds charge it apart, and no claim sizes it. By hand: fix
all key pairs and one ciphertext c. Another encapsulation that gives c and decapsulates rightly has the secret that its own
receiver reads from c, whichever receiver that is. So n encapsulations give at most n fails + n (n - 1) p / 2, where p is
the greatest chance of one secret under one public key. In ML-KEM the same holds for the message of 32 bytes, if c decrypts
rightly. This gives n δ + n (n - 1) / 2^257 for the rate δ at which decryption fails. FIPS 203 (Table 1) gives 2^-174.8 for
decapsulation in ML-KEM-1024, with the hashes taken as random functions, and then the two rates differ by a factor
1 - 2^-256. At n = 2^39 the bound is about 2^-135.8, the size of the term for failures. -/
def twins : ℝ := Textbook.pr (unif M.Coins) fun z => ¬ Distinct (M.deal (fun b => (M.gen (z.1 b)).1) z).pub
/-- Both gaps, in chances and in roots, at a bound T on the chance of a find. -/
def Gap (E : Env G RG) (A : M.Player RG α) (d : ℕ) (T : ℝ) : Prop := ∀ P,
  Textbook.Close (chance State.point E A P) (chance State.entry E A P) (2 * √(d * T)) (T + Fintype.card M.E * M.fails + M.twins)
end Box
open Box
/-- With n encapsulations and no use of names. At q = d = 0 the gap is at most the sum of the advantages and
n ((n - 1 + ν h)/|K| + fails) + twins. The root term grows as sqrt n while n is below the number of queries. No term grows with the number of corruptions. -/
def Tables : Prop := Each fun {K _ _ _ _ _} M E A _ q d h => let n : ℝ := Fintype.card M.E; let μ : ℝ := M.ν / Fintype.card K
  Gap E A d (∑ e, advantage E A e + n * ((n - 1) / Fintype.card K + (√((q + h) * μ) + √(q * μ)) ^ 2))
/-- If at most b encapsulations may stand in a place and η (d + 1) < 1, the search term is 8 b (q + h) μ, where Tables has between n h μ and
n (4 q + 2 h) μ, and all terms but failures and twins are divided by 1 - η (d + 1). A place whose secret counts only beside its own ciphertext
has b = 1, since the bounds charge equal ciphertexts apart (twins). A receiver's name does not serve in place of the ciphertext where
names are settled in the run, as when a name is a hash of a committee's description. -/
def Named : Prop := Each fun {K _ _ _ _ _} M E A _ q d h => ∀ b : ℕ, (∀ pub, Distinct pub → ∀ x j, {e | M.may pub x j e}.ncard ≤ b) →
  let n : ℝ := Fintype.card M.E; let η : ℝ := 8 * (q + h) * M.ν / Fintype.card K; η * (d + 1) < 1 →
  Gap E A d ((∑ e, advantage E A e + n * (n - 1) / Fintype.card K + b * η) / (1 - η * (d + 1)))
/-- The reduction has the player's slots and layers, one call for each query, and at most one call for each classical call. -/
def Counts : Prop := Each fun _ _ A a q d _ => ∀ e,
  (solver A e).Meets (fun _ => false) (Law.Plain (Sum.elim (Sum.elim a fun _ => false) fun _ => true) · 1) q d 0 ∧
  ∀ N, (∀ i, Law.Calls (fun _ => true) (A.tree i).skel N) → ∀ i, Law.Calls (fun _ => true) ((solver A e).tree i).skel N
def Claim : Prop := Tables ∧ Named ∧ Counts
end Adaptive.Tables
