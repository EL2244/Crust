import OutsideTables.Statement.Wire.Translator
import OutsideTables.Statement.Honest

/-! # Frazil for outside signers, on messages: honest parties sign

The coordinator of section 3 runs the lists of `Statement/Honest` on messages. It weighs the rows, adds the messages of each step, reads the tokens `κ^P`, removes the
wraps, tells the verdict by the commitments, shows it, and forms `Z` from Respond, the messages for `y` and the streams `G(V, ·)`. Corrupt helpers follow the steps on
their named points, with zero seeds and tokens, and corrupt signers hold zero shares, since their streams are left out.

The true noise is not kept on messages. So the claims run a copy of the game that notes it (`noting`), and `NotesOnly` ties this copy to the game. They are for
fixed functions in place of all oracles but `H₊`. They ask that the accept sums of a refused position miss a commitment (`Shut`), which fails with a chance near
`2^-255` for each attempt and kit when the oracles are random. No claim gives this chance, or a rate. -/
noncomputable section
namespace OutsideTables.Wire
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Fp committed)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (v : Choices p)

/-! ## The coordinator -/
variable (R) in
/-- What the adversary names, the hand-offs and rows of enrolment of all honest helpers, and all commitments. -/
structure Tally where (key : p.Helper → KeyPart R) (ν : Named R) (handed : p.Helper → Handed R) (enrolled : p.Helper → Rows R) (sealed : Sealed p)
def play (x : Move R) : Player R x.Reply := call (R := Two (fun _ => Out) Move.Reply) (.inr x)
def everyone {β : Type} (S : Finset p.Holder) (x : p.Holder → Player R β) : Player R (List β) := (S \ Cs).toList.mapM x
/-- The value of a message under the label `l`. -/
def valueAt (l : Label R) : Option (Message R) → l.Msg
  | some m => if h : m.1 = l then h ▸ m.2 else 0
  | none => 0
namespace Tally
variable (T : Tally R)
/-- What helper `a` sent for the attempt `n`. -/
def gift (n : Name) (a : p.Helper) : Gift R := beyond (T.handed a).attempts n.unpair.2
/-- The rows of a helper. Those of a corrupt one come from its named points. -/
def rows (z : Home p) (a : p.Helper) : Rows R := if a ∈ C then Mine.packed { T.ν.points a with toKeyPart := T.key a } (2 * v.stock) z a else
  match z with | .enrol _ => T.enrolled a | .attempt n => (T.gift n a).1 | .kits _ t => beyond (T.handed a).kits t
/-- The sum of the messages under a label, with the same form on the weighed rows. -/
def total (l : Label R) (ms : List (Option (Message R))) : l.Msg := let z := homes (R := R) l.listing.signers l.position
  (ms.map (valueAt l)).sum + term (fun k => (k.grid R).weigh (R.senders (z k.group) k) ∅ (T.rows C v (z k.group) · k)) 0 0 l
/-- The actions on messages. Steps 2 and 3 give `D`, `e^P` and `e²`. -/
def hands : Hands p (Bytes ⊕ Move R) (Two (fun _ => Out) Move.Reply) (Fp × R.L × R.K) where
  hash x := call (R := Two (fun _ => Out) Move.Reply) (.inl x)
  plus e l i := Prod.fst <$> play (.call (.plus e l i))
  list l := do
    let u : Seeds p := T.total C v (.list l) (← everyone Cs l.signers fun j =>
      Prod.snd <$> play (.call (.list j l.coin l.msg (l.positions.map fun x => (x.attempt, x.kit)) none)))
    let e (t) := let a := p.keeper (.coin l.coin) t; if a ∈ C then 0 else u t + T.ν.seed l.coin a
    let _ ← everyone Cs l.signers fun j => play (.seeds j l.coin e)
    pure e
  ahead l i π := do
    let d : Fp := T.total C v (.mask l i π) (← everyone Cs l.signers fun j => Prod.snd <$> play (.call (.mask j l.coin i)))
    (d, ·) <$> T.total C v (.open l i π d) <$> everyone Cs l.signers fun j => Prod.snd <$> play (.call (.open j l.coin i d))
  test l i π x := do
    let n := (l.at i).attempt; let a := p.keeper (.attempt n); let part (t) := if a t ∈ C then 0 else T.ν.token n (a t)
    let u : p.Place → R.Tok × (Bool → R.K) := T.total C v (.answer l i π x.1 x.2) (← everyone Cs l.signers fun j => play (.answer j l.coin i x.2))
    let tok (t) := (u t).1 + (part t).1
    let w : p.Place → Wrap R ← each (p.h + 1) fun t =>
      if a t ∈ C then pure 0 else (fun w : Wrap R => w - (T.gift n (a t)).2.2.2) <$> play (.oracle (.wrap n (a t) (tok t)))
    let κ (b t) := (u t).2 b - ∑ t', w t' t b + (part t).2 b
    let c : p.Place → Word ← each (p.h + 1) fun t => play (.oracle (.show n (a t) true (κ true t)))
    if c = fun t => T.sealed.1 n.unpair.2 t true then do
      let r : Vec 5 Fq := T.total C v (.respond l i π x.1) (← everyone Cs l.signers fun j => Prod.snd <$> play (.call (.respond j l.coin i)))
      let V : p.Place → Vec 5 Fq ← each (p.h + 1) fun t => if a t ∈ C then pure 0 else play (.oracle (.cover n (a t) (tok t) (κ true t)))
      let _ ← everyone Cs l.signers fun j => play (.show j l.coin i true (κ true))
      pure (some (r + ∑ b ∈ p.wide n \ C, (T.gift n b).2.2.1 + ∑ t, V t))
    else do
      let _ ← everyone Cs l.signers fun j => play (.show j l.coin i false (κ false))
      pure none
end Tally
/-- The whole run, with the named points `named` of the key and the named values `ν` of the batch. -/
def coordinate (named : p.Helper → KeyPart R) (ν : Named R) (msg msg' : Bytes) : Player R (Outcome p) := do
  let some k ← play (.key fun _ => named) | pure {}
  let _ ← play (R := R) (.call (.order 0 v.order))
  let _ ← everyone Cs v.signers fun j => do let _ ← play (R := R) (.call (.draw j)); Prod.fst <$> play (R := R) (.call (.join j 0))
  (List.range (2 * v.stock)).forM fun i => do let _ ← play (R := R) (.call (.kit (nameOf 0 i) (v.pool i)))
  (List.range v.stock).forM fun i => do let _ ← play (R := R) (.call (.nonce (nameOf 0 i) (v.cover i)))
  let handed : p.Helper → Handed R ← each p.M fun a => (·.getD ⟨0, 0, 0, 0⟩) <$> play (.hand a 0 ν)
  let enrolled : p.Helper → Rows R ← each p.M fun a => (·.getD 0) <$> play (.enrol a v.signers)
  let shows ← each p.most fun i => each (p.h + 1) fun t => let a := p.keeper (.attempt (nameOf 0 i)) t; if a ∈ C then do
      let c₀ : Word ← play (.oracle (.show (nameOf 0 i) a false 0)); let c₁ : Word ← play (.oracle (.show (nameOf 0 i) a true 0))
      pure fun b => if b then c₁ else c₀
    else pure ((handed a).sealed.1 i t)
  let seals ← each p.most fun i => each (p.h + 1) fun t => let a := p.keeper (.coin (nameOf 0 i)) t
    if a ∈ C then play (.oracle (.commit (nameOf 0 i) a 0)) else pure ((handed a).sealed.2 i t)
  let T : Tally R := ⟨named, ν, handed, enrolled, beyond shows, beyond seals⟩
  let terms (i : ℕ) := (p.narrow (nameOf 0 i)).toList.map fun a => if a ∈ C then image k.1.2 (v.help i a) else (T.gift (nameOf 0 i) a).2.1
  let _ ← everyone Cs v.signers fun j =>
    play (.take j 0 (fun i => committed v.digits k.1.2 0 (terms i)) T.sealed (∑ a with a ∉ C, (handed a).macs j))
  (T.hands C Cs v).lists k v C terms T.sealed msg msg'

/-! ## The run -/
/-- `move`, where a helper draws its noises first, and their sums over the honest makers are noted. Nothing reads this note. -/
def noting (key : Key) : (x : Move R) → (Desk R × Vault p) × (Name → Pair) → With R Bytes (fun _ => Out) (x.Reply × (Desk R × Vault p) × (Name → Pair))
  | .hand a b ν, ((W, V), y) => (W.book.orders b).elim (pure (none, (W, V), y)) fun x => if W.Ready C a b x then do
      let ν := W.naming b ν
      let (W, _) ← (List.range x.attempts).foldlM (fun s i => (·.2) <$> booked C Cs cap key True (.commit (nameOf b i) (ν.split C' (nameOf b i))) s) (W, V)
      let W := { W with named := update W.named b (some ν) }
      if ∀ i < x.attempts, nameOf b i ∈ W.book.committed then do
        let m ← points C' key V ν b a
        let u ← sample (each p.most fun i => if i < x.attempts then m.noise ν (nameOf b i) a else pure 0)
        (fun r => (some r, ({ W with handed := insert (a, b) W.handed }, V), fun n => if n.unpair.1 = b then y n + beyond u n.unpair.2 else y n)) <$>
          hand C Cs m ν W.matrix a (fun n => pure (beyond u n.unpair.2)) b x
      else pure (none, (W, V), y)
    else pure (none, (W, V), y)
  | x, (s, y) => (fun r => (r.1, r.2, y)) <$> move C C' Cs cap key x s
/-- Fixed functions for `H` and the further oracles. -/
def oracles (H : Bytes → Out) (g : (z : Table R) → z.Val) : (z : Bytes ⊕ Table R) → Two (fun _ => Out) Table.Val z | .inl z => H z | .inr z => g z
/-- The ends of a run, in the game and in the copy that notes the noise. -/
def played {α : Type} (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (P' : Player R α) : PMF (α × Desk R × Vault p) :=
  fixed (oracles H g) (P'.serve (σ := Desk R × Vault p) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Cs cap key x s) ({}, {}))
def noted {α : Type} (H : Bytes → Out) (g : (z : Table R) → z.Val) (key : Key) (P' : Player R α) : PMF (α × (Desk R × Vault p) × (Name → Pair)) :=
  fixed (oracles H g) (P'.serve (σ := (Desk R × Vault p) × (Name → Pair)) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => noting C C' Cs cap key x s) (({}, {}), 0))
/-- The true noise: the noted sums and the noise of the corrupt makers. -/
def trueNoise (y : Name → Pair) (n : Name) : Vec 5 Fq × Vec 6 Fq := (modq (y n + v.helped C n).1, modq (y n + v.helped C n).2)
/-- For each attempt and kit of the batch, some honest keeper has an accept token `κ¹` such that `κ¹ + f¹ λ'` misses its commitment. -/
def Shut (g : (z : Table R) → z.Val) (ν : Named R) : Prop := ∀ i < v.stock, ∀ i' < 2 * v.stock, ∃ t, let n := nameOf 0 i; let a := p.keeper (.attempt n) t
  let κ := (∑ j ∈ v.signers \ Cs, g (.parts n) a j).2.2.2 true + (ν.token n a).2 true
  a ∉ C ∧ g (.oracle (.show n a true (κ + (g (.guards (nameOf 0 i'))).2.2 t true * (g .locks).2))) ≠ g (.oracle (.show n a true κ))

/-- **The note changes nothing else.** -/
def NotesOnly : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (α : Type) (P' : Player R α) H g key,
  (noted C C' Cs cap H g key P').map (fun r => (r.1, r.2.1)) = played C C' Cs cap H g key P'
/-- **Lists sign on messages,** also on freed items. -/
def SignsOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (v : Choices p) named (ν : Named R) H g key
  (msg msg' : Bytes) (ε ε' : ℝ), Stands C Cs cap v key → Fine C C' Cs R ε ε' → Shut C Cs v g ν →
  ∀ r ∈ (noted C C' Cs cap H g key (coordinate C Cs v named ν msg msg')).support,
    BothServed H key r.2.1.2 (trueNoise C v r.2.2) r.2.1.1.book v msg msg' r.1
/-- **All tests can pass together on messages,** for all oracles that meet `Shut`, and such oracles exist. -/
def MaySignOnMessages : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (v : Choices p) named (ν : Named R) H key
  (msg msg' : Bytes) (ε ε' : ℝ) (i : ℕ), Stands C Cs cap v key → Fine C C' Cs R ε ε' → Tame v H key msg msg' → i + 1 < v.stock → (∃ g, Shut C Cs v g ν) ∧
  ∀ g, Shut C Cs v g ν → ∃ r ∈ (noted C C' Cs cap H g key (coordinate C Cs v named ν msg msg')).support,
    BothMet H key r.2.1.2 (trueNoise C v r.2.2) v i r.1

end OutsideTables.Wire
