import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.Model.Game
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
/-! # Rime: the forgery game with the identity scheme as code

The game is that of Rime.Model.Game, but for three things. The oracles are one function on byte strings for SHAKE128
and one for SHAKE256, which the adversary, the identity scheme and honest code all read, and the adversary gets whole
streams. The identity scheme is code that may call both functions in key generation, signing and verification. The win
does not count the adversary's calls. A stream of SHAKE128 has 8 blocks. ML-KEM-1024 and F stay fixed functions. -/
open Common Rime.Model
noncomputable section
namespace Rime.Shake
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {σ α : Type}

abbrev Hash := Bytes ⊕ Bytes
abbrev Ans (L : ℕ) : Hash → Type := Two (fun _ => Wide.Stream) fun _ => B L
def law (L : ℕ) : (z : Hash) → PMF (Ans L z) := laws (fun _ => unif Wide.Stream) fun _ => unif (B L)
abbrev Code (L : ℕ) := Prog Hash (Ans L)
def spot (p : Wide.Spot) : Bytes := p.1.bytes ++ [.ofNat 256 p.2.2, .ofNat 256 p.2.1]
def reads (L : ℕ) : (z : Whole.Hash) → Code L (z.Ans L)
  | .o y => .ask (.inr y) .ret | .a rho => Wide.expandA (fun p => .ask (.inl (spot p)) .ret) rho
def text {G : Setting} {T : Signer G} (C : Whole.Coding T) (z : Ora T) : Code C.L z.Ans := (C.text z).via (reads C.L)
def full {G : Setting} {T : Signer G} (C : Whole.Coding T) : Face T :=
  ⟨Hash, Ans C.L, law C.L, Hash, Ans C.L, fun z => call z, text C⟩
structure Coded (L : ℕ) (VK σ : Type) where
  (key : Key → Code L VK) (sign : Key → (ctx msg : Bytes) → Key → Code L (Option σ))
  (verify : VK → (ctx msg : Bytes) → σ → Code L Bool)

inductive Sent (ρ : Row) (W : World ρ.n) (σ : Type)
  | one (e : FirstEntry) | two (e : SecondEntry (setting ρ W) × σ) | three (e : ThirdEntry (setting ρ W)) (parcels : List (Parcel (setting ρ W)))
  | four (op : Option Seed) | sealed (vw : Dig) (pub : Public (setting ρ W)) (s : Box × σ)
inductive Reply (ρ : Row) (W : World ρ.n) (σ : Type)
  | one (e : Party (setting ρ W) → FirstEntry) | two (e : Party (setting ρ W) → SecondEntry (setting ρ W) × σ)
  | three (e : Party (setting ρ W) → ThirdEntry (setting ρ W)) (parcel : Party (setting ρ W) → Parcel (setting ρ W)) | four (e : Party (setting ρ W) → Option Seed)
structure Rec (ρ : Row) (W : World ρ.n) (σ : Type) where (V : Dig) (pub : Public (setting ρ W)) (seals : Party (setting ρ W) → Box × σ)
inductive Run (ρ : Row) (W : World ρ.n) (σ : Type)
  | two (run rs vw₁ : Dig) (e₁ : Party (setting ρ W) → FirstEntry) (mine : SecondEntry (setting ρ W) × σ) | other (a : _root_.Rime.Run (setting ρ W))
def bare : Model.Message ρ W → Option (Sent ρ W σ)
  | .one e => some (.one e) | .three e l => some (.three e l) | .four op => some (.four op) | _ => none

section
variable (x : Tests) (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))
def roundDigest (vw₁ : Dig) (j : Party (setting ρ W)) (m : SecondEntry (setting ρ W)) : Y (signer ρ W) Dig := do
  H (.round vw₁ 2 (number j) (← H (.entry (.two m))))
def toTwo (run rs : Dig) (mine : FirstEntry) (e : Party (setting ρ W) → FirstEntry) : Y (signer ρ W) (Dig × SecondEntry (setting ρ W) × Dig × Key) := do
  let pid ← H (.description p)
  test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
  if x.emptyDeals then all (parties _) fun j => all ((above j).filter (sent j · = [])) fun k => do
    test ((e j).deal j k = some (← H (.dealDigest pid j k [])))
  let vw₁ ← view pid 1 fun j => .one (e j)
  let m : SecondEntry (setting ρ W) := ⟨(W.kem.gen (← H (.draw run vw₁ .kem))).1, ← H (.dealDraw rs .coin)⟩
  pure (vw₁, m, ← roundDigest vw₁ i m, ← H (.draw run vw₁ .sig))
def toThree (run rs vw₁ : Dig) (e₁ : Party (setting ρ W) → FirstEntry) (e : Party (setting ρ W) → SecondEntry (setting ρ W)) :
    Y (signer ρ W) (ThirdEntry (setting ρ W) × List (Parcel (setting ρ W)) × _root_.Rime.Run (setting ρ W)) := do
  let pid ← H (.description p)
  test (∀ j, W.kem.valid (e j).ek)
  all (parties _) fun j => do test ((← H (.coin pid j (e j).coin)) = (e₁ j).coin)
  let vw₂ ← view vw₁ 2 fun j => .two (e j)
  let (rho, sid) ← H (.rho vw₁ fun j => (e j).coin); let A ← expandA rho
  let E ← (dealtBy i).mapM fun C => do piece (← H (.dealDraw rs (.seed C))) sid C
  let out ← (above i).mapM fun j => do
    let (enc, key) := W.kem.enc (e j).ek (← H (.draw run vw₂ (.m (number j) (e j).ek)))
    let ps ← H (.pair key vw₂ (number i) (number j) enc); let y ← dealSeeds rs i j; let y' := hide y (← H (.pad ps))
    test (x.zeros → y = [] ∨ y' ≠ y); pure ((enc, y'), ← H (.tag ps y'), ← H (.give ps))
  let κ := (← H (.rootKey (← H (.dealDraw rs .root)))).1
  let ids ← ((above i).zip out).mapM fun (j, o) => do keyId (← H (.pairKey o.2.2)) sid i j
  let img ← if dealtBy i = [] then pure none else do
    let op ← H (.dealDraw rs (.opening vw₂)); let (head, pad) ← H (.image vw₂ i op)
    test (x.zeros → op ≠ 0 ∧ ∀ k, pad k ≠ 0)
    pure (some (head, List.zipWith Wide.xor (E.map fun y => Wide.of (Common.image A y.2)) (List.ofFn pad)))
  let m : ThirdEntry (setting ρ W) := ⟨out.map (·.2.1), ← keyId κ sid i i, ids, none, img⟩
  pure (m, out.map (·.1), .three run rs vw₁ vw₂ e₁ rho sid (fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0) m)
def toCert (run rs vw₂ vw₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party (setting ρ W) → ThirdEntry (setting ρ W)) (ps : Party (setting ρ W) → Dig)
    (got : Party (setting ρ W) → List Key) (mine : Option Seed) (e : Party (setting ρ W) → Option Seed) :
    Y (signer ρ W) (Dig × Public (setting ρ W) × Box × Dig × Key) := do
  test (e i = mine ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ [])
  let pads ← (parties _).mapM fun j => (e j).elim (pure []) fun op => do
    let (head, pad) ← H (.image vw₂ j op); test ((e₃ j).images.map (·.1) = some head); pure (List.ofFn pad)
  let im (C : PieceSet (setting ρ W)) : Option (Vec 6 Fq) := do
    let j ← dealer C; let k := (dealtBy j).idxOf C
    Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← pads[j.val]?)[k]?))
  test (∀ C, (im C).isSome)
  let pub : Public (setting ρ W) := ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (im C).getD 0⟩
  let vw₄ ← view vw₃ 4 fun j => .four (e j)
  let gid ← H (.group (← H (.description p)) vw₄ (← H (.publicValues pub)))
  let κ ← (others i).mapM fun j => H (.pairKey (ps j))
  let sp ← (held i).mapM fun C => match dealer C with
    | some j => if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
    | none => failure
  let sec := flat ((← H (.dealDraw rs .root)) :: κ ++ sp)
  let mac ← H (G := setting ρ W) (.mac seed gid (number i) sec); let b : Box := (xorBytes sec (← H (.box seed mac)).bytes, mac)
  discard (load pub i (keys (← unbox seed gid (number i) b))); test (x.zeros → b.1 ≠ sec)
  pure (vw₄, pub, b, ← H (.certify gid (number i) b), ← H (.draw run vw₄ .sig))
def named (V : Dig) (pub : Public (setting ρ W)) : Y (signer ρ W) Dig := do H (.group (← H (.description p)) V (← H (.publicValues pub)))
end

variable (x : Tests) (C : Whole.Coding (signer ρ W)) (S : Coded C.L W.identity.VK σ)
abbrev Step := OptionT (Code C.L)
def up (u : Y (signer ρ W) α) : Step C α := OptionT.mk (u.run.via (text C))
def sign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Step C σ := do
  let xi ← up C (H (.identity seed)); OptionT.mk (S.sign xi (context c) m.bytes rnd)
def passes (vk : W.identity.VK) (c : String) (m : Dig) (s : σ) : Step C Unit := do
  let b ← OptionT.lift (S.verify vk (context c) m.bytes s); up C (test b)
section
variable (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W))
def round1 : Step C (Sent ρ W σ × Run ρ W σ) := do
  let y ← up C (Model.round1 p seed i); pure (← up C (need (bare y.1)), .other y.2)
def round : Run ρ W σ → Reply ρ W σ → Step C (Sent ρ W σ × Option (Run ρ W σ))
  | .other (.one run rs mine), .one e => do
    let (vw₁, m, d, rnd) ← up C (toTwo x p i run rs mine e); let s ← sign C S seed "round" d rnd
    pure (.two (m, s), some (.two run rs vw₁ e (m, s)))
  | .two run rs vw₁ e₁ mine, .two e => do
    up C (test (e i = mine))
    (parties _).forM fun j => do passes C S (p.keys j) "round" (← up C (roundDigest vw₁ j (e j).1)) (e j).2
    let (m, l, a) ← up C (toThree x p i run rs vw₁ e₁ fun j => (e j).1); pure (.three m l, some (.other a))
  | .other a, .three e parcel => do
    let y ← up C (Model.round x p seed i a (.three e parcel)); pure (← up C (need (bare y.1)), y.2.map .other)
  | .other (.four run rs vw₂ vw₃ rho sid e₃ ps got mine), .four e => do
    let (vw₄, pub, b, d, rnd) ← up C (toCert x p seed i run rs vw₂ vw₃ rho sid e₃ ps got mine e)
    pure (.sealed vw₄ pub (b, ← sign C S seed "certify" d rnd), none)
  | _, _ => failure
def check (r : Rec ρ W σ) : Step C (Group (setting ρ W)) := do
  up C (test (∀ j, Listed j (r.pub.ids j).2.1 (r.pub.ids j).2.2 ∧ (r.seals j).1.1.length = 32 * secretLength j))
  let gid ← up C (named p r.V r.pub)
  (parties _).forM fun j => do passes C S (p.keys j) "certify" (← up C (H (.certify gid (number j) (r.seals j).1))) (r.seals j).2
  pure ⟨gid, r.pub.rho, ← up C (expandA r.pub.rho), r.pub.img, fun j => (r.pub.ids j).2.2⟩
def recover (r : Rec ρ W σ) : Step C (Group (setting ρ W) × Held (setting ρ W)) := do
  let g ← check C S p r; pure (g, ← up C do load r.pub i (keys (← unbox seed g.gid (number i) (r.seals i).1)))
end

inductive Move (ρ : Row) (W : World ρ.n) (σ : Type)
  | name (p : Description (setting ρ W)) | start (i : Fin ρ.n) | deliver (m : ℕ) (r : Reply ρ W σ)
  | recover (i : Fin ρ.n) (r : Rec ρ W σ) | ack (i : Fin ρ.n) (gid : Dig) | request (m : ℕ) (y : Masked.Req ρ W)
abbrev Move.Reply : Move ρ W σ → Type
  | name _ => Unit | start _ | deliver .. => Option (Sent ρ W σ) | recover .. => Bool | ack .. => Option σ
  | request _ y => Option y.Rep
structure State (ρ : Row) (W : World ρ.n) (σ : Type) where (base : Model.State ρ W) (live : ℕ → Option (Run ρ W σ))
def opening : Code C.L (Keys ρ W × State ρ W σ) := do
  let seed ← sample (unif (Fin ρ.n → Key))
  let vk ← each ρ.n fun j => if j ∉ W.C then some <$> (text C (.h (.identity (seed j))) >>= S.key) else pure none
  pure (vk, ⟨⟨seed, vk, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩, fun _ => none⟩)
def answer : (y : Move ρ W σ) → State ρ W σ → Code C.L (y.Reply × State ρ W σ)
  | .name p, s => (fun r => (r.1, { s with base := r.2 })) <$> (Model.answer x (.name p) s.base).via (text C)
  | .start j, s => match s.base.description with
    | some p => if j ∉ W.C then (round1 C p (s.base.seed j) j).run >>= fun o =>
        pure (o.map (·.1), ⟨{ s.base with runs := s.base.runs ++ [(j, none)] }, update s.live s.base.runs.length (o.map (·.2))⟩)
      else pure (none, s)
    | none => pure (none, s)
  | .deliver m r, s => match s.base.description, s.base.runs[m]?, s.live m with
    | some p, some (j, _), some a => (round x C S p (s.base.seed j) j a r).run >>= fun o =>
        pure (o.map (·.1), { s with live := update s.live m (o.bind (·.2)) })
    | _, _, _ => pure (none, s)
  | .recover j r, s => match s.base.description with
    | some p => if j ∉ W.C then (recover C S p (s.base.seed j) j r).run >>= fun o =>
        pure (o.isSome, { s with base := { s.base with processes := s.base.processes ++ o.toList } })
      else pure (false, s)
    | none => pure (false, s)
  | .ack j gid, s => if j ∉ W.C then do
      let rnd ← sample (unif Key); (·, s) <$> (sign C S (s.base.seed j) "ack" gid rnd).run
    else pure (none, s)
  | .request m y, s => (fun r => (r.1, { s with base := r.2 })) <$> (Model.answer x (.request m y) s.base).via (text C)
structure Output (ρ : Row) (W : World ρ.n) (σ : Type) where (record : Rec ρ W σ) (ctx msg sig : Bytes)
def final (k : Counts) (least : Prop) (weak : Bool) (f : Output ρ W σ) (s : State ρ W σ) : Code C.L Bool :=
  s.base.description.elim (pure false) fun p => do
    (← (check C S p f.record).run).elim (pure false) fun g => do
      let l := under (G := setting ρ W) s.base.log g.gid; let msg := format f.ctx f.msg
      let a ← pointOf (fun y => text C (Ora.f y)) g.pk msg f.sig
      pure (decide (f.ctx.length < 256 ∧ (∃ y ∈ a, if weak then ∀ j S con, (j, .bind S con msg) ∉ l else ¬ Released l y) ∧
        Within k least s.base))
abbrev Replies (ρ : Row) (W : World ρ.n) (σ : Type) (L : ℕ) := Two (Ans L) (Move.Reply (ρ := ρ) (W := W) (σ := σ))
abbrev Player (ρ : Row) (W : World ρ.n) (σ : Type) (L : ℕ) := Keys ρ W → Prog (Hash ⊕ Move ρ W σ) (Replies ρ W σ L) (Output ρ W σ)
def host : (y : Hash ⊕ Move ρ W σ) → State ρ W σ → Code C.L (Replies ρ W σ C.L y × State ρ W σ)
  | .inl z, s => (·, s) <$> call z
  | .inr y, s => answer x C S y s
def game (k : Counts) (least : Prop) (weak : Bool) : Game (Keys ρ W) (Replies ρ W σ C.L) (Output ρ W σ) :=
  .on (law C.L) (opening C S) (host x C S) (final C S k least weak)
end Rime.Shake
