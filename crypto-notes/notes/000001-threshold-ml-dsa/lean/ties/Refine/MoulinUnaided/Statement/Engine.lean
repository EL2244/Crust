import Refine.MoulinUnaided.Statement.EngineSteps
import Refine.MoulinUnaided.Statement.Reading
/-! # The lattice engine

A party's engine runs seven calls in turn. Each gives the message, the shares or the refusal of the step in EngineSteps,
on any reply that has the form of its fields. Further claims cover the fields, the coordinator's decoding, the pad, the
reference string and the key of draws. The calls come in order and end at the first refusal. Met joins them to the sessions,
which call them so. -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits calls fieldOf EngineStep Holding Ends)
open _root_.Moulin (Fp)
open engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine
variable {G : Setup} [X : Ext]

/-! ## What a session hands to the engine -/
/-- The layout answers as the model's, which keeps the caps. -/
structure Laid (L : layout.Layout) (D : Scene G) (opened : ℕ) (held : List ℕ) : Prop where
  caps : D.L.cts ≤ 176 ∧ D.L.pairs.length ≤ 192 ∧ ∀ p ∈ D.L.pairs, p.1 ∈ D.cts ∧ p.2 ∈ D.cts
  sizes : layout.Layout.impl.ciphertexts L ⦃ n => n.val = D.L.cts ⦄ ∧ layout.Layout.impl.pairs L ⦃ n => n.val = D.L.pairs.length ⦄
  products : L.products ⦃ r => r.start.val = 16384 * D.L.cts ⦄
  pair : ∀ p ∈ D.pairs, ∀ i : Usize, i.val = p → L.pair i ⦃ a => nats a.val = [(D.pair p).1.val, (D.pair p).2.val] ⦄
  shown : ∀ p ∈ D.pairs, ∀ i : Usize, i.val = p → L.opened_in i ⦃ r => let b := 16384 * (D.L.cts + p)
    (∀ x ∈ r.val, b ≤ x.start.val ∧ x.end.val ≤ b + 16384) ∧
    ∀ c : Cell, (∃ x ∈ r.val, x.start.val ≤ b + c ∧ b + c < x.end.val) ↔ D.L.Shown D.t p c ⦄
  counts : L.shown_count ⦃ n => n.val = opened ⦄ ∧ held.length = D.T ∧
    ∀ i n : Usize, i.val < D.T → n.val = D.T → L.held_count i n ⦃ c => c.val = held.getD i 0 ⦄
/-- A party of the signer set: its setting, its seat, and the counts of slots that the layout opens and hands out. -/
structure Signer (G : Setup) where (s : engine.Setting) (j : Party G) (opened : ℕ) (held : List ℕ)
variable (H : Calls) (P : Signer G) (D : Scene G)
structure InPlace : Prop where
  laid : Laid P.s.layout D P.opened P.held
  parties : nats P.s.parties.val = (signers D).map G.point ∧ D.T ≤ 128
  place : (signers D)[P.s.place.val]? = some P.j
  wide : Wire.Wide
/-- The reference string holds what the session reads of the model's. -/
structure CrsIs (c : crs.Crs) : Prop where
  a : ∀ k ∈ D.cts, ∃ r ∈ c.a.val[k.val]?, Residues r .Q1 16384 (co (D.s.a k))
  ka : Residues c.ka .Q2 16384 (co (D.s.ka 0))
  ca : Residues c.ca .Q3 16384 (co D.s.ca)
  cb : Residues c.cb .Q3 16384 (co D.s.cb)
  cm : Residues c.cm .Q1 16384 (co D.s.cm)
  ae : Residues c.ae .Q3 (1024 * 6 * 6) (coefs 16 fun n => nth (nth D.s.Ae (n / 6)) (n % 6))
  inside : (∀ i e, In 16 (D.s.Ae i e)) ∧ ∀ i g e, In 16 (D.s.W i g e)
  escrow : ∀ i ∈ D.t.old, ∀ x : U8, x.val = G.point i →
    c.escrow P.s.seed x ⦃ r => Residues r .Q3 (1024 * 32 * 6) (coefs 16 fun n => nth (nth (D.s.W i) (n / 6)) (n % 6)) ⦄
/-- The reply holds the fields of the step from number a on, each in its form. -/
structure Came (s : EngineStep) (L : channel.Landed) (a : Usize) (l : Landed) : Prop where
  landed : LandedIs L l
  signers : l.parties.signers.length = D.T
  fits : ∀ i f, (shape D P.opened P.held s)[i]? = some f →
    l.fields[a.val + i]? = some f ∧ Fits (f.common l.parties) (l.common.getD (a.val + i) [])
def coinOf (t : toss.Coin) : Wire.Coin := ⟨bytes t.sid.val, t.number.val, bytes t.sum.val⟩
/-- The program weighs what it opened as weigh says, on the three unread streams of toss 2. -/
def Weighed (p : program.Program) (t : Wire.Coin) (weigh : Stream → Form × Fp) : Prop :=
  ∀ i : Fin 3, let f := t.stream H (12 + i) 0; let y := weigh f
    program.Program.weigh p (moulin_core.hash.opened 136#usize f) ⦃ r =>
      Holding r.1.val (slotted D.L.cts (fun k c => y.1.1 (.inl (k, c))) ++
        slotted D.L.pairs.length fun k c => y.1.1 (.inr (k, c))) ∧ Word r.2 (y.2 - y.1.2) ⦄
/-- H is the code's hash functions. -/
def Serves : Prop := H = calls
/-- The key of draws is the first 64 bytes of the stream. -/
def KeyOf (d : engine.sample.Draws) (f : Stream) : Prop := bytes d.val = f.first 64

/-! ## The claims -/
/-- Each call of a party's engine gives the result of the step, and a state that holds the step's state. The relation
Is n holds after call number n. -/
structure Meets (Is : ℕ → engine.lattice.Lattice → Held G → Prop) : Prop where
  upload : ∀ c d f, CrsIs P D c → KeyOf d f → upload c P.s d ⦃ r => let o := Held.upload H P.j f D
    Is 1 r.1 o.1 ∧ owned r.2.1.val = o.2.1 ∧ Holding r.2.2.val o.2.2 ⦄
  jointKey : ∀ e s L a l d f pad z, Is 1 e s → Came P D .upload L a l → KeyOf d f → Residues pad .Q2 16384 z →
    joint_key e L a d pad ⦃ r => let o := s.jointKey H P.j l a f z; Is 2 r.2 o.1 ∧ owned r.1.val = o.2 ⦄
  multiply : ∀ e s c L a l t d f, Is 2 e s → CrsIs P D c → Came P D .jointKey L a l → KeyOf d f →
    multiply e c L a t d ⦃ r => Ends (fun b o => Is 3 r.2 o.1 ∧ owned b.1.val = o.2.1 ∧ Holding b.2.val o.2.2) r.1
      (s.multiply H P.j l a (coinOf t) f) ⦄
  projected : ∀ e s L a l, Is 3 e s → Came P D .multiply L a l →
    projected e L a ⦃ r => Ends (fun _ o => Is 4 r.2 o) r.1 (s.projected l a) ⦄
  commit : ∀ e s c t p weigh d f, Is 4 e s → CrsIs P D c → Weighed H D p (coinOf t) weigh → KeyOf d f →
    commit e c t p d ⦃ r => Ends (fun b o => Is 5 r.2 o.1 ∧ owned b.val = o.2) r.1 (s.commit H P.j (coinOf t) f weigh) ⦄
  respond : ∀ e s L a l t, Is 5 e s → Came P D .commit L a l →
    respond e L a t ⦃ r => Ends (fun b o => Is 6 r.2 o.1 ∧ owned b.val = o.2) r.1 (s.respond H P.j l a (coinOf t)) ⦄
  check : ∀ e s c L a l, Is 6 e s → CrsIs P D c → Came P D .respond L a l →
    check e c L a ⦃ r => Ends (fun _ _ => True) r (s.finish l a) ⦄
def Runs : Prop := ∀ (G : Setup) H (P : Signer G) D, Serves H → InPlace P D → ∃ Is, Meets H P D Is
def stepOf : engine.Step → EngineStep
  | .Upload => .upload | .JointKey => .jointKey | .Multiply => .multiply | .Commit => .commit | .Respond => .respond
def Fields : Prop := ∀ (G : Setup) (D : Scene G) L opened held s (n : Usize), Laid L D opened held → n.val = D.T →
  0 < D.T ∧ D.T ≤ 128 → fields s L n ⦃ r => r.val.map fieldOf = shape D opened held (stepOf s) ⦄
def Decodes : Prop := ∀ (n : Usize) (sums : Slice U64), 0 < n.val ∧ n.val ≤ 128 → sums.val.length ≤ 16384 * 192 →
  (∀ v ∈ sums.val, v.val < 2 ^ bt n) →
  engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine.slots n sums ⦃ r => Holding r.val (decoded n (nats sums.val)) ⦄
/-- The pad on Ko starts at 0, and gains or loses the values of a stream. -/
def Pads : Prop := engine.KeyPad.zero ⦃ r => Residues r .Q2 16384 (padOf []) ⦄ ∧
  ∀ pad l s f neg, Residues pad .Q2 16384 (padOf l) → Yields s f →
    engine.KeyPad.add pad s neg ⦃ r => Residues r.1 .Q2 16384 (padOf (l ++ [(f, neg)])) ⦄
/-- All that the string c holds is as section 3 of specs/moulin-unaided-engine.md expands it. -/
structure Expanded (c : crs.Crs) : Prop where
  a : ∀ k, ∀ r ∈ c.a.val[k]?, Residues r .Q1 16384 (co (crsElem H .Q1 1 "ct" none k 0))
  ka : Residues c.ka .Q2 16384 (co (crsElem H .Q2 1 "ka" none 0 0))
  ca : Residues c.ca .Q3 16384 (co (crsElem H .Q3 1 "ca" none 0 0))
  cb : Residues c.cb .Q3 16384 (co (crsElem H .Q3 1 "cb" none 0 0))
  cm : Residues c.cm .Q1 16384 (co (crsElem H .Q1 1 "cm" none 0 0))
  ae : Residues c.ae .Q3 (1024 * 6 * 6) (coefs 16 fun n => crsElem H .Q3 16 "ae" none (n / 6) (n % 6))
  keys : ∀ k ∈ c.keys.val, Residues k.escrow .Q3 (1024 * 32 * 6) (coefs 16 fun n =>
    crsElem H .Q3 16 "w" (k.seed.map (bytes ·.val)) (32 * (k.number.val - 1) + n / 6) (n % 6))
def Strings : Prop := ∀ H, Serves H → crs.Crs.new ⦃ c => Expanded H c ⦄ ∧ ∀ c, Expanded H c →
  (∀ (G : Setup) (P : Signer G) D, InPlace P D → D.s = strOf H (P.s.seed.map (bytes ·.val)) →
    c.holds P.s.seed P.s.parties.deref P.s.layout ⦃ b => b = true → CrsIs P D c ⦄) ∧
  crs.Crs.forget_parties c ⦃ c => Expanded H c ⦄ ∧
  ∀ seed (signers : Slice U8) L (n : Usize), (∀ i ∈ signers.val, 1 ≤ i.val ∧ i.val ≤ 128) →
    layout.Layout.impl.ciphertexts L = ok n → n.val ≤ 656 → c.keys.val.length + signers.val.length ≤ Usize.max →
    c.expand_for seed signers L ⦃ c => Expanded H c ∧ c.holds seed signers L = ok true ⦄
/-- A key of draws, its streams, and the wide values of share conversion. -/
def Keyed : Prop := (∀ s f, Yields s f → engine.sample.Draws.fresh s ⦃ d => KeyOf d f ⦄) ∧
  ∀ H (d : engine.sample.Draws), Serves H →
    (∀ (v : Str) (i : U16), engine.sample.Draws.stream d v i ⦃ s =>
      Yields s (H.g (purpose "draw") [bytes d.val, bytes v.val, Wire.le 2 i.val]) ⦄) ∧
    ∀ ch (v : Str) (n : Usize), engine.sample.Chain.plain 13#usize = ok ch → bytes v.val = ascii "wide" → n.val < 2 ^ 20 →
      engine.sample.wide d v 0#usize ch n ⦃ r => Ints r.val n (chain H (bytes d.val) 13 0 "wide" 0) ⦄
/-- Toss 3 gives a challenge of the model's set. -/
def Challenges : Prop := ∀ f, ∃ c, challengeOf f = challenge c
end Refine.MoulinUnaided.Engine
