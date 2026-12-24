import Rust.MoulinMPC.Funs
import Refine.MoulinBlock.Statement.EngineSteps
import Refine.MoulinUnaided.Statement.Engine
/-! # The lattice engine of a block

A party's engine runs seven calls in turn. Each gives the message, the shares or the refusal of the step in EngineSteps,
on any reply that has the form of its fields. The code is the second build of the engine's files, engine::long. Further
claims cover the fields, the coordinator's decoding and the reference string. The pad and the key of draws are those of
Refine.MoulinUnaided. The calls come in order and end at the first refusal. Met joins them to the session, which calls them so. -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits calls fieldOf EngineStep Holding Ends)
open Refine.MoulinUnaided.Engine (coefs bt slotted coinOf Serves KeyOf stepOf Expanded)
open engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine
variable {G : Setup} [X : Ext]

/-! ## What a session hands to the engine -/
/-- The layout answers as the model's, which keeps the caps and takes the constants of a block. -/
structure Laid (L : layout.Layout) (D : Scene G) (opened : ℕ) (held : List ℕ) : Prop where
  block : D.L.block = true
  caps : D.L.cts ≤ 656 ∧ D.L.pairs.length ≤ 728 ∧ ∀ p ∈ D.L.pairs, p.1 ∈ D.cts ∧ p.2 ∈ D.cts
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
/-- The program weighs what it opened as weigh says, on the three unread streams of toss 2. -/
def Weighed (p : program.Program) (t : Wire.Coin) (weigh : Stream → Form × Fp) : Prop :=
  ∀ i : Fin 3, let f := t.stream H (12 + i) 0; let y := weigh f
    program.Program.weigh p (moulin_core.hash.opened 136#usize f) ⦃ r =>
      Holding r.1.val (slotted D.L.cts (fun k c => y.1.1 (.inl (k, c))) ++
        slotted D.L.pairs.length fun k c => y.1.1 (.inr (k, c))) ∧ Word r.2 (y.2 - y.1.2) ⦄

/-! ## The claims -/
/-- Each call of a party's engine gives the result of the step, and a state that holds the step's state. The relation
Is n holds after call number n. -/
structure Meets (Is : ℕ → engine.long.lattice.Lattice → Held G → Prop) : Prop where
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
def Fields : Prop := ∀ (G : Setup) (D : Scene G) L opened held s (n : Usize), Laid L D opened held → n.val = D.T →
  0 < D.T ∧ D.T ≤ 128 → fields s L n ⦃ r => r.val.map fieldOf = shape D opened held (stepOf s) ⦄
def Decodes : Prop := ∀ (n : Usize) (sums : Slice U64), 0 < n.val ∧ n.val ≤ 128 → sums.val.length ≤ 16384 * 728 →
  (∀ v ∈ sums.val, v.val < 2 ^ bt n) →
  engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.slots n sums ⦃ r => Holding r.val (decoded n (nats sums.val)) ⦄
/-- A string that is expanded as the text says, and passes the test of the session, holds what the engine reads. -/
def Strings : Prop := ∀ H, Serves H → ∀ c, Expanded H c → ∀ (G : Setup) (P : Signer G) D, InPlace P D →
  D.s = strOf H (P.s.seed.map (bytes ·.val)) → c.holds P.s.seed P.s.parties.deref P.s.layout ⦃ b => b = true → CrsIs P D c ⦄
end Refine.MoulinBlock.Engine
