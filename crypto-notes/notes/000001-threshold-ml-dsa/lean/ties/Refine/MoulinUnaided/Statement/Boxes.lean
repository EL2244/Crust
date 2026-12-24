import Refine.MoulinUnaided.Statement.Making
import Refine.MoulinUnaided.Statement.Sign
/-! # What the sessions ask of an engine and of the programs

The claims on batches, key generation and resharing hold for any engine of the code and any programs that meet these
premises. Runs shows them for the crate's programs, and Met for the lattice engine. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {E ε ω β T : Type}

def coinOf (t : toss.Coin) : Coin := ⟨bytes t.sid.val, t.number.val, bytes t.sum.val⟩
def stepOf : engine.Step → EngineStep
  | .Upload => .upload | .JointKey => .jointKey | .Multiply => .multiply | .Commit => .commit | .Respond => .respond
/-- The reply of n signers holds the fields fs from number i on, each in its form. -/
structure Came (L : channel.Landed) (l : Landed) (n i : ℕ) (fs : List Field) : Prop where
  (landed : LandedIs L l) (signers : l.parties.signers.length = n)
  fits : ∀ k f, fs[k]? = some f → l.fields[i + k]? = some f ∧ Fits (f.common l.parties) (l.common.getD (i + k) [])
/-- The key of draws is the first 64 bytes of the stream. -/
def KeyOf (d : engine.sample.Draws) (f : Stream) : Prop := bytes d.val = f.first 64
/-- The ranges r cover the places a + i for i in l, in order. -/
def Covers (r : List (core.ops.range.Range Usize)) (a : ℕ) (l : List ℕ) : Prop :=
  (∀ x ∈ r, x.start.val ≤ x.end.val) ∧ r.flatMap (fun x => List.range' x.start.val (x.end.val - x.start.val)) = l.map (a + ·)
/-- What fixes the engine of a session: the signers, this place and the CRS seed. -/
structure Seat where (signers : List ℕ) (place : ℕ) (crs : Option Bytes)
def Chan.seat (ch : Chan) : Seat := ⟨ch.parties.signers, ch.place, ch.crs⟩
/-- The code's engine I on the layout L, with nf fresh values and np products, meets En at the seat σ, and so do the calls
of L, the key pad and Program.shed. Is k holds after call number k. Ready, Pad and Weighed read the reference string, the
key pad and the program. -/
structure Box (I : engine.Engine E) (L : layout.Layout) (En : Engine ε ω) (σ : Seat) where
  (nf np : ℕ) (Is : ℕ → E → ε → Prop) (Ready : crs.Crs → Prop) (Pad : engine.KeyPad → List (Stream × Bool) → Prop)
  Weighed : program.Program → ω → Prop
  fields : ∀ s (n : Usize) ps, n.val = σ.signers.length → ps.signers.length = n.val → ps.Fine →
    I.fields s L n ⦃ v => FieldsAre v.val ps (En.fields (stepOf s) n) ⦄
  shape : ∀ s, let fs := En.fields s σ.signers.length; fs.length ≤ 700 ∧ ∀ i f, fs[i]? = some f → f.src = .signers ∧
    f.dst = .signers ∧ if s = .multiply ∧ i = 0 then f.route = .products En.shown.length
      ((List.range σ.signers.length).map fun j => (En.held j σ.signers.length).length) ∧ ∃ b, f.entry = [⟨np, b, 2 ^ b⟩]
    else f.route = .listed ∨ f.route = .summed
  places : 0 < np ∧ nf + np ≤ 2 ^ 25 ∧ En.fields .multiply σ.signers.length ≠ [] ∧ En.shown.IsChain (· < ·) ∧ (∀ i ∈ En.shown, i < np) ∧
    ∀ j n, ∀ i ∈ En.held j n, i < np
  products : L.products ⦃ r => r.start.val = nf ∧ r.end.val = nf + np ⦄
  shown : ∀ i : Usize, nf ≤ i.val → i.val < nf + np → layout.Layout.impl.shown L i ⦃ b => b = true ↔ i.val - nf ∈ En.shown ⦄
  held : ∀ j n : Usize, 0 < n.val → L.held j n ⦃ r => Covers r.val nf (En.held j n) ∧
    ∀ x ∈ r.val, nf ≤ x.start.val ∧ x.end.val ≤ nf + np ⦄
  slots : ∀ (n : Usize) (x : Slice U64) b f, n.val = σ.signers.length → (En.fields .multiply n)[0]? = some f →
    f.entry = [⟨np, b, 2 ^ b⟩] → x.val.length = np → (∀ a ∈ x.val, a.val < 2 ^ b) →
    I.slots n x ⦃ v => Holding v.val (En.slots n (nats x.val)) ∧ v.val.length = np ⦄
  zero : engine.KeyPad.zero ⦃ p => Pad p [] ⦄
  add : ∀ p l s k t ps neg, Pad p l → Yields s (calls.prf k t ps) →
    engine.KeyPad.add p s neg ⦃ r => Pad r.1 (l ++ [(calls.prf k t ps, neg)]) ⦄
  shed : ∀ p, program.Program.shed p ⦃ p' => ∀ w, Weighed p w → Weighed p' w ⦄
  upload : ∀ c (s : engine.Setting) d f, Ready c → s.layout = L → σ = ⟨nats s.parties.val, s.place.val, s.seed.map (bytes ·.val)⟩ →
    KeyOf d f → I.upload c s d ⦃ r => let o := En.upload σ.crs σ.signers σ.place f
      Is 1 r.1 o.1 ∧ owned r.2.1.val = o.2.1 ∧ Holding r.2.2.val o.2.2 ⦄
  jointKey : ∀ e s R l (i : Usize) d f p pad, Is 1 e s → Came R l σ.signers.length i (En.fields .upload σ.signers.length) →
    KeyOf d f → Pad p pad → I.joint_key e R i d p ⦃ r => let o := En.jointKey s l i f pad; Is 2 r.2 o.1 ∧ owned r.1.val = o.2 ⦄
  multiply : ∀ e s c R l (i : Usize) t d f, Is 2 e s → Ready c →
    Came R l σ.signers.length i (En.fields .jointKey σ.signers.length) → KeyOf d f → I.multiply e c R i t d ⦃ r =>
      Ends (fun b o => Is 3 r.2 o.1 ∧ owned b.1.val = o.2.1 ∧ Holding b.2.val o.2.2) r.1 (En.multiply s l i (coinOf t) f) ⦄
  projected : ∀ e s R l (i : Usize), Is 3 e s → Came R l σ.signers.length i (En.fields .multiply σ.signers.length) →
    I.projected e R i ⦃ r => Ends (fun _ o => Is 4 r.2 o) r.1 (En.projected s l i) ⦄
  commit : ∀ e s c t p w d f, Is 4 e s → Ready c → Weighed p w → KeyOf d f → I.commit e c t p d ⦃ r =>
    Ends (fun b o => Is 5 r.2 o.1 ∧ owned b.val = o.2) r.1 (En.commit s (coinOf t) w f) ⦄
  respond : ∀ e s R l (i : Usize) t, Is 5 e s → Came R l σ.signers.length i (En.fields .commit σ.signers.length) →
    I.respond e R i t ⦃ r => Ends (fun b o => Is 6 r.2 o.1 ∧ owned b.val = o.2) r.1 (En.respond s l i (coinOf t)) ⦄
  check : ∀ e s c R l (i : Usize), Is 6 e s → Ready c → Came R l σ.signers.length i (En.fields .respond σ.signers.length) →
    I.check e c R i ⦃ r => Ends (fun _ _ => True) r (En.check s l i) ⦄
  /-- Each message has the lengths of its fields. -/
  sizes : let n := σ.signers.length; let Sized s (d : List Bytes) := d.map List.length = (En.fields s n).map (len ·.entry)
    (∀ f, let o := En.upload σ.crs σ.signers σ.place f; Sized .upload o.2.1 ∧ o.2.2.length = nf) ∧
    (∀ s l i f pad, Sized .jointKey (En.jointKey s l i f pad).2) ∧
    (∀ e s l i t f o, Is 2 e s → En.multiply s l i t f = .ok o → Sized .multiply o.2.1 ∧ o.2.2.length = np) ∧
    (∀ s t w f o, En.commit s t w f = .ok o → Sized .commit o.2) ∧ ∀ s l i t o, En.respond s l i t = .ok o → Sized .respond o.2

/-! ## The programs -/
/-- From the state (s, p) the code's stages follow the tree. -/
def Walks (stage : T → program.Program → Result (core.result.Result Bool Abort × T × program.Program))
    (Keeps : T → program.Program → β → Prop) : Steps β → T → program.Program → Prop
  | .done (.error a), s, p => stage s p ⦃ r => r.1 = .Err a ⦄
  | .done (.ok b), s, p => stage s p ⦃ r => r.1 = .Ok false ∧ Keeps r.2.1 r.2.2 b ⦄
  | .round x next, s, p => stage s p ⦃ r => r.1 = .Ok true ∧ x.length ≤ 2 ^ 24 ∧ program.Program.pending r.2.2 ⦃ v => Holding v.val x ⦄ ∧
      ∀ (y : Slice U64) v, Holding y.val v → v.length = x.length →
        program.Program.receive r.2.2 y ⦃ p' => Walks stage Keeps (next v) r.2.1 p' ⦄ ⦄
/-- The program on a party's shares of the fresh values, with the flag of the least party, or at the coordinator. -/
def Began (L : layout.Layout) (p : program.Program) : Option (List Fp × Bool) → Prop
  | some (x, least) => ∃ v : alloc.vec.Vec U64, Holding v.val x ∧ program.Program.new L v least = ok p
  | none => program.Program.public L = ok p
/-- A holder of nf fresh values and np products, as the words y hold the latter, with the m opened products o. -/
def Holds (nf np m : ℕ) (mine : Option (List Fp × List Fp × Bool)) (y z : Slice U64) (o : List Fp) : Prop :=
  Holding z.val o ∧ o.length = m ∧ match mine with
    | some (a, b, _) => a.length = nf ∧ b.length = np ∧ Holding y.val b
    | none => y.val = []
/-- Programs can begin on the layout L. -/
def Begins (L : layout.Layout) (nf : ℕ) : Prop := (∃ p, program.Program.public L = ok p) ∧
  ∀ (v : alloc.vec.Vec U64) (x : List Fp) least, Holding v.val x → x.length = nf → ∃ p, program.Program.new L v least = ok p
def role (mine : Option (List Fp × List Fp × Bool)) : Bool × Bool := (mine.isSome, (mine.map (·.2.2)).getD false)
def started (mine : Option (List Fp × List Fp × Bool)) : Option (List Fp × Bool) := mine.map fun x => (x.1, x.2.2)
variable {I : engine.Engine E} {En : Engine ε ω} {σ : Seat}
/-- What the program of a batch of n attempts keeps: the key rows, and the rows of each attempt that is not void. -/
def BatchKeeps (n : ℕ) (k : Size) (r : Bool × Bool) (y : batch.program.Kept) (x : BatchKept) : Prop :=
  KeptIs y.loaded r.2 x.1.batch.1 x.1.batch.2.1 ∧ (x.2.map slotNo).IsChain (· < ·) ∧ (∀ a ∈ x.2, slotNo a < n) ∧
    ∀ pk, List.Forall₂ (fun z a => z.1.val = slotNo a ∧ RowsAre (settingOf x.1 r.1 r.2 k pk 0 0 a) (x.1.pub a) z.2) y.attempts.val x.2
def BatchRuns (pl : placement.Placement) (B : Box I pl.layout En σ) (n : ℕ) (k : Size) (run : BatchRun ω) : Prop :=
  Begins pl.layout B.nf ∧ pl.layout.tosses.val = 3 ∧ pl.attempts ⦃ a => a.val = n ⦄ ∧
  ∀ params mine p y z o, ParamsAre params k → Began pl.layout p (started mine) → Holds B.nf B.np En.shown.length mine y z o →
    program.Program.take_products p y z ⦃ p => batch.program.BatchProgram.new p pl params ⦃ r => match r.1 with
      | .Err a => run mine o = .done (.error a)
      | .Ok s => Walks batch.program.BatchProgram.stage (fun s p x => B.Weighed p x.2 ∧
          batch.program.BatchProgram.keep s p ⦃ y => BatchKeeps n k (role mine) y x.1 ⦄) (run mine o) s r.2 ⦄ ⦄
/-- The first round of a key session's program, and the rounds after it. -/
def WalksFirst (stage : T → program.Program → Result (core.result.Result Bool Abort × T × program.Program))
    (Keeps : T → program.Program → β → Prop) (r : Except Abort (List Fp × (List Fp → Steps β))) (s : T) (p : program.Program) : Prop :=
  match r with
  | .error a => Walks stage Keeps (.done (.error a)) s p
  | .ok (x, next) => 6 ≤ x.length ∧ Walks stage Keeps (.round x next) s p
/-- The program p, also after a signer has read the shares that it deals, meets Q. -/
def Deals' (R : KeyRun ω) (dealt : program.Program → Result (program.Wires × program.Program)) (pl : placement.Placement)
    (m : Option (List Fp × Bool)) (p : program.Program) (Q : program.Program → Prop) : Prop := match m with
  | none => Q p
  | some (x, least) => dealt p ⦃ a => pl.sum_masks a.2 ⦃ b =>
      program.Program.concat b.2 (Array.make 2#usize [a.1, b.1]).to_slice ⦃ c =>
        program.Program.shares_of c.2 c.1 ⦃ v => Below P v.val (R.masks x least) ⦄ ∧ Q c.2 ⦄ ⦄ ⦄
def MadeKeeps (first : Bool) (y : keygen.program.Kept) (x : KeyKept) : Prop :=
  AfterSeedIs ⟨y.conversion, y.test_bits, y.t⟩ first x.1 ∧ Carries y.seed first (.refl _) (.refl _) x.1.2.2.2.1 ∧
    Below P y.shift.val (authValues x.2)
/-- The program of key generation from the products on. -/
def KeygenGoes (pl : placement.Placement) (B : Box I pl.layout En σ) (R : KeyRun ω) (params : moulin_core.params.Params)
    (m : Option (List Fp × Bool)) (p : program.Program) : Prop := ∀ mine y z o t, started mine = m →
  Holds B.nf B.np En.shown.length mine y z o → program.Program.take_products p y z ⦃ p =>
    keygen.program.KeygenProgram.new p pl params ⦃ r => match r.1 with
      | .Err a => R.run mine o (coinOf t) = .error a
      | .Ok s => WalksFirst (keygen.program.KeygenProgram.stage · · t) (fun s p x => B.Weighed p x.2 ∧
          keygen.program.KeygenProgram.keep s p ⦃ y => MadeKeeps (role mine).2 y x.1 ⦄) (R.run mine o (coinOf t)) s r.2 ⦄ ⦄
def KeygenRuns (pl : placement.Placement) (B : Box I pl.layout En σ) (k : Size) (R : KeyRun ω) : Prop :=
  Begins pl.layout B.nf ∧ pl.layout.tosses.val = 4 ∧ ∀ params m p, ParamsAre params k → Began pl.layout p m →
    (∀ x ∈ m, x.1.length = B.nf) → Deals' R pl.dealt_masks pl m p (KeygenGoes pl B R params m)
def MovedKeeps (first : Bool) (y : reshare.program.Kept) (x : KeyKept) : Prop :=
  ConversionIs y.conversion first x.1 ∧ Carries y.seed first (.refl _) (.refl _) x.1.2.2.2.1 ∧ KeptIs y.loaded first x.1.1 x.1.2.1
def ReshareGoes (pl : placement.Placement) (B : Box I pl.layout En σ) (R : KeyRun ω) (m : Option (List Fp × Bool))
    (s : reshare.program.ReshareProgram) (p : program.Program) : Prop := ∀ mine y z o t, started mine = m →
  Holds B.nf B.np En.shown.length mine y z o → program.Program.take_products p y z ⦃ p =>
    WalksFirst (reshare.program.ReshareProgram.stage · · t) (fun s p x => B.Weighed p x.2 ∧
      reshare.program.ReshareProgram.keep s p ⦃ y => MovedKeeps (role mine).2 y x.1 ⦄) (R.run mine o (coinOf t)) s p ⦄
def ReshareRuns (pl : placement.Placement) (B : Box I pl.layout En σ) (R : KeyRun ω) : Prop :=
  Begins pl.layout B.nf ∧ pl.layout.tosses.val = 3 ∧ ∀ m p, Began pl.layout p m → (∀ x ∈ m, x.1.length = B.nf) →
    reshare.program.ReshareProgram.new p pl ⦃ s => Deals' R s.1.dealt pl m s.2 (ReshareGoes pl B R m s.1) ⦄
/-- The three calls of ML-KEM return, on seeds of 64 bytes, what K gives. Encapsulation gives 1,568 and 32 bytes. -/
structure Encapsulates (K : Kem) : Prop where
  pub : ∀ s : Slice U8, s.val.length = 64 → ext.kem_public s ⦃ y => bytes y.val = K.pub (bytes s.val) ⦄
  enc : ∀ k r, ext.encapsulate k r ⦃ o => o.map (fun x => (bytes x.1.val, bytes x.2.val)) = K.enc (bytes k.val) (bytes r.val) ⦄
  dec : ∀ (s : Slice U8) c, s.val.length = 64 → ext.decapsulate s c ⦃ o => o.map (bytes ·.val) = K.dec (bytes s.val) (bytes c.val) ⦄
  sizes : ∀ k r, ∀ x ∈ K.enc k r, x.1.length = 1568 ∧ x.2.length = 32
end Refine.MoulinUnaided.Wire
