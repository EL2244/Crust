import NistP.Small.Aeneas.Portable.Ops
import NistP.Small.Aeneas.Numbers
/-! # The operations as the Rust does them -/
namespace NistP.Small.Aeneas.Port
open _root_.Aeneas _root_.Aeneas.Std WP fastp

structure St where
  m : machine.Memory
  out : Slice U8
  ok : U64

def seg {α} (l : List α) (a n : ℕ) : List α := (l.drop a).take n
def put {α} (l : List α) (a : ℕ) (x : List α) : List α := l.take a ++ x ++ l.drop (a + x.length)
def digitOf (m : List U64) (i : ℕ) : ℕ := (m[250 + i / 4]!).val / 2 ^ (16 * (i % 4)) % 2 ^ 15

variable {E : Type} {L : Usize} (inst : words.Element E L) (tables : Slice U64) (in0 in1 : Slice U8)

/-- One turn of twice. -/
def double (s eta t h : Std.Array U64 L) : Result (Std.Array U64 L × Std.Array U64 L × Std.Array U64 L × Std.Array U64 L) := do
  let w ← inst.sub h s
  let e ← inst.sub w t
  let tt ← inst.sqr t
  let g ← inst.mul s e
  let ww ← inst.sqr w
  let ee ← inst.sqr e
  let f ← inst.sub g ww
  let s1 ← inst.mul ee g
  let h1 ← inst.mul tt f
  let t1 ← inst.sqr f
  let eta1 ← inst.mul eta f
  .ok (s1, eta1, t1, h1)

/-- Q of the N words from a on, which lie in the memory. -/
def At (s : St) (N : Usize) (a : ℕ) (Q : Std.Array U64 N → Prop) : Prop := a + N.val ≤ 7704 ∧ ∀ x : Std.Array U64 N, x.val = seg s.m.val a N.val → Q x
/-- Q after z is written at d. -/
def To (s : St) (d : ℕ) (z : List U64) (Q : St → Prop) : Prop := d + z.length ≤ 7704 ∧ ∀ m' : machine.Memory, m'.val = put s.m.val d z → Q { s with m := m' }
def From (s : St) (b : ℕ) (Q : Slice U64 → Prop) : Prop := b ≤ 7704 ∧ ∀ t : Slice U64, t.val = s.m.val.drop b → Q t
def U (n : ℕ) (Q : Usize → Prop) : Prop := ∀ x : Usize, x.val = n → Q x

/-- The operation ends, in a state of which Q holds. -/
def wp (s : St) (Q : St → Prop) : Op → Prop
  | .check a b => At s 9#usize a fun x => At s 9#usize b fun y => words.check s.ok x y ⦃ r => Q { s with ok := r } ⦄
  | .load d a b n => let i := if a = 0 then in0 else in1
    b + n ≤ i.length ∧ ∀ x : Slice U8, x.val = seg i.val b n → modulus.from_bytes x ⦃ z => To s d z.val Q ⦄
  | .store d a n => d + n ≤ s.out.length ∧ At s 9#usize a fun x => ∀ o : Slice U8, o.val = seg s.out.val d n → words.store o x s.ok ⦃ o' =>
      o'.length = n ∧ ∀ u : Slice U8, u.val = put s.out.val d o'.val → Q { s with out := u } ⦄
  | .wadd d a b => At s 9#usize a fun x => At s 9#usize b fun y => modulus.add x y ⦃ z => To s d z.val Q ⦄
  | .reduce d a b => At s 9#usize a fun x => At s 9#usize b fun y => modulus.reduce x y ⦃ z => To s d z.val Q ⦄
  | .wmul d a b n => At s 9#usize d fun x => At s 9#usize a fun y => From s b fun t => U n fun n => modulus.mul x y t n ⦃ z => To s d z.val Q ⦄
  | .invert d a b count passes pub => At s 9#usize a fun x => From s b fun t => U count fun c => U passes fun k => modulus.inverse x t c k pub ⦃ z => To s d z.val Q ⦄
  | .digits d a n lo top => At s 9#usize a fun x => U d fun d => U n fun n => U lo fun lo => U top fun top => machine.digits s.m d x n lo top ⦃ m' => Q { s with m := m' } ⦄
  | .set d a => d + L.val ≤ 7704 ∧ At s 9#usize a fun x => inst.set x ⦃ z => To s d z.val Q ⦄
  | .get d a => At s L a fun x => inst.get x ⦃ z => To s d z.val Q ⦄
  | .mul d a b => At s L a fun x => At s L b fun y => inst.mul x y ⦃ z => To s d z.val Q ⦄
  | .sqr d a => At s L a fun x => inst.sqr x ⦃ z => To s d z.val Q ⦄
  | .add d a b => At s L a fun x => At s L b fun y => inst.add x y ⦃ z => To s d z.val Q ⦄
  | .sub d a b => At s L a fun x => At s L b fun y => inst.sub x y ⦃ z => To s d z.val Q ⦄
  | .mov d a => At s L a fun x => To s d x.val Q
  | .scan d a i off size => i < 216 ∧ off + 2 * L.val * size ≤ tables.length ∧ ∀ (g : U64) (t u : Slice U64), g.val = digitOf s.m.val i →
      t.val = seg tables.val off (L.val * size) → u.val = seg tables.val (off + L.val * size) (L.val * size) →
      words.scan L t g ⦃ x => To s d x.val fun s' => words.scan L u g ⦃ y => words.flip inst.EntryInst y g ⦃ z => To s' a z.val Q ⦄ ⦄ ⦄
  | .dbl d => At s L d fun a => At s L (d + L.val) fun b => At s L (d + 2 * L.val) fun c => At s L (d + 3 * L.val) fun e =>
      double inst a b c e ⦃ z => To s d (z.1.val ++ z.2.1.val ++ z.2.2.1.val ++ z.2.2.2.val) Q ⦄

def wps (Q : St → Prop) : List Op → St → Prop
  | [], s => Q s
  | o :: r, s => wp inst tables in0 in1 s (wps Q r) o

end NistP.Small.Aeneas.Port
