import NistP.Small.Aeneas.Kit
/-! # What the exported functions promise (statements) -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp NistP.SmallBase
variable {C : Curve} (K : Kit C) {L : Usize} {T : Type}

abbrev Res (α : Type) := core.result.Result α curve.Error

/-- The curve holds the programs and constants of the dump, and both combs of G. -/
structure Made (c : curve.Curve L) : Prop where
  size : L.val = C.bytes
  params : Params K c.c
  programs : Programs K.D c.start c.programs.val
  made : c.made.val = K.D.made
  windows : Tabling K.D c.windows c.programs.val
  public' : ∃ t, Begun 1 (K.D.comb 0).shape C.G t ∧ Tabled C K.D K.X K.split 0 c.public.val t
  secret : ∃ t, Begun 1 (K.D.comb 1).shape C.G t ∧ Tabled C K.D K.X K.split 1 c.secret.val t

def half (x : Std.Array (Std.Array U8 L) 2#usize) (i : ℕ) : Bytes := ((x.val.map fun h => bl h.val).getD i [])
/-- Status and output as Answer has them; an error has no output. -/
def pairOut (n : ℕ) : Res (Std.Array (Std.Array U8 L) 2#usize) → List (List ℕ)
  | .Ok x => [0] :: shown (half x 0 ++ half x 1)
  | .Err _ => refusal (2 * n)
def status : Res Unit → List ℕ
  | .Ok _ => [0]
  | .Err _ => [1]

/-- as_mut lends the words s of w, and as_ref shows what was given back. -/
def Lends (mu : core.convert.AsMut T (Slice U64)) (re : core.convert.AsRef T (Slice U64)) (w : T) (s : Slice U64) : Prop :=
  ∃ back, mu.as_mut w = .ok (s, back) ∧ ∀ s' : Slice U64, s'.length = s.length → re.as_ref (back s') = .ok s'

/-- The comb shows enough words, of this field and layout, with the tables t of comb i from its start on. -/
def Combed (re : core.convert.AsRef T (Slice U64)) (c : curve.Comb T) (enough i : ℕ) (t : List (List (C.F × C.F))) (rest : List U64 → Prop) : Prop :=
  (c.field = K.f.kind ∧ c.method.val = K.layout) ∧ c.start.val < 8 ∧ ∃ s, re.as_ref c.words = .ok s ∧ enough ≤ s.length ∧ Tabled C K.D K.X K.split i (s.val.drop c.start.val) t ∧ rest (s.val.drop c.start.val)

def Keyed (re : core.convert.AsRef T (Slice U64)) (key : curve.Key T L) (x y : Bytes) : Prop :=
  half key.2 0 = x ∧ half key.2 1 = y ∧ ∃ P t, Names C x y P ∧ Begun 1 (K.D.comb 0).shape P t ∧ Combed K re key.1 28199 0 t fun _ => True
def Peered (re : core.convert.AsRef T (Slice U64)) (peer : curve.Peer T L) (x y seed : Bytes) : Prop :=
  ∃ P t, Names C x y P ∧ Begun (factorFor true seed : C.F) (K.D.comb 3).shape P t ∧ Combed K re peer 10379 3 t fun w => num ((w.drop 10368).take 4) = beNat seed
/-- Too few words, another field, or another layout. -/
def Foreign (re : core.convert.AsRef T (Slice U64)) (c : curve.Comb T) (enough : ℕ) : Prop :=
  ∃ s, re.as_ref c.words = .ok s ∧ (s.length < enough ∨ c.field ≠ K.f.kind ∨ c.method.val ≠ K.layout)

/-- All calls end without a panic or an overflow, for all inputs and all that the work area holds. -/
structure Answers (c : curve.Curve L) : Prop where
  public_key : ∀ w d, curve.Curve.public_key c w d ⦃ y => Answer C (bl d.val) [] [] [] [] [] [] 0 0 (pairOut C.bytes y.1) ⦄
  ecdh : ∀ w shared d point seed, curve.Curve.ecdh c w shared d point seed ⦃ y =>
    Answer C (bl d.val) [] [] (half point 0) (half point 1) [] [] 0 1 (status y.1 :: shown (bl y.2.2.val)) ⦄
  sign : ∀ w d k h, curve.Curve.sign c w d k h ⦃ y => Answer C (bl d.val) (bl k.val) (bl h.val) [] [] [] [] 0 2 (pairOut C.bytes y.1) ⦄
  verify : ∀ w point h rs, curve.Curve.verify c w point h rs ⦃ y => Answer C [] [] (bl h.val) (half point 0) (half point 1) (half rs 0) (half rs 1) 0 3 [status y.1] ⦄
  prepare_key : ∀ T mu re w (words : T) s point, Lends mu re words s → curve.Curve.prepare_key mu c w words point ⦃ y => match y.1 with
    | .Ok key => 28199 ≤ s.length ∧ Keyed K re key (half point 0) (half point 1)
    | .Err _ => s.length < 28199 ∨ ¬ ∃ P, Names C (half point 0) (half point 1) P ⦄
  verify_prepared : ∀ T re w (key : curve.Key T L) x y ok h rs, ok = 1 ∧ Keyed K re key x y ∨ ok = 0 ∧ Foreign K re key.1 28199 →
    curve.Curve.verify_prepared re c w key h rs ⦃ z => Answer C [] [] (bl h.val) x y (half rs 0) (half rs 1) ok 4 [status z.1] ⦄
  prepare_peer : ∀ T mu re w (words : T) s point seed, Lends mu re words s → curve.Curve.prepare_peer mu c w words point seed ⦃ y => match y.1 with
    | .Ok peer => 10379 ≤ s.length ∧ Peered K re (L := L) peer (half point 0) (half point 1) (bl seed.val)
    | .Err _ => s.length < 10379 ∨ ¬ ∃ P, Names C (half point 0) (half point 1) P ⦄
  ecdh_prepared : ∀ T re mu w shared d (peer : curve.Peer T L) x y seed ok, ok = 1 ∧ seed.length = 32 ∧ Peered K re (L := L) peer x y seed ∨ ok = 0 ∧ Foreign K re peer 10379 →
    curve.Curve.ecdh_prepared re mu c w shared d peer ⦃ z => Answer C (bl d.val) [] [] x y [] [] ok 5 (status z.1 :: shown (bl z.2.2.val)) ⦄

/-- Curve::new refuses too few words, and else makes the curve. -/
def Makes (L : Usize) (cpu : system.Cpu) : Prop := ∀ words w, curve.Curve.new L words w cpu ⦃ y => match y.1 with
  | .Ok c => 40887 ≤ words.length ∧ Made K c
  | .Err _ => words.length < 40887 ⦄

/-- The same for Curve::with with the method of the dump and the layout. -/
def MakesWith (L : Usize) (cpu : system.Cpu) : Prop := ∀ words w (m : Usize), m.val = K.D.method + 256 * K.layout → curve.Curve.with L words w cpu m ⦃ y => match y.1 with
  | .Ok c => 40887 ≤ words.length ∧ Made K c
  | .Err _ => words.length < 40887 ⦄

end NistP.Small.Aeneas
