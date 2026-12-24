import Refine.MoulinUnaided.Statement.Rows
import MoulinUnaided.Statement.Online
/-! # One attempt online

The five steps of src/online.rs compute openW, openV, openCheck, respond and assemble of MoulinUnaided.Statement.Online, on any
values that the coordinator returns. In f x ⦃ r => Q r ⦄ the call f x returns, with no panic and no overflow, an r for
which Q r holds. Each step uses up the state that the step before gave, so the states after a step are related to the
model's attempt and to what was returned so far. -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

/-- An attempt of the model, with what its batch fixed: the size of the signer set, the key, the loaded sums d and dw,
and the public part of y. The coordinator runs the same steps on zero shares, with party unset. -/
structure Setting where
  (party first : Bool) (k : Size) (pk : PK) (d : KeyVec) (dw : Fin 768 → Fp) (ypub : Vec 5 Fq) (a : Attempt)

/-- The values of the test row as the code orders them: the slots of x and of u_m, then Γ'(m) and E + r. -/
def inSlots {S : Type} [AddCommGroup S] [Module Fp S] (v : TestMask → S) (n : Fin 3201) : S :=
  if h : n.val < 1280 then slots (n := 5) (fun k => v (.inl (.inl k))) ⟨n, h⟩
  else if h : n.val < 2816 then slots (n := 6) (fun k => v (.inl (.inr k))) ⟨n - 1280, by omega⟩
  else if h : n.val < 3072 then slot (fun k => v (.inr (.inl k))) ⟨n - 2816, by omega⟩
  else if h : n.val < 3200 then v (.inr (.inr (.inl ⟨n - 3072, by omega⟩))) else v (.inr (.inr (.inr ())))

variable (c : Setting)
/-- The digit rows carry mw. -/
def DigitsAre (S : RowsOf 256 3) : Prop := ∀ g, c.a.rows.1 (.digit g) = S.share g ∧
  ∀ k, (S.held c.first g).2.1 k = el (c.a.mw ⟨3 * g + k, by omega⟩)
def TestIs (R : mac.Rows) : Prop := ∃ S : RowsOf 1 3201, Stores R c.first S ∧
  S.held c.first 0 = ((c.a.rows.1 .test).1, inSlots fun k => el (c.a.test k), inSlots (c.a.rows.1 .test).2)
def CellsAre (R : mac.Rows) : Prop := ∃ S : RowsOf 1 120, Stores R c.first S ∧ c.a.rows.1 .cell = S.share 0
/-- The masks of the first three cover rows are the coordinates of φ. -/
def CoverIs (R : mac.Rows) : Prop := ∃ S : RowsOf 429 1, Stores R c.first S ∧
  (∀ j, c.a.rows.2.2 j = ((S.share j).1, (S.share j).2 0)) ∧ ∀ l : Fin 3, coords c.a.rows.2.1 l = S.mask (l.castLE (by norm_num)) 0
/-- The cover rows, the public part (y_pub, y'_pub) of the nonce and, at a party, its share of y. -/
structure LastIs (cover : mac.Rows) (pub y : List U32) : Prop where
  cover : CoverIs c cover
  pub : ∃ y' : Vec 6 Fq, Below q pub (Fin.append c.ypub y') ∧ c.a.pub = phase (c.pk.A.app c.ypub + y')
  nonce : c.party → Below q y c.a.y

structure AttemptIs (t : online.Attempt) : Prop where
  dw : Below P t.masked_w.val c.dw
  digits : ∃ S, Stores t.rows.digits c.first S ∧ DigitsAre c S
  test : TestIs c t.rows.test
  cells : CellsAre c t.rows.cells
  last : LastIs c t.rows.cover t.public.val t.y.val
/-- What all attempts of a batch read. -/
structure LoadedIs (l : online.Loaded) : Prop where
  key : KeyIs l.key c.pk
  table : moulin_core.pick.OffsetTable.new l.key.matrix = ok l.table
  params : ParamsAre l.params c.k
  slots : Below P l.slots.val (Fin.append (slots c.d.s1) (slots c.d.s2))
  gram : Below P l.gram.val c.d.gamma

structure SentWIs (s : online.SentW) : Prop where
  w : ∃ S, Opens s.w c.first S (fun _ => basis) (fun g => group c.dw g) ∧ DigitsAre c S
  test : TestIs c s.test
  cells : CellsAre c s.cells
  last : LastIs c s.last.cover s.last.public.val s.last.y.val
variable (H : Bytes → Out) (mu : Bytes) (W' : Fin 768 → Fp) (p : Moulin.Pick)
/-- The code's pick holds p, which is the model's pick on the returned W'. -/
structure Picked (r : moulin_core.pick.Pick) : Prop where
  holds : PickIs r c.pk.A (unpack W' + c.a.pub) p
  gives : Gives H (pick call c.pk.A mu (unpack W' + c.a.pub)) (some p)
/-- After round 2 the code keeps the check share of the digit rows, and the test row as an opening whose factors f on
slots give the same sum as the model's factors on coefficients. -/
structure SentVIs (s : online.SentV) : Prop where
  w : Below P s.w_check.val (coords (∑ g : Fin 256, (bare (group (W' - c.dw) g)).check (c.a.rows.1 (.digit g))))
  v : ∃ (S : RowsOf 1 3201) (f : Fin 3201 → Fp), Opens s.v c.first S (fun _ n => el (f n)) (fun _ => el (vConst c.k.row p.c c.d)) ∧
    S.key 0 = (c.a.rows.1 .test).1 ∧
    ∑ n, el (f n) * (S.share 0).2 n = ∑ k : TestMask, el (vCoef c.k.row p.c c.d k) * (c.a.rows.1 .test).2 k
  cells : CellsAre c s.cells
  pick : Picked c H mu W' p s.pick
  last : LastIs c s.last.cover s.last.public.val s.last.y.val
structure SentCheckIs (s : online.SentCheck) : Prop where
  pick : Picked c H mu W' p s.pick
  last : LastIs c s.last.cover s.last.public.val s.last.y.val

variable [X : Ext]
/-- Round 1. -/
def OpenW : Prop := ∀ c t, AttemptIs c t →
  online.open_w t ⦃ r => SentWIs c r.1 ∧ Below P r.2.val (c.a.openW c.first c.dw) ⦄
/-- Round 2, on any returned W'. -/
def OpenV : Prop := ∀ H, Reads H → ∀ c s l (mu : Array U8 64#usize) (w : Array U64 768#usize) W',
  SentWIs c s → LoadedIs c l → Below P w.val W' →
  online.open_v s l mu w ⦃ r => ∃ m, Gives H (c.a.openV c.first call c.k.row c.d c.pk.A (bytes mu.val) W') m ∧
    Option.Rel (fun r m => SentVIs c H (bytes mu.val) W' m.1 r.1 ∧ Word r.2 m.2) r m ⦄
/-- Round 3, on any returned v'. -/
def OpenCheck : Prop := ∀ c H mu W' p s params v (v' : Fp), SentVIs c H mu W' p s → ParamsAre params c.k → Word v v' →
  online.open_check s params v ⦃ r => SentCheckIs c H mu W' p r.1 ∧ Elt r.2 (c.a.openCheck c.k.row c.d p.c c.dw W' v') ⦄
/-- Round 4, on any returned σ'. -/
def Respond : Prop := ∀ c H mu W' p s σ σ' (share : Array U32 1280#usize) ks,
  SentCheckIs c H mu W' p s → c.party → Elt σ σ' → Below q share.val ks →
  online.respond s σ share ⦃ z => Below P z.val (c.a.respond p.c ks σ') ⦄
/-- The coordinator's last step, on any sum Z of responses. -/
def Assemble : Prop := ∀ H, Reads H → ∀ c msg W' p s key (mu : Array U8 64#usize) (sums : Array U64 1280#usize) Z,
  SentCheckIs c H (bytes mu.val) W' p s → KeyIs key c.pk → Gives H (digest call c.pk msg) (bytes mu.val) →
  Below P sums.val Z → online.assemble s key mu sums ⦃ r => ∃ m,
    Gives H (assemble call c.pk msg p W' c.a.pub c.ypub Z) m ∧ r.map (fun b => bytes b.val) = m.map sigBytes ⦄
end Refine.MoulinUnaided
