import QuantumJoin.HistoryChain
import QuantumJoin.KeyEndToEnd
import QuantumLedger.KeyOpening
import QuantumEngine.SeekAsDecider
import FlatLedger.PrunedValidator
/-! The ledger with a searched key as one system: any wallet proof with (CK), correct circuits, any block proof with (RB). -/
open Finset hiding dens
open Classical
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace LedgerJoin.KeyRoute
open QuantumRewinding QueryEngine FlatLedger.Par FlatLedger.Par.Key FlatLedger.Gate.OneCallLayout
/-- Bit strings of bounded length. -/
def Str (m : ℕ) : Type := {s : List FlatLedger.Gate.F // s.length ≤ 2 ^ 52 + m}
instance {m} : Fintype (Str m) := @Fintype.ofFinite _ (List.finite_length_le _ _).to_subtype
instance {m} : Nonempty (Str m) := ⟨⟨[], Nat.zero_le _⟩⟩
irreducible_def put {m} (s : List FlatLedger.Gate.F) : Str m := if h : s.length ≤ 2 ^ 52 + m then ⟨_, h⟩ else ⟨[], Nat.zero_le _⟩
theorem put_val {m s} (h : s.length ≤ 2 ^ 52) : (put (m := m) s).1 = s := by
  rw [put_def]; exact congrArg Subtype.val (dif_pos (h.trans (Nat.le_add_right _ _)))
variable [CmWidth] {Z : Side} {S0 : KeyCall (par Z)}
/-- The instance of a wallet proof: statement and ports, without the history. -/
def pub (u : Label S0) : Label S0 := { u with nt := fun _ => [], Fs := fun _ => [], ty := True }
/-- The tests of format and range on a statement. -/
def Formed (x : (par Z).Stmt) : Prop := (∃ t, Mined.Ok ⟨t, x.f⟩) ∧ x.R.length = (par Z).ix x.f.l
/-- The payment relation with ranges and clause 6. -/
def Pays (u : Label S0) (w : (par Z).Wit × Bv 256) : Prop :=
  FlatLedger.Par.Rel u.x u.q w.1 ∧ w.1.Rng u.x.f ∧ KeyClause u w.1 w.2
/-- The fixed data: parsers of entries, transactions and ports, the type of a transaction, digests of d bits, the key as symbols,
the wallet proof. -/
structure Ledger (Z : Side) (S0 : KeyCall (par Z)) (Ty Bl Fo Lk K Rs : Type) (k m r ℓ t : ℕ) where
  tg : ∀ y ν, S0.tg y ν = Z.H (stIn y ν)
  ht : Bl → ℕ
  fo : Bl → Fo
  form : Fo → (par Z).Form
  f0 : (par Z).Form
  ports : Str m → (par Z).Ports × Bv 512 × S0.Ce
  ty : (par Z).Form → Ty
  d : ℕ
  pack : Ty → Bv 256 → Fin k → K
  A : Wallet Ty (Label S0) (Str m) (Bv 512) Lk (Vl K k Rs) ((par Z).Wit × Bv 256) r ℓ t
/-- An entry of the output: the mined transaction, the number of entries under its anchor, stub and links. -/
structure Entry (N r : ℕ) (Bl Dg Lk : Type) where
  bl : Bl
  a : Fin N
  ds : Fin (r + 1) → Dg
  lk : ℕ → Lk
/-- What the run outputs: entries, history digests, and the game's accounts, log and openings. -/
structure Output (Z : Side) (N r : ℕ) (Bl Lk Y : Type) where
  es : List (Entry N r Bl (Bv 512) Lk)
  zs : ℕ → Y
  game : View (par Z)
abbrev Point (N r : ℕ) (Y Fo Lk Oth : Type) := Pnt (Fin N × Y × Fo) (Bv 512) Lk Oth r
variable {W X Y Pl Ty Bl Fo Lk Oth K Rs : Type} {k m r ℓ t N lb : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [LinearOrder X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Bl] [Fintype Fo] [Fintype Lk] [Fintype Oth] [DecidableEq (Point N r Y Fo Lk Oth)]
  [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] {pl : X → Pl}
namespace Ledger
section
variable (T : Ledger Z S0 Ty Bl Fo Lk K Rs k m r ℓ t)
/-- Correct circuits: on statements that pass the tests, a witness of the proof is a witness of the payment relation. -/
def Correct : Prop := ∀ u w, Formed u.x → (T.A.iop (T.ty u.x.f)).R (pub u) w → Pays u w
def mined (b : Bl) : (par Z).Mined := ⟨T.ht b, T.form (T.fo b)⟩
def lab (ch : List (par Z).Mined) (f : (par Z).Form) (p : (par Z).Ports × Bv 512 × S0.Ce) (t : Prop) : Label S0 :=
  ⟨stmt ch f, p.1, p.2.1, p.2.2, notes (pre ch f.l), FlatLedger.Par.F (pre ch f.l), t⟩
def Fits (x : Hist Bl N × Fo) : Prop := (∀ b ∈ x.1.1, T.ht b < (T.form x.2).l) ∧ ∃ t, Mined.Ok ⟨t, T.form x.2⟩
/-- History, transaction, and whether the reading gave them. -/
def parts (z : Option (Hist Bl N × Fo)) : List (par Z).Mined × (par Z).Form × Prop :=
  (z.filter fun x => T.Fits x).elim ([], T.f0, False) fun x => (x.1.1.map T.mined, T.form x.2, True)
def lbl (z : Option (Hist Bl N × Fo)) (s : Str m) : Label S0 := lab (T.parts z).1 (T.parts z).2.1 (T.ports s) (T.parts z).2.2
def record (o : Output Z N r Bl Lk Y) (e : Entry N r Bl (Bv 512) Lk) : Form (Fin N × Y × Fo) (Bv 512) Lk r :=
  ⟨(e.a, o.zs e.a, T.fo e.bl), e.ds, e.lk, r + 1⟩
def chain (o : Output Z N r Bl Lk Y) : List (par Z).Mined := o.es.map fun e => T.mined e.bl
/-- The history and transaction that the validator reads from the chain for an entry. -/
def mine (o : Output Z N r Bl Lk Y) (e : Entry N r Bl (Bv 512) Lk) : Option (Hist Bl N × Fo) :=
  fit ((o.es.map (·.bl)).take e.a) (T.fo e.bl)
variable (C : ZidChain pl Y Bl N) (out : W → Output Z N r Bl Lk Y)
  (bd : Point N r Y Fo Lk Oth → B2 W X Y (Point N r Y Fo Lk Oth) (Vl K k Rs) → Body (Str m) (Fin ℓ) (lb + 1))
def brk (z : Option (Hist Bl N × Fo)) (s : Str m) (w : (par Z).Wit × Bv 256) : Str m × Str m :=
  (TapeTheorems.search (fun s : Str m => Z.H s.1) ((w.1.calls (T.lbl z s).x.f ++ (T.lbl z s).calls).map fun c => put (enc Z.pid c))).getD (s, s)
def sys : Compiled W pl Y (Fin N × Y × Fo) Oth T.A (Option (Hist Bl N × Fo)) N 1 lb where
  h s := Z.H s.1
  hd s := res 512 (ex (res T.d (ex (Z.H s.1))))
  hw s := Z.H s.1
  ty z := T.ty (T.parts z).2.1
  inst z s := pub (T.lbl z s)
  R := ⟨fun x _ => (C.walk x.1 x.2.1).bind fun o => .ret (o.bind (fit · x.2.2)), fun x _ D π =>
    (Tr.count_bind _ _ _ _).trans_le ((C.walk_count _ π _ _).trans (by split_ifs <;> omega)), none⟩
  fs w := (out w).es.map (T.record (out w))
  bd := bd
  O := ⟨0, fun z w => T.pack (T.ty (T.parts z).2.1) w.2, 0, 0, fun _ => ∅, fun u _ => T.brk u.2.2 u.2.1⟩
def led (c : T.Correct) : Led (T.sys C out bd).data Z S0 where
  lbl := T.lbl
  wit _ _ w := w.1
  ky w := w.2
  rows z s w h := c (T.lbl z s) w ⟨by
    have : (T.parts z).2.2 := h.ty
    show ∃ t, Mined.Ok ⟨t, (T.parts z).2.1⟩
    unfold parts at this ⊢
    rcases e : z.filter fun x => T.Fits x with _ | x <;> rw [e] at this
    exacts [this.elim, (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2).2], by rw [h.R, List.length_map, List.length_range]⟩
  str := .subtype _
  put := put
  put_str _ := put_val
  dg := .refl _
  d := T.d
  h _ := rfl
  hd _ := rfl
  hw := rfl
  tg := T.tg
  brk _ _ _ := rfl
/-- The ports in the body that the reader gives for an entry. -/
def pts (b : B2 W X Y (Point N r Y Fo Lk Oth) (Vl K k Rs)) (e : Entry N r Bl (Bv 512) Lk) :=
  T.ports ((bd (T.A.point Oth (T.record (out b.1.1) e) 0) b).msg 0)
def kv0 (b : B2 W X Y (Point N r Y Fo Lk Oth) (Vl K k Rs)) : KV S0 :=
  ⟨{ (out b.1.1).game with items := (out b.1.1).es.map fun e => (T.mined e.bl, (T.pts out bd b e).1) },
    fun u => (((out b.1.1).es.find? fun e => T.mined e.bl = u.1).map fun e => (T.pts out bd b e).2).getD (T.ports T.A.m0).2,
    fun _ _ => none⟩
/-- The view of the finders: the chain with the reader's ports; a key is opened with the label's own trees. -/
def kv (b : B2 W X Y (Point N r Y Fo Lk Oth) (Vl K k Rs)) : KV S0 :=
  { T.kv0 out bd b with opn := fun u => opener ((T.kv0 out bd b).label u) }
/-- The validator's own tests, with (Tr) and the tests of Approve. -/
structure Native (N' : ℕ) (log : DB X Y) (o : Output Z N r Bl Lk Y) (g : Point N r Y Fo Lk Oth → Vl K k Rs) : Prop where
  listed : T.A.Listed N (o.es.map (T.record o)) g
  zid : C.Logged log (o.es.map (·.bl)) o.zs
  anchor : ∀ e ∈ o.es, e.a ≤ o.es.length ∧ (T.chain o).take e.a = pre (T.chain o) (T.mined e.bl).f.l
  once : (T.chain o).Nodup
  slots : ((T.chain o).map (·.f.sd.n)).sum ≤ N'
  valid : Valid o.game.len (T.chain o)
  tr : Tr (T.chain o)
  approved : ∀ z ∈ o.game.lg, z.2.Ok ∧ (fm Z).tx (z.2.sd (o.game.A z.1))
  named : ∀ x ∈ o.game.named, x.Rng
/-- What a block proof shows: every entry has a body that passes Check and Tie. -/
def Bodies (b : B2 W X Y (Point N r Y Fo Lk Oth) (Vl K k Rs)) : Prop := ∀ e ∈ (out b.1.1).es,
  (T.sys C out bd).Checks (T.mine (out b.1.1) e) (T.record (out b.1.1) e) b ∧ Tie (T.mined e.bl).f (T.pts out bd b e).1
/-- Sup, Dbl or Dev. -/
def Wins (o : Output Z N r Bl Lk Y) : Prop := (∃ c ⊆ o.game.named, Sup (T.chain o) c) ∨ Dbl (T.chain o) o.game.named ∨
  Dev o.game.A o.game.lg (T.chain o) o.game.named
/-- The block proof P inside the validator: its verdict beside the native tests, and Bodies as its claim. -/
def block (N' : ℕ) {𝒯 : Two W X Y (Point N r Y Fo Lk Oth) (Vl K k Rs)} {Γ β} (P : Seal 𝒯 pl Γ β) : Seal 𝒯 pl Γ β :=
  { P with acc := fun w g => T.Native C N' (P.log w) (out w) g ∧ P.acc w g, good := T.Bodies C out bd }
/-- A block proof whose own claim gives the bodies meets the hypothesis on block. -/
theorem block_ok {N' : ℕ} {𝒯 : Two W X Y (Point N r Y Fo Lk Oth) (Vl K k Rs)} {Γ β ϵ} {P : Seal 𝒯 pl Γ β} (o : P.Ok ϵ)
    (h : ∀ b, T.Native C N' (P.log b.1.1) (out b.1.1) b.2 → P.Pi b → T.Bodies C out bd b) : (T.block C out bd N' P).Ok ϵ :=
  ⟨o.ϵ0, o.steps, o.bud, o.shown, o.ne, o.zero, o.sub, o.dens, o.len, o.tr, fun b a c n => h b a.1 ⟨a.2, c, o.RB b a.2 c n⟩⟩
theorem kv_ch (b) : (T.kv out bd b).V.ch = T.chain (out b.1.1) := List.map_map
variable {T C out bd} {N' : ℕ} {log : DB X Y} {b : B2 W X Y (Point N r Y Fo Lk Oth) (Vl K k Rs)}
  (n : T.Native C N' log (out b.1.1) b.2)
include n
theorem Native.clean (y : T.Bodies C out bd b) : (T.kv out bd b).V.Clean ∧ (T.kv out bd b).V.Rng (fm Z) :=
  ⟨⟨T.kv_ch out bd b ▸ n.valid, T.kv_ch out bd b ▸ n.tr, List.forall_mem_map.2 fun e he => (y e he).2, fun z hz => (n.approved z hz).1⟩,
    fun x hx => form_fmt Z (n.valid.each x (T.kv_ch out bd b ▸ hx)), fun z hz => (n.approved z hz).2, n.named⟩
theorem Native.label {e} (h : e ∈ (out b.1.1).es) : T.lbl (T.mine (out b.1.1) e) ((bd (T.A.point Oth (T.record (out b.1.1) e) 0) b).msg 0)
    = (T.kv out bd b).label (T.mined e.bl, (T.pts out bd b e).1) := by
  have c : (((out b.1.1).es.map (·.bl)).take e.a).map T.mined = pre (T.chain (out b.1.1)) (T.mined e.bl).f.l := by
    rw [← (n.anchor e h).2, List.map_take, List.map_map]; rfl
  have x : (T.kv out bd b).ex (T.mined e.bl, (T.pts out bd b e).1) = (T.pts out bd b e).2 := by
    obtain ⟨e', f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨e, h, decide_eq_true (rfl : T.mined e.bl = T.mined e.bl)⟩ :
      ((out b.1.1).es.find? fun e' => T.mined e'.bl = T.mined e.bl).isSome)
    obtain rfl := List.inj_on_of_nodup_map n.once (List.mem_of_find?_eq_some f) h (by simpa using List.find?_some f)
    simp only [kv, kv0, f, Option.map_some, Option.getD_some]
  rw [lbl, parts, mine, fit, dif_pos ((List.length_take_le _ _).trans e.a.2.le), Option.filter_some_pos (by
    exact decide_eq_true ⟨fun b hb => (mem_pre.1 (c ▸ List.mem_map_of_mem (f := T.mined) hb)).2,
      _, n.valid.each _ (List.mem_map_of_mem h)⟩), Option.elim, c, KV.label, x, kv_ch]
  have p := pre_pre (T.chain (out b.1.1)) (le_refl (T.form (T.fo e.bl)).l)
  simp only [lab, stmt, mined, p]; rfl
/-- Under Cons every entry occurs with the chain's own label. -/
theorem Native.occurs (c : Cons pl log b.1.2) (y : T.Bodies C out bd b) {e} (h : e ∈ (out b.1.1).es) : (T.sys C out bd).data.occ
    (T.A.point Oth (T.record (out b.1.1) e) 0, (bd (T.A.point Oth (T.record (out b.1.1) e) 0) b).msg 0, T.mine (out b.1.1) e) b :=
  Compiled.occurs (S := T.sys C out bd) n.listed (List.mem_map_of_mem h) ((Tr.eval_bind _ _ _).trans (congrArg (Option.bind · _)
    (ZidChain.walk_log (by simpa using n.listed.len) n.zid c _ (by rw [List.length_map]; exact (n.anchor e h).1)))) (y e h).1
end
variable {Key : Type} [Fintype Key] {Zs : Key → Side} {Sκ : ∀ κ, KeyCall (par (Zs κ))}
  (T : ∀ κ, Ledger (Zs κ) (Sκ κ) Ty Bl Fo Lk K Rs k m r ℓ t) (C : ZidChain pl Y Bl N) (out : ∀ κ, W → Output (Zs κ) N r Bl Lk Y)
  (bd : Key → Point N r Y Fo Lk Oth → B2 W X Y (Point N r Y Fo Lk Oth) (Vl K k Rs) → Body (Str m) (Fin ℓ) (lb + 1)) (N' : ℕ)
  {𝒯 : Key → Two W X Y (Point N r Y Fo Lk Oth) (Vl K k Rs)} {Γ : ℕ} {β' : Bg} (P : ∀ κ, Seal (𝒯 κ) pl Γ β')
/-- The clauses on Π are theorems. -/
def run : Run (fun κ => (T κ).block C (out κ) (bd κ) N' (P κ)) Sκ N N' where
  view κ := (T κ).kv (out κ) (bd κ)
  win κ w _ := (T κ).Wins (out κ w)
  three κ b _ h := by rw [KV.Three, kv_ch]; exact h
  clean _ _ p := p.1.1.clean p.2.2
  opens _ _ p _ hu _ v := (opener_valid (KV.sound (p.1.1.clean p.2.2).1 (p.1.1.clean p.2.2).2 hu) v).imp fun _ e =>
    ⟨e, (opener_some e).1, (opener_some e).2.1⟩
  size κ b p := ⟨by simpa [kv, kv0] using p.1.1.listed.len, le_trans (by
    simp [KV.slots, kv, kv0, chain, List.length_flatMap, Function.comp_def]) p.1.1.slots⟩
theorem all [NeZero N] [NeZero N'] (c : ∀ κ, (T κ).Correct) : (run T C out bd N' P).All fun κ => (T κ).led C (out κ) (bd κ) (c κ) :=
  fun κ b p u hu => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
    exact ⟨_, p.1.1.occurs p.2.1 p.2.2 he, p.1.1.label he⟩
end Ledger
end LedgerJoin.KeyRoute
