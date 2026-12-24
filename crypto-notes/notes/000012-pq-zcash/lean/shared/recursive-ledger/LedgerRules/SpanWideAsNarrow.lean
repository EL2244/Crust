import LedgerRules.SpanWideBlocks
import LedgerRules.SpanWideChildRows
/-! A wide table read as a narrow one. rdW moves the second half of the blocks xb as WideChildrenModel.ren does, clears the adder's words and the control words that no row reads; ctlOk and clean are the tests on the file. -/
set_option linter.deprecated false
namespace LedgerRules.BackendDecider.CarryBlocks
open CompiledCircuits RowChecker Leaf TowerField WideChildrenModel
/-- advice for a block: its control word is a constant plus multiples of forms that are bits (a form may hold the word itself); none: no row reads it -/
abbrev Ct := Nat → Option (TowerField.K × List (CompiledCircuits.Kv × TowerField.K))
def sumF (l : List (CompiledCircuits.Kv × TowerField.K)) : CompiledCircuits.Kv := l.foldr (fun e => CompiledCircuits.add (scl e.2 e.1)) []
variable (xb : Nat → Bool) (ct : Ct)
def rdB (x u : Bool) (z : Nat → TowerField.K) (j : Nat) : TowerField.K := if j = 167 then (if u then 0 else if x then z j ^^^ 2 ^ 63 else z j) else if 188 ≤ j ∧ j < 193 then 0 else
  if x then z (if 180 ≤ j ∧ j < 184 then j + 10 else if 240 ≤ j ∧ j < 244 then j - 60 else j) else z j
def rdW (w : Nat → TowerField.K) (c : Nat) : TowerField.K := rdB (xb (c / 256)) (ct (c / 256)).isNone (blk w (c / 256)) (c % 256)
/-- no selector in xb, no bit 63 elsewhere -/
def msk (x : Bool) : TowerField.K := if x then 0x7e00000000000000 else 0x8000000000000000
def ctlOk (T : Array RowChecker.Row) (fd : RowChecker.Row → Nat) (cap : Nat) : Bool := let has := fun q => let r := toRow q; T[fd r]? = some r
  (List.range cap).all fun j => (ct j).all fun a => has (CompiledCircuits.eqR (vr (256 * j + 167)) (CompiledCircuits.add (ck a.1) (sumF a.2))) ∧ a.1 &&& msk (xb j) = 0 ∧ ∀ e ∈ a.2, has ([(e.1, e.1)], e.1) ∧ e.2 &&& msk (xb j) = 0
def fine (c : Nat) : Bool := let j := c % 256; j < 240 && j != 188 && j != 189 && (j < 190 || 193 ≤ j || xb (c / 256)) && (j != 167 || (ct (c / 256)).isSome)
def clean (r : RowChecker.Row) : Bool := r.c.all (fine xb ct ·.1) && r.ps.all fun p => p.1.all (fine xb ct ·.1) && p.2.all (fine xb ct ·.1)
variable {xb ct} {w : Nat → TowerField.K}
theorem rdB_bk {x u z} (h : WB z) (m : u = false → z 167 &&& msk x = 0) : BK RealLg (rdB x u z) := by
  have al : Block.AluRel (rdB x u z) := by unfold Block.AluRel Block.cin; simp [rdB]
  cases u; swap
  · exact ⟨fun o => by simp [rdB] at o, fun _ _ o => by simp [rdB] at o, al⟩
  have b : ∀ i, (msk x).getLsbD i = true → (z 167).getLsbD i = false := fun i e => by simpa [e, -BitVec.getLsbD_eq_getElem] using congrArg (·.getLsbD i) (m rfl)
  cases x
  · exact rel_bk h.1 (fun u l o => by have := h.2.1 u l o; interval_cases u <;> exact this) al fun _ o => by rw [show rdB false false z 167 = z 167 from rfl, b 63 rfl] at o; cases o
  have t : ∀ i < 63, (z 167 ^^^ 2 ^ 63).getLsbD i = (z 167).getLsbD i := fun i l => by
    rw [BitVec.getLsbD_xor, (by decide +kernel : ∀ i < 63, (2 ^ 63 : TowerField.K).getLsbD i = false) i l, Bool.xor_false]
  have f : ∀ p < 2, (z 167 ^^^ 2 ^ 63).extractLsb' (32 * p) 32 &&& 0xff#32 = (z 167).extractLsb' (32 * p) 32 &&& 0xff#32 := fun p l => BitVec.eq_of_getLsbD_eq fun i n => by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb']
    by_cases e : i = 31; subst e; simp
    rw [t _ (by omega)]
  have f0 : Bits.half (rdB true false z) 334 &&& 0xff#32 = Bits.half z 334 &&& 0xff#32 := f 0 (by omega)
  have f1 : Bits.half (rdB true false z) 335 &&& 0xff#32 = Bits.half z 335 &&& 0xff#32 := f 1 (by omega)
  have o : (rdB true false z 167).getLsbD 56 = (z 167).getLsbD 56 := t 56 (by omega)
  refine rel_bk ?_ (fun u l o => ?_) al fun a _ => ?_
  · unfold Block.HashRel Block.iv Block.oneBit; rw [f0, f1, o]; exact h.1
  · rw [show rdB true false z 167 = z 167 ^^^ 2 ^ 63 from rfl, t _ (by omega), b _ (by interval_cases u <;> rfl)] at o; cases o
  · rw [f0, f1]; exact h.2.2 (o ▸ a)
theorem bk_congr {Lg z y} (e : ∀ j < 256, z j = y j) (h : BK Lg y) : BK Lg z := by
  refine ⟨?_, fun u l => ?_, ?_⟩
  · have := h.1; simpa (disch := omega) only [Gate, d4, e] using this
  · rw [e _ (by omega), e _ (by omega), e _ (by unfold Block.inW; split <;> omega)]; exact h.2.1 u l
  · unfold Block.AluRel Block.cin; rw [e 188 (by omega), e 189 (by omega), e 190 (by omega), e 191 (by omega), e 192 (by omega)]; exact h.2.2
theorem xa (a b m : TowerField.K) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by ext; simp [Bool.and_xor_distrib_right]
theorem ev_msk {m : TowerField.K} : ∀ l, (∀ e ∈ l, Bit (CompiledCircuits.ev w e.1) ∧ e.2 &&& m = 0) → CompiledCircuits.ev w (sumF l) &&& m = 0
  | [], _ => BitVec.zero_and
  | e :: l, h => by
    obtain ⟨⟨a, b⟩, h⟩ := List.forall_mem_cons.1 h
    rw [sumF, List.foldr_cons, ev_add, ev_scl, xa, ← sumF, ev_msk l h]; rcases a with a | a <;> simp [a, b]
theorem rdW_one : rdW xb ct w 168 = w 168 := by simp [rdW, rdB, blk]
section
variable (one : w 168 = 1#64)
include one
/-- BLOCKS -/
theorem rdW_bk {T fd cap} (c : ctlOk xb ct T fd cap = true) (s : ∀ r ∈ T, r.Holds w) (b : ∀ j < cap, WB (blk w j)) : ∀ j < cap, BK RealLg (blk (rdW xb ct w) j) := fun j l => by
  refine bk_congr (fun i n => by rw [blk, rdW, show (256 * j + i) / 256 = j by omega, show (256 * j + i) % 256 = i by omega]) (rdB_bk (b j l) fun u => ?_)
  have := List.all_eq_true.1 c j (List.mem_range.2 l)
  obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (Option.isNone_eq_false_iff.1 u)
  simp only [e, Option.all_some, decide_eq_true_eq] at this
  have g := fun q (x : T[fd (toRow q)]? = some (toRow q)) => (holds_toRow q).1 (s _ (Array.mem_of_getElem? x))
  have p := (CompiledCircuits.holds_eq ..).1 (g _ this.1); rw [ev_vr, ev_add, ev_ck one] at p
  rw [blk, p, xa, this.2.1, ev_msk _ fun e m => ⟨by simpa only [CompiledCircuits.holds_mul, kmul_idem, CompiledCircuits.Bit] using g _ (this.2.2 e m).1, (this.2.2 e m).2⟩]; rfl
theorem lcv_ren : ∀ l : Lc, l.all (fine xb ct ·.1) = true → lcv (rdW xb ct w) (l.flatMap fun e => if xb (e.1 / 256) then (if e.1 % 256 = 167 then [e, (168, fmul e.2 (kT (2 ^ 63)))] else
    [(if 180 ≤ e.1 % 256 ∧ e.1 % 256 < 184 then e.1 + 60 else if 190 ≤ e.1 % 256 ∧ e.1 % 256 < 194 then e.1 - 10 else e.1, e.2)]) else [e]) = lcv w l
  | [], _ => rfl
  | (c, v) :: l, h => by
    obtain ⟨f, h⟩ := Bool.and_eq_true_iff.1 h
    rw [List.flatMap_cons, lcv_append, lcv_ren l h, lcv]; congr 1
    simp only [fine, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at f
    have k : ∀ d, rdW xb ct w d = w c → lcv (rdW xb ct w) [(d, v)] = fmul v ⟨w c, 0#64, 0#64⟩ := fun d e => by simp [lcv, e]
    have n : c % 256 = 167 → (ct (c / 256)).isNone = false := fun e => Option.isNone_eq_false_iff.2 (f.2.resolve_left (· e))
    have u : ∀ j < 256, rdW xb ct w (256 * (c / 256) + j) = rdB (xb (c / 256)) (ct (c / 256)).isNone (blk w (c / 256)) j := fun j l => by
      rw [rdW, show (256 * (c / 256) + j) / 256 = c / 256 by omega, show (256 * (c / 256) + j) % 256 = j by omega]
    have d := Nat.div_add_mod c 256
    dsimp only; split_ifs with x a b e
    · have : rdW xb ct w c = w c ^^^ 2 ^ 63 := by simp only [rdW, rdB, a, n a, x, blk, ite_true, Bool.false_eq_true, ite_false]; rw [← a, d]
      simp only [lcv, this, rdW_one, one]; show fadd (fmul v (kT _)) (fadd (fmul _ RowChecker.one) _) = fmul v (kT _)
      rw [show kT (w c ^^^ 2 ^ 63) = fadd (kT (w c)) (kT (2 ^ 63)) by simp [kT, fadd]]; generalize kT (w c) = p; generalize kT (2 ^ 63) = q; tf; ring_nf; simp [CharTwo.two_eq_zero]
    · refine k _ ?_; rw [show c + 60 = 256 * (c / 256) + (c % 256 + 60) by omega, u _ (by omega), rdB, if_neg (by omega), if_neg (by omega), if_pos x, if_neg (by omega), if_pos (by omega), blk]; exact congrArg w d
    · refine k _ ?_; rw [show c - 10 = 256 * (c / 256) + (c % 256 - 10) by omega, u _ (by omega), rdB, if_neg (by omega), if_neg (by omega), if_pos x, if_pos (by omega), blk]; congr 1; omega
    · refine k _ ?_; rw [rdW, rdB, if_neg a, if_neg (by omega), if_pos x, if_neg b, if_neg (by omega), blk, d]
    · refine k _ ?_; have := f.1.2.resolve_right x; rw [rdW, rdB, if_neg x, if_neg x, blk, d]; split_ifs with a b e
      exacts [(nomatch (n a).symm.trans b), rfl, by omega, rfl]
/-- ROWS -/
theorem ren_holds {r} (c : clean xb ct r = true) (h : r.Holds w) : (WideChildrenModel.ren xb r).Holds (rdW xb ct w) := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 c
  rw [WideChildrenModel.ren, holds_norm, Row.Holds, lcv_ren one _ a, ← h]; generalize r.ps = l at b; induction l with
  | nil => rfl
  | cons p l i => obtain ⟨u, b⟩ := Bool.and_eq_true_iff.1 b; obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 u; simp only [List.map_cons, dotv, lcv_ren one _ u, lcv_ren one _ v, i b]
theorem clean_holds {r} (c : clean (fun _ => false) ct r = true) (h : r.Holds w) : r.Holds (rdW (fun _ => false) ct w) := by simpa [WideChildrenModel.ren, holds_norm] using ren_holds one c h
omit one in
/-- both readings keep every word outside 167 and 188..192, and in the blocks of xb also outside 180..183 and from 240 on -/
theorem rdW_same {c} (h : c % 256 ≠ 167 ∧ (c % 256 < 188 ∨ 193 ≤ c % 256) ∧ (xb (c / 256) = true → (c % 256 < 180 ∨ 184 ≤ c % 256) ∧ c % 256 < 240)) : rdW xb ct w c = w c := by
  rw [rdW, rdB, if_neg h.1, if_neg (by omega)]; split
  · next x => have := h.2.2 x; rw [if_neg (by omega), if_neg (by omega), blk, Nat.div_add_mod]
  · rw [blk, Nat.div_add_mod]
omit one in
/-- a call of the reading is the call of the real block (the other words: rdW_same) -/
theorem rdB_ctl {x u z} (h : (rdB x u z 167).getLsbD 56 = true) : (z 167).getLsbD 56 = true ∧ rdB x u z 167 &&& 0xff000000ff = z 167 &&& 0xff000000ff := by
  cases u; swap; · simp [rdB] at h
  cases x; exact ⟨h, rfl⟩
  exact ⟨by rwa [show rdB true false z 167 = z 167 ^^^ 2 ^ 63 from rfl, BitVec.getLsbD_xor, (by decide +kernel : (2 ^ 63 : TowerField.K).getLsbD 56 = false), Bool.xor_false] at h, (xa (z 167) (2 ^ 63) _).trans (by rw [(by decide +kernel : (2 ^ 63 : TowerField.K) &&& 0xff000000ff = 0#64), BitVec.xor_zero])⟩
end
/-- the control and bit rows (any sub-table would do) -/
def ctT (T : Array RowChecker.Row) : Array RowChecker.Row := T.filter fun r => if r.ps.isEmpty then r.c.isEmpty || r.c.any (·.1 % 256 = 167) else r.ps = [(r.c, r.c)]
/-- Untrusted advice: the first row that holds the control word of a block with coefficient 1, else a bit row on the word alone -/
def ctAdv (b : ByteArray) : Std.HashMap Nat (TowerField.K × List (CompiledCircuits.Kv × TowerField.K)) := let C := ctT (tableC b); let s : TowerField.K := 0x7800000000000000
  C.foldl (fun m r => match r.ps, r.c with | [_], [a, e] => if a.1 = 168 ∧ e.1 % 256 = 167 then m.insertIfNew (e.1 / 256) (kmul s a.2.c0, [([(168, a.2.c0), (e.1, e.2.c0)], s)]) else m | _, _ => m) <|
  C.foldl (fun m r => if r.ps.isEmpty then r.c.foldl (fun m e => if e.1 % 256 = 167 then
  m.insertIfNew (e.1 / 256) (((r.c.lookup 168).map (·.c0)).getD 0, (r.c.filter fun x => x.1 ≠ 168 ∧ x.1 ≠ e.1).map fun x => (vr x.1, x.2.c0)) else m) m else m) {}
variable (xb ct) in
/-- The test of a wide file; it serves both readings -/
def wideOk (b : ByteArray) (cap : Nat) : Bool := let T := tableC b; let C := ctT T; let i := index C; T.all (clean xb ct) && (ctlOk xb ct C i.find cap && ctlOk (fun _ => false) ct C i.find cap)
variable {k b cap} (e : wideEq k = true) (o : wideOk xb ct b cap = true) (one : w 168 = 1#64) (s : ∀ j < cap, SatW k (blk w j)) (r : (glueC b).Sat w)
include e o one s r
attribute [local irreducible] tableC ctlOk clean index wideEq SatW checkW Met
/-- the premises of WideChildrenModel.wide_rows -/
theorem wide_read : let v := rdW xb ct w; v 168 = 1#64 ∧ (∀ j < cap, BK RealLg (blk v j)) ∧ ∀ q ∈ tableC b, (WideChildrenModel.ren xb q).Holds v := by
  simp only [wideOk, Bool.and_eq_true, Array.all_eq_true'] at o
  exact ⟨rdW_one.trans one, rdW_bk one o.2.1 (fun q m => tableC_holds r q (Array.mem_filter.1 m).1) fun j l => wide_wb e (s j l), fun q m => ren_holds one (o.1 q m) (tableC_holds r q m)⟩
/-- End for the text of a wide node -/
theorem wide_text {kind g L} (h : checkW kind g xb b cap L = true) : Met (stmW kind g) (rdW xb ct w) fun i => CompiledCircuits.ev (rdW xb ct w) (L.var i) :=
  have z := wide_read e o one s r; wide_rows z.1 z.2.1 h z.2.2
/-- End for the frames (SatT): T = any true rows that pass clean with no block moved, as tableF b f (clean ..) -/
theorem wide_frame {T : Array RowChecker.Row} (t : ∀ q ∈ T, q.Holds w ∧ clean (fun _ => false) ct q = true) : let v := rdW (fun _ => false) ct w; v 168 = 1#64 ∧ (∀ j < cap, BK RealLg (blk v j)) ∧ ∀ q ∈ T, q.Holds v := by
  simp only [wideOk, Bool.and_eq_true, Array.all_eq_true'] at o
  exact ⟨rdW_one.trans one, rdW_bk one o.2.2 (fun q m => tableC_holds r q (Array.mem_filter.1 m).1) fun j l => wide_wb e (s j l), fun q m => clean_holds one (t q m).2 (t q m).1⟩
#print axioms wide_text
#print axioms wide_frame
end LedgerRules.BackendDecider.CarryBlocks
