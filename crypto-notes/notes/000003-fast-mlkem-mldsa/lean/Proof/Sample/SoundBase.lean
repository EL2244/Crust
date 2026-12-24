import Proof.Sample.Check
import Proof.Sample.EvalSound
/-! # The meaning of the facts that the checker holds; words, forms and comparisons -/
namespace PQ.Sample
open Isa Isa.Core X86 Sym

/-- One run along a path: values of nodes and variables, and what the call has to produce. -/
structure Scene where
  σ : Nat → W
  γ : Nat → Int
  β : Nat → W
  wd : World
  inp : W
  sp : W
  back : W
  total : Nat
  pos : Nat                    -- input bytes consumed before the head
  t0 : Nat                     -- candidates consumed before the head
  verdict : Nat → Option Nat
  S : Nat → Nat                -- number of entries after a number of candidates
  tgt : Nat → Nat              -- the expected entries
  fin : Mem
  tell : Nat → Bool → W        -- the value of a node that may leak

def win (m : Mem) (a : W) (p len : Nat) : Nat := (m.readNat a (p + len) >>> p) % 2 ^ len
def sbit (m : Mem) (a : W) (p : Nat) : Bool := (m (a + BitVec.ofNat 64 (p / 8))).getLsbD (p % 8)

theorem win_bit (m : Mem) (a : W) (p len i : Nat) : (win m a p len).testBit i = (decide (i < len) && sbit m a (p + i)) := by
  rw [win, testBit_piece, readNat_bit]
  by_cases h : i < len
  · simp [h, sbit, show p + i < 8 * (p + len) by omega]
  · simp [h]

theorem win_lt (m : Mem) (a : W) (p len : Nat) : win m a p len < 2 ^ len := Nat.mod_lt _ (Nat.two_pow_pos _)

def Scene.sb (z : Scene) (p : Nat) : Bool := sbit z.wd.m0 z.inp p
def Scene.cnd (z : Scene) (g : Shape) (t : Nat) : Nat := win z.wd.m0 z.inp (g.stride * t) g.bits
def Scene.FlagIs (z : Scene) (f : Nat × Nat × Bool) : Prop := z.σ f.1 = z.tell (z.t0 + f.2.1) f.2.2

structure Scene.Ok (z : Scene) (w : Way) : Prop where
  text : w.x.Ok z.β z.wd.m0 z.σ
  one : z.γ 0 = 1
  out : z.γ 1 = z.wd.out.toNat
  stop : z.γ 2 = z.inp.toNat + z.total
  sp : z.γ 3 = z.sp.toNat
  link : z.γ 4 = z.back.toNat
  left : ev z.γ 0 w.h.left + z.pos = z.total
  t0 : w.g.stride * z.t0 = 8 * z.pos
  cand : ∀ t, w.g.stride * (t + 1) ≤ 8 * z.total → z.verdict t = w.g.rule.take (z.cnd w.g t)
  tellFlag : w.g.known = false → ∀ t b, z.tell t b = W.ofBool ((z.verdict t).isSome != b)
  tellCand : w.g.known = true → ∀ t b, w.g.stride * (t + 1) ≤ 8 * z.total → z.tell t b = BitVec.ofNat 64 (z.cnd w.g t)
  step : ∀ t, z.S (t + 1) = z.S t + (z.verdict t).isSome.toNat
  tgt : ∀ t v, z.verdict t = some v → z.tgt (z.S t) = v
  pop : ∀ v t n, 7 ≤ v → w.leaf.defs[v - 7]? = some (.pop t n) → z.γ v = (z.S (z.t0 + t + n) : Int) - z.S (z.t0 + t)
  clamp : ∀ v c top, 7 ≤ v → w.leaf.defs[v - 7]? = some (.clamp c top) → c.length ≤ v → z.γ v = min (ev z.γ 0 c) top
  rdIn : ∀ (a : W) n, z.inp.toNat ≤ a.toNat → a.toNat + n ≤ z.inp.toNat + z.total + w.g.over → z.wd.rd a n
  rdBack : w.g.a64 = false → z.wd.rd z.sp 8 ∧ z.back = z.wd.m0.word z.sp 8 0
  size : z.wd.size = w.g.room
  low : z.wd.out.toNat < 2 ^ 64 - 2 ^ 16 ∧ z.inp.toNat < 2 ^ 64 - 2 ^ 16 ∧ z.total + w.g.over ≤ 2 ^ 14
  tidy : w.g.tidy = true
  asm : ∀ a ∈ w.R.asm, ∀ fl : List (Nat × Nat × Bool), (∀ f ∈ fl, f ∈ w.leaf.shown ∧ z.FlagIs f) →
    (w.g.timed = true → a.1.isPub (w.pub fl) = true) → (a.1.eval z.σ != 0) = a.2

def Pos (c : Int) (S : Nat) : Prop := c = S ∨ (256 ≤ c ∧ 256 ≤ S)

def MemOk (e : Nat) (out : W) (tgt : Nat → Nat) (S : Nat) (m : Mem) : Prop :=
  ∀ j, j < min S 256 → m.readNat (out + BitVec.ofNat 64 (e * j)) e = tgt j

def fwd (σ : Nat → W) : List Store → Mem → Mem
  | [], m => m
  | s :: r, m => fwd σ r (m.write (s.addr.eval σ) s.size (s.words.map (·.eval σ)))

/-- The store holds the accepted values among the candidates `t .. t+n-1`, and `p` is their number. -/
structure Gathered (z : Scene) (w : Way) (t n : Nat) (p : Form) (s : Store) : Prop where
  count : ev z.γ 0 p + z.S (z.t0 + t) = z.S (z.t0 + t + n)
  size : w.g.entry * n ≤ s.size
  bound : w.g.stride * (z.t0 + t + n) ≤ 8 * z.total
  lanes : ∀ j, z.S (z.t0 + t) + j < z.S (z.t0 + t + n) → catNat z.σ (lane w.g.entry .nil s j) = z.tgt (z.S (z.t0 + t) + j)

def Ready (z : Scene) (w : Way) (ahead : Nat) : Nat → List (Nat × Form × Store) → Prop
  | t, [] => ahead = t
  | t, e :: r => Gathered z w t e.1 e.2.1 e.2.2 ∧ Ready z w ahead (t + e.1) r

structure KOk (z : Scene) (w : Way) (K : Know) : Prop where
  forms : ∀ i f, K.forms.get i = some f → z.σ i = BitVec.ofInt 64 (ev z.γ 0 f)
  iv : ∀ i s, K.iv.get i = some s → In (z.γ i) s
  facts : ∀ e ∈ K.facts, In (ev z.γ 0 e.1) e.2
  src : ∀ i o len, K.src.get i = some (o, len) → ∀ j, j < len → (z.σ i).getLsbD j = z.sb (8 * z.pos + o + j)
  pos : ∀ c ∈ K.pos, Pos (ev z.γ 0 c) (z.S (z.t0 + K.t))
  mem : ∃ mc, fwd z.σ K.todo mc = z.fin ∧ MemOk w.g.entry z.wd.out z.tgt (z.S (z.t0 + K.t)) mc
  stores : ∀ s ∈ w.R.stores, s ∈ K.todo ∨ Inside (s.addr.eval z.σ) s.size z.wd.out z.wd.size
  seen : ∀ j ∈ K.seen, ∀ l, w.R.loads[j]? = some l → l.Fine z.wd w.x.g z.σ
  flags : ∀ f ∈ K.flags, f ∈ w.leaf.shown ∧ z.FlagIs f
  bound : w.g.stride * (z.t0 + K.t) ≤ 8 * z.total
  ready : Ready z w K.ahead K.t K.ready

theorem tidy_parts {g : Shape} (h : g.tidy = true) : 0 < g.stride ∧ g.bits ≤ g.stride ∧ g.bits < 63 ∧
    (g.entry = 1 ∨ g.entry = 2 ∨ g.entry = 4) ∧ g.block * max 1 g.blocks + g.over ≤ 2 ^ 14 ∧ g.room ≤ 2 ^ 14 ∧
    8 * g.block % g.stride = 0 ∧ g.blocks < 2 ^ 14 := by
  simp only [Shape.tidy, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, beq_iff_eq] at h
  omega

/-! ### Words and integers -/

theorem ofInt_of_dvd {x y : Int} (h : (2 ^ 64 : Int) ∣ x - y) : BitVec.ofInt 64 x = BitVec.ofInt 64 y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  congr 1
  omega

theorem dvd_of_ofInt {w : W} {x : Int} (h : w = BitVec.ofInt 64 x) : (2 ^ 64 : Int) ∣ x - w.toNat := by
  rw [h, BitVec.toNat_ofInt]; omega

theorem eq_ofInt {w : W} {x : Int} (h : (2 ^ 64 : Int) ∣ x - w.toNat) : w = BitVec.ofInt 64 x := by
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  rw [BitVec.toNat_ofInt]; omega

theorem toNat_ofInt {w : W} {x : Int} (h : w = BitVec.ofInt 64 x) (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) : (w.toNat : Int) = x := by
  have := dvd_of_ofInt h; have := w.isLt; omega

theorem same64_ev {γ f g} (h : same64 f g = true) : BitVec.ofInt 64 (ev γ 0 f) = BitVec.ofInt 64 (ev γ 0 g) :=
  ofInt_of_dvd (by have := multiple_dvd (γ := γ) 0 h; rwa [ev_fsub] at this)

variable {z : Scene} {w : Way} {K : Know}

theorem KOk.range (k : KOk z w K) {f s} (h : K.range f = some s) : In (ev z.γ 0 f) s := rangeBy_in k.iv k.facts h

theorem KOk.within (k : KOk z w K) {f lo hi} (h : K.within f lo hi = true) : lo ≤ ev z.γ 0 f ∧ ev z.γ 0 f ≤ hi := by
  unfold Know.within at h
  split at h
  · rename_i s e
    have := k.range e
    simp only [Bool.and_eq_true, decide_eq_true_eq, In] at *; omega
  · cases h

theorem KOk.form (Z : z.Ok w) (k : KOk z w K) {a f} (h : K.form a = some f) : a.eval z.σ = BitVec.ofInt 64 (ev z.γ 0 f) := by
  cases a with
  | c v => cases h; rw [ev_cst Z.one]; exact BitVec.ofInt_toInt.symm
  | n i => exact k.forms i f h

theorem KOk.formIs (Z : z.Ok w) (k : KOk z w K) {a g} (h : (K.form a).any (same64 g) = true) :
    a.eval z.σ = BitVec.ofInt 64 (ev z.γ 0 g) := by
  obtain ⟨f, hf, e⟩ := (Option.any_eq_true _ _).1 h
  rw [k.form Z hf, same64_ev e]

theorem KOk.posIs (k : KOk z w K) {c} (h : K.pos.any (same c) = true) : Pos (ev z.γ 0 c) (z.S (z.t0 + K.t)) := by
  obtain ⟨d, hd, e⟩ := List.any_eq_true.1 h
  rw [same_ev e]; exact k.pos d hd

theorem field_eq {x lo len : Nat} {L M : Int} (hL : 0 ≤ L ∧ L ≤ 2 ^ lo - 1) (hM : 0 ≤ M ∧ M ≤ 2 ^ len - 1)
    (h : (2 ^ (lo + len) : Int) ∣ x - (L + 2 ^ lo * M)) : (((x >>> lo) % 2 ^ len : Nat) : Int) = M := by
  obtain ⟨H, hH⟩ := h
  have a : (0 : Int) < 2 ^ lo := Int.pow_pos (by decide)
  have e : (x : Int) = L + 2 ^ lo * (M + 2 ^ len * H) := by
    rw [Int.mul_add, ← Int.mul_assoc, ← Int.pow_add]; omega
  rw [Nat.shiftRight_eq_div_pow, Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow, Int.natCast_pow, e]
  show (L + 2 ^ lo * (M + 2 ^ len * H)) / 2 ^ lo % 2 ^ len = M
  rw [Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hL.1 (by omega), Int.zero_add, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt hM.1 (by omega)]

theorem catForm_sound (Z : z.Ok w) (k : KOk z w K) : ∀ {l : List Slice} {at_ hints f}, catForm K at_ l hints = some f →
    (2 ^ 64 : Int) ∣ ev z.γ 0 f - 2 ^ at_ * catNat z.σ l
  | [], _, _, _, h => by cases h; simp [ev, catNat]
  | s :: r, at_, hints, f, h => by
    have split2 : ∀ (A : Nat), (2 ^ at_ : Int) * ((A + 2 ^ s.len * catNat z.σ r : Nat) : Int) =
        2 ^ at_ * (A : Int) + 2 ^ (at_ + s.len) * catNat z.σ r := by
      intro A
      rw [Int.natCast_add, Int.mul_add, Int.natCast_mul, Int.natCast_pow, Int.pow_add, Int.mul_assoc]; rfl
    simp only [catForm] at h
    rw [catNat, split2]
    split at h
    · rename_i v hv
      obtain ⟨f', h', rfl⟩ := Option.map_eq_some_iff.1 h
      have := catForm_sound Z k h'
      rw [ev_fadd, ev_cst Z.one, hv, nat_eq]
      simp only [Atom.eval]
      omega
    · rename_i i hi
      split at h
      · cases h
      rename_i g hg
      have e := dvd_of_ofInt (k.forms i g hg)
      simp only [hi, Atom.eval]
      split at h
      · rename_i c
        cases h
        obtain ⟨H, hH⟩ := e
        have d : (2 ^ 64 : Int) ∣ 2 ^ (at_ + s.len) := by
          obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le c.2
          rw [hu, Int.pow_add]; exact Int.dvd_mul_right ..
        have q : ((z.σ i).toNat : Int) = ((z.σ i).toNat % 2 ^ s.len : Nat) + 2 ^ s.len * (((z.σ i).toNat / 2 ^ s.len : Nat) : Int) := by
          have := Nat.mod_add_div (z.σ i).toNat (2 ^ s.len)
          exact_mod_cast this.symm
        rw [ev_fmul, c.1, Nat.shiftRight_zero, show ev z.γ 0 g = (z.σ i).toNat + 2 ^ 64 * H by omega]
        generalize ((z.σ i).toNat % 2 ^ s.len : Nat) = A at *
        rw [q, Int.mul_add, Int.mul_add, ← Int.mul_assoc (2 ^ at_) (2 ^ s.len), ← Int.pow_add, Int.mul_left_comm (2 ^ at_) (2 ^ 64)]
        have d1 := Int.dvd_mul_of_dvd_left (c := (((z.σ i).toNat / 2 ^ s.len : Nat) : Int)) d
        have d2 := Int.dvd_mul_of_dvd_left (c := (catNat z.σ r : Int)) d
        omega
      · split at h
        · cases h
        rename_i L M hints
        split at h
        case isFalse => cases h
        rename_i c
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        obtain ⟨f', h', rfl⟩ := Option.map_eq_some_iff.1 h
        have ih := catForm_sound Z k h'
        have m := multiple_dvd (γ := z.γ) 0 c.2
        simp only [ev_fsub, ev_fadd, ev_fmul] at m
        have d : (2 ^ (s.lo + s.len) : Int) ∣ 2 ^ 64 := by
          obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le c.1.1.1
          rw [hu, Int.pow_add _ (s.lo + s.len)]; exact Int.dvd_mul_right ..
        have := field_eq (x := (z.σ i).toNat) (k.within c.1.1.2) (k.within c.1.2) (by
          have := Int.dvd_sub m (Int.dvd_trans d e)
          rwa [show ∀ a b c : Int, a - b - (a - c) = c - b by intros; omega] at this)
        rw [ev_fadd, ev_fmul, this]
        omega

theorem catForm_word (Z : z.Ok w) (k : KOk z w K) {l hints f} (h : catForm K 0 l hints = some f) :
    catEval z.σ l = BitVec.ofInt 64 (ev z.γ 0 f) := by
  apply eq_ofInt
  have := catForm_sound Z k h
  simp only [catEval, BitVec.toNat_ofNat]
  omega

theorem linStmt_sound (Z : z.Ok w) (k : KOk z w K) {hints s f i F} (hs : s.Sat F z.σ i) (h : linStmt K hints s = some f) :
    z.σ i = BitVec.ofInt 64 (ev z.γ 0 f) := by
  unfold linStmt at h
  split at h
  · obtain ⟨f1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f2, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hs, k.form Z h1, k.form Z h2, ev_fadd, BitVec.ofInt_add]; rfl
  · obtain ⟨f1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f2, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hs, k.form Z h1, k.form Z h2, ev_fsub, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]; rfl
  · obtain ⟨f1, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hs, k.form Z h1, ev_fmul, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.mul_comm]; rfl
  · rw [hs]; exact catForm_word Z k h
  · cases h

theorem svForm_sound (Z : z.Ok w) (k : KOk z w K) {hints v f} (h : svForm K hints v = some f) {cx : Ctx} (hc : cx.σ = z.σ) {x}
    (hx : v.Is cx x) : x = BitVec.ofInt 64 (ev z.γ 0 f) := by
  unfold svForm at h
  split at h
  · cases h; rw [hx, ev_cst Z.one]; exact BitVec.ofInt_toInt.symm
  · rw [hx, hc]; exact k.forms _ _ h
  · rw [hx, hc]; exact catForm_word Z k h
  · cases h

/-! ### Comparisons -/

theorem compareOf_sound (Z : z.Ok w) (k : KOk z w K) {s f lt i F} (hs : s.Sat F z.σ i) (h : compareOf K s = some (f, lt)) :
    z.σ i = W.ofBool (if lt then decide (ev z.γ 0 f < 0) else decide (ev z.γ 0 f = 0)) := by
  unfold compareOf at h
  split at h
  · obtain ⟨f1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    case isFalse => cases h
    rename_i a _ _ c
    cases h
    have r := k.within c
    have d := dvd_of_ofInt (k.form Z h1)
    have l := (a.eval z.σ).isLt
    rw [hs]
    simp only [Op.eval, Bool.false_eq_true, ite_false]
    congr 1
    rw [decide_eq_decide, ← BitVec.toNat_inj]
    simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
    omega
  · split at h
    case isFalse => cases h
    rename_i o a b c _ ho
    obtain ⟨f1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    case isFalse => cases h
    rename_i c
    cases h
    simp only [Bool.and_eq_true] at c
    have r1 := k.within c.1
    have r2 := k.within c.2
    have e1 := toNat_ofInt (k.form Z h1) r1.1 (by omega)
    have e2 := toNat_ofInt (k.form Z h2) r2.1 (by omega)
    have l1 := (a.eval z.σ).isLt
    have l2 := (b.eval z.σ).isLt
    rw [hs]
    rcases ho with rfl | ⟨rfl, rfl⟩
    · simp only [Op.eval, ite_true, ev_fsub]
      congr 1
      rw [decide_eq_decide]; omega
    · simp only [Op.eval, ite_true, ev_fsub]
      congr 1
      rw [decide_eq_decide]
      simp only [show (Atom.eval z.σ (.c 0)).toNat = 0 from rfl]
      omega
  · cases h

def Sign (x s : Int) : Prop := (s < 0 ↔ x < 0) ∧ (s = 0 ↔ x = 0)

theorem signOf_sound (k : KOk z w K) {D s f u} (hD : Sign (ev z.γ 0 D) s) (h : signOf K D s f = some u) : Sign (ev z.γ 0 f) u := by
  unfold signOf at h
  split at h
  · rename_i c; cases h; rwa [same_ev c]
  split at h
  · rename_i c; cases h; rw [same_ev c, ev_fmul]; simp only [Sign] at *; omega
  split at h
  case h_2 => cases h
  rename_i x e
  have := k.range e
  simp only [In, Sign] at *
  split at h
  · cases h; omega
  split at h
  · cases h; omega
  split at h
  · cases h; omega
  · cases h

theorem frontVals_ok (Z : z.Ok w) (k : KOk z w K) {D s} (hD : Sign (ev z.γ 0 D) s) : ∀ l, (frontVals w K D s l).Ok z.σ
  | [] => ok_nil
  | i :: r => by
    have ih := frontVals_ok Z k hD r
    unfold frontVals
    split
    case h_2 => exact ih
    rename_i f lt e
    split
    case h_2 => exact ih
    rename_i u hu
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.1 e
    refine ih.set ?_
    have sg := signOf_sound k hD hu
    rw [catEval_whole, compareOf_sound Z k (Z.text.sat i st h1) h2]
    simp only [Atom.eval, sg.1, sg.2]

theorem refutes_sound {σ v a} (h : Vals.Ok σ v) (e : refutes v a = true) : (a.1.eval σ != 0) ≠ a.2 := by
  unfold refutes at e
  split at e
  · rename_i u hu
    rw [← look_sound h, const?_sound hu]
    simpa using e
  · cases e

theorem asm_sound (Z : z.Ok w) (k : KOk z w K) {j a} (h : w.asm K j = some a) : (a.1.eval z.σ != 0) = a.2 := by
  unfold Way.asm at h
  split at h
  case h_2 => cases h
  rename_i b e
  split at h
  case isFalse => cases h
  rename_i c
  cases h
  exact Z.asm _ (List.mem_of_getElem? e) K.flags k.flags fun t => by simpa [t] using c

end PQ.Sample
