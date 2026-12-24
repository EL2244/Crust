import Proof.Lanes.Small
import Proof.Lanes.PieceSound
import Proof.Lanes.EntrySound
/-! # Soundness of the conditions for small fields -/
namespace PQ.Lanes
open Isa

variable {α : Nat → Int} {σ : Nat → W}

theorem Val.At.val {v : Val} {V : Int} (h : v.At α V) : v.val α = V := by
  rw [Val.val, ← h.eq]; exact Int.mul_ediv_cancel _ (by positivity)

theorem Iff'.nil {P : Prop} (h : P) : Iff' α P [] := ⟨fun _ h => (nomatch h), by simp [h]⟩

theorem Iff'.single {P : Prop} {v : Val} {V lo hi : Int} (h : v.At α V) (e : P ↔ lo ≤ V ∧ V ≤ hi) : Iff' α P [⟨v, lo, hi⟩] :=
  ⟨by simpa [h.val] using h, by simpa [h.val] using e⟩

theorem Iff'.append {P Q : Prop} {a b : List Cond} (h1 : Iff' α P a) (h2 : Iff' α Q b) : Iff' α (P ∧ Q) (a ++ b) :=
  ⟨fun c h => (List.mem_append.1 h).elim (h1.1 c) (h2.1 c), by
    rw [h1.2, h2.2]; simp only [List.mem_append, or_imp, forall_and]; tauto⟩

theorem Iff'.congr {P Q : Prop} {a : List Cond} (h : Iff' α P a) (e : Q ↔ P) : Iff' α Q a := ⟨h.1, e.trans h.2⟩

abbrev fld (x lo len : Nat) : Nat := (x >>> lo) % 2 ^ len

def Little (x len t : Nat) (up : Bool) : Prop := bif up then x + 1 = 2 ^ len else x ≤ t

theorem fld_lt (x lo len : Nat) : fld x lo len < 2 ^ len := Nat.mod_lt _ (Nat.two_pow_pos len)

theorem fld_bit (x lo len i : Nat) : (fld x lo len).testBit i = (decide (i < len) && x.testBit (lo + i)) := by
  rw [fld, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem fld_eq {x lo y lo' len : Nat} : fld x lo len = fld y lo' len ↔ ∀ i, i < len → x.testBit (lo + i) = y.testBit (lo' + i) := by
  constructor
  · intro h i hi
    have := congrArg (·.testBit i) h
    simpa [fld_bit, hi] using this
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [fld_bit, fld_bit]
    by_cases c : i < len
    · rw [h i c]
    · simp [c]

theorem fld_zero {x lo len : Nat} : fld x lo len ≤ 0 ↔ ∀ i, i < len → x.testBit (lo + i) = false := by
  have := fld_eq (x := x) (lo := lo) (y := 0) (lo' := 0) (len := len)
  simpa [fld] using this

theorem fld_ones {x lo len : Nat} : fld x lo len + 1 = 2 ^ len ↔ ∀ i, i < len → x.testBit (lo + i) = true := by
  have p := Nat.two_pow_pos len
  have e : fld (2 ^ len - 1) 0 len = 2 ^ len - 1 := Nat.mod_eq_of_lt (by simp only [Nat.shiftRight_zero]; omega)
  have := fld_eq (x := x) (lo := lo) (y := 2 ^ len - 1) (lo' := 0) (len := len)
  rw [e] at this
  rw [show (fld x lo len + 1 = 2 ^ len) ↔ fld x lo len = 2 ^ len - 1 by omega, this]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  simp [Nat.testBit_two_pow_sub_one, hi]

theorem fld_word (x : W) : fld x.toNat 0 64 = x.toNat := Nat.mod_eq_of_lt x.isLt

theorem cast_pow (n : Nat) : ((2 ^ n : Nat) : Int) = 2 ^ n := by push_cast; rfl

theorem Ts.upward_sound : ∀ {a : Ts}, a.Ok α → a.upward = true → 0 ≤ a.sum α ∧ Iff' α (a.sum α = 0) a.zeros
  | .nil, _, _ => ⟨le_refl _, .nil rfl⟩
  | .cons c k lo hi r, h, u => by
    rw [Ts.upward, Bool.and_eq_true] at u
    obtain ⟨p, ih⟩ := Ts.upward_sound h.2 u.2
    have t : 0 ≤ c * α k ∧ c ≠ 0 := by
      have u := u.1
      have := h.1
      cases e : ineg c <;> rw [e] at u
      · simp only [Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true', izero_false', ineg_false] at u
        exact ⟨mul_nonneg (ineg_false.1 e) (by omega), u.1⟩
      · have := ineg_iff.1 e
        have := ile_iff.1 u
        exact ⟨mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega), by omega⟩
    refine ⟨by rw [Ts.sum]; omega, ?_⟩
    have one : Iff' α (α k = 0) [⟨.one k lo hi, 0, 0⟩] := .single (Val.one_at h.1.1 h.1.2) (by omega)
    refine (one.append ih).congr ?_
    rw [Ts.sum]
    constructor
    · intro z
      exact ⟨(mul_eq_zero.1 (show c * α k = 0 by omega)).resolve_left t.2, by omega⟩
    · intro z; rw [z.1, z.2]; simp

theorem leaf_is {v : Val} {x len : Nat} (t : Nat) (up : Bool) (h : v.At α x) (hx : x < 2 ^ len) :
    Iff' α (Little x len t up) (leaf v len t up) := by
  have e := cast_pow len
  have l := h.lo
  have u := h.hi
  unfold leaf Little
  cases up
  · cases f : ile v.hi t
    · cases g : Nat.beq t 0 && izero v.c && v.ts.upward
      · exact .single h (by simp only [Bool.cond_false]; omega)
      · simp only [Bool.and_eq_true, Nat.beq_eq, izero_iff] at g
        refine (Ts.upward_sound h.ok g.2).2.congr ?_
        have q := h.eq
        rw [g.1.2, zero_add] at q
        have p : (2 : Int) ^ v.s ≠ 0 := by positivity
        rw [← q, mul_eq_zero, g.1.1]
        simp [p]
    · have := ile_iff.1 f
      exact .nil (by simp only [Bool.cond_false]; omega)
  · cases f : ile (p2 len - 1) v.lo
    · exact .single h (by simp only [Bool.cond_true, p2_eq]; omega)
    · have := ile_iff.1 f
      rw [p2_eq] at this
      exact .nil (by simp only [Bool.cond_true]; omega)

theorem differAt_is {a b : Ent} {x y lo len : Nat} (ha : a.Is σ x) (hb : b.Is σ y) (hl : lo + len ≤ 64) :
    Iff' (anchor σ) (fld x lo len = fld y lo len) [differAt a b lo len] :=
  .single ((Ent.slice_exact ha hl).sub (Ent.slice_exact hb hl)) (by unfold fld; omega)

theorem fld_byte (x lo n : Nat) : fld x lo (8 * (n + 1)) = fld x lo 8 + 256 * fld x (lo + 8) (8 * n) := by
  unfold fld
  rw [show 8 * (n + 1) = 8 + 8 * n by ring, Nat.pow_add, Nat.mod_mul, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 8]

theorem differBytes_is {a b : Ent} {x y : Nat} (ha : a.Is σ x) (hb : b.Is σ y) : ∀ (n lo : Nat), lo + 8 * n ≤ 64 →
    Iff' (anchor σ) (fld x lo (8 * n) = fld y lo (8 * n)) (differBytes a b n lo)
  | 0, lo, _ => .nil (by simp [fld, Nat.mod_one])
  | n + 1, lo, hl => by
    refine ((differAt_is (len := 8) ha hb (by omega)).append (differBytes_is ha hb n (lo + 8) (by omega))).congr ?_
    have := fld_lt x lo 8
    have := fld_lt y lo 8
    rw [fld_byte, fld_byte]; omega

theorem differ_is {a b : Ent} {x y lo len : Nat} (ha : a.Is σ x) (hb : b.Is σ y) (hl : lo + len ≤ 64) :
    Iff' (anchor σ) (fld x lo len = fld y lo len) (differ a b lo len) := by
  unfold differ
  cases c : Nat.beq (Nat.mod len 8) 0
  · exact differAt_is ha hb hl
  · have m : len % 8 = 0 := Nat.eq_of_beq_eq_true c
    have e : len = 8 * (len / 8) := by omega
    have := differBytes_is ha hb (len / 8) lo (by omega)
    rwa [← e] at this

theorem isZero_eq {s : Sl} {x len : Nat} (h : s.Is α x) (hx : x < 2 ^ len) (e : s.isZero len = true) : x = 0 := by
  unfold Sl.isZero at e
  split at e
  · rename_i v ev; rw [known_eq h hx ev]; exact Nat.eq_of_beq_eq_true e
  · cases e

theorem flips_is {a b : Sl} {x y len j : Nat} (ha : a.Is α x) (hb : b.Is α y) (hy : y < 2 ^ len) (e : flips a b len = some j) :
    j ≤ len ∧ x < 2 ^ j ∧ y + 1 = 2 ^ j := by
  unfold flips at e
  split at e
  · rename_i v ev
    dsimp only at e
    generalize Nat.log2 v.succ = i at e
    cases c : Nat.beq (Nat.pow 2 i) v.succ && Nat.ble a.top i && Nat.ble i len <;> rw [c] at e <;> cases e
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at c
    exact ⟨c.2, Nat.lt_of_lt_of_le ha.1 (Nat.pow_le_pow_right (by decide) c.1.2), by rw [known_eq hb hy ev]; exact c.1.1.symm⟩
  · cases e

theorem numWhen_is {s : Sl} {z : Zero} {x lo len t : Nat} {up : Bool} {cs} (hs : s.Is α x) (hz : z.Is α x)
    (e : numWhen s z lo len t up = some cs) : Iff' α (Little (fld x lo len) len t up) cs := by
  cases z with
  | none => cases e
  | le u l =>
    simp only [numWhen] at e
    cases c : up || !Nat.beq t u <;> rw [c] at e
    · simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at c
      obtain ⟨rfl, rfl⟩ := c
      cases c1 : Nat.beq lo 0 && Nat.ble s.top len <;> rw [c1] at e
      · cases c2 : Nat.beq t 0 && (ile (-p2 lo) s.v.lo && ile s.v.hi 0) && Nat.ble s.top s.k && Nat.ble (Nat.add lo len) s.k && Nat.blt 0 len <;>
          rw [c2] at e <;> cases e
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, ile_iff, Nat.add_eq, p2_eq] at c2
        obtain ⟨⟨⟨⟨rfl, m⟩, h1⟩, h2⟩, h3⟩ := c2
        obtain ⟨hx, V, hV, d⟩ := hs
        have hx : x < 2 ^ s.k := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h1)
        have p := cast_pow s.k
        refine hz.congr ?_
        show fld x lo len ≤ 0 ↔ x ≤ 0
        have := hV.lo; have := hV.hi
        rcases (show V = 0 ∨ V < 0 by omega) with rfl | neg
        · have : x = 0 := by have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) d; omega
          simp [this, fld]
        · have q := cast_pow lo
          have lt : 2 ^ (lo + 1) ≤ 2 ^ s.k := Nat.pow_le_pow_right (by decide) (by omega)
          have big : 2 ^ s.k - 2 ^ lo ≤ x := by have := Int.le_of_dvd (by omega) d; omega
          have b : x.testBit (lo + 0) = true := by
            have e := Nat.testBit_two_pow_sub_succ (x := 2 ^ s.k - (x + 1)) (n := s.k) (by omega) lo
            rw [show 2 ^ s.k - (2 ^ s.k - (x + 1) + 1) = x by omega, Nat.testBit_lt_two_pow (x := 2 ^ s.k - (x + 1)) (by omega)] at e
            simpa [show lo < s.k by omega] using e
          constructor
          · intro h; rw [fld_zero.1 h 0 h3] at b; cases b
          · intro h; rw [show x = 0 by omega] at b; simp at b
      · cases e
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at c1
        obtain ⟨rfl, h1⟩ := c1
        have : fld x 0 len = x := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hs.1 (Nat.pow_le_pow_right (by decide) h1))
        rw [this]; exact hz
    · cases e
  | two u l =>
    simp only [numWhen] at e
    cases c : up && Nat.blt 0 len && Nat.beq (Nat.succ (Nat.mod (Nat.shiftRight u lo) (Nat.pow 2 len))) (Nat.pow 2 len) <;>
      rw [c] at e <;> cases e
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at c
    obtain ⟨⟨rfl, h1⟩, h2⟩ := c
    refine hz.2.2.congr ?_
    show fld x lo len + 1 = 2 ^ len ↔ x = u
    have := hz.2.1
    rcases hz.1 with h | h
    · have : 1 < 2 ^ len := Nat.one_lt_two_pow (by omega)
      have : fld x lo len = 0 := by simp [h, fld]
      omega
    · rw [h]; exact ⟨fun _ => rfl, fun _ => h2⟩

theorem tern_nat (imm a b c : Nat) {i : Nat} (hi : i < 64) :
    (tern imm a b c).testBit i = imm.testBit (4 * (a.testBit i).toNat + 2 * (b.testBit i).toNat + (c.testBit i).toNat) := by
  have := tern_lsb imm (.ofNat 64 a) (.ofNat 64 b) (.ofNat 64 c) hi
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and] at this
  exact this

theorem cons_bit (y l n z i : Nat) : (fld y l n + 2 ^ n * z).testBit i = if i < n then y.testBit (l + i) else z.testBit (i - n) := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (fld_lt ..), fld_bit]
  split <;> simp [*]

/-- A statement on all bits of a field of a bitwise operation. -/
theorem tern_all {imm u v w lo len : Nat} (hl : lo + len ≤ 64) (r : Bool) {P : Bool → Bool → Bool → Prop}
    (h : ∀ x y z : Bool, imm.testBit (4 * x.toNat + 2 * y.toNat + z.toNat) = r ↔ P x y z) :
    (∀ i, i < len → (tern imm u v w).testBit (lo + i) = r) ↔
      ∀ i, i < len → P (u.testBit (lo + i)) (v.testBit (lo + i)) (w.testBit (lo + i)) :=
  forall_congr' fun i => forall_congr' fun hi => by rw [tern_nat _ _ _ _ (by omega), h]

theorem all_and {n : Nat} {P Q : Nat → Prop} : (∀ i, i < n → P i ∧ Q i) ↔ (∀ i, i < n → P i) ∧ ∀ i, i < n → Q i :=
  ⟨fun h => ⟨fun i c => (h i c).1, fun i c => (h i c).2⟩, fun h i c => ⟨h.1 i c, h.2 i c⟩⟩

theorem Ent.when_is : ∀ {e : Ent} {x : Nat}, e.Is σ x → ∀ {lo len : Nat} (t : Nat) (up : Bool), lo + len ≤ 64 →
    Iff' (anchor σ) (Little (fld x lo len) len t up) (e.when lo len t up)
  | .num id s j k d z, x, h, lo, len, t, up, hl => by
    simp only [Ent.when]
    split
    · rename_i cs e; exact numWhen_is h.2.1 h.2.2.2.2 e
    · exact leaf_is t up (Ent.slice_exact h hl) (fld_lt ..)
  | .inp .., _, h, _, _, t, up, hl | .cst _, _, h, _, _, t, up, hl | .nil, _, h, _, _, t, up, hl =>
    leaf_is t up (Ent.slice_exact h hl) (fld_lt ..)
  | .cons e l n r, x, h, lo, len, t, up, hl => by
    have other := leaf_is t up (Ent.slice_exact h hl) (fld_lt ..)
    obtain ⟨hn, y, z, hy, hz, rfl⟩ := h
    simp only [Ent.when, Nat.add_eq, Nat.sub_eq]
    cases c1 : Nat.ble n lo
    · have c1 : lo < n := by rw [← Bool.not_eq_true, Nat.ble_eq] at c1; omega
      cases c2 : Nat.ble (lo + len) n
      · have c2 : n < lo + len := by rw [← Bool.not_eq_true, Nat.ble_eq] at c2; omega
        have a := Ent.when_is hy (lo := l + lo) (len := n - lo) t up (by omega)
        have parts : ∀ b, (∀ i, i < len → (fld y l n + 2 ^ n * z).testBit (lo + i) = b) ↔
            (∀ i, i < n - lo → y.testBit (l + lo + i) = b) ∧ ∀ i, i < len - (n - lo) → z.testBit (0 + i) = b := fun b => by
          constructor
          · intro k
            refine ⟨fun i hi => ?_, fun i hi => ?_⟩
            · have := k i (by omega)
              rwa [cons_bit, ite_eq_left (by omega), ← Nat.add_assoc] at this
            · have := k (n - lo + i) (by omega)
              rwa [cons_bit, ite_eq_right (by omega), show lo + (n - lo + i) - n = 0 + i by omega] at this
          · intro k i hi
            rw [cons_bit]; split
            · rw [← Nat.add_assoc]; exact k.1 i (by omega)
            · rw [show lo + i - n = 0 + (lo + i - n) by omega]; exact k.2 _ (by omega)
        cases c3 : up || Nat.beq t 0
        · cases c4 : Nat.beq (r.slice 0 (len - (n - lo)) false).top 0
          · exact other
          · have b := (Ent.slice_is false hz (lo := 0) (len := len - (n - lo)) (by omega)).1.1
            rw [Nat.eq_of_beq_eq_true c4] at b
            have b := fld_zero.1 (show fld z 0 (len - (n - lo)) ≤ 0 from Nat.le_of_lt_succ b)
            have : fld (fld y l n + 2 ^ n * z) lo len = fld y (l + lo) (n - lo) := by
              refine Nat.eq_of_testBit_eq fun i => ?_
              rw [fld_bit, fld_bit, cons_bit]
              by_cases c : i < n - lo
              · rw [ite_eq_left (by omega), Nat.add_assoc]; simp [c, show i < len by omega]
              · rw [ite_eq_right (by omega)]
                by_cases d : i < len
                · have := b (lo + i - n) (by omega)
                  rw [Nat.zero_add] at this
                  simp [c, this]
                · simp [c, d]
            rw [(Bool.or_eq_false_iff.1 c3).1] at a ⊢
            rw [this]; exact a
        · have b := Ent.when_is hz (lo := 0) (len := len - (n - lo)) t up (by omega)
          refine (a.append b).congr ?_
          cases up
          · obtain rfl : t = 0 := Nat.eq_of_beq_eq_true c3
            simp only [Little, Bool.cond_false, fld_zero]; exact parts false
          · simp only [Little, Bool.cond_true, fld_ones]; exact parts true
      · have c2 := Nat.le_of_ble_eq_true c2
        rw [show fld (fld y l n + 2 ^ n * z) lo len = fld y (l + lo) len from
          fld_eq.2 fun i hi => by rw [cons_bit, ite_eq_left (by omega), Nat.add_assoc]]
        exact Ent.when_is hy t up (by omega)
    · have c1 := Nat.le_of_ble_eq_true c1
      rw [show fld (fld y l n + 2 ^ n * z) lo len = fld z (lo - n) len from
        fld_eq.2 fun i hi => by rw [cons_bit, ite_eq_right (by omega), show lo + i - n = lo - n + i by omega]]
      exact Ent.when_is hz t up (by omega)
  | .bit id imm a b c, x, h, lo, len, t, up, hl => by
    have other := leaf_is t up (Ent.slice_exact h hl) (fld_lt ..)
    obtain ⟨_, u, v, w, hu, hv, hw, rfl⟩ := h
    have A := fun t up => Ent.when_is hu (lo := lo) (len := len) t up hl
    have B := fun t up => Ent.when_is hv (lo := lo) (len := len) t up hl
    have C := fun t up => Ent.when_is hw (lo := lo) (len := len) t up hl
    have su := (Ent.slice_is false hu hl).1
    have sv := (Ent.slice_is false hv hl).1
    have pick : ∀ {k : Nat} {P : Prop} {l r : List Cond}, (imm = k → Iff' (anchor σ) P l) → Iff' (anchor σ) P r →
        Iff' (anchor σ) P (bif Nat.beq imm k then l else r) := fun {k _ _ _} h1 h2 => by
      cases e : Nat.beq imm k
      · exact h2
      · exact h1 (Nat.eq_of_beq_eq_true e)
    simp only [Ent.when]
    cases up
    · cases c0 : Nat.beq t 0
      · exact other
      · obtain rfl := Nat.eq_of_beq_eq_true c0
        have xor : fld (tern 0x3c u v w) lo len ≤ 0 ↔ fld u lo len = fld v lo len := by
          rw [fld_zero, fld_eq]; exact tern_all (P := fun x y _ => x = y) hl false (by decide)
        refine pick (fun e => ((A 0 false).append (B 0 false)).congr ?_) <|
          pick (fun e => ((A 0 false).append ((B 0 false).append (C 0 false))).congr ?_) <|
          pick (fun e => ((A 0 false).append (differ_is hv hw hl)).congr ?_) <| pick (fun e => ?_) other
        · subst e
          simp only [Little, Bool.cond_false, fld_zero, ← all_and]
          exact tern_all (P := fun x y _ => x = false ∧ y = false) hl false (by decide)
        · subst e
          simp only [Little, Bool.cond_false, fld_zero, ← all_and]
          exact tern_all (P := fun x y z => x = false ∧ y = false ∧ z = false) hl false (by decide)
        · subst e
          simp only [Little, Bool.cond_false, fld_zero, fld_eq, ← all_and]
          exact tern_all (P := fun x y z => x = false ∧ y = z) hl false (by decide)
        · subst e
          split
          · rename_i j ej
            obtain ⟨h1, h2, h3⟩ := flips_is su sv (fld_lt ..) ej
            refine (Ent.when_is hu (lo := lo) (len := j) 0 true (by omega)).congr (xor.trans ?_)
            have : fld u lo j = fld u lo len := by
              exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h1)).symm.trans (Nat.mod_eq_of_lt h2)
            show _ ↔ fld u lo j + 1 = 2 ^ j
            rw [this]; unfold fld; omega
          · cases z : (b.slice lo len false).isZero len
            · exact (differ_is hu hv hl).congr xor
            · refine (A 0 false).congr (xor.trans ?_)
              have := isZero_eq sv (fld_lt ..) z
              show _ ↔ fld u lo len ≤ 0
              unfold fld; omega
    · refine pick (fun e => ((A t true).append (B t true)).congr ?_) <|
        pick (fun e => ((A t true).append ((B t true).append (C t true))).congr ?_) <| pick (fun e => ?_) other
      · subst e
        simp only [Little, Bool.cond_true, fld_ones, ← all_and]
        exact tern_all (P := fun x y _ => x = true ∧ y = true) hl true (by decide)
      · subst e
        simp only [Little, Bool.cond_true, fld_ones, ← all_and]
        exact tern_all (P := fun x y z => x = true ∧ y = true ∧ z = true) hl true (by decide)
      · subst e
        split
        · rename_i j ej
          cases f : Nat.beq j len
          · exact other
          · obtain rfl := Nat.eq_of_beq_eq_true f
            have o := fld_ones.1 (flips_is su sv (fld_lt ..) ej).2.2
            refine (A 0 false).congr ?_
            simp only [Little, Bool.cond_true, Bool.cond_false, fld_ones, fld_zero]
            rw [tern_all (P := fun x y _ => x = !y) hl true (by decide)]
            exact forall_congr' fun i => forall_congr' fun hi => by rw [o i hi]; rfl
        · exact other

theorem Ent.when_word {e : Ent} {x : W} (h : e.Is σ x.toNat) (t : Nat) : Iff' (anchor σ) (x.toNat ≤ t) (e.when 0 64 t false) := by
  have := Ent.when_is h (lo := 0) (len := 64) t false (by decide)
  rwa [fld_word] at this

end PQ.Lanes
