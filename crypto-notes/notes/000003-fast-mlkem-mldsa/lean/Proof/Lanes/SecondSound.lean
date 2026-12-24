import Proof.Lanes.Packed
import Proof.Lanes.CutSound
/-! # Soundness of the second pass -/
namespace PQ.Lanes
open Isa

/-- The value of a name. -/
def nameVal (σ : Nat → W) (ν : Nat → Int) (n : Nat) : Int := if n % 2 = 1 then ν (n / 2) else anchor σ (n / 2)

variable {σ : Nat → W} {ν β : Nat → Int} {P : Par} {small : List (List Step)}

theorem named_key (k : Nat) : nameVal σ ν (nameK k) = anchor σ k := by
  have : nameK k = 2 * k := rfl
  rw [nameVal, this, ite_eq_right (by omega), Nat.mul_div_cancel_left _ (by decide)]

theorem named_var (v : Nat) : nameVal σ ν (nameV v) = ν v := by
  have : nameV v = 2 * v + 1 := rfl
  rw [nameVal, this, ite_eq_left (by omega), show (2 * v + 1) / 2 = v by omega]

theorem named_odd {n : Nat} (h : Nat.beq (Nat.land n 1) 1 = true) : nameVal σ ν n = ν (Nat.shiftRight n 1) := by
  have : n % 2 = 1 := by rw [← Nat.and_one_is_mod]; exact Nat.eq_of_beq_eq_true h
  rw [nameVal, ite_eq_left this]; rfl

/-! ## Exact forms -/

def Xf.Is (β : Nat → Int) (a : Xf) (V : Int) : Prop := V * 2 ^ a.s = a.c + a.ts.sum β

theorem Xf.const_is (c : Int) : (Xf.const c).Is β c := by simp [Xf.Is, Xf.const, Ts.sum]
theorem Xf.unit_is (n : Nat) : (Xf.unit n).Is β (β n) := by simp [Xf.Is, Xf.unit, Ts.sum]
theorem Xf.affine_is (c d : Int) (n : Nat) : (⟨0, c, .cons d n 0 0 .nil⟩ : Xf).Is β (c + d * β n) := by simp [Xf.Is, Ts.sum]

theorem Xf.Is.mulAdd {a b : Xf} {A B : Int} (m : Int) (ha : a.Is β A) (hb : b.Is β B) : (Xf.mulAdd m a b).Is β (m * A + B) := by
  unfold Xf.mulAdd Xf.Is at *
  cases e : Nat.beq a.s b.s
  · cases e' : Nat.ble a.s b.s
    · have : b.s ≤ a.s := Nat.le_of_not_le fun n => Bool.noConfusion ((Nat.ble_eq_true_of_le n).symm.trans e')
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le this
      simp only [Bool.cond_false, Ts.add_sum, Ts.scale_sum, p2_eq, Nat.sub_eq]
      rw [show a.s - b.s = d by omega]
      rw [hd, pow_add] at ha
      rw [hd, pow_add]
      linear_combination m * ha + 2 ^ d * hb
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_ble_eq_true e')
      simp only [Bool.cond_false, Bool.cond_true, Ts.add_sum, Ts.scale_sum, p2_eq, Nat.sub_eq]
      rw [show b.s - a.s = d by omega]
      rw [hd, pow_add] at hb
      rw [hd, pow_add]
      linear_combination hb + m * 2 ^ d * ha
  · rw [← Nat.eq_of_beq_eq_true e] at hb
    simp only [Bool.cond_true, Ts.add_sum, Ts.scale_sum]
    linear_combination m * ha + hb

theorem Xf.Is.over {a : Xf} {V : Int} {s : Nat} (h : a.Is β (V * 2 ^ s)) : (a.over s).Is β V := by
  have e : V * 2 ^ (a.s + s) = a.c + a.ts.sum β := by rw [← h, pow_add]; ring
  unfold Xf.over
  simp only [Nat.add_eq]
  cases z : Nat.beq (a.s + s) 0
  · cases n : ((a.ts.low (a.s + s)).isNil && even a.c (a.s + s))
    · exact e
    · simp only [Bool.and_eq_true] at n
      obtain ⟨d, hd⟩ := even_iff.1 n.2
      rw [Ts.high_low (a.s + s), Ts.eq_nil n.1, hd] at e
      have p : (2 : Int) ^ (a.s + s) ≠ 0 := by positivity
      simp only [Bool.cond_false, Bool.cond_true, Xf.Is, p2_eq, hd, Int.mul_ediv_cancel_left _ p]
      refine mul_left_cancel₀ p ?_
      simp only [Ts.sum] at e
      linear_combination e
  · have := Nat.eq_of_beq_eq_true z
    obtain rfl : s = 0 := by omega
    simpa using h

theorem Xf.Is.isZero {a : Xf} {V : Int} (h : a.Is β V) (z : a.isZero = true) : V = 0 := by
  simp only [Xf.isZero, Bool.and_eq_true] at z
  have : V * 2 ^ a.s = 0 := by rw [h, izero_iff.1 z.1, Ts.eq_nil z.2]; rfl
  exact (mul_eq_zero.1 this).resolve_right (by positivity)

theorem Xf.Is.same {a b : Xf} {A B : Int} (ha : a.Is β A) (hb : b.Is β B) (z : a.same b = true) : A = B := by
  have := (ha.mulAdd (-1) hb).isZero z
  omega

theorem Xf.Is.multiple {a : Xf} {V : Int} {j : Nat} (h : a.Is β V) (z : a.multiple j = true) : (2 : Int) ^ j ∣ V := by
  simp only [Xf.multiple, Bool.and_eq_true, Nat.add_eq] at z
  obtain ⟨d, hd⟩ := even_iff.1 z.1
  have e := h
  rw [Xf.Is, Ts.high_low (a.s + j), Ts.eq_nil z.2, hd, pow_add] at e
  refine ⟨d + (a.ts.high (a.s + j)).sum β, mul_left_cancel₀ (show (2 : Int) ^ a.s ≠ 0 by positivity) ?_⟩
  simp only [Ts.sum] at e
  linear_combination e

/-! ## Residues -/

def IsQ (P : Par) (ν : Nat → Int) (o : Option Qf) (V : Int) : Prop := ∀ a, o = some a → a.Is P ν V

theorem IsQ.none (V : Int) : IsQ P ν none V := fun _ h => nomatch h
theorem IsQ.some {a : Qf} {V : Int} (h : a.Is P ν V) : IsQ P ν (some a) V := fun _ e => Option.some.inj e ▸ h
theorem IsQ.congr {o V V'} (h : IsQ P ν o V) (e : (P.q : Int) ∣ V' - V) : IsQ P ν o V' := fun a ha => (h a ha).congr e

theorem IsQ.same {a b A B m} (ha : IsQ P ν a A) (hb : IsQ P ν b B) (z : sameQ P a m b = true) : (P.q : Int) ∣ A - m * B := by
  cases a <;> cases b <;> simp only [sameQ, Bool.false_eq_true] at z
  exact (ha _ rfl).same (hb _ rfl) z

theorem IsQ.add {a b A B} (m : Nat) (ha : IsQ P ν a A) (hb : IsQ P ν b B) : IsQ P ν (addQ P m a b) (m * A + B) := by
  unfold addQ
  cases z : Nat.beq m 0
  · cases a <;> cases b <;> first | exact IsQ.none _ | exact IsQ.some ((ha _ rfl).mulAdd m (hb _ rfl))
  · rw [Nat.eq_of_beq_eq_true z]; simpa using hb

theorem coef_dvd (hq : 0 < P.q) (d : Int) (i : Nat) : (P.q : Int) ∣ i * d - (Nat.mod (Nat.mul (res P d) i) P.q : Nat) := by
  have := Int.dvd_add (Dvd.dvd.mul_left (res_dvd hq d) i) (cast_mod (res P d * i) P.q)
  show (P.q : Int) ∣ i * d - (res P d * i % P.q : Nat)
  convert this using 1; rw [Nat.cast_mul]; ring

theorem step_dvd {q m c A B d : Int} (h : q ∣ d - m) : q ∣ c + (d * A + B) - (m * A + (c + B)) := by
  have := Dvd.dvd.mul_right h A
  convert this using 1; ring

theorem unitsQ_is (hq : 0 < P.q) (i c : Nat) : ∀ ts : Ts, IsQ P ν (unitsQ P i c ts) (c + i * ts.sum (nameVal σ ν))
  | .nil => by simpa [unitsQ, Ts.sum] using IsQ.some (Qf.const_is c)
  | .cons d n _ _ r => by
    have ih := unitsQ_is hq i c r
    unfold unitsQ
    cases o : Nat.beq (Nat.land n 1) 1
    · exact IsQ.none _
    · cases e : unitsQ P i c r with
      | none => exact IsQ.none _
      | some a =>
        refine IsQ.some (((Qf.unit_is _).mulAdd _ (ih a e)).congr ?_)
        rw [Ts.sum, named_odd o, mul_add, ← mul_assoc]
        exact step_dvd (coef_dvd hq d i)

theorem scaled_dvd (hq : 0 < P.q) {s : Nat} (h : invOk P s = true) {V c S : Int} (e : V * 2 ^ s = c + S) :
    (P.q : Int) ∣ V - ((Nat.mod (Nat.mul (res P c) (inv2 P s)) P.q : Nat) + inv2 P s * S) := by
  have := Int.dvd_add (inv_dvd h V) (coef_dvd hq c (inv2 P s))
  rw [e] at this
  convert this using 1; ring

theorem Xf.Is.toQ (hq : 0 < P.q) {a : Xf} {V : Int} (h : a.Is (nameVal σ ν) V) : IsQ P ν (a.toQ P) V := by
  unfold Xf.toQ
  cases o : invOk P a.s
  · exact IsQ.none _
  · exact (unitsQ_is hq _ _ _).congr (scaled_dvd hq o h)

/-! ## Conditions -/

def Zs.Holds (ν : Nat → Int) (z : Zs) : Prop := ∀ e ∈ z, ∀ v, e.2.2.testBit v = true → e.1 ≤ ν v ∧ ν v ≤ e.2.1

def IsZ (ν : Nat → Int) (o : Option Zs) (Q : Prop) : Prop := ∀ z, o = some z → (Q ↔ z.Holds ν)

theorem IsZ.none (Q : Prop) : IsZ ν none Q := fun _ h => nomatch h
theorem IsZ.some {z : Zs} {Q : Prop} (h : Q ↔ z.Holds ν) : IsZ ν (some z) Q := fun _ e => Option.some.inj e ▸ h
theorem IsZ.congr {o Q Q'} (h : IsZ ν o Q) (e : Q' ↔ Q) : IsZ ν o Q' := fun z hz => e.trans (h z hz)

theorem Zs.holds_nil : Zs.Holds ν [] := fun _ h => nomatch h

theorem Zs.holds_cons {e : Int × Int × Nat} {r : Zs} :
    Zs.Holds ν (e :: r) ↔ (∀ v, e.2.2.testBit v = true → e.1 ≤ ν v ∧ ν v ≤ e.2.1) ∧ Zs.Holds ν r := List.forall_mem_cons

theorem Zs.holds_insert (lo hi : Int) (m : Nat) : ∀ z : Zs, (Zs.insert lo hi m z).Holds ν ↔ Zs.Holds ν ((lo, hi, m) :: z)
  | [] => Iff.rfl
  | e :: r => by
    unfold Zs.insert
    cases c : (ieq lo e.1 && ieq hi e.2.1)
    · simp only [Bool.cond_false, Zs.holds_cons, Zs.holds_insert lo hi m r]; tauto
    · simp only [Bool.and_eq_true, ieq_iff] at c
      have : ∀ v, (Nat.lor m e.2.2).testBit v = (m.testBit v || e.2.2.testBit v) := Nat.testBit_or m e.2.2
      simp only [Bool.cond_true, Zs.holds_cons, this, Bool.or_eq_true, ← c.1, ← c.2, or_imp, forall_and]
      tauto

theorem Zs.holds_join : ∀ a b : Zs, (a.join b).Holds ν ↔ a.Holds ν ∧ b.Holds ν
  | [], b => by simp [Zs.join, Zs.holds_nil]
  | e :: r, b => by rw [Zs.join, Zs.holds_insert, Zs.holds_cons, Zs.holds_join r b, Zs.holds_cons, and_assoc]

theorem Zs.has_mem {lo hi m} : ∀ {z : Zs}, Zs.has lo hi m z = true → (lo, hi, m) ∈ z
  | e :: r, h => by
    simp only [Zs.has, Bool.or_eq_true, Bool.and_eq_true, ieq_iff, Nat.beq_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (Zs.has_mem h)

theorem Zs.sub_holds {b : Zs} (hb : b.Holds ν) : ∀ {a : Zs}, Zs.sub b a = true → a.Holds ν
  | [], _ => Zs.holds_nil
  | e :: r, h => by
    simp only [Zs.sub, Bool.and_eq_true] at h
    exact Zs.holds_cons.2 ⟨hb _ (Zs.has_mem h.1), Zs.sub_holds hb h.2⟩

theorem bit_iff (v : Nat) (Q : Nat → Prop) : (∀ u, (Nat.shiftLeft 1 v).testBit u = true → Q u) ↔ Q v := by
  have : Nat.shiftLeft 1 v = 2 ^ v := Nat.one_shiftLeft v
  simp only [this, Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨fun h => h v rfl, fun h u e => e ▸ h⟩

theorem Zs.holds_one (v : Nat) (lo hi : Int) : (Zs.one v lo hi).Holds ν ↔ lo ≤ ν v ∧ ν v ≤ hi := by
  rw [Zs.one, Zs.holds_cons, bit_iff v fun v => lo ≤ ν v ∧ ν v ≤ hi]
  exact and_iff_left Zs.holds_nil

theorem IsZ.join {a b Q R} (ha : IsZ ν a Q) (hb : IsZ ν b R) : IsZ ν (joinZ a b) (Q ∧ R) := by
  cases a <;> cases b <;> first | exact IsZ.none _ | exact IsZ.some (by rw [Zs.holds_join, ha _ rfl, hb _ rfl])

theorem IsZ.same {a b Q R} (ha : IsZ ν a Q) (hb : IsZ ν b R) (z : sameZ a b = true) : Q ↔ R := by
  cases a <;> cases b <;> simp only [sameZ, Bool.false_eq_true, Bool.and_eq_true] at z
  rw [ha _ rfl, hb _ rfl]
  exact ⟨fun h => Zs.sub_holds h z.1, fun h => Zs.sub_holds h z.2⟩

theorem rangesZ_holds : ∀ l, (rangesZ l).Holds ν ↔ ∀ v ∈ l, v.2.1 ≤ ν v.1 ∧ ν v.1 ≤ v.2.2
  | [] => by simp [rangesZ, Zs.holds_nil]
  | e :: r => by
    rw [rangesZ, Zs.holds_insert, Zs.holds_cons, rangesZ_holds r, List.forall_mem_cons,
      bit_iff e.1 fun v => e.2.1 ≤ ν v ∧ ν v ≤ e.2.2]

theorem solve_iff {c m a b x : Int} (hm : m ≠ 0) :
    ((solve c m a b).1 ≤ x ∧ x ≤ (solve c m a b).2) ↔ a ≤ c + m * x ∧ c + m * x ≤ b := by
  unfold solve
  cases n : ineg m
  · have p : 0 < m := by have := ineg_false.1 n; omega
    simp only [Bool.cond_false]
    rw [neg_le, Int.le_ediv_iff_mul_le p, Int.le_ediv_iff_mul_le p]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · have p : 0 < -m := by have := ineg_iff.1 n; omega
    simp only [Bool.cond_true]
    rw [neg_le, Int.le_ediv_iff_mul_le p, Int.le_ediv_iff_mul_le p]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ## The table -/

structure Mean.Is (P : Par) (σ : Nat → W) (ν : Nat → Int) (m : Mean) (V : Int) : Prop where
  x : m.x.Is (nameVal σ ν) V
  q : IsQ P ν m.q V
  rg : ∀ r, m.rg = some r → r.1 ≤ V ∧ V ≤ r.2
  z : IsZ ν m.z (V = 0)

def Item.Is (P : Par) (small : List (List Step)) (σ : Nat → W) (ν : Nat → Int) : Item → Prop
  | .none => True
  | .val n m => m.Is P σ ν (nameVal σ ν n)
  | .line v l => ν v = l.eval P.q small ν
  | .twist k j c k' => (2 : Int) ^ j ∣ anchor σ k - c * anchor σ k'
  | .low k j x => ∃ V, x.Is (nameVal σ ν) V ∧ (2 : Int) ^ j ∣ anchor σ k - V
  | .one k z => (anchor σ k = 0 ∨ anchor σ k = 1) ∧ (anchor σ k = 1 ↔ z.Holds ν)

def Tab.Is (P : Par) (small : List (List Step)) (σ : Nat → W) (ν : Nat → Int) : Tab → Prop
  | .nil => True
  | .node e l r => e.Is P small σ ν ∧ l.Is P small σ ν ∧ r.Is P small σ ν

theorem Path.item_is : ∀ {p : Path} {T : Tab}, T.Is P small σ ν → (p.item T).Is P small σ ν
  | .here, .node .., h => h.1
  | .left p, .node .., h => Path.item_is (p := p) h.2.1
  | .right p, .node .., h => Path.item_is (p := p) h.2.2
  | .here, .nil, _ | .left _, .nil, _ | .right _, .nil, _ => trivial

theorem Path.put_is {e : Item} (he : e.Is P small σ ν) : ∀ {p : Path} {T : Tab}, T.Is P small σ ν → (p.put e T).Is P small σ ν
  | .here, .node .., h => ⟨he, h.2⟩
  | .here, .nil, _ => ⟨he, trivial, trivial⟩
  | .left p, .node .., h => ⟨h.1, Path.put_is he (p := p) h.2.1, h.2.2⟩
  | .left p, .nil, _ => ⟨trivial, Path.put_is he (p := p) (T := .nil) trivial, trivial⟩
  | .right p, .node .., h => ⟨h.1, h.2.1, Path.put_is he (p := p) h.2.2⟩
  | .right p, .nil, _ => ⟨trivial, trivial, Path.put_is he (p := p) (T := .nil) trivial⟩

theorem Keep.thin_is : ∀ {k : Keep} {T : Tab}, T.Is P small σ ν → (k.thin T).Is P small σ ν
  | .node k a b, .node .., h => ⟨by cases k; exacts [trivial, h.1], thin_is h.2.1, thin_is h.2.2⟩
  | .nil, _, _ => by unfold Keep.thin; trivial
  | .node .., .nil, _ => trivial

theorem Item.mean_is {e : Item} {n d} (he : e.Is P small σ ν) (hd : Mean.Is P σ ν d (nameVal σ ν n)) :
    (e.mean n d).Is P σ ν (nameVal σ ν n) := by
  cases e <;> try exact hd
  rename_i n' m
  unfold Item.mean
  cases c : Nat.beq n n'
  · simpa [c] using hd
  · obtain rfl := Nat.eq_of_beq_eq_true c
    simpa [c, Item.Is] using he

theorem no_rg {V : Int} : ∀ r : Int × Int, none = some r → r.1 ≤ V ∧ V ≤ r.2 := fun _ h => nomatch h

theorem unitK (k : Nat) : (Xf.unit (nameK k)).Is (nameVal σ ν) (anchor σ k) := named_key (ν := ν) k ▸ Xf.unit_is _
theorem unitV (v : Nat) : (Xf.unit (nameV v)).Is (nameVal σ ν) (ν v) := named_var (σ := σ) (ν := ν) v ▸ Xf.unit_is _

theorem Mean.ofVar_is (v : Nat) : (Mean.ofVar v).Is P σ ν (ν v) := ⟨unitV v, IsQ.some (Qf.unit_is v), no_rg, IsZ.none _⟩

variable {T : Tab}

theorem Tab.key_is (h : T.Is P small σ ν) (p : Path) (k : Nat) : (T.key p k).Is P σ ν (anchor σ k) := by
  rw [← named_key (ν := ν)]
  exact Item.mean_is (Path.item_is h) ⟨Xf.unit_is _, IsQ.none _, no_rg, IsZ.none _⟩

theorem Tab.var_is (h : T.Is P small σ ν) (p : Path) (v : Nat) : (T.var p v).Is P σ ν (ν v) := by
  have := Item.mean_is (n := nameV v) (Path.item_is (p := p) h) (d := .ofVar v) (by rw [named_var]; exact Mean.ofVar_is v)
  rwa [named_var] at this

theorem tsX_is (h : T.Is P small σ ν) (c : Int) : ∀ ts ps, (tsX T c ts ps).Is (nameVal σ ν) (c + ts.sum (anchor σ))
  | .nil, _ => by simpa [tsX, Ts.sum] using Xf.const_is c
  | .cons d k _ _ r, p :: ps => by
    have := (Tab.key_is h p k).x.mulAdd d (tsX_is h c r ps)
    rw [Ts.sum, add_left_comm]; exact this
  | .cons d k _ _ r, [] => by
    have := (unitK k).mulAdd d (tsX_is h c r [])
    rw [Ts.sum, add_left_comm]; exact this

theorem tsQ_is (hq : 0 < P.q) (h : T.Is P small σ ν) (i c : Nat) : ∀ ts ps, IsQ P ν (tsQ P T i c ts ps) (c + i * ts.sum (anchor σ))
  | .nil, _ => by simpa [tsQ, Ts.sum] using IsQ.some (Qf.const_is c)
  | .cons .., [] => IsQ.none _
  | .cons d k _ _ r, p :: ps => by
    refine ((Tab.key_is h p k).q.add _ (tsQ_is hq h i c r ps)).congr ?_
    rw [Ts.sum, mul_add, ← mul_assoc]
    exact step_dvd (coef_dvd hq d i)

theorem valX_is (h : T.Is P small σ ν) {v : Val} {V : Int} (hv : v.At (anchor σ) V) (ps) : (valX T v ps).Is (nameVal σ ν) V :=
  Xf.Is.over (hv.eq ▸ tsX_is h v.c v.ts ps)

theorem valQ_is (hq : 0 < P.q) (h : T.Is P small σ ν) {v : Val} {V : Int} (hv : v.At (anchor σ) V) (ps) :
    IsQ P ν (valQ P T v ps) V := by
  unfold valQ
  cases z : Nat.beq v.s 0
  · cases o : invOk P v.s
    · exact IsQ.none _
    · exact (tsQ_is hq h _ _ _ _).congr (scaled_dvd hq o hv.eq)
  · refine (tsQ_is hq h 1 _ _ _).congr ?_
    have e := hv.eq
    rw [Nat.eq_of_beq_eq_true z] at e
    convert res_dvd hq v.c using 1
    push_cast; linarith

theorem termsX_is (h : T.Is P small σ ν) (c : Int) : ∀ l ps, (termsX T c l ps).Is (nameVal σ ν) (c + sumTerms ν l)
  | [], _ => by simpa [termsX, sumTerms] using Xf.const_is c
  | t :: r, p :: ps => by
    have := (Tab.var_is h p t.2).x.mulAdd t.1 (termsX_is h c r ps)
    rw [sumTerms, add_left_comm]; exact this
  | t :: r, [] => by
    have := (unitV t.2).mulAdd t.1 (termsX_is h c r [])
    rw [sumTerms, add_left_comm]; exact this

theorem termsQ_is (hq : 0 < P.q) (h : T.Is P small σ ν) (c : Nat) : ∀ l ps, IsQ P ν (termsQ P T c l ps) (c + sumTerms ν l)
  | [], _ => by simpa [termsQ, sumTerms] using IsQ.some (Qf.const_is c)
  | t :: r, p :: ps => ((Tab.var_is h p t.2).q.add _ (termsQ_is hq h c r ps)).congr (step_dvd (res_dvd hq t.1))
  | t :: r, [] => ((IsQ.some (Qf.unit_is t.2)).add _ (termsQ_is hq h c r [])).congr (step_dvd (res_dvd hq t.1))

theorem linX_is (h : T.Is P small σ ν) (a : Lin) (ps) : (linX T a ps).Is (nameVal σ ν) (a.eval ν) := termsX_is h _ _ _

theorem linQ_is (hq : 0 < P.q) (h : T.Is P small σ ν) (a : Lin) (ps) : IsQ P ν (linQ P T a ps) (a.eval ν) :=
  (termsQ_is hq h _ _ _).congr (by convert res_dvd hq a.c using 1; rw [Lin.eval]; ring)

theorem eval_one (v : Nat) : Lin.eval ⟨0, [(1, v)]⟩ ν = ν v := by simp [Lin.eval, sumTerms]

theorem Mean.Is.zeros {m : Mean} {V : Int} (h : m.Is P σ ν V) : IsZ ν m.zeros (V = 0) := by
  have p : (2 : Int) ^ m.x.s ≠ 0 := by positivity
  have e := h.x
  unfold Mean.zeros
  split
  · rename_i z hz; exact hz ▸ h.z
  · cases c : izero m.x.c
    · exact IsZ.none _
    · rw [Xf.Is, izero_iff.1 c] at e
      simp only [Bool.cond_true]
      split
      · rename_i t
        rw [t] at e
        exact IsZ.some ⟨fun _ => Zs.holds_nil, fun _ => (mul_eq_zero.1 e).resolve_right p⟩
      · rename_i d n _ _ r t
        cases o : (r.isNil && !izero d && Nat.beq (Nat.land n 1) 1)
        · exact IsZ.none _
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at o
          have d0 : d ≠ 0 := fun z => by simp [izero_iff.2 z] at o
          rw [t, Ts.eq_nil o.1.1, Ts.sum, Ts.sum, named_odd o.2, zero_add, add_zero] at e
          refine IsZ.some ?_
          rw [Zs.holds_one, ← le_antisymm_iff]
          constructor
          · rintro rfl
            exact ((mul_eq_zero.1 (by linarith)).resolve_left d0).symm
          · intro z
            rw [← z, mul_zero] at e
            exact (mul_eq_zero.1 e).resolve_right p

theorem varsZ_is (h : T.Is P small σ ν) : ∀ l ps, IsZ ν (varsZ T l ps) (∀ v ∈ l, ν v = 0)
  | [], _ => by simpa [varsZ] using IsZ.some (ν := ν) (Q := True) ⟨fun _ => Zs.holds_nil, fun _ => trivial⟩
  | v :: r, p :: ps => ((Tab.var_is h p v).zeros.join (varsZ_is h r ps)).congr List.forall_mem_cons
  | v :: r, [] => ((IsZ.some (Q := ν v = 0) (by rw [Zs.holds_one]; omega)).join (varsZ_is h r [])).congr List.forall_mem_cons

theorem scale_iff {a V b p : Int} (hp : 0 < p) : (a * p ≤ V * p ∧ V * p ≤ b * p) ↔ a ≤ V ∧ V ≤ b := by
  rw [Int.mul_le_mul_right hp, Int.mul_le_mul_right hp]

theorem condZ_is (h : T.Is P small σ ν) {c : Cond} {V : Int} (hc : c.v.At (anchor σ) V) (w : Why) :
    IsZ ν (condZ T c w) (c.lo ≤ V ∧ V ≤ c.hi) := by
  have hd := Tab.var_is h w.pv w.v
  have hr := hd.x.mulAdd (-w.m) (valX_is h hc w.ps)
  unfold condZ
  simp only
  generalize Xf.mulAdd (-w.m) (T.var w.pv w.v).x (valX T c.v w.ps) = r at *
  have p := p2_pos r.s
  cases n : r.ts.isNil
  · exact IsZ.none _
  rw [Xf.Is, Ts.eq_nil n, Ts.sum, ← p2_eq] at hr
  have e : r.c + w.m * p2 r.s * ν w.v = V * p2 r.s := by linarith
  cases z : izero w.m
  · have m0 : w.m * p2 r.s ≠ 0 := mul_ne_zero (fun x => by simp [izero_iff.2 x] at z) p.ne'
    have said := solve_iff (c := r.c) (a := c.lo * p2 r.s) (b := c.hi * p2 r.s) (x := ν w.v) m0
    have known := solve_iff (c := r.c) (a := c.v.lo * p2 r.s) (b := c.v.hi * p2 r.s) (x := ν w.v) m0
    rw [e, scale_iff p] at said known
    have known := known.2 ⟨hc.lo, hc.hi⟩
    simp only [Bool.cond_true, Bool.cond_false]
    generalize solve r.c (w.m * p2 r.s) (c.lo * p2 r.s) (c.hi * p2 r.s) = s1 at *
    generalize solve r.c (w.m * p2 r.s) (c.v.lo * p2 r.s) (c.v.hi * p2 r.s) = s2 at *
    cases t : (ieq (imax s1.1 s2.1) (imax w.lo s2.1) && ieq (imin s1.2 s2.2) (imin w.hi s2.2))
    · exact IsZ.none _
    simp only [Bool.and_eq_true, ieq_iff, imax_eq, imin_eq] at t
    have key : (c.lo ≤ V ∧ V ≤ c.hi) ↔ w.lo ≤ ν w.v ∧ ν w.v ≤ w.hi := by rw [← said]; omega
    cases w.deep
    · exact IsZ.some (by rw [Zs.holds_one, key])
    · cases u : (izero w.lo && izero w.hi)
      · exact IsZ.none _
      · simp only [Bool.and_eq_true, izero_iff] at u
        exact hd.zeros.congr (by rw [key]; omega)
  · rw [izero_iff.1 z, zero_mul, zero_mul, add_zero] at e
    simp only [Bool.cond_true]
    cases t : (ile (c.lo * p2 r.s) r.c && ile r.c (c.hi * p2 r.s))
    · exact IsZ.none _
    · simp only [Bool.and_eq_true, ile_iff, e] at t
      exact IsZ.some ⟨fun _ => Zs.holds_nil, fun _ => (scale_iff p).1 t⟩

theorem condsZ_is (h : T.Is P small σ ν) : ∀ {cs : List Cond} (ws), (∀ c ∈ cs, c.v.At (anchor σ) (c.v.val (anchor σ))) →
    IsZ ν (condsZ T cs ws) (∀ c ∈ cs, c.lo ≤ c.v.val (anchor σ) ∧ c.v.val (anchor σ) ≤ c.hi)
  | [], _, _ => by simpa [condsZ] using IsZ.some (ν := ν) (Q := True) ⟨fun _ => Zs.holds_nil, fun _ => trivial⟩
  | _ :: _, [], _ => IsZ.none _
  | c :: r, w :: ws, a => ((condZ_is h (a c (by simp)) w).join (condsZ_is h ws fun c hc => a c (by simp [hc]))).congr List.forall_mem_cons

/-! ## Small functions -/

theorem sum_agree {a b : Nat → Int} : ∀ l, (∀ j, a j = b j ∨ without j l = true) → sumTerms a l = sumTerms b l
  | [], _ => rfl
  | t :: r, h => by
    have h1 : a t.2 = b t.2 := (h t.2).resolve_right (by simp [without])
    rw [sumTerms, sumTerms, h1, sum_agree r fun j => (h j).imp_right fun x => by simp only [without, Bool.and_eq_true] at x; exact x.2]

theorem sum_cong {q : Int} {a b : Nat → Int} (h : ∀ j, q ∣ a j - b j) : ∀ l, q ∣ sumTerms a l - sumTerms b l
  | [] => by simp [sumTerms]
  | t :: r => by
    have := Int.dvd_add (Dvd.dvd.mul_left (h t.2) t.1) (sum_cong h r)
    convert this using 1; rw [sumTerms, sumTerms]; ring

theorem Step.eval_agree {q : Nat} {a b : Nat → Int} (s : Step)
    (h : ∀ j, a j = b j ∨ (s.blind q j = true ∧ (q : Int) ∣ a j - b j)) : s.eval a = s.eval b := by
  have lin : ∀ l : Lin, (∀ j, s.blind q j = true → without j l.terms = true) → l.eval a = l.eval b := fun l hl => by
    rw [Lin.eval, Lin.eval, sum_agree _ fun j => (h j).imp_right fun x => hl j x.1]
  cases s with
  | mod x d =>
    by_cases c : d = q
    · subst c
      have : (d : Int) ∣ x.eval a - x.eval b := by
        have := sum_cong (q := d) (a := a) (b := b) (fun j => (h j).elim (fun e => by simp [e]) (·.2)) x.terms
        convert this using 1; rw [Lin.eval, Lin.eval]; ring
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd this)
    · simp only [Step.eval, lin x fun j hj => by simpa [Step.blind, c] using hj]
  | lin x | div x _ | pick x _ => simp only [Step.eval, lin x fun j hj => hj]
  | lt x y | mul x y | shr x y =>
    simp only [Step.blind, Bool.and_eq_true] at lin
    simp only [Step.eval, lin x fun j hj => hj.1, lin y fun j hj => hj.2]
  | ite x y z | bit _ _ x y z =>
    simp only [Step.blind, Bool.and_eq_true] at lin
    simp only [Step.eval, lin x fun j hj => hj.1.1, lin y fun j hj => hj.1.2, lin z fun j hj => hj.2]

/-- Lists of values that are equal, or congruent modulo q where the program is periodic in that argument. -/
def Near (q : Nat) (g : List Step) (a b : List Int) : Prop :=
  a.length = b.length ∧ ∀ j, a.getD j 0 = b.getD j 0 ∨ (periodic q j g = true ∧ (q : Int) ∣ a.getD j 0 - b.getD j 0)

theorem getD_snoc (a : List Int) (x : Int) (j : Nat) :
    (a ++ [x]).getD j 0 = if j = a.length then x else a.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rcases Nat.lt_trichotomy j a.length with h | h | h
  · rw [List.getElem?_append_left h, ite_eq_right (by omega)]
  · simp [h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega), ite_eq_right (by omega)]

theorem near_eval {q : Nat} : ∀ {g : List Step} {a b : List Int}, Near q g a b → Small.eval g a = Small.eval g b
  | [], a, b, h => by
    have : a = b := List.ext_getElem h.1 fun j h1 h2 => by
      simpa [periodic, List.getD_eq_getElem?_getD, h1, h2] using h.2 j
    rw [this]
  | [s], a, b, h => by
    have := s.eval_agree (q := q) h.2
    simp [Small.eval, runSteps] at this ⊢
    exact this
  | s :: t :: r, a, b, h => by
    have e := s.eval_agree (q := q) fun j => (h.2 j).imp_right fun x => by
      simp only [periodic, Bool.and_eq_true] at x; exact ⟨x.1.1, x.2⟩
    refine near_eval (q := q) (g := t :: r) (a := a ++ [_]) (b := b ++ [_]) ⟨by simp [h.1], fun j => ?_⟩
    rw [getD_snoc, getD_snoc, h.1]
    split
    · exact Or.inl e
    · exact (h.2 j).imp_right fun x => by simp only [periodic, Bool.and_eq_true] at x; exact ⟨x.1.2, x.2⟩

theorem argOk_near (hq : 0 < P.q) (h : T.Is P small σ ν) {g k v a i V} (hv : Val.At (anchor σ) k.1 V) (e : argOk P T g k v a i = true) :
    (if k.2 = 0 then V else V % k.2) = ν v ∨ (periodic P.q i g = true ∧ (P.q : Int) ∣ (if k.2 = 0 then V else V % k.2) - ν v) := by
  unfold argOk at e
  cases r : a.residue <;> simp only [r, Bool.cond_true, Bool.cond_false] at e
  · left
    cases z : Nat.beq k.2 0 <;> simp only [z, Bool.cond_true, Bool.cond_false, Bool.and_eq_true, Nat.beq_eq] at e
    · have i := Path.item_is (p := a.pl) h
      have e2 := e.2
      unfold isRed at e2
      split at e2
      · rename_i v' t hp
        simp only [Bool.and_eq_true, Nat.beq_eq] at e2
        rw [hp] at i
        have d := (valQ_is hq h hv _).same (Tab.var_is h _ t).q e2.2
        rw [ite_eq_right (by omega), e.1, e2.1, show ν v' = ν t % P.q from i]
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by simpa using d))
      · cases e2
    · rw [ite_eq_left (Nat.eq_of_beq_eq_true z)]
      exact (valX_is h hv _).same (Tab.var_is h _ v).x e
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at e
    have d : (P.q : Int) ∣ V - ν v := by simpa using (valQ_is hq h hv _).same (Tab.var_is h _ v).q e.2
    refine Or.inr ⟨e.1.2, ?_⟩
    split
    · exact d
    · rw [e.1.1.resolve_left ‹_›]
      convert Int.dvd_sub d (Int.dvd_self_sub_emod (x := V) (m := P.q)) using 1; ring

theorem argsOk_near (hq : 0 < P.q) (h : T.Is P small σ ν) (g : List Step) : ∀ {ks xs vs as i}, Args (anchor σ) ks xs →
    argsOk P T g ks vs as i = true → xs.length = vs.length ∧ ∀ j, xs.getD j 0 = (vs.map ν).getD j 0 ∨
      (periodic P.q (i + j) g = true ∧ (P.q : Int) ∣ xs.getD j 0 - (vs.map ν).getD j 0)
  | [], [], [], _, _, _, _ => ⟨rfl, fun _ => Or.inl rfl⟩
  | [], _ :: _, [], _, _, r, _ | _ :: _, [], _ :: _, _ :: _, _, r, _ => r.elim
  | k :: ks, _ :: _, v :: vs, a :: as, i, ⟨⟨V, hv, hx⟩, r⟩, e => by
    simp only [argsOk, Bool.and_eq_true] at e
    have ih := argsOk_near hq h g r e.2
    refine ⟨by simp [ih.1], fun j => ?_⟩
    cases j with
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih.2 j
    | zero => subst hx; exact argOk_near hq h hv e.1
  | [], _, _ :: _, _, _, _, e | _ :: _, _, [], _, _, _, e | _ :: _, _, _ :: _, [], _, _, e => by simp [argsOk] at e

/-! ## Results -/

theorem Field.anchor_eq {f : Field} (h : f.fits = true) (n : Nat) : anchor σ (f.key n) = bits (σ n).toNat f.lo f.len f.signed :=
  anchor_key σ n _ (Nat.le_of_ble_eq_true h)

theorem of_outs (outs : List Atom) (f : Field) :
    f.of (outs.map (·.eval σ)) = bits ((outs.getD f.word (.c 0)).eval σ).toNat f.lo f.len f.signed := by
  simp only [Field.of, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases outs[f.word]? <;> rfl

theorem outMean_is (hq : 0 < P.q) (h : T.Is P small σ ν) {outs f p m} (e : outMean P T outs f p = some m) :
    m.Is P σ ν (f.of (outs.map (·.eval σ))) := by
  rw [of_outs]
  unfold outMean at e
  split at e
  · rename_i w hw
    cases e
    rw [hw]
    exact ⟨Xf.const_is _, IsQ.some ((Qf.const_is _).congr (res_dvd hq _)), fun r e => by cases e; exact ⟨le_refl _, le_refl _⟩, IsZ.none _⟩
  · rename_i i hi
    cases c : f.fits <;> simp only [c, Bool.cond_false, Bool.cond_true, Option.some.injEq, reduceCtorEq] at e
    rw [hi, ← e, Atom.eval, ← Field.anchor_eq c]
    exact Tab.key_is h _ _

theorem onOut_true {o f} (e : onOut o f = true) : ∃ m, o = some m ∧ f m = true := by
  cases o
  · cases e
  · exact ⟨_, rfl, e⟩

theorem isKey_eq {outs f k} (e : isKey outs f k = true) : f.of (outs.map (·.eval σ)) = anchor σ k := by
  rw [of_outs]
  unfold isKey at e
  split at e
  · rename_i i hi
    simp only [Bool.and_eq_true, Nat.beq_eq] at e
    rw [hi, ← e.2, Field.anchor_eq e.1]; rfl
  · cases e

theorem fieldsX_is (hq : 0 < P.q) (h : T.Is P small σ ν) {outs a A} (ha : a.Is (nameVal σ ν) A) : ∀ {fs ps d},
    fieldsX P T outs a fs ps = some d → d.Is (nameVal σ ν) (sumFields (outs.map (·.eval σ)) fs + A)
  | [], _, _, e => by cases e; simpa [sumFields] using ha
  | _ :: _, [], _, e => nomatch e
  | t :: r, p :: ps, d, e => by
    unfold fieldsX at e
    split at e
    · rename_i m b e1 e2
      cases e
      rw [sumFields, add_assoc]
      exact (outMean_is hq h e1).x.mulAdd _ (fieldsX_is hq h ha e2)
    · cases e

theorem inside_le {r lo hi V} (h : ∀ x, r = some x → x.1 ≤ V ∧ V ≤ x.2) (e : inRange r lo hi = true) : lo ≤ V ∧ V ≤ hi := by
  cases r
  · cases e
  · simp only [inRange, Bool.and_eq_true, ile_iff] at e
    have := h _ rfl
    omega

theorem postOk_holds (hq : 0 < P.q) (h : T.Is P small σ ν) {outs p ps vs f} (e : postOk P T outs p ps vs f = true) :
    f.Holds P.q ν (outs.map (·.eval σ)) := by
  have wr : ∀ {f j a}, (onOut (outMean P T outs f p) fun m => (Xf.mulAdd (-1) (linX T a vs) m.x).multiple j) = true →
      (2 : Int) ^ j ∣ f.of (outs.map (·.eval σ)) - a.eval ν := fun e => by
    obtain ⟨m, e1, e2⟩ := onOut_true e
    convert ((linX_is h _ vs).mulAdd (-1) (outMean_is hq h e1).x).multiple e2 using 1; ring
  cases f with
  | range f lo hi => obtain ⟨m, e1, e2⟩ := onOut_true e; exact inside_le (outMean_is hq h e1).rg e2
  | is f v => obtain ⟨m, e1, e2⟩ := onOut_true e; exact ((outMean_is hq h e1).x.same (linX_is h _ _) e2).trans (eval_one v)
  | cong f a => obtain ⟨m, e1, e2⟩ := onOut_true e; simpa [Fact.Holds] using (outMean_is hq h e1).q.same (linQ_is hq h _ _) e2
  | zero f l => obtain ⟨m, e1, e2⟩ := onOut_true e; exact (outMean_is hq h e1).zeros.same (varsZ_is h _ _) e2
  | within f l =>
    obtain ⟨m, e1, e2⟩ := onOut_true e
    exact (outMean_is hq h e1).zeros.same (IsZ.some (rangesZ_holds l).symm) e2
  | same fs a =>
    simp only [postOk] at e
    split at e
    · rename_i d hd
      have := (fieldsX_is hq h ((linX_is h a vs).mulAdd (-1) (Xf.const_is 0)) hd).isZero e
      show _ = _
      omega
    · cases e
  | twist f j c g =>
    have i := Path.item_is (p := p) h
    simp only [postOk] at e
    split at e
    · rename_i k j' c' k' hp
      simp only [Bool.and_eq_true, Nat.beq_eq, ieq_iff] at e
      obtain ⟨⟨⟨rfl, rfl⟩, e1⟩, e2⟩ := e
      rw [hp] at i
      show _ ∣ _
      rw [isKey_eq e1, isKey_eq e2]; exact i
    · cases e
  | wraps f j a =>
    have i := Path.item_is (p := p) h
    simp only [postOk] at e
    split at e
    · rename_i k j' x hp
      simp only [Bool.and_eq_true, Nat.ble_eq] at e
      rw [hp] at i
      obtain ⟨V, i1, i2⟩ := i
      have := Int.dvd_add (((linX_is h a vs).mulAdd (-1) i1).multiple e.2) (Int.dvd_trans (pow_dvd_pow 2 e.1.1) i2)
      show _ ∣ _
      rw [isKey_eq e.1.2]
      convert this using 1; ring
    · exact wr e

/-! ## Commands -/

theorem val_key {k : Nat} {m : Mean} (h : m.Is P σ ν (anchor σ k)) : (Item.val (nameK k) m).Is P small σ ν := by
  rw [Item.Is, named_key]; exact h

theorem cond_is {c : Bool} {e : Item} (h : c = true → e.Is P small σ ν) : (bif c then e else Item.none).Is P small σ ν := by
  cases c
  · trivial
  · exact h rfl

theorem defined_is (hq : 0 < P.q) (h : T.Is P small σ ν) {v l} (e : ν v = Line.eval P.q small ν l) (ps x q) :
    (defined P T v ps x q l).Is P σ ν (ν v) := by
  cases l with
  | lin a _ _ =>
    refine ⟨?_, ?_, no_rg, IsZ.none _⟩
    · cases x; exacts [unitV v, e ▸ linX_is h a ps]
    · cases q; exacts [IsQ.none _, e ▸ linQ_is hq h a ps]
  | red a =>
    refine ⟨unitV v, (linQ_is hq h _ ps).congr ?_, no_rg, IsZ.none _⟩
    rw [e, eval_one, Line.eval, ← Int.dvd_neg, neg_sub]; exact Int.dvd_self_sub_emod
  | any l =>
    refine ⟨unitV v, IsQ.none _, no_rg, (varsZ_is h l ps).congr ?_⟩
    rw [e, Line.eval]
    split <;> simp_all
  | mul | fn => exact Mean.ofVar_is v

theorem in_field {x : List W} {nIn : Nat} (hx : ∀ i, i < nIn → σ i = x.getD i 0) {f : Field}
    (c : (f.fits && Nat.blt f.word nIn) = true) : anchor σ (f.key f.word) = f.of x := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at c
  rw [Field.anchor_eq c.1, hx _ c.2]; rfl

theorem given_is {X : Ctx} {x : List W} (hq : 0 < X.P.q) (h : T.Is X.P small σ ν) (hx : ∀ i, i < X.nIn → σ i = x.getD i 0)
    {f : Fact} (hf : f.Holds X.P.q ν x) (ps) : (given X T ps f).Is X.P small σ ν := by
  cases f <;> try trivial
  · refine cond_is fun c => val_key ?_
    rw [in_field hx c, show Field.of _ x = _ from hf, ← eval_one (ν := ν)]
    exact ⟨linX_is h _ _, linQ_is hq h _ _, no_rg, IsZ.none _⟩
  · refine cond_is fun c => val_key ⟨unitK _, (linQ_is hq h _ _).congr ?_, no_rg, IsZ.none _⟩
    rw [in_field hx c]; exact hf

theorem times_is (m v : Nat) : (Qf.mulAdd P m (.unit v) (.const 0)).Is P ν (m * ν v) := by
  simpa using (Qf.unit_is v).mulAdd m (Qf.const_is (P := P) (ν := ν) 0)

theorem product_is (h : T.Is P small σ ν) {k qa qb A B e} (ha : IsQ P ν qa A) (hb : IsQ P ν qb B) (hk : anchor σ k = A * B)
    (he : e.Is P small σ ν) (pa pb ma mb) : (productItem P T k qa qb pa pb ma mb e).Is P small σ ν := by
  unfold productItem
  split
  · rename_i v a b
    refine cond_is fun c => val_key ⟨unitK k, IsQ.some ((times_is _ v).congr ?_), no_rg, IsZ.none _⟩
    simp only [Bool.and_eq_true] at c
    have h1 := ha.same (Tab.var_is h pa a).q c.1
    have h2 := hb.same (Tab.var_is h pb b).q c.2
    have h3 := cast_mod (ma * mb) P.q
    have := Int.dvd_add (Int.dvd_add (Dvd.dvd.mul_right h1 B) (Dvd.dvd.mul_left h2 (ma * ν a))) (Dvd.dvd.mul_right h3 (ν a * ν b))
    rw [hk, show ν v = ν a * ν b from he]
    show (P.q : Int) ∣ A * B - (ma * mb % P.q : Nat) * (ν a * ν b)
    convert this using 1; rw [Nat.cast_mul]; ring
  · trivial

theorem modulo_is {a : Mean} {k m j : Nat} {x q V} (ha : a.Is P σ ν (anchor σ k)) (hx : Xf.Is (nameVal σ ν) x V) (hq : IsQ P ν q V)
    (e : (m : Int) ∣ anchor σ k - V) : (modulo P a k m j x q).Is P small σ ν := by
  unfold modulo
  cases z : Nat.beq m 0
  · cases y : Nat.beq (Nat.mod m P.q) 0
    · refine cond_is fun c => ⟨V, hx, ?_⟩
      rw [Nat.eq_of_beq_eq_true c] at e
      exact_mod_cast e
    · exact val_key ⟨ha.x, hq.congr (Int.dvd_trans (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true y))) e), ha.rg, ha.z⟩
  · rw [Nat.eq_of_beq_eq_true z] at e
    have : anchor σ k = V := by have := Int.zero_dvd.1 e; omega
    exact val_key ⟨this ▸ hx, this ▸ hq, ha.rg, ha.z⟩

theorem affineV (c d : Int) (v : Nat) : (⟨0, c, .cons d (nameV v) 0 0 .nil⟩ : Xf).Is (nameVal σ ν) (c + d * ν v) :=
  named_var (σ := σ) (ν := ν) v ▸ Xf.affine_is c d _

theorem applied_is {X : Ctx} (hq : 0 < X.P.q) (h : T.Is X.P X.small σ ν) {a : Mean} {k m j : Nat} {c d g ks xs e}
    (ha : a.Is X.P σ ν (anchor σ k)) (hx : Args (anchor σ) ks xs) (hk : (m : Int) ∣ anchor σ k - (c + d * Small.eval (X.small.getD g []) xs))
    (he : e.Is X.P X.small σ ν) (args pv) : (appliedItem X T a k m j c d g ks args pv e).Is X.P X.small σ ν := by
  unfold appliedItem
  split
  · rename_i v g' vs
    refine cond_is fun t => ?_
    simp only [Bool.and_eq_true, Nat.beq_eq] at t
    have n := argsOk_near hq h _ hx t.2
    rw [near_eval (q := X.P.q) (b := vs.map ν) ⟨by simp [n.1], by simpa using n.2⟩, t.1, ← show ν v = Small.eval (X.small.getD g' []) (vs.map ν) from he] at hk
    have x := (Tab.var_is h pv v).x.mulAdd d (Xf.const_is c)
    exact modulo_is ha x (x.toQ hq) (by rwa [add_comm])
  · trivial

theorem namedQ_is {a d : Mean} {k v} (ha : a.Is P σ ν (anchor σ k)) (hd : d.Is P σ ν (ν v)) (m) :
    (namedQ P a k d v m).Is P small σ ν :=
  cond_is fun c => val_key ⟨ha.x, IsQ.some ((times_is m v).congr (ha.q.same hd.q c)), ha.rg, ha.z⟩

theorem namedX_is (hq : 0 < P.q) {a d : Mean} {k v} (ha : a.Is P σ ν (anchor σ k)) (hd : d.Is P σ ν (ν v)) (m) :
    (namedX P a k d v m).Is P small σ ν := by
  have x : ((Xf.mulAdd m (.unit (nameV v)) (Xf.mulAdd (-m) d.x a.x)).over 0).Is (nameVal σ ν) (anchor σ k) :=
    Xf.Is.over (by convert (unitV v).mulAdd m (hd.x.mulAdd (-m) ha.x) using 1; ring)
  exact cond_is fun _ => val_key ⟨x, x.toQ hq, ha.rg, ha.z⟩

theorem namedRed_is (h : T.Is P small σ ν) {a : Mean} {k e} (ha : a.Is P σ ν (anchor σ k)) (he : e.Is P small σ ν) (pv) :
    (namedRed P T a k pv e).Is P small σ ν := by
  unfold namedRed
  split
  · rename_i v t
    refine cond_is fun c => val_key ⟨?_, ha.q, ha.rg, IsZ.none _⟩
    simp only [Bool.and_eq_true] at c
    have r := inside_le ha.rg c.1
    have d := ha.q.same (Tab.var_is h pv t).q c.2
    have : anchor σ k = ν v := by
      rw [show ν v = ν t % P.q from he, ← Int.emod_eq_of_lt r.1 (show anchor σ k < (P.q : Int) by have := r.2; simp at this; omega)]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by simpa using d))
    exact this ▸ unitV v
  · trivial

theorem any_cases {v : Nat} {l : List Nat} (he : ν v = Line.eval P.q small ν (.any l)) :
    (ν v = 0 ∨ ν v = 1) ∧ (ν v = 0 ↔ ∀ u ∈ l, ν u = 0) := by
  rw [he, Line.eval]
  split <;> simp_all

theorem namedAny_is (hq : 0 < P.q) (h : T.Is P small σ ν) {a : Mean} {k e} (ha : a.Is P σ ν (anchor σ k))
    (he : e.Is P small σ ν) (ps) : (namedAny P T a k ps e).Is P small σ ν := by
  unfold namedAny
  split
  · rename_i v l
    refine cond_is fun c => ?_
    have z := ha.z.same (varsZ_is h l ps) c
    have u := any_cases he
    rw [← u.2] at z
    cases i : inRange a.rg 0 1
    · refine cond_is fun i => ?_
      have r := inside_le ha.rg i
      have x := affineV (σ := σ) (ν := ν) 0 (-1) v
      rw [show 0 + -1 * ν v = anchor σ k by omega] at x
      exact val_key ⟨x, x.toQ hq, ha.rg, ha.z⟩
    · have r := inside_le ha.rg i
      have : ν v = anchor σ k := by omega
      exact val_key ⟨this ▸ unitV v, this ▸ IsQ.some (Qf.unit_is v), ha.rg, ha.z⟩
  · trivial

theorem namedOne_is (hq : 0 < P.q) (h : T.Is P small σ ν) {e e'} (he : e.Is P small σ ν) (he' : e'.Is P small σ ν) (ps) :
    (namedOne P T ps e e').Is P small σ ν := by
  unfold namedOne
  split
  · rename_i k z v l
    refine cond_is fun c => ?_
    have z := (IsZ.some he.2).same (varsZ_is h l ps) c
    have u := any_cases he'
    have o := he.1
    rw [← u.2] at z
    have x := affineV (σ := σ) (ν := ν) 1 (-1) v
    rw [show 1 + -1 * ν v = anchor σ k by omega] at x
    exact val_key ⟨x, x.toQ hq, fun r e => by cases e; omega, IsZ.none _⟩
  · trivial

theorem flipped_is {a : Mean} {k e} (ha : a.Is P σ ν (anchor σ k)) (he : e.Is P small σ ν) (d) :
    (flipped a k d e).Is P small σ ν := by
  unfold flipped
  split
  · rename_i k' z
    refine cond_is fun c => val_key ⟨ha.x, ha.q, ha.rg, IsZ.some (Iff.trans ?_ he.2)⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at c
    have d0 : d ≠ 0 := fun z => by simp [izero_iff.2 z] at c
    have := ha.x.same (Xf.affine_is d (-d) _) c.2
    rw [named_key] at this
    rcases he.1 with o | o <;> simp [this, o, d0]
  · trivial

theorem solved_is {a b : Xf} {V : Int} (ha : a.Is (nameVal σ ν) V) (hb : b.Is (nameVal σ ν) V) (t neg j) :
    (solved a b t neg j).Is P small σ ν := by
  have d := hb.mulAdd (-1) ha
  have z : (⟨0, (Xf.mulAdd (-1) b a).c, (Xf.mulAdd (-1) b a).ts⟩ : Xf).Is (nameVal σ ν) 0 := by
    simpa [Xf.Is] using d
  have := z.mulAdd (bif neg then 1 else -1) (Xf.affine_is 0 (p2 j) (nameK t))
  refine val_key ⟨Xf.Is.over ?_, IsQ.none _, no_rg, IsZ.none _⟩
  convert this using 1
  rw [named_key, p2_eq]; ring

theorem fieldItem_is (h : T.Is P small σ ν) (n lo len pa pb) : (fieldItem T n lo len pa pb).Is P small σ ν := by
  refine cond_is fun c => val_key ⟨Xf.Is.over ?_, IsQ.none _, no_rg, IsZ.none _⟩
  have c : lo + len ≤ 64 := Nat.le_of_ble_eq_true c
  convert (Tab.key_is h pb _).x.mulAdd (-1) (Tab.key_is h pa _).x using 1
  rw [anchor_key σ n _ c, anchor_key σ n _ (show 0 + lo ≤ 64 by omega), anchor_key σ n _ (show 0 + Nat.add lo len ≤ 64 by simpa using c)]
  simp only [bits, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_eq, Nat.pow_add, Nat.mod_mul,
    Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  push_cast; ring

theorem runSteps_append : ∀ (a b : List Step) (vs : List Int), runSteps vs (a ++ b) = runSteps (runSteps vs a) b
  | [], _, _ => rfl
  | _ :: r, b, _ => runSteps_append r b _

theorem runSteps_prefix : ∀ (g : List Step) (vs : List Int), ∃ l, runSteps vs g = vs ++ l ∧ l.length = g.length
  | [], vs => ⟨[], by simp [runSteps]⟩
  | s :: r, vs => by
    obtain ⟨l, e, n⟩ := runSteps_prefix r (vs ++ [s.eval (vs.getD · 0)])
    exact ⟨s.eval (vs.getD · 0) :: l, by rw [runSteps, e, List.append_assoc]; rfl, by simp [n]⟩

theorem lastTerms_sum {vs last u} {w : Nat → Int} (h1 : w last = ν u) (h2 : ∀ i v, vs[i]? = some v → w i = ν v) :
    ∀ {ts l}, lastTerms vs last u ts = some l → sumTerms w ts = sumTerms ν l
  | [], _, e => by cases e; rfl
  | t :: r, _, e => by
    unfold lastTerms at e
    split at e <;> cases e
    rename_i v l e1 e2
    rw [sumTerms, sumTerms, lastTerms_sum h1 h2 e2]
    cases c : Nat.beq t.2 last <;> simp only [c, Bool.cond_false, Bool.cond_true, Option.some.injEq] at e1
    · rw [h2 _ _ e1]
    · rw [Nat.eq_of_beq_eq_true c, h1, e1]

theorem unfolded_is {X : Ctx} (hq : 0 < X.P.q) (h : T.Is X.P X.small σ ν) {v l e} (hv : ν v = Line.eval X.P.q X.small ν l)
    (he : e.Is X.P X.small σ ν) (ps) : (unfolded X T v ps l e).Is X.P X.small σ ν := by
  unfold unfolded
  split <;> try trivial
  rename_i g vs u g' vs'
  split <;> try trivial
  rename_i a s r _ e0
  split <;> try trivial
  rename_i l el
  refine cond_is fun c => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨rfl, c⟩ := c
  have hu : ν u = Small.eval (s :: r) (vs.map ν) := e0 ▸ he
  obtain ⟨w, ew, nw⟩ := runSteps_prefix (s :: r) (vs.map ν)
  have : ν v = Lin.eval ⟨a.c, l⟩ ν := by
    rw [hv, Line.eval, c, Small.eval, runSteps_append, ew]
    simp only [runSteps, List.getLastD_concat, Step.eval, Lin.eval]
    rw [lastTerms_sum ?_ ?_ el]
    · rw [hu, Small.eval, ew, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
      simp [nw]
    · intro i x hx
      obtain ⟨this, rfl⟩ := List.getElem?_eq_some_iff.1 hx
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, this]
  rw [Item.Is, named_var, this]
  exact ⟨linX_is h _ _, linQ_is hq h _ _, no_rg, IsZ.none _⟩

theorem foundItem_is {X : Ctx} (hq : 0 < X.P.q) (h : T.Is X.P X.small σ ν) {a f e} (hf : Found.Holds X.small (anchor σ) f)
    (r : foundItem X T a f = some e) : e.1.Is X.P X.small σ ν := by
  unfold foundItem at r
  split at r <;> cases r
  · rename_i p ps x q dst k v
    refine val_key ⟨?_, ?_, fun r e => by cases e; exact ⟨hf.lo, hf.hi⟩, (Tab.key_is h _ _).z⟩
    · cases x; exacts [unitK k, valX_is h hf ps]
    · cases q; exacts [IsQ.none _, valQ_is hq h hf ps]
  · rename_i swap _ _ _ _
    obtain ⟨A, B, ha, hb, e⟩ := hf
    cases swap
    · exact product_is h (valQ_is hq h ha _) (valQ_is hq h hb _) e (Path.item_is h) ..
    · exact product_is h (valQ_is hq h hb _) (valQ_is hq h ha _) (e.trans (mul_comm ..)) (Path.item_is h) ..
  · obtain ⟨xs, hx, e⟩ := hf
    exact applied_is hq h (Tab.key_is h _ _) hx e (Path.item_is h) _ _
  · obtain ⟨V, hv, e⟩ := hf
    exact modulo_is (Tab.key_is h _ _) (valX_is h hv _) (valQ_is hq h hv _) e
  · obtain ⟨V, hv, e⟩ := hf
    exact ⟨V, valX_is h hv _, e⟩
  · rename_i k _
    refine val_key ⟨(Tab.key_is h _ _).x, (Tab.key_is h _ _).q, ?_, (condsZ_is h _ hf.1).congr hf.2⟩
    cases b : Nat.beq (Nat.mod k 256) 2
    · exact (Tab.key_is h _ _).rg
    · have : k % 256 = 2 := Nat.eq_of_beq_eq_true b
      rintro _ ⟨⟩
      simp only [anchor, bits, show k / 2 % 128 = 1 by omega, show k % 2 = 0 by omega]
      simp; omega
  · rename_i ws _ k cs
    have := condsZ_is h ws hf.2.1
    cases e : condsZ T cs ws
    · trivial
    · exact ⟨hf.1, hf.2.2.trans (this _ e)⟩
  · exact hf

/-- The assumptions of a state. -/
structure Two.Given (X : Ctx) (σ : Nat → W) (ν : Nat → Int) (x : List W) (S : Two) : Prop where
  tab : S.T.Is X.P X.small σ ν
  lines : ∀ i l, S.lines[i]? = some l → ν (S.v + i) = l.eval X.P.q X.small ν
  pre : ∀ f ∈ S.pre, f.Holds X.P.q ν x
  found : ∀ f ∈ S.found, f.Holds X.small (anchor σ)

def Two.Owed (X : Ctx) (σ : Nat → W) (ν : Nat → Int) (S : Two) : Prop := ∀ f ∈ S.post, f.Holds X.P.q ν (X.outs.map (·.eval σ))

theorem act_sound {X : Ctx} {x : List W} (hq : 0 < X.P.q) (hx : ∀ i, i < X.nIn → σ i = x.getD i 0) {a S S'}
    (e : act X a S = some S') (g : S.Given X σ ν x) : S'.Given X σ ν x ∧ (S'.Owed X σ ν → S.Owed X σ ν) := by
  obtain ⟨T, v, lines, pre, found, post⟩ := S
  obtain ⟨h, hl, hp, hf⟩ := g
  dsimp only at h hl hp hf
  have put : ∀ {p i}, Item.Is X.P X.small σ ν i → Two.put ⟨T, v, lines, pre, found, post⟩ p i = some S' →
      S'.Given X σ ν x ∧ (S'.Owed X σ ν → Two.Owed X σ ν ⟨T, v, lines, pre, found, post⟩) := fun i e => by
    cases e; exact ⟨⟨Path.put_is i h, hl, hp, hf⟩, id⟩
  have next : ∀ {l r}, lines = l :: r → ν v = l.eval X.P.q X.small ν ∧
      ∀ i l, r[i]? = some l → ν (v.succ + i) = l.eval X.P.q X.small ν := fun e => by
    subst e
    exact ⟨hl 0 _ rfl, fun i l e => by rw [show v.succ + i = v + (i + 1) by omega]; exact hl (i + 1) l e⟩
  have on : onFound X a ⟨T, v, lines, pre, found, post⟩ = some S' →
      S'.Given X σ ν x ∧ (S'.Owed X σ ν → Two.Owed X σ ν ⟨T, v, lines, pre, found, post⟩) := fun e => by
    unfold onFound at e
    dsimp only at e
    split at e
    · split at e <;> cases e
      rename_i r
      exact ⟨⟨Path.put_is (foundItem_is hq h (hf _ (by simp)) r) h, hl, hp, fun f m => hf f (by simp [m])⟩, id⟩
    · cases e
  cases a <;> simp only [act] at e
  case skipLine => split at e <;> cases e; exact ⟨⟨h, (next rfl).2, hp, hf⟩, id⟩
  case skipPre => split at e <;> cases e; exact ⟨⟨h, hl, fun f m => hp f (by simp [m]), hf⟩, id⟩
  case skipFound => split at e <;> cases e; exact ⟨⟨h, hl, hp, fun f m => hf f (by simp [m])⟩, id⟩
  case line => split at e <;> cases e; exact ⟨⟨Path.put_is (e := .line ..) (next rfl).1 h, (next rfl).2, hp, hf⟩, id⟩
  case define =>
    split at e
    · exact put (by rw [Item.Is, named_var]; exact defined_is hq h (next rfl).1 ..) e
    · cases e
  case pre =>
    split at e <;> cases e
    exact ⟨⟨Path.put_is (given_is hq h hx (hp _ (by simp)) _) h, hl, fun f m => hp f (by simp [m]), hf⟩, id⟩
  case nameQ => exact put (namedQ_is (Tab.key_is h ..) (Tab.var_is h ..) _) e
  case nameX => exact put (namedX_is hq (Tab.key_is h ..) (Tab.var_is h ..) _) e
  case nameRed => exact put (namedRed_is h (Tab.key_is h ..) (Path.item_is h) _) e
  case nameAny => exact put (namedAny_is hq h (Tab.key_is h ..) (Path.item_is h) _) e
  case nameOne => exact put (namedOne_is hq h (Path.item_is h) (Path.item_is h) _) e
  case flip => exact put (flipped_is (Tab.key_is h ..) (Path.item_is h) _) e
  case solve => exact put (solved_is (Tab.key_is h ..).x (Tab.key_is h ..).x ..) e
  case field => exact put (fieldItem_is h ..) e
  case unfold =>
    split at e
    · exact put (unfolded_is hq h (next rfl).1 (Path.item_is h) _) e
    · cases e
  case keep => cases e; exact ⟨⟨Keep.thin_is h, hl, hp, hf⟩, id⟩
  case post p ps vs =>
    split at e
    · rename_i f r
      cases c : postOk X.P T X.outs p ps vs f <;> simp only [c, Bool.cond_false, Bool.cond_true, reduceCtorEq] at e
      cases e
      exact ⟨⟨h, hl, hp, hf⟩, fun o => List.forall_mem_cons.2 ⟨postOk_holds hq h c, o⟩⟩
    · cases e
  all_goals exact on e

theorem acts_sound {X : Ctx} {x : List W} (hq : 0 < X.P.q) (hx : ∀ i, i < X.nIn → σ i = x.getD i 0) : ∀ {as S S'},
    acts X as S = some S' → S.Given X σ ν x → S'.Given X σ ν x ∧ (S'.Owed X σ ν → S.Owed X σ ν)
  | [], _, _, e, g => by cases e; exact ⟨g, id⟩
  | a :: r, S, S', e, g => by
    unfold acts at e
    split at e
    · rename_i S1 e1
      have h1 := act_sound hq hx e1 g
      have h2 := acts_sound hq hx e h1.1
      exact ⟨h2.1, h1.2 ∘ h2.2⟩
    · cases e

/-- From this state on, the assumptions imply the remaining postconditions. -/
def Two.Good (X : Ctx) (S : Two) : Prop :=
  ∀ σ ν x, (∀ i, i < X.nIn → σ i = x.getD i 0) → S.Given X σ ν x → S.Owed X σ ν

theorem Two.good_end {X : Ctx} {T v l p f} : Two.Good X ⟨T, v, l, p, f, []⟩ := fun _ _ _ _ _ _ h => nomatch h

theorem Two.good_step {X : Ctx} {as S S'} (hq : Nat.blt 0 X.P.q = true) (e : acts X as S = some S') (g : Two.Good X S') :
    Two.Good X S := fun σ ν x hx h =>
  have := acts_sound (by simpa using hq) hx e h
  this.2 (g σ ν x hx this.1)

/-- The findings of the chunks, oldest first. -/
def inOrder (Ls : List (List Found)) : List Found := Ls.flatMap List.reverse

/-- The second pass is sound. -/
theorem second_sound {C : Claim} {h big nIn : Nat} {outs : List Atom} {Ls : List (List Found)}
    (g : Two.Good ⟨⟨C.q, h, big⟩, C.small, nIn, outs⟩ ⟨.nil, C.free, C.lines, C.pre, inOrder Ls, C.post⟩)
    {σ ν x} (pre : C.Pre ν x) (hx : ∀ i, i < nIn → σ i = x.getD i 0)
    (hf : ∀ l ∈ Ls, ∀ f ∈ l, Found.Holds C.small (anchor σ) f) : C.Post ν (outs.map (·.eval σ)) :=
  g σ ν x hx ⟨trivial, pre.1, pre.2.2.1, fun f m => by
    obtain ⟨l, m1, m2⟩ := List.mem_flatMap.1 m
    exact hf l m1 f (List.mem_reverse.1 m2)⟩

end PQ.Lanes
