import Proof.Lanes.Step
import Proof.Lanes.EntrySound
/-! # Soundness of the abstract operations -/
namespace PQ.Lanes
open Isa Isa.Sym

variable {α : Nat → Int} {σ : Nat → W}

theorem sl_word (a : W) : sl a.toNat 0 64 = a.toNat := Nat.mod_eq_of_lt a.isLt

theorem Ent.whole_is {e : Ent} {a : W} (h : e.Is σ a.toNat) : e.word.Is (anchor σ) a.toNat ∧ e.word.k ≤ 64 := by
  have := Ent.slice_good 0 64 false h (le_refl _)
  rw [sl_word] at this; exact ⟨this.is, by have := this.few; unfold Ent.word; omega⟩

theorem Ent.nat_at {e : Ent} {x w : Nat} (h : e.Is σ x) (hw : w ≤ 64) : (e.nat w).At (anchor σ) (x % 2 ^ w : Nat) :=
  Ent.slice_exact h (by omega)

theorem Ent.nat_word {e : Ent} {a : W} (h : e.Is σ a.toNat) : (e.nat 64).At (anchor σ) a.toNat := by
  have := nat_at h (le_refl 64); rwa [Nat.mod_eq_of_lt a.isLt] at this

theorem signedOf_at {a : Atom} {e : Ent} {w : Nat} (h : e.Is σ (a.eval σ).toNat) (h0 : 0 < w) (hw : w ≤ 64) :
    (signedOf a e w).At (anchor σ) (bits (a.eval σ).toNat 0 w true) := by
  cases a with
  | c v => exact Val.const_at _
  | n i => exact Ent.signed_at h (by omega) h0 (anchor_key σ i true (by omega))

theorem plain_is {id : Nat} {v : Val} {V : Int} {k top : Nat} {d : How} (hv : v.At (anchor σ) V)
    (hk : (2 : Int) ^ k ∣ (σ id).toNat - V) (ht : (σ id).toNat < 2 ^ top) (hd : d.Is (anchor σ) (σ id).toNat) :
    (plain id v k top d).Is σ (σ id).toNat :=
  ⟨rfl, ⟨ht, V, hv, hk⟩, by simp [anchor_zero, Nat.mod_one], hd, trivial⟩

theorem nmin_eq (a b : Nat) : nmin a b = min a b := by
  unfold nmin; cases h : Nat.ble a b
  · have := ble_false h; simp only [Bool.cond_false]; omega
  · have := ble_true h; simp only [Bool.cond_true]; omega
theorem nmax_eq (a b : Nat) : nmax a b = max a b := by
  unfold nmax; cases h : Nat.ble a b
  · have := ble_false h; simp only [Bool.cond_false]; omega
  · have := ble_true h; simp only [Bool.cond_true]; omega

theorem dvd_left {a b : Nat} {x : Int} (h : (2 : Int) ^ a ∣ x) : (2 : Int) ^ nmin a b ∣ x :=
  (pow_dvd_pow 2 (by rw [nmin_eq]; omega)).trans h
theorem dvd_right {a b : Nat} {x : Int} (h : (2 : Int) ^ b ∣ x) : (2 : Int) ^ nmin a b ∣ x :=
  (pow_dvd_pow 2 (by rw [nmin_eq]; omega)).trans h

theorem isConst_eq {v : Val} {V : Int} (h : v.At α V) (c : v.isConst = true) : V = v.lo := by
  have := ieq_iff.1 c; have := h.lo; have := h.hi; omega

/-- The low `k` bits of a node, as an anchor. -/
theorem raw_at (id : Nat) {k : Nat} (hk : k ≤ 64) :
    (Val.one (key id 0 k false) 0 (p2 k - 1)).At (anchor σ) ((σ id).toNat % 2 ^ k : Nat) ∧
      (2 : Int) ^ k ∣ (σ id).toNat - ((σ id).toNat % 2 ^ k : Nat) := by
  refine ⟨((good_raw (ex := true) ((anchor_key σ id false (by omega)).trans (bits_u ..)) (sl_lt ..)).exact rfl).1, ?_⟩
  have := (dvd_mod_sub (σ id).toNat k).neg_right
  push_cast; simpa using this

theorem mul_range {a b A B : Int} {c d : Int} (h1 : a ≤ A) (h2 : A ≤ b) (h3 : c ≤ B) (h4 : B ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ A * B ∧ A * B ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have s : ∀ x : Int, min (x * c) (x * d) ≤ x * B ∧ x * B ≤ max (x * c) (x * d) := fun x => by
    rcases le_total 0 x with h | h
    · exact ⟨(min_le_left ..).trans (by nlinarith), le_trans (by nlinarith) (le_max_right ..)⟩
    · exact ⟨(min_le_right ..).trans (by nlinarith), le_trans (by nlinarith) (le_max_left ..)⟩
  rcases le_total 0 B with h | h
  · exact ⟨(min_le_left ..).trans ((s a).1.trans (by nlinarith)), le_trans (le_trans (by nlinarith) (s b).2) (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans ((s b).1.trans (by nlinarith)), le_trans (le_trans (by nlinarith) (s a).2) (le_max_left ..)⟩

theorem prodEnt_is {id ka kb : Nat} {a b : Val} {A B : Int} (ha : a.At (anchor σ) A) (hb : b.At (anchor σ) B)
    (hk : nmin ka kb ≤ 64) (h : (2 : Int) ^ nmin ka kb ∣ (σ id).toNat - A * B) : (product id a b ka kb).Is σ (σ id).toNat := by
  unfold product
  dsimp only
  generalize nmin ka kb = k at *
  cases c : b.isConst
  swap
  · refine plain_is (ha.scale _) ?_ (σ id).isLt trivial
    have := h.sub ((centre_cong b.lo k).mul_right A)
    rw [isConst_eq hb c] at this; convert this using 1; ring
  cases d : a.isConst
  swap
  · refine plain_is (hb.scale _) ?_ (σ id).isLt trivial
    have := h.sub ((centre_cong a.lo k).mul_right B)
    rw [isConst_eq ha d] at this; convert this using 1; ring
  simp only [Bool.cond_false, imin_eq, imax_eq]
  have r := mul_range ha.lo ha.hi hb.lo hb.hi
  generalize min (min (a.lo * b.lo) _) _ = lo at *
  generalize max (max (a.lo * b.lo) _) _ = hi at *
  cases t : Nat.beq k 64 && (Val.one (key id 0 64 true) lo hi).fitsS 64
  · exact plain_is (raw_at id hk).1 (raw_at id hk).2 (σ id).isLt ⟨A, B, ha, hb, h⟩
  · simp only [Bool.and_eq_true, Nat.beq_eq, fitsS_iff] at t
    obtain ⟨rfl, t1, t2⟩ := t
    have e : anchor σ (key id 0 64 true) = A * B := (anchor_key σ id true (by omega)).trans
      (signed_eq (by decide) (by rw [sl_word]; exact h) (t1.trans r.1) (lt_of_le_of_lt r.2 t2))
    exact plain_is (Val.one_at (e ▸ r.1) (e ▸ r.2)) (e ▸ h) (σ id).isLt ⟨A, B, ha, hb, h⟩

theorem flag_is {id : Nat} {d : How} (h : (σ id).toNat ≤ 1) (hd : d.Is (anchor σ) (σ id).toNat) :
    (plain id (.one (key id 0 1 false) 0 1) 64 1 d).Is σ (σ id).toNat := by
  have := (raw_at (σ := σ) id (show 1 ≤ 64 by decide)).1
  rw [Nat.mod_eq_of_lt (by omega)] at this
  exact plain_is this (by simp) (by omega) hd

theorem less_is {id : Nat} {a b : Val} {A B : Int} (ha : a.At (anchor σ) A) (hb : b.At (anchor σ) B)
    (h : ((σ id).toNat : Int) = if A < B then 1 else 0) : (less id a b).Is σ (σ id).toNat := by
  have := ha.lo; have := ha.hi; have := hb.lo; have := hb.hi
  have d := (ha.sub hb).tight
  have := d.lo; have := d.hi
  unfold less
  cases c : ile b.lo a.hi
  · have := ile_false.1 c; show _ = 1; split at h <;> omega
  cases c : ile b.hi a.lo
  swap
  · have := ile_iff.1 c; show _ = 0; split at h <;> omega
  simp only [Bool.cond_true, Bool.cond_false]
  cases c : ineg (a.sub b).tight.hi
  swap
  · have := ineg_iff.1 c; show _ = 1; split at h <;> omega
  cases c : ineg (a.sub b).tight.lo
  · have := ineg_false.1 c; show _ = 0; split at h <;> omega
  · exact flag_is (by split at h <;> omega) ⟨A, B, ha, hb, h⟩

theorem isZero_is {id : Nat} {a : Val} {A : Int} (ha : a.At (anchor σ) A)
    (h : ((σ id).toNat : Int) = if A = 0 then 1 else 0) : (isZero id a).Is σ (σ id).toNat := by
  have := ha.lo; have := ha.hi
  unfold isZero
  cases c : ile 1 a.lo || ineg a.hi
  swap
  · simp only [Bool.or_eq_true, ile_iff, ineg_iff] at c; show _ = 0; split at h <;> omega
  cases c : izero a.lo && izero a.hi
  · exact flag_is (by split at h <;> omega) ⟨A, ha, h⟩
  · simp only [Bool.and_eq_true, izero_iff] at c; show _ = 1; split at h <;> omega

theorem tern_xor (u v w : Nat) : tern 0x3c u v w = 0 ↔ u % 2 ^ 64 = v % 2 ^ 64 := by
  have lt : tern 0x3c u v w < 2 ^ 64 := BitVec.isLt _
  have t : ∀ x y z, ternAt 0x3c x y z = (x ^^ y) := by decide
  constructor
  · intro h
    refine eq_of_bits (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) fun i hi => ?_
    have := tern_testBit 0x3c u v w i hi
    rw [h, t] at this
    simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]
    revert this; cases u.testBit i <;> cases v.testBit i <;> simp
  · intro h
    refine eq_of_bits lt (by decide) fun i hi => ?_
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at this
    rw [tern_testBit _ _ _ _ _ hi, t, this]; simp

theorem Ent.test_at {e : Ent} {a : W} (h : e.Is σ a.toNat) : ∃ A, e.test.At (anchor σ) A ∧ (A = 0 ↔ a.toNat = 0) := by
  have plain : ∃ A, (e.nat 64).At (anchor σ) A ∧ (A = 0 ↔ a.toNat = 0) := ⟨_, nat_word h, by omega⟩
  cases e with
  | bit id imm x y z =>
    unfold Ent.test
    dsimp only
    cases c : Nat.beq imm 0x3c
    · exact plain
    · obtain rfl := beq_true c
      obtain ⟨_, u, v, w, hu, hv, _, e⟩ := h
      exact ⟨_, (nat_at hu (le_refl _)).sub (nat_at hv (le_refl _)), by rw [e, tern_xor]; omega⟩
  | _ => exact plain

theorem choice_is {id : Nat} {c : Val} {C : Int} {ea eb : Ent} {a b : W} (hc : c.At (anchor σ) C) (h0 : 0 ≤ C)
    (ha : ea.Is σ a.toNat) (hb : eb.Is σ b.toNat) (h : σ id = if C = 0 then b else a) : (choice id c ea eb).Is σ (σ id).toNat := by
  have := hc.lo; have := hc.hi
  unfold choice
  cases t : ile 1 c.lo
  swap
  · have := ile_iff.1 t; rw [h, ite_eq_right (by omega)]; exact ha
  cases t : izero c.hi
  swap
  · have := izero_iff.1 t; rw [h, ite_eq_left (by omega)]; exact hb
  obtain ⟨⟨ta, A, a1, a2⟩, ka⟩ := Ent.whole_is ha
  obtain ⟨⟨tb, B, b1, b2⟩, kb⟩ := Ent.whole_is hb
  simp only [Bool.cond_false, imin_eq, imax_eq]
  generalize ea.word = x at *
  generalize eb.word = y at *
  have top : (σ id).toNat < 2 ^ nmax x.top y.top := by
    rw [h, nmax_eq]; split
    · exact lt_of_lt_of_le tb (Nat.pow_le_pow_right (by decide) (by omega))
    · exact lt_of_lt_of_le ta (Nat.pow_le_pow_right (by decide) (by omega))
  have cg : (2 : Int) ^ nmin x.k y.k ∣ (σ id).toNat - if C = 0 then B else A := by
    rw [h]; split
    · exact dvd_right b2
    · exact dvd_left a2
  have lo : min x.v.lo y.v.lo ≤ if C = 0 then B else A := by have := a1.lo; have := b1.lo; split <;> omega
  have hi : (if C = 0 then B else A) ≤ max x.v.hi y.v.hi := by have := a1.hi; have := b1.hi; split <;> omega
  have hk : nmin x.k y.k ≤ 64 := by rw [nmin_eq]; omega
  have df : (How.mux c x.v y.v (nmin x.k y.k)).Is (anchor σ) (σ id).toNat := ⟨C, A, B, hc, a1, b1, cg⟩
  generalize nmin x.k y.k = k at *
  cases t : ile c.hi 1 && (x.v.sub y.v).tight.isConst
  swap
  · simp only [Bool.and_eq_true, ile_iff] at t
    have d := isConst_eq (a1.sub b1).tight t.2
    have v := b1.add (hc.scale (x.v.sub y.v).tight.lo)
    have e : B + (x.v.sub y.v).tight.lo * C = if C = 0 then B else A := by
      rw [← d]; split
      · simp [*]
      · rw [show C = 1 by omega]; ring
    rw [e] at v
    exact plain_is ⟨v.ok, v.eq, lo, hi⟩ cg top trivial
  simp only [Bool.cond_false]
  generalize (if C = 0 then B else A) = V at *
  cases f : (Val.one (key id 0 k false) (min x.v.lo y.v.lo) (max x.v.hi y.v.hi)).fitsU k
  swap
  · have f := fitsU_iff.1 f
    have e : anchor σ (key id 0 k false) = V := by
      rw [anchor_key σ id false (by omega), bits_u, sl_zero, mod_cong cg (le_refl _)]
      exact Int.emod_eq_of_lt (f.1.trans lo) (lt_of_le_of_lt hi f.2)
    exact plain_is (Val.one_at (e ▸ lo) (e ▸ hi)) (e ▸ cg) top df
  cases g : (Val.one (key id 0 k false) (min x.v.lo y.v.lo) (max x.v.hi y.v.hi)).fitsS k && Nat.blt 0 k
  · exact plain_is (raw_at id hk).1 (raw_at id hk).2 top df
  · simp only [Bool.and_eq_true, fitsS_iff, Nat.blt_eq] at g
    have e : anchor σ (key id 0 k true) = V := by
      rw [anchor_key σ id true (by omega)]
      refine signed_eq g.2 ?_ (g.1.1.trans lo) (lt_of_le_of_lt hi g.1.2)
      rw [sl_zero, mod_cong cg (le_refl _)]; exact dvd_mod_sub _ _
    exact plain_is (Val.one_at (e ▸ lo) (e ▸ hi)) (e ▸ cg) top df

theorem Ent.lowKey_is {e : Ent} {i j : Nat} (h : e.Is σ (σ i).toNat) (hj : j ≤ 64) :
    2 ^ (j - e.lowKey i j / 2 % 128) * anchor σ (e.lowKey i j) = ((σ i).toNat % 2 ^ j : Nat) := by
  have own := own_low hj ((anchor_key σ i (lo := 0) (len := j) false (by omega)).trans (bits_u ..))
  cases e with
  | num id s c k d z =>
    unfold Ent.lowKey
    dsimp only
    cases t : Nat.beq c j
    · exact own
    · exact beq_true t ▸ h.2.2.1
  | _ => exact own

theorem pop_succ : ∀ n x, popAux (n + 1) x = popAux n x + x >>> n % 2
  | 0, x => by simp [popAux]
  | n + 1, x => by
    rw [popAux, pop_succ n, popAux, Nat.shiftRight_succ_inside]; omega

theorem pop_high {x t : Nat} (h : x < 2 ^ t) : ∀ d, popAux (t + d) x = popAux t x
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, pop_succ, pop_high h d, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl

theorem pop_le : ∀ n x, popAux n x ≤ n
  | 0, _ => le_refl _
  | n + 1, x => by have := pop_le n (x / 2); rw [popAux]; omega

theorem ones_at {e : Ent} {x : Nat} (h : e.Is σ x) : ∀ n, n ≤ 64 → (ones e n).At (anchor σ) (popAux n x : Nat)
  | 0, _ => Val.const_at 0
  | n + 1, hn => by
    have := (Ent.slice_exact h (show n + 1 ≤ 64 from hn)).add (ones_at h n (by omega))
    rw [pop_succ]; push_cast at this ⊢; rwa [add_comm] at this

theorem bits_sval (a : W) (w : Nat) : bits a.toNat 0 w true = a.sval w := by
  simp only [bits, W.sval, Bool.true_and, decide_eq_true_eq, Nat.shiftRight_zero]
  split <;> split <;> first | rfl | omega

theorem bits_toInt (a : W) : bits a.toNat 0 64 true = a.toInt := by
  have := a.isLt
  simp only [bits, BitVec.toInt_eq_toNat_cond, Bool.true_and, decide_eq_true_eq, Nat.shiftRight_zero]
  split <;> split <;> omega

theorem ofInt_cong (V : Int) : (2 : Int) ^ 64 ∣ (BitVec.ofInt 64 V).toNat - V := by
  rw [BitVec.toNat_ofInt]; omega

theorem ofBool_int (p : Prop) [Decidable p] : ((W.ofBool (decide p)).toNat : Int) = if p then 1 else 0 := by
  by_cases h : p <;> simp [h, W.ofBool]

theorem bit_is {id imm : Nat} {ea eb ec : Ent} {a b c : W} (ha : ea.Is σ a.toNat) (hb : eb.Is σ b.toNat) (hc : ec.Is σ c.toNat)
    (h : ∀ i, i < 64 → (σ id).getLsbD i = ternAt imm (a.getLsbD i) (b.getLsbD i) (c.getLsbD i)) :
    (Ent.bit id imm ea eb ec).Is σ (σ id).toNat :=
  ⟨rfl, _, _, _, ha, hb, hc, eq_of_bits (σ id).isLt (BitVec.isLt _) fun i hi => by rw [tern_testBit _ _ _ _ _ hi]; exact h i hi⟩

theorem opEnt_is {id : Nat} {o : Op} {a b c : Atom} {ea eb ec : Ent} (ha : ea.Is σ (a.eval σ).toNat) (hb : eb.Is σ (b.eval σ).toNat)
    (hc : ec.Is σ (c.eval σ).toNat) (h : σ id = o.eval (a.eval σ) (b.eval σ) (c.eval σ)) :
    (opEnt id o a b ea eb ec).Is σ (σ id).toNat := by
  obtain ⟨⟨ta, A, a1, a2⟩, ka⟩ := Ent.whole_is ha
  obtain ⟨⟨tb, B, b1, b2⟩, kb⟩ := Ent.whole_is hb
  have c1 := Ent.nat_at hc (show 1 ≤ 64 by decide)
  have hk : nmin ea.word.k eb.word.k ≤ 64 := by rw [nmin_eq]; omega
  have lin : ∀ {u v : Int} {z : Int}, (2 : Int) ^ 64 ∣ (σ id).toNat - (u * (a.eval σ).toNat + v * (b.eval σ).toNat + z) →
      (2 : Int) ^ nmin ea.word.k eb.word.k ∣ (σ id).toNat - (u * A + v * B + z) := fun {u v z} d => by
    have := (((pow_dvd_pow 2 hk).trans d).add ((dvd_left a2).mul_left u)).add ((dvd_right b2).mul_left v)
    convert this using 1; ring
  have lt := (σ id).isLt
  have z0 : (Ent.cst 0).Is σ (0 : W).toNat := rfl
  generalize hx : a.eval σ = x at *
  generalize hy : b.eval σ = y at *
  generalize c.eval σ = z at *
  have := x.isLt; have := y.isLt
  have one : (z &&& 1).toNat = z.toNat % 2 := by simp [BitVec.toNat_and, Nat.and_one_is_mod]
  cases o <;> try exact Ent.any_is σ id
  all_goals simp only [Op.eval] at h
  case add =>
    refine plain_is (a1.add b1) ?_ lt trivial
    simpa using lin (u := 1) (v := 1) (z := 0) (by rw [h, BitVec.toNat_add]; omega)
  case sub =>
    refine plain_is (a1.sub b1) ?_ lt trivial
    have := lin (u := 1) (v := -1) (z := 0) (by rw [h, BitVec.toNat_sub]; omega)
    convert this using 1; ring
  case sbb =>
    refine plain_is ((a1.sub b1).sub c1) ?_ lt trivial
    have := lin (u := 1) (v := -1) (z := -(z.toNat % 2 ^ 1 : Nat)) (by rw [h, BitVec.toNat_sub, BitVec.toNat_sub, one]; omega)
    convert this using 1; ring
  case mul =>
    refine prodEnt_is a1 b1 hk ?_
    have d : (2 : Int) ^ 64 ∣ (σ id).toNat - x.toNat * y.toNat := by
      rw [h, BitVec.toNat_mul]; push_cast; exact dvd_mod_sub _ 64
    have := (((pow_dvd_pow 2 hk).trans d).add ((dvd_left a2).mul_right y.toNat)).add ((dvd_right b2).mul_left A)
    convert this using 1; ring
  case mul32s =>
    refine prodEnt_is (signedOf_at (hx ▸ ha) (by decide) (by decide)) (signedOf_at (hy ▸ hb) (by decide) (by decide)) (by decide) ?_
    rw [hx, hy, h, bits_sval, bits_sval]; exact ofInt_cong _
  case mul32u =>
    refine prodEnt_is (Ent.nat_at ha (by decide)) (Ent.nat_at hb (by decide)) (by decide) ?_
    rw [h, BitVec.toNat_ofNat, ← Nat.cast_mul, Int.natCast_mod]; exact dvd_mod_sub _ 64
  case sext w =>
    unfold opEnt
    dsimp only
    cases t : Nat.blt 0 w && Nat.ble w 64
    · exact Ent.any_is σ id
    · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at t
      refine plain_is (signedOf_at (hx ▸ ha) t.1 t.2) ?_ lt trivial
      rw [hx, h, bits_sval]; exact ofInt_cong _
  case sar =>
    unfold opEnt
    dsimp only
    split
    · rename_i i j
      cases t : Nat.blt 0 j.toNat && Nat.blt j.toNat 64
      · exact Ent.any_is σ id
      · simp only [Bool.and_eq_true, Nat.blt_eq] at t
        obtain rfl : j = y := hy
        obtain rfl : σ i = x := hx
        have s := signedOf_at (a := .n i) ha (show 0 < 64 by decide) (le_refl _)
        refine plain_is (s.floor ?_ (anchor_zero σ)) ?_ lt trivial
        · rw [Ent.lowKey_is ha (by omega)]
          exact mod_cong (k := 64) (by have := bits_cong (σ i).toNat 0 64 true; rwa [sl_word] at this) (by omega)
        · have e : (σ id).toInt = (σ i).toInt / 2 ^ j.toNat := by
            rw [h, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, show min j.toNat 63 = j.toNat by omega]; simp
          show _ ∣ _ - bits (σ i).toNat 0 64 true / _
          rw [bits_toInt, ← e, ← bits_toInt]
          have := bits_cong (σ id).toNat 0 64 true; rwa [sl_word] at this
    · exact Ent.any_is σ id
  case shr =>
    have e : (σ id).toNat = x.toNat / 2 ^ y.toNat := by
      rw [h]; split
      · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      · exact (Nat.div_eq_of_lt (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    have k : anchor σ (key id 0 64 false) = (σ id).toNat := by rw [anchor_key σ id false (by omega), bits_u, sl_word]
    have := (Ent.nat_word ha).hi
    have : x.toNat / 2 ^ y.toNat ≤ x.toNat := Nat.div_le_self ..
    refine plain_is (Val.one_at (by omega) (by omega)) (by simp [k]) lt ⟨_, _, Ent.nat_word ha, Ent.nat_word hb, by omega, ?_⟩
    rw [e]; simp
  case lts =>
    refine less_is (signedOf_at (hx ▸ ha) (by decide) (by decide)) (signedOf_at (hy ▸ hb) (by decide) (by decide)) ?_
    rw [hx, hy, h, bits_toInt, bits_toInt, ofBool_int]
  case ltu =>
    refine less_is (Ent.nat_word ha) (Ent.nat_word hb) ?_
    rw [h, ofBool_int]; simp
  case borrow w =>
    unfold opEnt
    dsimp only
    cases t : Nat.ble w 64
    · exact Ent.any_is σ id
    · refine less_is (Ent.nat_at ha (ble_true t)) ((Ent.nat_at hb (ble_true t)).add c1) ?_
      rw [h, ofBool_int]; congr 1; rw [← Nat.cast_add, Nat.cast_lt, Nat.pow_one]
  case eqz =>
    obtain ⟨T, t1, t2⟩ := Ent.test_at ha
    refine isZero_is t1 ?_
    rw [h, ofBool_int]; congr 1
    rw [t2, eq_iff_iff, BitVec.toNat_eq]; rfl
  case mux =>
    refine choice_is (Ent.nat_word ha) (by omega) hb hc ?_
    rw [h]; congr 1
    rw [eq_iff_iff, BitVec.toNat_eq]; simp
  case and => exact bit_is ha hb z0 fun i _ => by rw [h]; simp; cases x.getLsbD i <;> cases y.getLsbD i <;> decide
  case or => exact bit_is ha hb z0 fun i _ => by rw [h]; simp; cases x.getLsbD i <;> cases y.getLsbD i <;> decide
  case xor => exact bit_is ha hb z0 fun i _ => by rw [h]; simp; cases x.getLsbD i <;> cases y.getLsbD i <;> decide
  case tern imm => exact bit_is ha hb hc fun i hi => by rw [h]; exact tern_bit imm x y z i hi
  case popcnt =>
    have tp : ea.word.top ≤ 64 := (Ent.slice_good 0 64 false ha (le_refl _)).top
    refine plain_is (ones_at ha _ tp) ?_ lt trivial
    have := pop_le 64 x.toNat
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← pop_high ta (64 - ea.word.top), Nat.add_sub_cancel' tp]; simp

end PQ.Lanes
