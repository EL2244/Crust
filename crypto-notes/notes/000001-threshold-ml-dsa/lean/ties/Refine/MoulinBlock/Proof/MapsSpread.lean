import Rust.MoulinBlock.Funs
import Refine.MoulinLines.Proof.Write
/-! # Weights of lines, added to the weights of the points that they read -/
noncomputable section
namespace Refine.MoulinBlock.Maps
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin Refine.MoulinLines
open Refine.MoulinLines.Factor moulin_block
open _root_.Moulin (P Fp sign)

/-- The sum of the values e under the first n words of l as weights. -/
def dot (l : List U64) (n : ℕ) (e : ℕ → Fp) : Fp := ∑ j ∈ range n, (l[j]!.val : Fp) * e j
theorem set_get {α : Type} [Inhabited α] {l : List α} {i : ℕ} (hi : i < l.length) (x : α) (j : ℕ) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  by_cases c : j = i
  · subst c; simp [hi]
  · simp [List.getElem!_eq_getElem?_getD, c, Ne.symm c]
theorem dot_set {l : List U64} {n i d : ℕ} (hl : l.length = n) (hi : i < n) {x : U64} (hx : x.val = l[i]!.val + d) (e : ℕ → Fp) :
    dot (l.set i x) n e = dot l n e + d * e i := by
  have one : (d : Fp) * e i = ∑ j ∈ range n, if j = i then (d : Fp) * e j else 0 := by simp [hi]
  rw [dot, dot, one, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [set_get (hl ▸ hi)]
  split_ifs with c
  · rw [hx, c, Nat.cast_add, add_mul]
  · rw [add_zero]
theorem mod_shift {c s q : ℕ} (hc : c < q) (hs : s < q) : (c + s) % q = if c + s < q then c + s else c + s - q := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- One of the first k lines reads the point j. -/
def Hit (start shift q k j : ℕ) : Prop := ∃ c < k, j = start + (c + shift) % q
/-- One level: line c adds to the point at c + shift in a row of q points. -/
theorem level_spec (self : maps.Lines) (v : alloc.vec.Vec U8) (s on : Slice U64) (kinds : Slice Usize) (start row shift : Usize)
    (weights : Array U64 4#usize) {q n B : ℕ} {f w : ℕ → Fp} {κ : ℕ → ℕ} (hq : self.profile.prime.val = q) (q8 : q < 256)
    (hs : s.val.length = n) (hstart : start.val + q ≤ n) (hrow : row.val + (q + 7) / 8 ≤ v.val.length) (hshift : shift.val < q)
    (hon : Fps on.val q f) (hk : nats kinds.val = (List.range q).map κ) (hκ : ∀ c, κ c ≤ 3) (hw : Capped weights.val 4 12 w)
    (hB : ∀ j, start.val ≤ j → s.val[j]!.val ≤ B) (cap : B + 12 * P < 2 ^ 64) :
    maps.Lines.spread_loop0_loop1 self ⟨0#usize, self.profile.prime⟩ v s on kinds start row shift weights ⦃ r =>
      r.val.length = n ∧ (∀ j, if start.val ≤ j ∧ j < start.val + q then r.val[j]!.val ≤ B + 12 * P else r.val[j]! = s.val[j]!) ∧
      ∀ e, dot r.val n e = dot s.val n e + ∑ c ∈ range q,
        f c * (w (κ c) * (sign (!bitOf (bytes v.val) (8 * row.val + c)) * e (start.val + (c + shift.val) % q))) ⦄ := by
  have lo := hon.1
  have lw := hw.1
  have lk : kinds.val.length = q := by simpa using congrArg List.length hk
  have top := s.property
  unfold maps.Lines.spread_loop0_loop1
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = n ∧
    (∀ j, (Hit start.val shift.val q k j → r.val[j]!.val ≤ B + 12 * P) ∧ (¬ Hit start.val shift.val q k j → r.val[j]! = s.val[j]!)) ∧
    ∀ e, dot r.val n e = dot s.val n e + ∑ c ∈ range k,
      f c * (w (κ c) * (sign (!bitOf (bytes v.val) (8 * row.val + c)) * e (start.val + (c + shift.val) % q))))
    _ _ _ _ (by simp) ⟨hs, by simp [Hit], by simp⟩ ?_ ?_
  · rintro c it it' r hc en ⟨len, hr, hd⟩
    rw [hq] at hc
    have lt : (c.val + shift.val) % q < q := Nat.mod_lt _ (by omega)
    have fresh : ¬ Hit start.val shift.val q c.val (start.val + (c.val + shift.val) % q) := by
      rintro ⟨c', h1, h2⟩
      rw [mod_shift hc hshift, mod_shift (h1.trans hc) hshift] at h2
      split_ifs at h2 <;> omega
    unfold maps.Lines.spread_loop0_loop1.body
    simp only [en, bind_tc_ok, moulin_core.field.Fp.value]
    step as ⟨z, hz⟩
    step as ⟨x, hx⟩
    have fx : Fp1 x (f c.val) := hx ▸ hon.get _
    step with bit_spec v.deref row c (by simp; omega) as ⟨b, hb⟩
    rw [deref_val] at hb
    have sg : (if b = 1#u64 then do let p ← moulin_core.field.P; p - x else ok x : Result U64) ⦃ t =>
        t.val ≤ P ∧ (t.val : Fp) = sign (!bitOf (bytes v.val) (8 * row.val + c.val)) * f c.val ⦄ := by
      have x1 : x.val < P := fx.1
      split
      · have : bitOf (bytes v.val) (8 * row.val + c.val) = true := by
          by_contra h; rw [Bool.eq_false_iff.2 h, Bool.toNat_false] at hb; scalar_tac
        step with Circ.p_spec as ⟨p, hp⟩
        step as ⟨t, ht⟩
        exact ⟨by omega, by rw [ht, hp, Nat.cast_sub x1.le, fx.2, this]; simp [sign]⟩
      · have : bitOf (bytes v.val) (8 * row.val + c.val) = false := by
          by_contra h; rw [Bool.eq_true_of_not_eq_false h, Bool.toNat_true] at hb; scalar_tac
        exact (spec_ok _).2 ⟨x1.le, by rw [fx.2, this]; simp [sign]⟩
    step with sg as ⟨t, t1, t2⟩
    step as ⟨k, hk'⟩
    have ek : k.val = κ c.val := by
      simpa [nats, hk'] using List.getElem_of_eq hk (i := c.val) (by simpa [lk] using hc)
    have k3 := hκ c.val
    step as ⟨u, hu⟩
    obtain ⟨u1, u2⟩ := hw.2 k.val (by omega)
    rw [getElem!_pos _ _ (by omega), ← hu] at u1 u2
    have ut : u.val * t.val ≤ 12 * P := Nat.mul_le_mul u1 t1
    step as ⟨d, hd'⟩
    have hz1 : (if z < self.profile.prime then ok z else z - self.profile.prime) ⦃ t => t.val = (c.val + shift.val) % q ⦄ := by
      rw [mod_shift hc hshift]
      split
      · rw [spec_ok, if_pos (by scalar_tac), hz]
      · step as ⟨t, ht⟩
        rw [if_neg (by scalar_tac)]; scalar_tac
    step with hz1 as ⟨z1, hz1⟩
    step as ⟨j, hj⟩
    rw [hz1] at hj
    step as ⟨o, ho⟩
    have eo : o = r.val[j.val]! := by rw [ho, getElem!_pos _ _ (by omega)]
    have old : o.val ≤ B := by rw [eo, (hr _).2 (hj ▸ fresh)]; exact hB _ (by omega)
    step as ⟨g, hg⟩
    step as ⟨r', hr'⟩
    replace hr' : r'.val = r.val.set j.val g := by rw [hr', Slice.set_val_eq]
    refine ⟨_, rfl, by simp [hr', len], fun i => ?_, fun e => ?_⟩
    · rw [hr', set_get (by omega)]
      by_cases same : i = j.val
      · rw [if_pos same]
        exact ⟨fun _ => by omega, fun h => absurd ⟨c.val, by omega, same.trans hj⟩ h⟩
      · rw [if_neg same]
        refine ⟨fun ⟨c', h1, h2⟩ => (hr i).1 ⟨c', ?_, h2⟩, fun h => (hr i).2 fun ⟨c', h1, h2⟩ => h ⟨c', by omega, h2⟩⟩
        exact lt_of_le_of_ne (by omega) fun e => same (by rw [h2, e, hj])
    · rw [hr', dot_set len (by omega) (d := d.val) (by rw [hg, eo]), hd, sum_range_succ, hd', Nat.cast_mul, u2, t2, ek, hj]
      ring
  · rintro it it' r en ⟨len, hr, hd⟩
    unfold maps.Lines.spread_loop0_loop1.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, len, fun j => ?_, hq ▸ hd⟩
    split_ifs with c
    · by_cases h : Hit start.val shift.val q self.profile.prime.val j
      · exact (hr j).1 h
      · rw [(hr j).2 h]; exact (hB j c.1).trans (Nat.le_add_right ..)
    · refine (hr j).2 fun ⟨c', _, h2⟩ => c ?_
      have := Nat.mod_lt (c' + shift.val) (show 0 < q by omega)
      omega

variable {D : moulin_lines.profile.Profile} {M : Profile} {first : Fin 3 → M.Line} {N : Source M.Public M.Secret M.attempts}
  (L : Layout D M first N) (G : Good M first)
include L G
/-- The weights of level k, by class. -/
theorem weights_spec (k : Usize) : maps.Lines.spread_loop0_loop0 ⟨0#usize, moulin_lines.profile.KINDS⟩ D.prime D.levels D.directions
    D.mixed D.counts D.weights D.lengths D.own_short D.own_long D.attempts D.variance D.noise k (Array.repeat 4#usize 0#u64) ⦃ r =>
      Capped r.val 4 12 fun i => levelWeight M first i k.val ⦄ := by
  have three : moulin_lines.profile.KINDS.val = 3 := by unfold moulin_lines.profile.KINDS; rfl
  unfold maps.Lines.spread_loop0_loop0
  refine spec_mono (fill_loop _ (fun i (v : U64) => (v.val : ℤ) = levelWeight M first i k.val) _ _ _ (by simp) (by simp [three])
    (fun i it it' x _ hi en _ _ => ?_) fun it it' x en => ?_) fun r ⟨h1, h2⟩ => ⟨r.property, fun i hi => ?_⟩
  · unfold maps.Lines.spread_loop0_loop0.body
    simp only [en, bind_tc_ok, profile_eta]
    step with L.weight i k as ⟨v, hv⟩
    step as ⟨x', hx⟩
    exact ⟨v, hv, by rw [hx]⟩
  · unfold maps.Lines.spread_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · by_cases c : i < 3
    · have e := h1 i (by simp) (by omega)
      have := (G.small i k.val).2
      exact ⟨by omega, by beta_reduce; rw [← e, Int.cast_natCast]⟩
    · obtain rfl : i = 3 := by omega
      rw [h2 3 (.inr three.le)]
      simp [levelWeight]

/-- The levels from lo up to hi, for the lines of direction a and offset b with the weights f. -/
theorem spread_spec (y : alloc.vec.Vec U8) (s on : Slice U64) (kinds : Slice Usize) (a b lo hi : Usize) {B : ℕ} {f : ℕ → Fp}
    {κ : ℕ → ℕ} (hy : y.val.length = publicBytes M) (hs : s.val.length = pointCount M) (hB : ∀ j : ℕ, s.val[j]!.val ≤ B)
    (cap : B + 12 * P < 2 ^ 64) (hon : Fps on.val M.q f) (hk : nats kinds.val = (List.range M.q).map κ) (hκ : ∀ c, κ c ≤ 3)
    (ha : a.val < directions M) (hb : b.val < M.q) (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ M.length) :
    maps.Lines.spread ⟨D, y⟩ s on kinds a b lo hi ⦃ r => r.val.length = pointCount M ∧ (∀ j : ℕ, r.val[j]!.val ≤ B + 12 * P) ∧
      ∀ e, dot r.val (pointCount M) e = dot s.val (pointCount M) e +
        ∑ c ∈ range M.q, f c * ∑ k ∈ Ico lo.val hi.val, term M first (bytes y.val) e (κ c) a.val b.val c k ⦄ := by
  have S := L.sized
  have hq := G.q
  have hl := G.length.2
  have hd := G.directions
  have q0 := Nat.pos_of_ne_zero M.q_ne
  have eq := S.prime
  have big := usize_big
  unfold maps.Lines.spread maps.Lines.spread_loop0
  refine Circ.span_loop _ (fun k (r : Slice U64) => r.val.length = pointCount M ∧
    (∀ j : ℕ, r.val[j]!.val ≤ if j < M.q * k * M.q then B + 12 * P else B) ∧
    ∀ e, dot r.val (pointCount M) e = dot s.val (pointCount M) e +
      ∑ c ∈ range M.q, f c * ∑ j ∈ Ico lo.val k, term M first (bytes y.val) e (κ c) a.val b.val c j) _ _ _ _ hlo
    ⟨hs, fun j => (hB j).trans (by split_ifs <;> omega), by simp⟩ ?_ ?_
  · rintro k it it' r hk0 hk1 en ⟨len, hr, hdot⟩
    have hl' : k.val < M.length := by omega
    have ak : a.val * k.val ≤ 64 * 128 := Nat.mul_le_mul (by omega) (by omega)
    have aa : a.val * a.val ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
    have aak : a.val * a.val * k.val ≤ 64 * 64 * 128 := Nat.mul_le_mul aa (by omega)
    unfold maps.Lines.spread_loop0.body
    simp only [en, bind_tc_ok, profile_eta]
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    rw [h9, h8, eq] at h10
    have lt : i10.val < M.q := h10 ▸ Nat.mod_lt _ q0
    step with L.point (⟨k.val, hl'⟩, ⟨i10.val, lt⟩, ⟨0, q0⟩) k i10 0#usize rfl rfl rfl as ⟨start, hst⟩
    step with L.row a k b ha hl' hb as ⟨row, hrow⟩
    replace hst : start.val = (M.q * k.val + i10.val) * M.q := hst
    step as ⟨i14, h14⟩
    rw [← h14] at aak
    step as ⟨i15, h15⟩
    step as ⟨i16, h16⟩
    rw [h15, h14, eq, ← pow_two] at h16
    step with weights_spec L G k as ⟨ws, hw⟩
    have from' : M.q * k.val * M.q ≤ start.val := hst ▸ Nat.mul_le_mul_right _ (Nat.le_add_right ..)
    have upto : start.val + M.q ≤ M.q * (k.val + 1) * M.q := by
      rw [hst, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by rw [mul_add, mul_one]; omega)
    step with level_spec ⟨D, y⟩ y r on kinds start row i16 ws eq hq len (hst ▸ points_end hl' lt)
      (hrow ▸ (row_end ha hl' hb).trans hy.ge) (h16 ▸ Nat.mod_lt _ q0) hon hk hκ hw
      (fun j hj => by simpa only [if_neg (show ¬ j < M.q * k.val * M.q by omega)] using hr j) cap as ⟨r', l1, l2, l3⟩
    refine ⟨_, rfl, l1, fun j => ?_, fun e => ?_⟩
    · have now := l2 j
      have old := hr j
      by_cases c : start.val ≤ j ∧ j < start.val + M.q
      · rw [if_pos c] at now; rwa [if_pos (by omega)]
      · rw [if_neg c] at now; rw [now]
        split_ifs at old ⊢ <;> omega
    · rw [l3, hdot, add_assoc, ← sum_add_distrib]
      refine congrArg _ (sum_congr rfl fun c _ => ?_)
      rw [sum_Ico_succ_top hk0, mul_add, term, hrow, hst, h10, h16, Nat.add_mod_mod]
  · rintro it it' r en ⟨len, hr, hdot⟩
    unfold maps.Lines.spread_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, len, fun j => (hr j).trans (by split_ifs <;> omega), hdot⟩
end Refine.MoulinBlock.Maps
