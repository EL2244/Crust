import Refine.GlazeLevers.Proof.Session.Meaning
import Refine.GlazeLevers.Statement.Carries
/-! # Sums, quotients and carries -/
noncomputable section
namespace Refine.GlazeLevers.Carried
open Rust Classical Refine Refine.GlazeLevers.Session Refine.GlazeLevers.Sums
open Common (Bytes)
open Refine.GlazeLasting (ZQ Q Go need due)
open Refine.GlazeLasting.Ring (slotsOf each)
open Refine.GlazeSamples.Session (go_inv)
open Refine.MoulinUnaided.Wire (pack unpack)

theorem carry_right (q B s c : ℕ) (hq : 0 < q) (X : List ℕ) (hs : X.length = s) (T : ℤ) (h : (X.sum : ℤ) = T + q * c)
    (room : 2 * B * |T| + s * q < B * q) : (2 * (X.map fun x => B * x / q).sum + s + B) / (2 * B) = c := by
  have key : ∀ Y : List ℕ, q * (Y.map fun x => B * x / q).sum ≤ B * Y.sum ∧ B * Y.sum ≤ q * (Y.map fun x => B * x / q).sum + Y.length * q := by
    intro Y
    induction Y with
    | nil => simp
    | cons y Y ih =>
      have a := Nat.mul_div_le (B * y) q
      have b := Nat.lt_mul_div_succ (B * y) hq
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      constructor <;> nlinarith [ih.1, ih.2]
  obtain ⟨k1, k2⟩ := key X
  rw [hs] at k2
  generalize (X.map fun x => B * x / q).sum = C at *
  generalize X.sum = S at *
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with z | z
    · subst z; simp at room; have : (0:ℤ) ≤ (s:ℤ) * q := by positivity
      omega
    · exact z
  have t1 := le_abs_self T
  have t2 := neg_abs_le T
  have k1' : (q:ℤ) * C ≤ B * S := by exact_mod_cast k1
  have k2' : (B:ℤ) * S ≤ q * C + s * q := by exact_mod_cast k2
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  have hB' : (0:ℤ) < B := by exact_mod_cast hB
  rw [h] at k1' k2'
  have lo : (q:ℤ) * (c * (2 * B)) ≤ q * (2 * C + s + B) := by nlinarith
  have hi : (q:ℤ) * (2 * C + s + B) < q * ((c + 1) * (2 * B)) := by nlinarith
  have lo' := le_of_mul_le_mul_left lo hq'
  have hi' := lt_of_mul_lt_mul_left hi hq'.le
  apply Nat.div_eq_of_lt_le
  · exact_mod_cast lo'
  · exact_mod_cast hi'

theorem quotient_right (cut sb su : ℕ) (h : cut + sb = 132) :
    ((2 ^ cut * (su % 2 ^ sb) : ℕ) : ZQ) = ((2 ^ cut * su : ℕ) : ZQ) - 10239 * ((su / 2 ^ sb : ℕ) : ZQ) := by
  have e : 2 ^ cut * su = 2 ^ cut * (su % 2 ^ sb) + (Q + 10239) * (su / 2 ^ sb) := by
    have : Q + 10239 = 2 ^ cut * 2 ^ sb := by rw [← pow_add, h]; decide +kernel
    rw [this, mul_assoc, ← mul_add, Nat.mod_add_div]
  rw [e]; push_cast; simp

theorem ranges (s sb cb v : ℕ) (hs : 0 < s) : (v ≤ s * (2 ^ sb - 1) → v / 2 ^ sb < s) ∧ (v ≤ s * (2 ^ cb - 1) → (2 * v + s + 2 ^ cb) / 2 ^ (cb + 1) < s + 1) := by
  have p1 : 0 < 2 ^ sb := by positivity
  have p2 : 0 < 2 ^ cb := by positivity
  constructor
  · intro h; rw [Nat.div_lt_iff_lt_mul p1]
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ sb = m + 1 := ⟨2 ^ sb - 1, by omega⟩
    rw [hm] at h ⊢; simp at h; nlinarith
  · intro h; rw [Nat.div_lt_iff_lt_mul (by positivity), pow_succ]
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ cb = m + 1 := ⟨2 ^ cb - 1, by omega⟩
    rw [hm] at h ⊢; simp at h; nlinarith
theorem flat_length (v : List ℕ) (c s r : ℕ) (hv : v.length = 256 * c) :
    ((ranked c s r).flatMap fun e => (v.drop (256 * e)).take 256).length = 256 * (ranked c s r).length := by
  have : ∀ l : List ℕ, (∀ e ∈ l, e < c) → (l.flatMap fun e => (v.drop (256 * e)).take 256).length = 256 * l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := hl a (by simp)
      rw [List.flatMap_cons, List.length_append, ih fun e he => hl e (by simp [he])]
      simp only [List.length_take, List.length_drop, List.length_cons]; omega
  exact this _ fun e he => (ranked_mem.1 he).1
theorem ownRank_byRank (σ : Sess) (v : List ℕ) (count bits bound : ℕ) (pl : σ.pairs.place < σ.size) (hv : v.length = 256 * count)
    (hb : ∀ x ∈ v, x < bound) (hbits : bound ≤ 2 ^ bits) :
    σ.ownRank count bits bound (byRank v σ.size bits)[σ.pairs.place]! =
      .ok ((ranked count σ.size σ.pairs.place).flatMap fun e => (v.drop (256 * e)).take 256) := by
  have e : (byRank v σ.size bits)[σ.pairs.place]! = pack bits ((ranked count σ.size σ.pairs.place).flatMap fun e => (v.drop (256 * e)).take 256) := by
    simp [byRank, pl, hv]
  have l := flat_length v count σ.size σ.pairs.place hv
  have m : ∀ x ∈ (ranked count σ.size σ.pairs.place).flatMap fun e => (v.drop (256 * e)).take 256, x < bound := by
    intro x hx
    obtain ⟨e, -, he⟩ := List.mem_flatMap.1 hx
    exact hb x (List.mem_of_mem_drop (List.mem_of_mem_take he))
  generalize ((ranked count σ.size σ.pairs.place).flatMap fun e => (v.drop (256 * e)).take 256) = w at *
  have u := Refine.MoulinUnaided.Wire.unpack_pack (bits := bits) (l := w) fun x hx => (m x hx).trans_le hbits
  rw [l] at u
  have len : (pack bits w).length = 256 * (ranked count σ.size σ.pairs.place).length * bits / 8 := by
    rw [Refine.MoulinUnaided.Wire.length_pack, l, mul_assoc]; omega
  simp only [Sess.ownRank, e, u, need, len, if_true, if_pos m]; rfl
theorem within_once (σ : Sess) (c k k' : ℕ) (a : σ.Owns c k) (b : σ.Owns c k') (h : σ.within k = σ.within k') : k = k' := by
  unfold Sess.within at h
  have h1 := Nat.mod_add_div (k / 256) σ.size; have h2 := Nat.mod_add_div (k' / 256) σ.size
  rw [a.2] at h1; rw [b.2] at h2
  have : k / 256 / σ.size = k' / 256 / σ.size := by omega
  rw [this] at h1; omega

theorem takeSums_closeSums (σ : Sess) (su : List ℕ) (fit : σ.plan.Fits) (two : 2 ≤ σ.size) (few : σ.size ≤ 32) (pl : σ.pairs.place < σ.size)
    (l : su.length = σ.plan.n) (hv : ∀ v ∈ su, v ≤ σ.size * (2 ^ σ.plan.sb - 1)) :
    ∃ τ, takeSums σ (σ.plan.closeSums σ.size su).1 (σ.plan.closeSums σ.size su).2[σ.pairs.place]! = .ok τ := by
  have w := widths two few; have f := fits_small fit
  have p : 0 < 2 ^ σ.plan.sb := by positivity
  have lt : ∀ v ∈ su, v < σ.size * 2 ^ σ.plan.sb := fun v m => (hv v m).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have l1 : ((su.take (256 * σ.plan.last)).map (· % 2 ^ σ.plan.sb)).length = 256 * σ.plan.last := by simp; omega
  have l2 : (su.drop (256 * σ.plan.last)).length = 256 * (σ.plan.samples - σ.plan.last) := by simp; omega
  have b1 : (pack σ.plan.sb ((su.take (256 * σ.plan.last)).map (· % 2 ^ σ.plan.sb))).length = 32 * σ.plan.last * σ.plan.sb := by
    rw [Refine.MoulinUnaided.Wire.length_pack, l1, mul_assoc, mul_assoc]; omega
  have b2 : (pack (σ.plan.sb + qb σ.size) (su.drop (256 * σ.plan.last))).length = 32 * (σ.plan.samples - σ.plan.last) * (σ.plan.sb + qb σ.size) := by
    rw [Refine.MoulinUnaided.Wire.length_pack, l2, mul_assoc, mul_assoc]; omega
  have u1 := Refine.MoulinUnaided.Wire.unpack_pack (bits := σ.plan.sb) (l := (su.take (256 * σ.plan.last)).map (· % 2 ^ σ.plan.sb)) fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ p
  have u2 := Refine.MoulinUnaided.Wire.unpack_pack (bits := σ.plan.sb + qb σ.size) (l := su.drop (256 * σ.plan.last)) fun x hx =>
    (lt x (List.mem_of_mem_drop hx)).trans_le (by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ w.2.2.2.1)
  rw [l1] at u1; rw [l2] at u2
  have o := ownRank_byRank σ ((su.take (256 * σ.plan.last)).map (· / 2 ^ σ.plan.sb)) σ.plan.last (qb σ.size) σ.size pl (by simp; omega)
    (fun x hx => by obtain ⟨y, m, rfl⟩ := List.mem_map.1 hx; exact (Nat.div_lt_iff_lt_mul p).2 (lt y (List.mem_of_mem_take m))) w.2.2.2.1
  have r : ∀ x ∈ (su.take (256 * σ.plan.last)).map (· % 2 ^ σ.plan.sb) ++ su.drop (256 * σ.plan.last), x < σ.size * 2 ^ σ.plan.sb := fun x hx => by
    rcases List.mem_append.1 hx with a | a
    · obtain ⟨y, m, rfl⟩ := List.mem_map.1 a; exact (Nat.mod_le _ _).trans_lt (lt y (List.mem_of_mem_take m))
    · exact lt x (List.mem_of_mem_drop a)
  unfold takeSums Plan.closeSums
  simp only [List.length_append, b1, b2, List.take_left' b1, List.drop_left' b1, u1, u2, o, need, Plan.summed, if_true, if_pos r]
  exact ⟨_, rfl⟩

theorem slots_congr (x y : List Moulin.Fp) (k : ℕ) (e : x.length = y.length) (h : ∀ t < 256, x[256 * (k / 256) + t]! = y[256 * (k / 256) + t]!) :
    (slotsOf x)[k]! = (slotsOf y)[k]! := by
  have f : (fun u : Fin 256 => x[256 * (k / 256) + u.val]!) = fun u : Fin 256 => y[256 * (k / 256) + u.val]! := funext fun u => h u.val u.2
  unfold slotsOf each
  rw [e]
  by_cases c : k < y.length
  · rw [getElem!_pos _ k (by simpa using c), getElem!_pos _ k (by simpa using c), List.getElem_map, List.getElem_map, List.getElem_range]
    exact congrArg (fun g => Moulin.Proof.ntt g (.ofNat 256 (k % 256))) f
  · rw [getElem!_neg _ k (by simpa using c), getElem!_neg _ k (by simpa using c)]
theorem bind_ok {α β : Type} {x : Except glaze_lasting.error.Abort α} {f : α → Except glaze_lasting.error.Abort β} {v} (h : x >>= f = .ok v) : ∃ a, f a = .ok v := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, h⟩
theorem last_stays (σ τ : Sess) (u q : Bytes) (h : takeSums σ u q = .ok τ) (tie : σ.slots = slotsOf (σ.phase.map Int.cast)) (k : ℕ) (hk : σ.plan.last ≤ k / 256) :
    τ.slots[k]! = σ.slots[k]! := by
  obtain ⟨_, h⟩ := bind_ok h; obtain ⟨_, h⟩ := bind_ok h; obtain ⟨qu, h⟩ := bind_ok h
  have e := congrArg Sess.slots (Except.ok.inj h)
  rw [← e, tie]
  refine slots_congr _ _ k (by simp) fun t ht => ?_
  have : ¬ σ.Owns σ.plan.last (256 * (k / 256) + t) := fun o => by have := o.1; omega
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_mapIdx]
  cases σ.phase[256 * (k / 256) + t]? with
  | none => rfl
  | some z => simp only [Option.map_some, if_neg this]

theorem read [glaze_lasting_levers.Ext] : Read := ⟨fun σ v count bits bound pl hv hb hbits => ⟨_, ownRank_byRank σ v count bits bound pl hv hb hbits, fun k hk =>
  (Session.meaning.2.2.2 σ v count pl k hk).resolve_right (by omega)⟩, within_once⟩
theorem passed [glaze_lasting_levers.Ext] : Passed := fun σ fit two few pl => ⟨fun su => takeSums_closeSums σ su fit two few pl, fun c st l hv => by
  have w := widths two few
  have o := ownRank_byRank σ (c.map fun x => (2 * x + σ.size + 2 ^ cb σ.size) / 2 ^ (cb σ.size + 1)) σ.plan.products.length (yb σ.size) (σ.size + 1) pl (by simpa using l)
    (fun x hx => by obtain ⟨v, m, rfl⟩ := List.mem_map.1 hx; exact (ranges σ.size 0 _ v (by omega)).2 (hv v m)) (by omega)
  unfold multiplied Sess.turn closeCarries
  rw [o, need, if_pos st]
  exact ⟨_, rfl⟩⟩
theorem split_sum (q B : ℕ) (X : List ℕ) : q * (X.map fun x => B * x / q).sum + (X.map fun x => B * x % q).sum = B * X.sum := by
  induction X with
  | nil => simp
  | cons y Y ih =>
    have a := Nat.div_add_mod (B * y) q
    simp only [List.map_cons, List.sum_cons, mul_add]
    omega
theorem carry_exact (q B N c : ℕ) (hq : 0 < q) (hB : 0 < B) (z : ℤ) (e : z = q * ((N : ℤ) - 2 * B * c - B)) :
    (N / (2 * B) = c ↔ -((B : ℤ) * q) ≤ z ∧ z < B * q) ∧ (N / (2 * B) = c → z = q * (((N % (2 * B) : ℕ) : ℤ) - B)) := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have m : (2 * B : ℤ) * ((N / (2 * B) : ℕ) : ℤ) + ((N % (2 * B) : ℕ) : ℤ) = N := by exact_mod_cast Nat.div_add_mod N (2 * B)
  have l : ((N % (2 * B) : ℕ) : ℤ) < 2 * B := by exact_mod_cast Nat.mod_lt N (by omega : 0 < 2 * B)
  have p : (0 : ℤ) ≤ ((N % (2 * B) : ℕ) : ℤ) := Int.natCast_nonneg _
  have two : N / (2 * B) = c → z = q * (((N % (2 * B) : ℕ) : ℤ) - B) := fun h => by rw [h] at m; rw [e, ← m]; ring
  refine ⟨⟨fun h => ?_, fun ⟨lo, hi⟩ => ?_⟩, two⟩
  · rw [two h]; constructor <;> nlinarith
  · rw [e] at lo hi
    have lo' : (0 : ℤ) ≤ (N : ℤ) - 2 * B * c := by
      by_contra n; push Not at n; nlinarith
    have hi' : (N : ℤ) - 2 * B * c < 2 * B := by
      by_contra n; push Not at n; nlinarith
    apply Nat.div_eq_of_lt_le
    · have : ((c * (2 * B) : ℕ) : ℤ) ≤ N := by push_cast; linarith
      exact_mod_cast this
    · have : (N : ℤ) < (((c + 1) * (2 * B) : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
theorem carries : Carry := fun b c X T h => by
  have s : (Q : ℤ) * ((X.map fun x => 2 ^ b * x / Q).sum : ℕ) + ((X.map fun x => 2 ^ b * x % Q).sum : ℕ) = 2 ^ b * (T + Q * c) := by
    rw [← h]; exact_mod_cast split_sum Q (2 ^ b) X
  have x := carry_exact Q (2 ^ b) (2 * (X.map fun x => 2 ^ b * x / Q).sum + X.length + 2 ^ b) c (by decide +kernel) (by positivity) (slip b X T) (by
    rw [slip]
    generalize (X.map fun x => 2 ^ b * x / Q).sum = C at *
    generalize (X.map fun x => 2 ^ b * x % Q).sum = R at *
    push_cast; linarith)
  rw [carry, pow_succ, mul_comm (2 ^ b) 2]
  rw [Nat.cast_pow, Nat.cast_ofNat] at x
  exact ⟨x.1, x.2, fun room => carry_right Q (2 ^ b) X.length c (by decide +kernel) X rfl T h (by push_cast; exact room)⟩
theorem decides : Decides := ⟨by decide +kernel, by decide +kernel⟩
theorem some_inv {α β : Type} {t : Option α} {g : α → Go β} {y} (h : (liftM t >>= g).run = some (.ok y)) : ∃ a, (g a).run = some (.ok y) := by
  cases t with
  | none => cases h
  | some a => exact ⟨a, h⟩
theorem stays [glaze_lasting_levers.Ext] : Stays := by
  intro l π p sid dg key x σ h l' dg' y i u q b τ g k hk
  have made : σ.plan = p ∧ σ.slots = slotsOf (σ.phase.map Int.cast) := by
    unfold upload at h
    obtain ⟨_, -, h⟩ := go_inv h; obtain ⟨_, -, h⟩ := go_inv h; dsimp only at h
    iterate 5 obtain ⟨_, h⟩ := some_inv h
    cases h; exact ⟨rfl, rfl⟩
  unfold uploaded at g
  obtain ⟨_, -, g⟩ := go_inv g; obtain ⟨_, -, g⟩ := go_inv g; obtain ⟨t, e, g⟩ := go_inv g; obtain ⟨_, -, g⟩ := go_inv g; obtain ⟨_, g⟩ := some_inv g
  cases g
  exact last_stays σ t u q e made.2 k (made.1 ▸ hk)

end Refine.GlazeLevers.Carried
