import MoulinTables.Statement.Engine.Translator
import MoulinCores.Proof.Circuits.Lifts
import SeedEngine.Proof.PlainWires

/-! # Controls on the program of a batch and on the game around the engine -/
noncomputable section
namespace MoulinTables.Run.Controls
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Frame Frame.Order
open MoulinCores.Run (val total drawn const times Words)
open MoulinCores.Circuits (Bit number root lifted root_square)

/-! ## Pieces that are named too late -/
theorem piece_error (a υ : Fp) : (scaled (a, υ) : ℝ) - 2 ^ 22 * a.val / prime = (υ.val - (2 ^ 22 * a + υ).val) / prime := by
  have m : (2 ^ 22 * a + υ).val = (2 ^ 22 * a.val + υ.val) % prime := by
    rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have := congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod (2 ^ 22 * a.val + υ.val) prime)
  have p0 : (prime : ℝ) ≠ 0 := by norm_num [prime]
  rw [m, scaled]
  push_cast at this
  field_simp
  linarith
/-- **Control.** Let the pieces `r̂_U` be named after the pieces `υ_U` were read. From 1,000 known pieces on, so also at 1,081,574, each family of `υ_U` has pieces
`r̂_U` whose errors pass the bound of Lemma 4. -/
theorem named_late {m : ℕ} (hm : 1000 ≤ m) (υ : Fin m → Fp) (e : ZMod (2 ^ 22)) : ∃ a : Fin m → Fp, ¬ Face.Small ⟨fun U => (a U, υ U), e⟩ := by
  have inv : (2 ^ 22 * 181537617696677 : Fp) = 1 := by decide +kernel
  have last : ((-1 : Fp).val : ℝ) = prime - 1 := by rw [show (-1 : Fp).val = 506115506930880 by decide +kernel]; norm_num [prime]
  have err (t : Fp) : Face.error ⟨fun U => (181537617696677 * (t - υ U), υ U), e⟩ = ((∑ U, (υ U).val : ℝ) - m * t.val) / prime := by
    rw [Face.error, sum_congr rfl fun U _ => piece_error _ _, ← sum_div]
    simp only [← mul_assoc, inv, one_mul, sub_add_cancel, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm' : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have root : √((m : ℝ) + 1) ≤ m / 30 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  by_contra! all
  have a := abs_le.1 (all fun U => 181537617696677 * (0 - υ U))
  have b := abs_le.1 (all fun U => 181537617696677 * (-1 - υ U))
  rw [err] at a b
  rw [last] at b
  rw [ZMod.val_zero, show (prime : ℝ) = 506115506930881 by norm_num [prime]] at a
  rw [show (prime : ℝ) = 506115506930881 by norm_num [prime]] at b
  push_cast at a
  linarith [a.2, b.1]

theorem pr_kind {H σ : Type} {n : ℕ} (w : Words H σ n) (m : Fin (n + 1)) (y : w.R) :
    (w.kind m).pr y = ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (m.val + 1))) (w.pr y) := rfl
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

/-! ## Values of written wires -/
theorem root_even {n : ℕ} {x : ZMod (2 ^ (n + 1))} (h : parity x = 0) : root (MoulinCores.Circuits.square x) = x :=
  Proof.eq_of_square (root_square x).2 ((root_square x).1.trans h.symm)
theorem root_zero {n : ℕ} : root (n := n) 0 = 0 := (congrArg root (by simp [MoulinCores.Circuits.square])).trans (root_even (x := 0) (by simp [parity]))
theorem root_two {n : ℕ} : root (n := n) 2 = -2 := by
  have two : parity (n := n) (-2) = 0 := by
    have := map_neg (ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2)) 2
    rw [map_ofNat, ZMod.castHom_apply, ← ZMod.natCast_val] at this
    exact this.trans (by decide)
  rw [← root_even two]; exact congrArg _ (by unfold MoulinCores.Circuits.square; norm_num)
/-- The lift of a bit in the ring of index `n`, from the pieces `g` and the reply `θ` to the square. -/
def liftAt (s : F.R.Slot) (n : Fin 22) (g : F.Sources → ZMod (2 ^ (n.val + 1))) (θ : F.Values → ZMod (2 ^ (n.val + 1))) : F.Line C C' (.ring n) :=
  times (fun e => Ring.inverse (-1 - 2 * root (θ e))) ((draw s (.ring n) g).add (const s _ fun e => -root (θ e)))
/-- The written lift is this one, in the ring of its root. -/
theorem up_eq (r : F.Root) : upWire (C := C) (C' := C') r = liftAt (slotOf r.item) r.size (·.root r) (· (.square r)) := rfl
section Values
variable (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : F.Values)
theorem wire_times {k : Kind p.Party F.R.Slot} (c : F.Values → k.V) (w : (F.setting C C').Wire k) :
    P.wire (times c w) none h e = k.up (c e) * P.wire w none h e := wire_map P none h e w _
theorem wire_draw {z : F.R.Slot} (s : Sort' p) (g : F.Sources → (F.kind s).V) :
    P.wire (draw (C := C) (C' := C') z s g) none h e = ∑ U, (F.kind s).up (g (h.t U).1) := wire_drawn_none P h e _ _
theorem wire_scale {m : Fin 22} (n : Fin 22) (c : ℤ) (w : F.Line C C' (.ring m)) :
    P.wire (scaleTo n c w) none h e = (c : F.words.R) * P.wire w none h e := wire_map P none h e w _
theorem wire_lift (s n g θ) : P.wire (liftAt (C := C) (C' := C') s n g θ) none h e =
    F.words.alg ((Ring.inverse (-1 - 2 * root (θ e))).val * (∑ U, (g (h.t U).1).val + (-root (θ e)).val)) := by
  rw [liftAt, wire_times, wire_add_none, wire_draw, map_mul, map_add, Nat.cast_sum, map_sum]
  exact congrArg _ (congrArg _ (wire_public P none h e _ _))
theorem lift_nat (s n g θ) {x y : ZMod (2 ^ (n.val + 1))} {k : ℕ} (hx : Ring.inverse (-1 - 2 * root (θ e)) = x) (hy : -root (θ e) = y)
    (hk : ∑ U, (g (h.t U).1).val = k) : P.wire (liftAt (C := C) (C' := C') s n g θ) none h e = F.words.alg (x.val * (k + y.val)) := by
  rw [wire_lift, hx, hy, hk]
/-- In its own ring the lift is the lifted bit. -/
theorem pr_lift (s n g θ) : (F.words.kind n).pr (P.wire (liftAt (C := C) (C' := C') s n g θ) none h e) = lifted (∑ U, g (h.t U).1) (θ e) := by
  rw [wire_lift]
  rw [pr_kind, F.words.pr_alg, lifted, mul_comm (_ - _), sub_eq_add_neg (∑ U, g (h.t U).1)]
  simp only [map_mul, map_add, map_natCast, Nat.cast_sum, map_sum, ZMod.natCast_zmod_val]
theorem up_zero {r : F.Root} (z : ∀ U, (h.t U).1.root r = 0) (he : e (.square r) = 0) : P.wire (upWire r) none h e = 0 := by
  rw [up_eq, wire_lift]
  simp [z, he, root_zero]
theorem wire_bit (l : F.Lifted) : P.wire (bitWire l) none h e =
    (F.words.kind _).up (ZMod.val (n := 2) (e (.lifted l))) +
      (F.words.kind (Root.mask l).size).up (1 - 2 * ZMod.val (n := 2) (e (.lifted l))) * P.wire (upWire (.mask l)) none h e := by
  rw [bitWire, wire_add_none, wire_times]
  exact congrArg (· + _) (wire_public P none h e _ _)
end Values
/-- The hand with these streams, and zeros on lasting wires. -/
def plain (P : (F.setting C C').Program) (t : F.Streams) : (F.setting C C').Hand := ⟨t, fun s c => (P.reads s c).map fun _ => 0, 0, 0⟩
theorem plain_values (P : (F.setting C C').Program) (t : F.Streams) : P.Values (plain P t) :=
  ⟨fun _ _ => ⟨zero_mem _, rfl⟩, fun _ _ => zero_mem _⟩

/-! ## Lifts -/
/-- A value of the ring, read modulo `2^16`. -/
def narrowed (y : F.words.R) : ZMod (2 ^ 16) := (F.words.kind 15).pr y
theorem parity_top (n : Fin 22) (e : n = 21) : parity (n := n) 0 = 0 ∧ parity (n := n) 1 = 1 := by
  subst e; decide +kernel
theorem lift_top {H σ ι : Type} [Fintype ι] (w : Words H σ 21) (n : Fin 22) (e : n = 21) (r : ι → ZMod (2 ^ (n.val + 1)))
    (two : ∀ {β : Type} [AddCommMonoid β] (g : _ → β), g 0 = 0 → ∑ V, g (r V) = g 1 + g 1) {x y}
    (hx : HEq x (MoulinCores.Circuits.square (2 : ZMod (2 ^ 22)))) (hy : (w.kind n).pr y = lifted (∑ V, r V) x) : w.pr y = 0 := by
  subst e
  obtain rfl := eq_of_heq hx
  refine (RingHom.congr_fun ZMod.castHom_self (w.pr y) :).symm.trans (hy.trans ?_)
  rw [show ∑ V, r V = 2 from (two id rfl).trans one_add_one_eq_two, lifted, root_even (n := 21) (by decide +kernel), sub_self, zero_mul]
/-- **Control.** Let two sets give the piece 1 under the mask of a bit of `E_lo`, and all others 0. The mask is the bit 0, and so is its lift on the true
reply to the square. With no lift, the parities of the pieces sum to 2 modulo `2^22`. -/
theorem unlifted (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : F.Values) (a : F.Index) {U U' : Sets p.Party p.f} (ne : U ≠ U')
    (ht : ∀ V, (h.t V).1.root (.mask (.low a 0)) = if V = U ∨ V = U' then 1 else 0) (he : e (.square (.mask (.low a 0))) = MoulinCores.Circuits.square (2 : ZMod (2 ^ 22))) :
    F.prE (P.wire (parityWire (.mask (.low a 0))) none h e) = 0 ∧ F.words.pr (P.wire (upWire (.mask (.low a 0))) none h e) = 0 ∧
    F.words.pr (P.wire (draw (C := C) (C' := C') (F.kitSlot a) (.ring 21) fun t => ((parity (t.root (.mask (.low a 0)))).val : ZMod (2 ^ 22))) none h e) = 2 := by
  have two {β : Type} [AddCommMonoid β] (g : ZMod (2 ^ ((.mask (.low a 0) : F.Root).size.val + 1)) → β) (g0 : g 0 = 0) :
      ∑ V, g ((h.t V).1.root (.mask (.low a 0))) = g 1 + g 1 := by
    rw [← sum_pair (f := fun _ => g 1) ne, ← sum_subset (subset_univ {U, U'}) fun V _ hV => ?_]
    · exact sum_congr rfl fun V hV => by rw [ht, if_pos (by simpa using hV)]
    · rw [ht, if_neg (by simpa using hV)]; exact g0
  obtain ⟨p0, p1⟩ := parity_top (.mask (.low a 0) : F.Root).size rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [parityWire, wire_draw, map_sum]
    exact (sum_congr rfl fun V _ => F.bits.pr_up _).trans ((two parity p0).trans (by rw [p1]; rfl))
  · rw [up_eq]
    exact lift_top _ (.mask (.low a 0) : F.Root).size rfl _ two (heq_of_eq he) (pr_lift P h e _ (.mask (.low a 0) : F.Root).size _ _)
  · rw [wire_draw, ← show (F.words.kind 21).pr _ = F.words.pr _ from (RingHom.congr_fun ZMod.castHom_self (F.words.pr _) :), map_sum]
    exact (sum_congr rfl fun V _ => (F.words.kind 21).pr_up _).trans
      ((two (fun x => ((parity x).val : ZMod (2 ^ 22))) (by rw [p0]; decide +kernel)).trans (by rw [p1]; decide +kernel))
theorem inverse_eq {R : Type} [CommRing R] {x y : R} (h : x * y = 1) : Ring.inverse x = y := Ring.inverse_unit (Units.mkOfMulEqOne x y h)
/-- The index of the ring modulo `2^12`. -/
def eleven : Fin 22 := ⟨11, by decide⟩
abbrev Twelve := ZMod (2 ^ (eleven.val + 1))
theorem small_ring {n : ℕ} (hn : n = 11) :
    Ring.inverse (-1 - 2 * root (2 : ZMod (2 ^ (n + 1)))) = 2731 ∧ -root (2 : ZMod (2 ^ (n + 1))) = 2 ∧
    ((8193 : ℕ) : ZMod (2 ^ (n + 1))) = 1 ∧ (1 : ZMod (2 ^ (n + 1))).val = 1 ∧
      ((2731 : ZMod (2 ^ (n + 1))).val * ((1 : ℕ) + (2 : ZMod (2 ^ (n + 1))).val) : ZMod (2 ^ (21 + 1))) = (8193 : ℕ) := by
  subst hn
  exact ⟨by rw [root_two]; exact inverse_eq (by decide +kernel), by rw [root_two, neg_neg], by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem pr_nat (n : Fin 22) (k : ℕ) : (F.words.kind n).pr (F.words.alg k) = (k : ZMod (2 ^ (n.val + 1))) := by rw [pr_kind, F.words.pr_alg, map_natCast]
theorem narrowed_nat (k : ℕ) : narrowed (F.words.alg k) = k := pr_nat 15 k
/-- **Control.** Let the sign of a place of the narrow part be drawn and lifted modulo `2^12` alone, with one piece 1 and the true reply 2 to its square. The
lift is the bit 1 modulo `2^12` and 8,193 modulo `2^16`, and `m - 31 s` lies outside `[-31, 31]` there for each value `m` in `[0, 31]` of the five lifted bits. -/
theorem short_sign (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : F.Values) (s : F.R.Slot) (g : F.Sources → Twelve)
    (U : Sets p.Party p.f) (ht : ∀ V, g (h.t V).1 = if V = U then 1 else 0) :
    let y := P.wire (liftAt (C := C) (C' := C') s eleven g fun _ => 2) none h e
    MoulinCores.Circuits.square (1 : Twelve) = 2 ∧ (F.words.kind eleven).pr y = 1 ∧ narrowed y = 8193 ∧
      ∀ m : Fin 32, 31 < |((m.val : ZMod (2 ^ 16)) - 31 * narrowed y).valMinAbs| := by
  intro y
  obtain ⟨r1, r2, r3, r4, r5⟩ := small_ring (n := eleven.val) rfl
  have s1 : ∑ V, (g (h.t V).1).val = 1 := by
    rw [Fintype.sum_eq_single U fun V hV => by rw [ht, if_neg hV]; simp, ht, if_pos rfl]; exact r4
  have hy : y = F.words.alg (8193 : ℕ) :=
    (lift_nat P h e s eleven g (fun _ => 2) r1 r2 s1).trans (congrArg _ r5)
  have n : narrowed y = 8193 := by rw [hy, narrowed_nat, Nat.cast_ofNat]
  refine ⟨by unfold MoulinCores.Circuits.square; norm_num, ?_, n, ?_⟩
  · rw [hy, pr_nat]; exact r3
  · rw [n]; decide +kernel
/-- **Control.** Let all pieces of the sign of a narrow place be zero, so that the true reply to its square is 0. The false reply 2 passes the public test.
On it `m - 31 s` lies outside `[-31, 31]` for each value `m` in `[0, 31]` of the five lifted bits. -/
theorem false_square (P : (F.setting C C').Program) (h : (F.setting C C').Hand) {a : F.Index} {i} (z : ∀ U, (h.t U).1.root (.sign a (.inr i)) = 0)
    {e : F.Values} (he : e (.square (.sign a (.inr i))) = (2 : ZMod (2 ^ 16))) : parity (n := 15) (e (.square (.sign a (.inr i)))) = 0 ∧
    ∀ m : Fin 32, 31 < |((m.val : ZMod (2 ^ 16)) - 31 * narrowed (P.wire (upWire (.sign a (.inr i))) none h e)).valMinAbs| := by
  refine ⟨he ▸ (by decide +kernel : parity (n := 15) 2 = 0), ?_⟩
  have inv : Ring.inverse (-1 - 2 * -2 : ZMod (2 ^ (15 + 1))) = 43691 :=
    Ring.inverse_unit (⟨_, 43691, by decide +kernel, by decide +kernel⟩ : (ZMod (2 ^ (15 + 1)))ˣ)
  have : narrowed (P.wire (upWire (.sign a (.inr i))) none h e) = 21846 := by
    refine (pr_lift P h e _ 15 _ _).trans ?_
    refine (congrArg₂ (lifted (n := 15)) (sum_eq_zero fun U _ => z U) he).trans ?_
    rw [lifted, root_two, inv]; decide +kernel
  rw [this]
  exact (by decide +kernel : ∀ m : Fin 32, 31 < |((m.val : ZMod (2 ^ 16)) - 31 * 21846).valMinAbs|)

/-! ## Covered places and the order -/
/-- The program with another role at one place. -/
def recast (P : (F.setting C C').Program) (x : F.Spot) (r : (F.setting C C').Role (F.kind x.sort)) : (F.setting C C').Program :=
  { P with role := update P.role x r }
theorem role_recast (P : (F.setting C C').Program) (x r) : (recast P x r).role x = r := by
  unfold recast; simp
theorem truth_opened (P : (F.setting C C').Program) {x : F.Spot} {S φ how} (hx : P.role x = .opened S φ how) (h y e) : P.truth h y e x =
    (F.kind x.sort).pr ((φ.prods.map fun t => P.wire t.1 none h (P.before (P.round x) e) * P.wire t.2 none h (P.before (P.round x) e)).sum +
      (φ.lin.map fun w => P.wire w none h (P.before (P.round x) e)).sum) := by
  rw [Program.truth, Program.masked, hx]
  exact congrArg _ ((sub_zero _).trans (form_one ..))
theorem up_nil (n : Fin 22) : (F.words.kind n).up 0 = 0 := by
  change F.words.alg (ZMod.val (n := 2 ^ (n.val + 1)) 0) = 0
  rw [ZMod.val_zero, Nat.cast_zero, map_zero]
/-- `e_o`, if all pieces and replies to squares are zero but for the mask of the lowest bit of `E_lo`, and the higher bits of `E_lo` opened as zeros. -/
theorem difference_eq (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : F.Values) (a : F.Index)
    (z : ∀ U, (h.t U).1.mask a = 0 ∧ (h.t U).1.round a = 0 ∧ ∀ r ≠ Root.mask (.low a 0), (h.t U).1.root r = 0) (sq : ∀ r, e (.square r) = 0)
    (up : ∀ b ≠ 0, e (.lifted (.low a b)) = 0) :
    ((differenceForm a).lin.map fun w => P.wire w none h e).sum = -P.wire (bitWire (.low a 0)) none h e := by
  rw [differenceForm, List.cons_append, List.map_cons, List.sum_cons, wire_draw, sum_eq_zero fun U _ => ?_, zero_add, List.map_append, List.sum_append,
    List.sum_eq_zero, zero_add, List.map_map, List.finRange_succ, List.map_cons, List.sum_cons, List.sum_eq_zero, add_zero, comp, wire_scale]
  · simp
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    rw [comp, wire_scale, wire_bit, up _ c.succ_ne_zero, up_zero P h e (fun U => (z U).2.2 _ (by simp [c.succ_ne_zero])) (sq _), mul_zero, add_zero,
      ZMod.val_zero, Nat.cast_zero, up_nil, mul_zero]
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hw
    rw [wire_scale, up_zero P h e (r := .cell a c) (fun U => (z U).2.2 _ (by simp)) (sq _), mul_zero]
  · rw [(z U).1, (z U).2.1, show scaled (0, 0) = 0 by decide +kernel, Nat.cast_zero, neg_zero]
    exact up_nil 21
theorem up_one : (F.words.kind 21).up 1 = 1 := by
  change F.words.alg (ZMod.val (n := 2 ^ (21 + 1)) 1) = 1
  rw [show ZMod.val (n := 2 ^ (21 + 1)) 1 = 1 by decide +kernel, Nat.cast_one, map_one]
theorem up_unit (n : Fin 22) : (F.words.kind n).up 1 = 1 := by
  have : Fact (1 < 2 ^ (n.val + 1)) := ⟨Nat.one_lt_two_pow n.val.succ_ne_zero⟩
  change F.words.alg (ZMod.val (n := 2 ^ (n.val + 1)) 1) = 1
  rw [ZMod.val_one, Nat.cast_one, map_one]
theorem apart_top (n : Fin 22) (e : n = 21) {y y' : F.words.R} (h : (F.words.kind n).pr y = lifted (n := n.val) (-1) (0 : (F.words.kind n).V))
    (h' : (F.words.kind n).pr y' = lifted (n := n.val) 0 (0 : (F.words.kind n).V)) :
    (F.words.kind 21).pr (-y) ≠ (F.words.kind 21).pr (-y') := by
  subst e
  rw [map_neg, map_neg, h, h', lifted, lifted, show root (n := 21) _ = 0 from root_zero, mul_zero, sub_zero, sub_zero, inverse_eq (y := -1) (by simp)]
  exact (by decide +kernel : ¬ (-(-1 * -1) : ZMod (2 ^ (21 + 1))) = -(0 * -1))
theorem neg_one_ne : (F.words.kind 21).pr (0 + -1) ≠ (F.words.kind 21).pr (0 + -0) := by
  rw [zero_add, neg_zero, add_zero, map_zero, map_neg, pr_kind, F.words.one, map_one]
  exact (by decide +kernel : (-1 : ZMod (2 ^ (21 + 1))) ≠ 0)
theorem before_zero (P : (F.setting C C').Program) (r) {e : F.Values} {x} (h : e x = 0) : P.before r e x = 0 := by
  unfold Program.before; rw [h, ite_self]

/-- **Control.** If `e_o` is marked as a fixed place, the rule on fixed places fails under each matching. Its true reply reads the replies of the bits of `E_lo`. -/
theorem fixed_difference {a : F.Index} (ha : a.val < o.kits) (S) (M : (F.setting C C').Matching) :
    ¬ (recast (o.program L) (.difference a) (.opened S (differenceForm a) .fixed)).Unread M := fun u => by
  let P := recast (o.program L) (.difference a) (.opened S (differenceForm a) .fixed)
  let h := plain P fun _ => (default, 0)
  have has : o.Has (false, a) := ha
  have e := (u.1 h h (plain_values P _) ⟨rfl, rfl, rfl, rfl⟩).1 0 0 (update 0 (.lifted (.low a 0)) (1 : Bit)) 0 (.difference a) ⟨S, _, role_recast ..⟩
  have lt : P.round (.lifted (.low a 0)) < P.round (.difference a) := by
    change ite (o.Has (false, a)) _ _ < ite (o.Has (false, a)) _ _
    rw [if_pos has, if_pos has]; exact Nat.lt_succ_self _
  have z (U) : (h.t U).1.mask a = 0 ∧ (h.t U).1.round a = 0 ∧ ∀ r ≠ Root.mask (.low a 0), (h.t U).1.root r = 0 := ⟨rfl, rfl, fun _ _ => rfl⟩
  have sq (r) : update (0 : F.Values) (.lifted (.low a 0)) (1 : Bit) (.square r) = 0 := update_of_ne (by simp) ..
  rw [truth_opened P (role_recast ..), truth_opened P (role_recast ..),
    difference_eq P h _ a z (fun r => before_zero P _ (sq r)) (fun b hb => before_zero P _ (update_of_ne (by simpa using hb) ..)),
    difference_eq P h _ a z (fun _ => before_zero P _ rfl) (fun _ _ => before_zero P _ rfl), wire_bit, wire_bit,
    up_zero P h _ (fun _ => rfl) (before_zero P _ (sq _)), up_zero P h _ (fun _ => rfl) (before_zero P _ rfl)] at e
  have one : P.before (P.round (.difference a)) (update 0 (.lifted (.low a 0)) (1 : Bit)) (.lifted (.low a 0)) = (1 : Bit) := by
    simp only [Program.before, update_self, if_pos lt]
  rw [one, before_zero P _ (e := 0) rfl, mul_zero, mul_zero, add_zero, add_zero, show ZMod.val (n := 2) (1 : Bit) = 1 from rfl, Nat.cast_one, up_unit,
    ZMod.val_zero, Nat.cast_zero, up_nil] at e
  exact neg_one_ne e

/-- Streams that are zero but for the sources `g v` of `C⁺`. -/
def hiddenAs (g : F.Sources) : F.Streams := update (fun _ => (default, 0)) C' (g, 0)
theorem hiddenAs_self (g : F.Sources) : hiddenAs (C' := C') g C' = (g, 0) := update_self ..
theorem hiddenAs_known (g g' : F.Sources) : known (G := F.setting C C') (hiddenAs (C' := C') g) = known (hiddenAs (C' := C') g') := funext fun U => by
  by_cases e : U = C'
  · simp only [known, Frame.plus_eq, if_pos e]
  · simp only [known, Frame.plus_eq, if_neg e, hiddenAs, update_of_ne e]
theorem hiddenAs_root (g : F.Sources) (r) : ∑ U, (hiddenAs (C' := C') g U).1.root r = g.root r := by
  rw [Fintype.sum_eq_single C' fun U e => by rw [hiddenAs, update_of_ne e]; rfl, hiddenAs_self]

/-- **Control.** If `r` is left out of the place that opens `u - r`, this place is not one to one in its matched piece, so rule (W2) fails under the written matching. -/
theorem bare_cover {a : F.Index} (ha : a.val < o.nonces) (c S) :
    ¬ (recast (o.program L) (.cover a c) (.opened S ⟨(coverForm a c).prods, []⟩ .covered)).Ordered (matching (o.program L)) := fun u => by
  let P := o.program L
  let g (v : Short) : F.Sources := { (default : F.Sources) with r := Pi.single a (Pi.single c v) }
  have z (v U) : (hiddenAs (C' := C') (g v) U).1.root = 0 := by
    by_cases e : U = C'
    · rw [e, hiddenAs_self]; rfl
    · rw [hiddenAs, update_of_ne e]; rfl
  have key := u (plain P (hiddenAs (g 0))) (plain P (hiddenAs (g 1))) 0 0 (.cover a c) (plain_values P _) ⟨hiddenAs_known _ _, ?_, rfl, rfl⟩ rfl
    (by rw [Program.Matched, role_recast]; trivial) ?_
  · have zero (v) : (recast P (.cover a c) (.opened S ⟨(coverForm a c).prods, []⟩ .covered)).truth (plain P (hiddenAs (C' := C') (g v))) 0 0 (.cover a c) = 0 := by
      rw [truth_opened _ (role_recast ..), List.map_nil, List.sum_nil, add_zero, List.sum_eq_zero, map_zero]
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      simp only [coverForm, List.mem_append, List.mem_map] at hy
      rcases hy with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> rw [wire_times, wire_last] <;> exact (congrArg (· * _) (mul_zero _)).trans (zero_mul _)
    have := key.1 ((zero 0).trans (zero 1).symm)
    change (hiddenAs (C' := C') (g 0) C').1.r a c = (hiddenAs (C' := C') (g 1) C').1.r a c at this
    rw [hiddenAs_self, hiddenAs_self] at this
    simp only [g, Pi.single_eq_same] at this
    revert this; decide +kernel
  · simp only [matching, plain, z]
    simp only [hiddenAs_self, g]
    congr 2
    funext b
    by_cases e : b = a
    · subst e
      funext c'
      have : (o.program L).Opens (.cover b c') .covered := ⟨_, _, if_pos ha⟩
      rw [if_pos this, if_pos this]
    · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e]
  · intro x _ lt
    rcases x with _ | _ | _ | _ | _ | _ | ⟨a', c'⟩ | _ <;> simp only [matching, plain, z, hiddenAs_self]
    simp only [g]
    by_cases e : a' = a
    · subst e; exact absurd lt (lt_irrefl _)
    · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e]

/-- **Control.** If no place stands before `e_o` in the order, rule (W2) fails. The true reply of `e_o` reads the bits under the masks of `E_lo`. -/
theorem unordered {a : F.Index} (ha : a.val < o.kits) (rank : F.Spot → ℕ) (first : rank (.difference a) = 0) :
    ¬ (o.program L).Ordered { matching (o.program L) with rank := rank } := fun u => by
  let P := o.program L
  let g (v : ZMod (2 ^ ((Root.mask (F := F) (.low a 0)).size.val + 1))) : F.Sources := { (default : F.Sources) with root := update (β := fun r : F.Root => ZMod (2 ^ (r.size.val + 1))) 0 (.mask (.low a 0)) v }
  have has : o.Has (false, a) := ha
  have role : P.role (.difference a) = .opened (L.panel (.difference a)) (differenceForm a) .covered := if_pos has
  have off (v r) (hr : r ≠ Root.mask (.low a 0)) : (g v).root r = 0 := update_of_ne hr ..
  have here (v) : (g v).root (.mask (.low a 0)) = v := by simp only [g, update_self]
  have z (v U) : (hiddenAs (C' := C') (g v) U).1.mask a = 0 ∧ (hiddenAs (C' := C') (g v) U).1.round a = 0 ∧
      ∀ r ≠ Root.mask (.low a 0), (hiddenAs (C' := C') (g v) U).1.root r = 0 := by
    by_cases e : U = C'
    · rw [e, hiddenAs_self]; exact ⟨rfl, rfl, off v⟩
    · rw [hiddenAs, update_of_ne e]; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  have any (v v') (rest) := u (plain P (hiddenAs (g v))) (plain P (hiddenAs (g v'))) 0 0 (.difference a) (plain_values P _) ⟨hiddenAs_known _ _, rest, rfl, rfl⟩ rfl
    (by rw [Program.Matched, role]; trivial) fun x _ lt => absurd (lt.trans_eq first) (Nat.not_lt_zero _)
  have key := any (-1) 0 ?_
  · have b (x) : P.before (P.round (.difference a)) 0 x = 0 := before_zero P _ rfl
    have value (v) : P.truth (plain P (hiddenAs (C' := C') (g v))) 0 0 (.difference a) = (F.words.kind 21).pr
        (-P.wire (upWire (.mask (.low a 0))) none (plain P (hiddenAs (C' := C') (g v))) (P.before (P.round (.difference a)) 0)) := by
      rw [truth_opened P role, difference_eq P _ _ a (z v) (fun _ => b _) (fun _ _ => b _), wire_bit, b, ZMod.val_zero, Nat.cast_zero, up_nil, mul_zero,
        sub_zero, zero_add, up_unit, one_mul]
      exact congrArg _ (zero_add _)
    have lift (v) := (pr_lift P (plain P (hiddenAs (C' := C') (g v))) (P.before (P.round (.difference a)) 0)
      (F.kitSlot a) (Root.mask (F := F) (.low a 0)).size (·.root (.mask (.low a 0))) (· (.square (.mask (.low a 0))))).trans
      (congrArg₂ lifted ((hiddenAs_root _ _).trans (here v)) (b (.square (.mask (.low a 0)))))
    have same := key.2 (by simp only [matching, plain, fun v U b => (z v U).2.2 (.cell a b) (by simp)])
    rw [value, value, up_eq] at same
    exact apart_top (Root.mask (F := F) (.low a 0)).size rfl (lift _) (lift _) same
  · have sq : MoulinCores.Circuits.square (-1 : ZMod (2 ^ ((Root.mask (F := F) (.low a 0)).size.val + 1))) = MoulinCores.Circuits.square 0 := by unfold MoulinCores.Circuits.square; ring
    generalize (-1 : ZMod (2 ^ ((Root.mask (F := F) (.low a 0)).size.val + 1))) = v at sq ⊢
    simp only [matching, plain, hiddenAs_self]
    congr 2
    funext r
    by_cases e : r = .mask (.low a 0)
    · subst e
      have : (o.program L).Opens (.lifted (.low a 0)) .covered := ⟨_, _, if_pos has⟩
      simp only [if_pos this]
      exact (congrArg MoulinCores.Circuits.square ((hiddenAs_root _ _).trans (here _))).trans
        (sq.trans (congrArg MoulinCores.Circuits.square ((hiddenAs_root _ _).trans (here _))).symm)
    · cases r <;> simp only [fun v => off v _ e, fun v U => (z v U).2.2 _ e]

/-! ## Refusals -/
section Refusals
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (N : ℕ) (E : Ports F C C' Q A Z β B) (key : Key) (υ : F.Dg → F.Rounds)
/-- **Rule of the game.** The pieces `υ_U` cannot be read before the other streams are named. Once they are named, a later naming changes nothing. -/
theorem read_waits (s : F.Home) : (¬ s.fixed → ∀ rid, turn N E key υ (.read rid) s = pure (none, s)) ∧
    (s.fixed → ∀ k, turn N E key υ (.fix k) s = pure ((), s)) :=
  ⟨fun h _ => congrArg (fun y => pure (y, s)) (if_neg fun e => h e.1), fun h _ => if_pos h⟩
end Refusals
/-- **Rule of the game.** A batch with a nonce is refused, in the engine and in its functionality, while a coefficient of the key was not stored in some slot at the
party's salt. In the game a salt follows the stored key, so this rule never decides there. -/
theorem no_key (X : F.Rules C C') (hn : 0 < o.nonces) {j} {s : (F.setting C C').Real} {s' : (F.setting C C').Func} {i : F.R.Slot × Entry}
    (h : s.stood j (.ring 16) i = none) (h' : s'.stood j (.ring 16) i = none) :
    engine X.profile (.start j (.inl o) ()) s = pure (none, s) ∧ user X.profile (.start j (.inl o) ()) s' = pure (none, s') := by
  by_cases e : o.Fits
  · have : X.profile.parse (.inl o) = some ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩ := if_pos e
    simp only [engine, user, this]
    exact ⟨if_neg fun f => Option.isSome_iff_ne_none.1 (f.2.2.2.1 (.ring 16) i ⟨hn, rfl⟩) h,
      if_neg fun f => Option.isSome_iff_ne_none.1 (f.2.2.2.1 (.ring 16) i ⟨hn, rfl⟩) h'⟩
  · have : X.profile.parse (.inl o) = none := if_neg e
    simp only [engine, user, this, and_self]

end MoulinTables.Run.Controls
