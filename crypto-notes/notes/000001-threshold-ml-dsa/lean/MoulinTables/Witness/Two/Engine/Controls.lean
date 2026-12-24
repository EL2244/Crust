import MoulinTables.Statement.Two.Engine.Translator
import MoulinTables.Witness.Engine.Controls

/-! # Controls on the program of a batch in two rounds and on the game around the engine -/
noncomputable section
namespace MoulinTables.Two.Run.Controls
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain _root_.MoulinTables.Two.Run.Frame _root_.MoulinTables.Two.Run.Frame.Order
open MoulinCores.Run (val total drawn const times Words)
open MoulinCores.Circuits (Bit number root lifted root_square)
open MoulinTables.Run.Controls (pr_kind root_even root_zero root_two inverse_eq eleven Twelve small_ring)
open MoulinCores (Chal)

/-! ## Pieces that are named too late -/
theorem slip_eq {a : ℕ} [NeZero a] (b : ℕ) (x υ : ZMod a) : slip b (x, υ) = (υ.val - (b * x + υ).val) / a := by
  have m : (b * x + υ).val = (b * x.val + υ.val) % a := by
    rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have := congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod (b * x.val + υ.val) a)
  have p0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne a)
  rw [m, slip, scaled]
  push_cast at this
  field_simp
  linarith
theorem modulus_facts (m : ℕ) : 95041567 ≤ modulus m ∧ (2 ^ 22).Coprime (modulus m) := by
  unfold modulus primes; split <;> exact ⟨by decide, by decide +kernel⟩
/-- **Control.** Let the pieces `r̂_U` be named after the pieces `υ_U` were read. From 8,000 known pieces on, so also at 1,081,574, each family of `υ_U` has known pieces
whose summed error passes the bound `scatter` at all challenges. Nothing is shown at 119 pieces. -/
theorem named_late {r : Row} {m : ℕ} (hm : 8000 ≤ m) (υ : Fin m → Piece r m) (e : Opened r) :
    ∃ x : Fin m → Piece r m, ∀ c, ¬ Cover.Small ⟨x, υ, e⟩ c := by
  obtain ⟨big, co⟩ := modulus_facts m
  obtain ⟨u, inv⟩ := ((ZMod.isUnit_iff_coprime _ _).2 co).exists_right_inv
  have M : (95041567 : ℝ) ≤ modulus m := by exact_mod_cast big
  have last : ((-1 : Fm m).val : ℝ) = modulus m - 1 := by
    rw [ZMod.neg_val, if_neg, ZMod.val_one'' (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    exact fun h => absurd ((ZMod.val_one'' (by omega)).symm.trans ((congrArg ZMod.val h).trans ZMod.val_zero)) one_ne_zero
  let x (t : Fm m) (U : Fin m) : Piece r m := (0, 0, u * (t - (υ U).2.2))
  let y : ℝ := ∑ U, (x 0 U).error (υ U) 0
  have none {a : ℕ} [NeZero a] (v : ZMod a) : slip (modulus m) (0, v) = 0 := by
    simp [slip, scaled, Nat.div_eq_of_lt (ZMod.val_lt v)]
  have err (t : Fm m) (c) : ∑ U, (x t U).error (υ U) c = y + m * t.val / modulus m / 2 ^ 22 := by
    have one (t : Fm m) (U) : slip (2 ^ 22) ((x t U).2.2, (υ U).2.2) = (((υ U).2.2.val : ℝ) - t.val) / modulus m := by
      rw [slip_eq, ← mul_assoc, inv, one_mul, sub_add_cancel]
    have step (U : Fin m) : (x t U).error (υ U) c = (x 0 U).error (υ U) 0 + t.val / modulus m / 2 ^ 22 := by
      rw [Piece.error, Piece.error, one, one, ZMod.val_zero]
      simp only [x, Pi.zero_apply, none, weigh, mul_zero, sum_const_zero]; push_cast; ring
    rw [sum_congr rfl fun U _ => step U, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hm' : (8000 : ℝ) ≤ m := by exact_mod_cast hm
  have wide : scatter m ≤ 10.9 * (m / 89 * (3.95 / 2 ^ 22)) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (by norm_num)
    rw [mul_pow]
    refine mul_le_mul (by nlinarith) (le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) M 2))) (by norm_num)) (by positivity) (by positivity)
  by_contra! all
  obtain ⟨c, a⟩ := all (x 0)
  obtain ⟨c', b⟩ := all (x (-1))
  replace a := abs_le.1 a
  replace b := abs_le.1 b
  rw [err] at a b
  rw [last] at b
  have : 0.99 * m ≤ m * (modulus m - 1 : ℝ) / modulus m := by rw [le_div_iff₀ (by linarith)]; nlinarith
  simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero] at a
  have h := a.1; have h' := b.2
  norm_num at wide h' ⊢
  linarith

/-- The lowest bit of `E_lo`. -/
abbrev lowest (r : Row) : Fin r.lowBits := ⟨0, by cases r <;> decide⟩
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

/-! ## Values of written wires -/
/-- The lift of a bit in the ring of index `n`, from the pieces `g` and the reply `θ` to the square. -/
def liftAt (s : F.R.Slot) (n : Fin 22) (g : F.Sources → ZMod (2 ^ (n.val + 1))) (θ : F.Values → ZMod (2 ^ (n.val + 1))) : F.Line C C' (.ring n) :=
  times (fun e => Ring.inverse (-1 - 2 * root (θ e))) ((draw s (.ring n) g).add (const s _ fun e => -root (θ e)))
/-- The written lift is this one, in the ring of its root. -/
theorem up_eq (r : F.Root) : upWire (C := C) (C' := C') r = liftAt (F.slot r.index) r.size (·.root r) (· (.square r)) := rfl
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
/-- A value of the ring, read modulo `2^(n - 1)`. -/
def narrowed (y : F.words.R) : ZMod (2 ^ (p.row.narrowTop.val + 1)) := (F.words.kind p.row.narrowTop).pr y
theorem narrow_cases (r : Row) : r.narrowTop.val = 15 ∨ r.narrowTop.val = 16 := by cases r <;> simp [Row.narrowTop]
theorem pr_upWire (P : (F.setting C C').Program) (h e) (r : F.Root) :
    (F.words.kind r.size).pr (P.wire (upWire r) none h e) = lifted (∑ U, (h.t U).1.root r) (e (.square r)) := pr_lift P h e _ _ _ _
theorem pr_top {n : Fin 22} (hn : n = 21) {y} (h0 : (F.words.kind n).pr y = (0 : ZMod (2 ^ (n.val + 1)))) : F.words.pr y = 0 := by
  subst hn
  exact (RingHom.congr_fun ZMod.castHom_self (F.words.pr y) :).symm.trans h0
theorem two_pieces {ι : Type} [Fintype ι] {n : Fin 22} (hn : n = 21) {U U' : ι} (ne : U ≠ U') {ϱ : ι → ZMod (2 ^ (n.val + 1))}
    [∀ V, Decidable (V = U ∨ V = U')] (ht : ∀ V, ϱ V = if V = U ∨ V = U' then 1 else 0) {θ : ZMod (2 ^ (n.val + 1))}
    (he : HEq θ (MoulinCores.Circuits.square (2 : ZMod (2 ^ 22)))) :
    ∑ V, parity (ϱ V) = 0 ∧ lifted (∑ V, ϱ V) θ = 0 ∧ ∑ V, ((parity (ϱ V)).val : ZMod (2 ^ 22)) = 2 := by
  subst hn
  have two {β : Type} [AddCommMonoid β] (g : ZMod (2 ^ 22) → β) (g0 : g 0 = 0) : ∑ V, g (ϱ V) = g 1 + g 1 := by
    rw [← sum_pair (f := fun _ => g 1) ne, ← sum_subset (subset_univ {U, U'}) fun V _ hV => ?_]
    · exact sum_congr rfl fun V hV => by rw [ht, if_pos (by simpa using hV)]
    · rw [ht, if_neg (by simpa using hV)]; exact g0
  refine ⟨(two (parity (n := 21)) (by decide +kernel)).trans (by decide +kernel), ?_,
    (two (fun x => ((parity (n := 21) x).val : ZMod (2 ^ 22))) (by decide +kernel)).trans (by decide +kernel)⟩
  have : ∑ V, ϱ V = (2 : ZMod (2 ^ 22)) := (two id rfl).trans one_add_one_eq_two
  refine (congrArg₂ (lifted (n := 21)) this (eq_of_heq he)).trans ?_
  rw [lifted, root_even (n := 21) (by decide +kernel), sub_self, zero_mul]
/-- **Control.** Let two sets give the piece 1 under the mask of a bit of `E_lo`, and all others 0. The mask is the bit 0, and so is its lift on the true
reply to the square. With no lift, the parities of the pieces sum to 2 modulo `2^22`. -/
theorem unlifted (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : F.Values) (a : F.Index) {U U' : Sets p.Party p.f} (ne : U ≠ U')
    (ht : ∀ V, (h.t V).1.root (.mask (.low a (lowest _))) = if V = U ∨ V = U' then 1 else 0) (he : e (.square (.mask (.low a (lowest _)))) = MoulinCores.Circuits.square (2 : ZMod (2 ^ 22))) :
    F.prE (P.wire (parityWire (.mask (.low a (lowest _)))) none h e) = 0 ∧ F.words.pr (P.wire (upWire (.mask (.low a (lowest _)))) none h e) = 0 ∧
    F.words.pr (P.wire (draw (C := C) (C' := C') (F.slot a) (.ring 21) fun t => ((parity (t.root (.mask (.low a (lowest _))))).val : ZMod (2 ^ 22))) none h e) = 2 := by
  have size : (Root.mask (F := F) (.low a (lowest _))).size = 21 := rfl
  have two := two_pieces size ne ht (heq_of_eq he)
  have top (y) : (F.words.kind 21).pr y = F.words.pr y := (RingHom.congr_fun ZMod.castHom_self (F.words.pr y) :)
  refine ⟨?_, ?_, ?_⟩
  · rw [parityWire, wire_draw, map_sum]
    exact (sum_congr rfl fun V _ => F.bits.pr_up _).trans two.1
  · exact pr_top size ((pr_upWire P h e _).trans two.2.1)
  · rw [wire_draw, ← top, map_sum]
    exact (sum_congr rfl fun V _ => (F.words.kind 21).pr_up _).trans two.2.2
theorem pr_nat (n : Fin 22) (k : ℕ) : (F.words.kind n).pr (F.words.alg k) = (k : ZMod (2 ^ (n.val + 1))) := by rw [pr_kind, F.words.pr_alg, map_natCast]
theorem narrowed_nat (k : ℕ) : narrowed (F.words.alg k) = k := pr_nat _ k
/-- **Control.** Let the sign of a place of the narrow part be drawn and lifted modulo `2^12` alone, with one piece 1 and the true reply 2 to its square. The
lift is the bit 1 modulo `2^12` and 8,193 modulo `2^(n - 1)`, and `m - 31 s` lies outside `[-31, 31]` there for each value `m` in `[0, 31]` of the five lifted bits. -/
theorem short_sign (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : F.Values) (s : F.R.Slot) (g : F.Sources → Twelve)
    (U : Sets p.Party p.f) (ht : ∀ V, g (h.t V).1 = if V = U then 1 else 0) :
    let y := P.wire (liftAt (C := C) (C' := C') s eleven g fun _ => 2) none h e
    MoulinCores.Circuits.square (1 : Twelve) = 2 ∧ (F.words.kind eleven).pr y = 1 ∧ narrowed y = 8193 ∧
      ∀ m : Fin 32, 31 < |((m.val : ZMod (2 ^ (p.row.narrowTop.val + 1))) - 31 * narrowed y).valMinAbs| := by
  intro y
  obtain ⟨r1, r2, r3, r4, r5⟩ := small_ring (n := eleven.val) rfl
  have s1 : ∑ V, (g (h.t V).1).val = 1 := by
    rw [Fintype.sum_eq_single U fun V hV => by rw [ht, if_neg hV]; simp, ht, if_pos rfl]; exact r4
  have hy : y = F.words.alg (8193 : ℕ) :=
    (lift_nat P h e s eleven g (fun _ => 2) r1 r2 s1).trans (congrArg _ r5)
  have n : narrowed y = 8193 := by rw [hy, narrowed_nat, Nat.cast_ofNat]
  refine ⟨by unfold MoulinCores.Circuits.square; norm_num, ?_, n, ?_⟩
  · rw [hy, pr_nat]; exact r3
  · have far {k : ℕ} (hk : k = 15 ∨ k = 16) : ∀ m : Fin 32, 31 < |((m.val : ZMod (2 ^ (k + 1))) - 31 * 8193).valMinAbs| := by
      rcases hk with rfl | rfl <;> decide +kernel
    rw [n]; exact far (narrow_cases _)
/-- **Control.** Let all pieces of the sign of a narrow place be zero, so that the true reply to its square is 0. The false reply 2 passes the public test.
On it `m - 31 s` lies outside `[-31, 31]` for each value `m` in `[0, 31]` of the five lifted bits. -/
theorem false_square (P : (F.setting C C').Program) (h : (F.setting C C').Hand) {a : F.Index} {i} (z : ∀ U, (h.t U).1.root (.sign a (.inr i)) = 0)
    {e : F.Values} (he : e (.square (.sign a (.inr i))) = (2 : ZMod (2 ^ (p.row.narrowTop.val + 1)))) :
    parity (n := p.row.narrowTop.val) (e (.square (.sign a (.inr i)))) = 0 ∧ ∀ m : Fin 32,
      31 < |((m.val : ZMod (2 ^ (p.row.narrowTop.val + 1))) - 31 * narrowed (P.wire (upWire (.sign a (.inr i))) none h e)).valMinAbs| := by
  have far {k : ℕ} (hk : k = 15 ∨ k = 16) : parity (n := k) 2 = 0 ∧
      ∀ m : Fin 32, 31 < |((m.val : ZMod (2 ^ (k + 1))) - 31 * lifted (n := k) 0 2).valMinAbs| := by
    rcases hk with rfl | rfl
    · rw [lifted, root_two, inverse_eq (y := 43691) (by decide +kernel)]; decide +kernel
    · rw [lifted, root_two, inverse_eq (y := 43691) (by decide +kernel)]; decide +kernel
  have : narrowed (P.wire (upWire (.sign a (.inr i))) none h e) = lifted (n := p.row.narrowTop.val) 0 2 :=
    (pr_lift P h e _ p.row.narrowTop _ _).trans (congrArg₂ (lifted (n := p.row.narrowTop.val)) (sum_eq_zero fun U _ => z U) he)
  rw [this]
  exact ⟨he ▸ (far (narrow_cases _)).1, (far (narrow_cases _)).2⟩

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
    (z : ∀ U, ((h.t U).1.piece a).2.2 = 0 ∧ (h.t U).1.round a = 0 ∧ ∀ r ≠ Root.mask (.low a (lowest _)), (h.t U).1.root r = 0) (sq : ∀ r, e (.square r) = 0)
    (up : ∀ b ≠ lowest _, e (.lifted (.low a b)) = 0) :
    ((differenceForm a).lin.map fun w => P.wire w none h e).sum = -P.wire (bitWire (.low a (lowest _))) none h e := by
  rw [differenceForm, List.cons_append, List.map_cons, List.sum_cons, wire_draw, sum_eq_zero fun U _ => ?_, zero_add, List.map_append, List.sum_append,
    List.sum_eq_zero, zero_add, List.map_map, ← Fin.sum_univ_def, Fintype.sum_eq_single (lowest _) fun c hc => ?_, comp, wire_scale]
  · simp
  · rw [comp, wire_scale, wire_bit, up _ hc, up_zero P h e (fun U => (z U).2.2 _ (by simpa using hc)) (sq _), mul_zero, add_zero,
      ZMod.val_zero, Nat.cast_zero, up_nil, mul_zero]
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hw
    rw [wire_scale, up_zero P h e (r := .cell a c) (fun U => (z U).2.2 _ (by simp)) (sq _), mul_zero]
  · rw [Piece.turn, (z U).1, (z U).2.1, scaled]
    simp only [Prod.snd_zero, ZMod.val_zero, mul_zero, add_zero, Nat.zero_div, Nat.cast_zero, neg_zero]
    exact up_nil 21
theorem up_one : (F.words.kind 21).up 1 = 1 := by
  change F.words.alg (ZMod.val (n := 2 ^ (21 + 1)) 1) = 1
  rw [show ZMod.val (n := 2 ^ (21 + 1)) 1 = 1 by decide +kernel, Nat.cast_one, map_one]
theorem up_one_at {n : Fin 22} (hn : n = 21) : (F.words.kind n).up 1 = 1 := by subst hn; exact up_one
theorem up_bit_at {n : Fin 22} (hn : n = 21) : (F.words.kind n).up (ZMod.val (n := 2) 1) = 1 := by subst hn; exact up_one
theorem lifts_differ {n : Fin 22} (hn : n = 21) {y y'} (h : (F.words.kind n).pr y = lifted (n := n.val) (-1) 0)
    (h' : (F.words.kind n).pr y' = lifted (n := n.val) 0 0) : (F.words.kind 21).pr (-y) ≠ (F.words.kind 21).pr (-y') := by
  subst hn
  rw [map_neg, map_neg, h, h', lifted, lifted, root_zero, mul_zero, sub_zero, sub_zero, inverse_eq (y := -1) (by simp)]
  exact (by decide +kernel : ¬ (-(-1 * -1) : ZMod (2 ^ (21 + 1))) = -(0 * -1))
theorem neg_one_ne : (F.words.kind 21).pr (0 + -1) ≠ (F.words.kind 21).pr (0 + -0) := by
  rw [zero_add, neg_zero, add_zero, map_zero, map_neg, pr_kind, F.words.one, map_one]
  exact (by decide +kernel : (-1 : ZMod (2 ^ (21 + 1))) ≠ 0)
theorem before_zero (P : (F.setting C C').Program) (r) {e : F.Values} {x} (h : e x = 0) : P.before r e x = 0 := by
  unfold Program.before; rw [h, ite_self]

/-- **Control.** If `e_o` is marked as a fixed place, the rule on fixed places fails under each matching. Its true reply reads the replies of the bits of `E_lo`. -/
theorem fixed_difference {a : F.Index} (ha : a.val < o.attempts) (S) (M : (F.setting C C').Matching) :
    ¬ (recast (o.program L) (.difference a) (.opened S (differenceForm a) .fixed)).Unread M := fun u => by
  let P := recast (o.program L) (.difference a) (.opened S (differenceForm a) .fixed)
  let h := plain P fun _ => (default, 0)
  have has : o.Has a := ha
  have e := (u.1 h h (plain_values P _) ⟨rfl, rfl, rfl, rfl⟩).1 0 0 (update 0 (.lifted (.low a (lowest _))) (1 : Bit)) 0 (.difference a) ⟨S, _, role_recast ..⟩
  have lt : P.round (.lifted (.low a (lowest _))) < P.round (.difference a) := by
    change ite (o.Has a) _ _ < ite (o.Has a) _ _
    rw [if_pos has, if_pos has]; exact Nat.lt_succ_self _
  have z (U) : ((h.t U).1.piece a).2.2 = 0 ∧ (h.t U).1.round a = 0 ∧ ∀ r ≠ Root.mask (.low a (lowest _)), (h.t U).1.root r = 0 := ⟨rfl, rfl, fun _ _ => rfl⟩
  have sq (r) : update (0 : F.Values) (.lifted (.low a (lowest _))) (1 : Bit) (.square r) = 0 := update_of_ne (by simp) ..
  rw [truth_opened P (role_recast ..), truth_opened P (role_recast ..),
    difference_eq P h _ a z (fun r => before_zero P _ (sq r)) (fun b hb => before_zero P _ (update_of_ne (by simpa using hb) ..)),
    difference_eq P h _ a z (fun _ => before_zero P _ rfl) (fun _ _ => before_zero P _ rfl), wire_bit, wire_bit,
    up_zero P h _ (fun _ => rfl) (before_zero P _ (sq _)), up_zero P h _ (fun _ => rfl) (before_zero P _ rfl)] at e
  simp only [Program.before, update_self, if_pos lt, Pi.zero_apply, mul_zero, add_zero] at e
  refine neg_one_ne (F := F) (Eq.trans ?_ (e.trans ?_)) <;> congr 3
  · exact (up_bit_at (n := (Root.mask (F := F) (.low a (lowest _))).size) rfl).symm
  · exact (congrArg (F.words.kind (Root.mask (F := F) (.low a (lowest _))).size).up Nat.cast_zero).trans (up_nil _)

/-- Streams that are zero but for the sources `g v` of `C⁺`. -/
def hiddenAs (g : F.Sources) : F.Streams := update (fun _ => (default, 0)) C' (g, 0)
theorem hiddenAs_self (g : F.Sources) : hiddenAs (C' := C') g C' = (g, 0) := update_self ..
theorem hiddenAs_known (g g' : F.Sources) : known (G := F.setting C C') (hiddenAs (C' := C') g) = known (hiddenAs (C' := C') g') := funext fun U => by
  by_cases e : U = C'
  · simp only [known, Frame.plus_eq, if_pos e]
  · simp only [known, Frame.plus_eq, if_neg e, hiddenAs, update_of_ne e]
theorem hiddenAs_root (g : F.Sources) (r) : ∑ U, (hiddenAs (C' := C') g U).1.root r = g.root r := by
  rw [Fintype.sum_eq_single C' fun U e => by rw [hiddenAs, update_of_ne e]; rfl, hiddenAs_self]

theorem hiddenAs_lift (P : (F.setting C C').Program) (g : F.Sources) (n) (r : F.Root) :
    (F.words.kind r.size).pr (P.wire (upWire r) none (plain P (hiddenAs (C' := C') g)) (P.before n 0)) = lifted (g.root r) 0 :=
  (pr_upWire ..).trans (congrArg₂ lifted (hiddenAs_root g r) (before_zero P n rfl))

/-- A matched place whose true reply reads no stream breaks the rules on matched pieces. -/
theorem blind (P : (F.setting C C').Program) (x : F.Spot) (hx : P.Matched x) (v : (F.kind x.sort).V) (hv : v ≠ 0)
    (same : ∀ t t', P.truth (plain P t) 0 0 x = P.truth (plain P t') 0 0 x) (M : (F.setting C C').Matching) : ¬ (P.Splits M ∧ P.Ordered M) := fun ⟨s, u⟩ => by
  let t : F.Streams := fun _ => (default, 0)
  obtain ⟨b, rest, piece⟩ := (s t).2 (update (M.piece t) x (M.piece t x + v))
  have k : known (G := F.setting C C') t = known (Setting.pick (G := F.setting C C') b t) := funext fun U => by
    by_cases e : U = C'
    · simp only [known, Frame.plus_eq, if_pos e]
    · simp only [known, Setting.pick, Frame.plus_eq, if_neg e]
  have := (u (plain P t) (plain P (Setting.pick (G := F.setting C C') b t)) 0 0 x (plain_values P _) ⟨k, rest.symm, rfl, rfl⟩ rfl hx fun y hy lt =>
    ((piece y hy).trans (update_of_ne (fun e => by rw [e] at lt; exact lt_irrefl _ lt) ..)).symm).1 (same _ _)
  exact hv (left_eq_add.1 (this.trans ((piece x hx).trans (update_self ..))))
/-- **Control.** If `r` is left out of the place that opens `u - r`, the rules (W2) on matched pieces fail under each matching. -/
theorem bare_cover (a : F.Index) (c S) (M : (F.setting C C').Matching) :
    let P := recast (o.program L) (.cover a c) (.opened S ⟨(coverForm a c).prods, []⟩ .covered); ¬ (P.Splits M ∧ P.Ordered M) := by
  intro P
  have zero (t) : P.truth (plain P t) 0 0 (.cover a c) = 0 := by
    rw [truth_opened _ (role_recast ..), List.map_nil, List.sum_nil, add_zero, List.sum_eq_zero, map_zero]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    simp only [coverForm, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> rw [wire_times, wire_last] <;> exact (congrArg (· * _) (mul_zero _)).trans (zero_mul _)
  have ne (r : Row) : (1 : ZMod (2 ^ (r.wideTop.val + 1))) ≠ 0 := by cases r <;> decide +kernel
  exact blind P (.cover a c) (by rw [Program.Matched, role_recast]; trivial) (1 : ZMod (2 ^ (p.row.wideTop.val + 1))) (ne _) (fun t t' => (zero t).trans (zero t').symm) M
/-- **Control.** If `γ` is left out of the place that opens `g₀ Γ - γ`, the rules (W2) on matched pieces fail under each matching. -/
theorem bare_gram (a : F.Index) (i S) (M : (F.setting C C').Matching) :
    let P := recast (o.program L) (.gram a i) (.opened S ⟨[], [.last (G := F.setting C C') .wide i]⟩ .covered); ¬ (P.Splits M ∧ P.Ordered M) := by
  intro P
  refine blind P (.gram a i) (by rw [Program.Matched, role_recast]; trivial) (1 : Fp) (show (1 : Fp) ≠ 0 by decide +kernel) (fun t t' => ?_) M
  rw [truth_opened _ (role_recast ..), truth_opened _ (role_recast ..)]; simp only [List.map_cons, wire_last]; rfl
/-- **Control.** If `e_Γ` is marked as a fixed place, the rule on fixed places fails under each matching. Its true reply reads the key. -/
theorem fixed_gram (a : F.Index) (i S) (M : (F.setting C C').Matching) :
    ¬ (recast (o.program L) (.gram a i) (.opened S (gramForm a i) .fixed)).Unread M := fun u => by
  let P := recast (o.program L) (.gram a i) (.opened S (gramForm a i) .fixed)
  let h := plain P fun _ => (default, 0)
  have e := (u.1 h { h with las := update h.las .wide fun _ => F.up 1 } (plain_values P _) ⟨rfl, rfl, rfl, rfl⟩).1 0 0 0 0 (.gram a i)
    ⟨S, _, role_recast ..⟩
  rw [truth_opened P (role_recast ..), truth_opened P (role_recast ..)] at e
  simp only [gramForm, List.map_nil, List.sum_nil, zero_add, List.map_cons, List.sum_cons, add_zero, wire_last, update_self, map_add] at e
  rw [wire_draw, wire_draw] at e
  exact absurd ((map_zero F.pr).symm.trans ((add_right_cancel e).trans (F.back 1))) (by decide +kernel)
/-- The program in which no ring checks residues modulo `P`. -/
def unchecked (P : (F.setting C C').Program) : (F.setting C C').Program := { P with into := update P.into .wide fun _ => none }
/-- **Control.** If no ring checks residues modulo `P`, a program with an attempt does not have the shape that the engine asks for, under any profile. -/
theorem unchecked_gram {a : F.Index} (ha : a.val < o.attempts) (X : (F.setting C C').Profile) : ¬ (unchecked (o.program L)).Shape X := fun s => by
  have role : (unchecked (o.program L)).role (.gram a 0) = .opened (L.panel (.gram a 0)) (gramForm a 0) .covered := if_pos ha
  have := (s.places (.gram a 0)).1
  rw [Program.Fitted, role] at this
  obtain ⟨c, hc⟩ := this.2.2.2
  simp [unchecked] at hc

/-- **Control.** If no place stands before `e_o` in the order, rule (W2) fails. The true reply of `e_o` reads the bits under the masks of `E_lo`. -/
theorem unordered {a : F.Index} (ha : a.val < o.attempts) (rank : F.Spot → ℕ) (first : rank (.difference a) = 0) :
    ¬ (o.program L).Ordered { matching (o.program L) with rank := rank } := fun u => by
  let P := o.program L
  have size : (Root.mask (F := F) (.low a (lowest _))).size = 21 := rfl
  let g (v : ZMod (2 ^ ((Root.mask (F := F) (.low a (lowest _))).size.val + 1))) : F.Sources := { (default : F.Sources) with root := update 0 (.mask (.low a (lowest _))) v }
  have has : o.Has a := ha
  have role : P.role (.difference a) = .opened (L.panel (.difference a)) (differenceForm a) .covered := if_pos has
  have off (v r) (hr : r ≠ Root.mask (.low a (lowest _))) : (g v).root r = 0 := update_of_ne hr ..
  have here (v) : (g v).root (.mask (.low a (lowest _))) = v := by simp only [g, update_self]
  have z (v U) : ((hiddenAs (C' := C') (g v) U).1.piece a).2.2 = 0 ∧ (hiddenAs (C' := C') (g v) U).1.round a = 0 ∧
      ∀ r ≠ Root.mask (.low a (lowest _)), (hiddenAs (C' := C') (g v) U).1.root r = 0 := by
    by_cases e : U = C'
    · rw [e, hiddenAs_self]; exact ⟨rfl, rfl, off v⟩
    · rw [hiddenAs, update_of_ne e]; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  have any (v v') (sq : MoulinCores.Circuits.square v = MoulinCores.Circuits.square v') := u (plain P (hiddenAs (g v))) (plain P (hiddenAs (g v'))) 0 0
    (.difference a) (plain_values P _) ⟨hiddenAs_known _ _, by
      simp only [matching, plain, hiddenAs_self]
      congr 2
      funext r
      by_cases e : r = .mask (.low a (lowest _))
      · subst e
        have : (o.program L).Opens (.lifted (.low a (lowest _))) .covered := ⟨_, _, if_pos has⟩
        simp only [if_pos this]
        exact (congrArg MoulinCores.Circuits.square ((hiddenAs_root _ _).trans (here _))).trans
          (sq.trans (congrArg MoulinCores.Circuits.square ((hiddenAs_root _ _).trans (here _))).symm)
      · cases r <;> simp only [fun v => off v _ e, fun v U => (z v U).2.2 _ e], rfl, rfl⟩ rfl
    (by rw [Program.Matched, role]; trivial) fun x _ lt => absurd (lt.trans_eq first) (Nat.not_lt_zero _)
  have key := any (-1) 0 (by unfold MoulinCores.Circuits.square; ring)
  have b (x) : P.before (P.round (.difference a)) 0 x = 0 := before_zero P _ rfl
  let y (v) := P.wire (upWire (.mask (.low a (lowest _)))) none (plain P (hiddenAs (C' := C') (g v))) (P.before (P.round (.difference a)) 0)
  have lift (v) : (F.words.kind _).pr (y v) = lifted v 0 :=
    (hiddenAs_lift ..).trans (congrArg (lifted · 0) (here v))
  have value (v) : P.truth (plain P (hiddenAs (C' := C') (g v))) 0 0 (.difference a) = (F.words.kind 21).pr (-y v) := by
    rw [truth_opened P role, difference_eq P _ _ a (z v) (fun _ => b _) (fun _ _ => b _), wire_bit, b, ZMod.val_zero, Nat.cast_zero, up_nil, mul_zero,
      sub_zero, zero_add]
    exact congrArg (F.words.kind 21).pr ((zero_add _).trans (congrArg Neg.neg ((congrArg (· * _) (up_one_at size)).trans (one_mul _))))
  have same := key.2 (by simp only [matching, plain, fun v U b => (z v U).2.2 (.cell a b) (by simp)])
  exact lifts_differ size (lift (-1)) (lift 0) ((value _).symm.trans (same.trans (value _)))

/-! ## Refusals -/
section Refusals
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (N : ℕ) (E : Ports F C C' Q A Z β B) (key : Key) (υ : F.Dg → F.Rounds)
/-- **Rule of the game.** The pieces `υ_U` cannot be read before the other streams are named. Once they are named, a later naming changes nothing. -/
theorem read_waits (s : F.Home) : (¬ s.fixed → ∀ rid, turn N E key υ (.read rid) s = pure (none, s)) ∧
    (s.fixed → ∀ k, turn N E key υ (.fix k) s = pure ((), s)) :=
  ⟨fun h _ => congrArg (fun y => pure (y, s)) (if_neg fun e => h e.1), fun h _ => if_pos h⟩
/-- **Rule of the game.** Once the values `ρ` of a batch are named, a later collect cannot name others. -/
theorem pairs_stay (s : F.Home) {j n rid o ρ₀} (run : s.runs j n = some (rid, o)) (named : s.pairs rid = some ρ₀) (ρ ρ') :
    turn N E key υ (.collect j n ρ) s = turn N E key υ (.collect j n ρ') s := by
  simp only [turn, run, Option.elim, named, Option.getD_some]
end Refusals
/-- **Rule of the game.** A batch with an attempt is refused, in the engine and in its functionality, while a coefficient of the key in some slot or one of `g₀ Γ` was not
stored at the party's salt. In the game a salt follows the stored key, so this rule never decides there. -/
theorem no_key (X : F.Rules C C') (hn : 0 < o.attempts) {j} {s : (F.setting C C').Real} {s' : (F.setting C C').Func}
    (h : (∃ i, s.stood j (.ring p.row.wideTop) i = none) ∨ ∃ i, s.stood j .wide i = none)
    (h' : (∃ i, s'.stood j (.ring p.row.wideTop) i = none) ∨ ∃ i, s'.stood j .wide i = none) :
    engine X.profile (.start j (.inl o) ()) s = pure (none, s) ∧ user X.profile (.start j (.inl o) ()) s' = pure (none, s') := by
  by_cases e : o.Fits
  · have : X.profile.parse (.inl o) = some ⟨o.program (X.layout o), o.salt, fun _ c => c.elim⟩ := if_pos e
    simp only [engine, user, this]
    refine ⟨if_neg fun f => ?_, if_neg fun f => ?_⟩
    · exact h.elim (fun ⟨i, z⟩ => Option.isSome_iff_ne_none.1 (f.2.2.2.1 (.ring _) i ⟨hn, rfl⟩) z)
        fun ⟨i, z⟩ => Option.isSome_iff_ne_none.1 (f.2.2.2.1 .wide i hn) z
    · exact h'.elim (fun ⟨i, z⟩ => Option.isSome_iff_ne_none.1 (f.2.2.2.1 (.ring _) i ⟨hn, rfl⟩) z)
        fun ⟨i, z⟩ => Option.isSome_iff_ne_none.1 (f.2.2.2.1 .wide i hn) z
  · have : X.profile.parse (.inl o) = none := if_neg e
    simp only [engine, user, this, and_self]

end MoulinTables.Two.Run.Controls
