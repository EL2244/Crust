import MoulinCores.Statement.Engine.Translator
import MoulinCores.Witness.Engine
import MoulinCores.Proof.Circuits.Lifts
import SeedEngine.Proof.PlainWires

/-! # Controls on the three programs -/
noncomputable section
namespace MoulinCores.Run.Controls
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Circuits Frame Frame.Order
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

/-! ## Values of written wires -/
section Values
variable (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : F.Values)
theorem wire_total {k : Kind p.Party F.Position} {s : F.Position} (ws : List ((F.setting C C').Wire k)) :
    P.wire (total (G := F.setting C C') s ws) none h e = (ws.map fun w => P.wire w none h e).sum := by
  induction ws with
  | nil => exact wire_public P none h e _ _
  | cons w ws ih => exact (wire_add_none P h e w (total (G := F.setting C C') s ws)).trans (by rw [ih]; rfl)
theorem wire_times {k : Kind p.Party F.Position} (c : F.Values → k.V) (w : (F.setting C C').Wire k) :
    P.wire (times c w) none h e = k.up (c e) * P.wire w none h e := wire_map P none h e w _
theorem wire_draw {z : F.Position} (s : Sort') (g : F.Sources → (F.kind s).V) :
    P.wire (draw (C := C) (C' := C') z s g) none h e = ∑ U, (F.kind s).up (g (h.t U).1) := wire_drawn_none P h e _ _
/-- The written lifted bit, on pieces that are all zero. -/
theorem wire_lifted {n : ℕ} {w : Words p.Party F.Position n} {m : Fin (n + 1)} {ϱ : (F.setting C C').Wire (w.kind m)} (z : P.wire ϱ none h e = 0)
    (θ : F.Values → ZMod (2 ^ (m.val + 1))) :
    P.wire (liftedBit ϱ θ) none h e = w.alg ((Ring.inverse (-1 - 2 * root (θ e))).val * (-root (θ e)).val) := by
  rw [liftedBit, wire_times, wire_add_none, z, zero_add, map_mul]
  exact congrArg _ (wire_public P none h e _ _)
theorem pr_lifted {n : ℕ} {w : Words p.Party F.Position n} {ϱ : (F.setting C C').Wire (w.kind ⟨n, n.lt_succ_self⟩)} (z : P.wire ϱ none h e = 0)
    (θ : F.Values → ZMod (2 ^ (n + 1))) : w.pr (P.wire (liftedBit (m := ⟨n, n.lt_succ_self⟩) ϱ θ) none h e) = lifted 0 (θ e) := by
  rw [wire_lifted P h e z, w.pr_alg, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, lifted, zero_sub, mul_comm]
theorem draw_zero {a : F.Position} (s : Sort') {g : F.Sources → (F.kind s).V} (z : ∀ U, g (h.t U).1 = 0) (up : (F.kind s).up 0 = 0) :
    P.wire (draw (C := C) (C' := C') a s g) none h e = 0 := by
  rw [wire_draw]; exact sum_eq_zero fun U _ => by rw [z U, up]
end Values
theorem up_zero {σ : Type} {n : ℕ} (w : Words p.Party σ n) (m) : (w.kind m).up 0 = 0 := by
  change w.alg (ZMod.val (n := 2 ^ (m.val + 1)) 0) = 0
  rw [ZMod.val_zero, Nat.cast_zero, map_zero]
theorem pr_top {σ : Type} {n : ℕ} (w : Words p.Party σ n) (y) : (w.kind ⟨n, n.lt_succ_self⟩).pr y = w.pr y :=
  (RingHom.congr_fun ZMod.castHom_self (w.pr y) :)
theorem root_even {n : ℕ} {x : ZMod (2 ^ (n + 1))} (h : parity x = 0) : root (square x) = x :=
  Proof.eq_of_square (root_square x).2 ((root_square x).1.trans h.symm)
/-- The hand with these streams, and zeros on carried and lasting wires. -/
def plain (P : (F.setting C C').Program) (t : F.Streams) : (F.setting C C').Hand := ⟨t, fun s c => (P.reads s c).map fun _ => 0, 0, 0⟩
theorem plain_values (P : (F.setting C C').Program) (t : F.Streams) : P.Values (plain P t) :=
  ⟨fun _ _ => ⟨zero_mem _, rfl⟩, fun _ _ => zero_mem _⟩

/-! ## The terms -/
theorem misses_below {e : Engine} (ok : e.Ok 11 10) {B l J x} (h : e.liftOf 11 10 B l J x < -e.below l) : Witness.Misses e B l J x := by
  intro n a b c d
  have := ok.short l
  rw [Lift.liftOf_eq B l J (r := 11) (r₂ := 10) a d (by omega) (by omega)] at h
  omega
/-- **Control.** The reply `2^20` fails the test on the terms. With no test it gives `J = 2^21`, and on the row for `f = 8` with bits of zero the lift
lies more than 16,000 points under the range. -/
theorem untested_reply (hr : p.r = 11 ∧ p.r₂ = 10) (o : F.Order) (a : F.Index) : ∃ e : F.Values, ¬ o.Test o.sends e ∧ (∀ i, sumOfCells a e i = 2 ^ 21) ∧
    let x := Witness.eight.residue 0 0 + 16 * ((Common.q - 1) / 2 ^ 11 * 2 ^ 21 : ℕ)
    Witness.Misses Witness.eight 0 0 (2 ^ 21) x ∧ Witness.eight.liftOf 11 10 0 0 (2 ^ 21) x < -16000 := by
  have v : (2 ^ 20 : Fq).val = 2 ^ 20 := by decide +kernel
  have r (i) : reply a (update (0 : F.Values) (.terms a) fun _ => (2 ^ 20 : Fq)) i = 2 ^ 20 := by rw [reply, update_self, v]
  refine ⟨update 0 (.terms a) fun _ => (2 ^ 20 : Fq), fun t => ?_, fun i => by rw [sumOfCells, r, hr.1, hr.2]; norm_num,
    misses_below Witness.engines_ok.2 (by decide +kernel), by decide +kernel⟩
  have := t.2 rfl a 0
  rw [r, hr.2] at this
  omega
/-- **Control.** A coefficient `q - 1` of a term has the cell `2^r`, which needs one bit more. The cut gives zeros there. -/
theorem void_cell (hr : p.r ≤ 13) {d : Vec 6 Fq} {i} (h : d i = -1) :
    (d i).val / ((Common.q - 1) / 2 ^ p.r) = 2 ^ p.r ∧ cells (p := p) d = 0 := by
  refine ⟨?_, if_pos ⟨i, h⟩⟩
  rw [h, show (-1 : Fq).val = 8380416 by decide +kernel]
  generalize p.r = r at hr
  interval_cases r <;> norm_num

/-! ## Dithers and dealers -/
/-- Two hands with the same known streams. -/
theorem known_value (P : (F.setting C C').Program) {k : Kind p.Party F.Position} {s : F.Position} {j : p.Party} (hj : j ∈ C'.1) (g : F.Sources × F.Values → k.W)
    {h h' : (F.setting C C').Hand} (hk : known h.t = known h'.t) (e e' : F.Values) :
    P.wire (.known s j g) none h e = P.wire (.known s j g) none h' e' := by
  rw [wire_known_none, wire_known_none]
  refine sum_congr rfl fun U _ => ?_
  by_cases u : U = C'
  · rw [if_pos (u ▸ hj), if_pos (u ▸ hj)]
  · have := congrFun hk U
    simp only [known, Frame.plus_eq, if_neg u, Option.some.injEq] at this
    rw [this]
/-- **Witness.** With `f + 1` holders of dithers, exactly one is the hidden holder of the translator at each place. -/
theorem one_hidden (hh : p.f + 1 ≤ F.core.holders) (i : Place) : ∃! x, o.Hidden (C' := C') i x := by
  have ex : ∃ x, F.holder o.crew i x ∉ C'.1 := by
    by_contra! all
    have := card_le_card (s := univ.map (F.holder o.crew i)) (t := C'.1) fun j hj => by obtain ⟨x, -, rfl⟩ := mem_map.1 hj; exact all x
    rw [card_map, card_univ, Fintype.card_fin, C'.2] at this
    omega
  obtain ⟨x, hx, min⟩ := (wellFounded_lt (α := Fin F.core.holders)).has_min {x | F.holder o.crew i x ∉ C'.1} ex
  refine ⟨x, ⟨hx, fun y lt => by_contra fun hy => min y hy lt⟩, fun y hy => ?_⟩
  exact le_antisymm (not_lt.1 fun lt => hx' x y hx hy lt) (not_lt.1 fun lt => min y hy.1 lt)
where hx' (x y) (hx : F.holder o.crew i x ∉ C'.1) (hy : o.Hidden (C' := C') i y) (lt : x < y) : False := hx (hy.2 x lt)
/-- **Control.** With `f` holders of dithers or fewer, some set of `f` parties holds all those of a place. -/
theorem few_holders (hN : p.f ≤ p.N) (hh : F.core.holders ≤ p.f) (o : F.Order) (i : Place) :
    ∃ D : Sets p.Party p.f, ∀ x, F.holder o.crew i x ∈ D.1 := by
  obtain ⟨D, a, b⟩ := exists_superset_card_eq (s := univ.map (F.holder o.crew i)) (n := p.f) (by simpa using hh) (by simpa using hN)
  exact ⟨⟨D, b⟩, fun x => a (mem_map_of_mem _ (mem_univ x))⟩
/-- **Control.** If `C⁺` holds all dithers of a place, no holder is hidden there, and no bit of these dithers reads the hidden stream. -/
theorem known_dithers {i : Place} (all : ∀ x, F.holder o.crew i x ∈ C'.1) : (∀ x, ¬ o.Hidden (C' := C') i x) ∧
    ∀ (P : (F.setting C C').Program) (h h' : (F.setting C C').Hand) e e' a y, known h.t = known h'.t →
      P.wire (o.carryWire a i (.inl (.inr y))) none h e = P.wire (o.carryWire a i (.inl (.inr y))) none h' e' :=
  ⟨fun x hx => hx.1 (all x), fun P _ _ e e' _ y hk => known_value P (all y.1) _ hk e e'⟩
/-- **Control.** If `C⁺` holds each dealer that the line of a place reads, the residue `ξ'` of a new block does not read the hidden stream. -/
theorem known_core {a} {i : Place} (new : o.New a (p.slot i))
    (all : ∀ d, (F.e.matrix (F.e.seat i).2 d : Fq) ≠ 0 → o.dealer (a, (F.e.seat i).1, d) ∈ C'.1) (P : (F.setting C C').Program)
    {h h' : (F.setting C C').Hand} (hk : known h.t = known h'.t) (e e') :
    P.wire (o.coreWire a i) none h e = P.wire (o.coreWire a i) none h' e' := by
  rw [coreWire, if_pos new, wire_total, wire_total, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
  refine (wire_times ..).trans (Eq.trans ?_ (wire_times ..).symm)
  by_cases z : (F.e.matrix (F.e.seat i).2 d : Fq) = 0
  · exact (mul_eq_zero_of_left z _).trans (mul_eq_zero_of_left z _).symm
  · rw [show P.wire (o.dealtWire (a, (F.e.seat i).1, d)) none h e = P.wire (o.dealtWire (a, (F.e.seat i).1, d)) none h' e' from
      known_value P (k := F.kind .residue) (all d z) (fun t => val _ (t.1.xi (a, (F.e.seat i).1, d))) hk e e']

section Tops
variable {e : Engine} {c : CoreCircuit e} {r r₂ : ℕ} (ok : c.Ok r r₂)
/-- `w₁` at one place, from the circuits. -/
def topAt (c : CoreCircuit e) (r r₂ : ℕ) (B : Fin e.dealers → Word) (l : Fin e.lines) (J : ℕ) (u : Fin c.holders → Fin 4 → Bit) : ZMod 16 :=
  (number (c.topBits J (c.keptBits (fun d => spell (B d)) l) u) + J * 2 ^ (r - r₂) / 2 ^ (r - 4) : ℕ)
include ok
/-- **Control.** If two attempts on one block take the same dithers, the difference of their tops is that of the two arcs, whatever the dithers are. -/
theorem old_dither (B l u) {J J' : ℕ} (h : J < 2 ^ r₂) (h' : J' < 2 ^ r₂) :
    topAt c r r₂ B l J u - topAt c r r₂ B l J' u = e.arc r r₂ B l (J * 2 ^ (r - r₂)) - e.arc r r₂ B l (J' * 2 ^ (r - r₂)) := by
  rw [topAt, topAt, ok.top B l J u h, ok.top B l J' u h']; ring
/-- **Witness.** One fresh dither makes the top uniform, whatever the block, `J` and the other dithers are. -/
theorem fresh_dither (B l u x) {J : ℕ} (h : J < 2 ^ r₂) :
    (unif (Fin 4 → Bit)).map (fun b => topAt c r r₂ B l J (update u x b)) = unif (ZMod 16) := by
  have bij : Bijective fun b : Fin 4 → Bit => (number b : ZMod 16) := by decide +kernel
  have : ∀ b, topAt c r r₂ B l J (update u x b) = ((Equiv.ofBijective _ bij).trans (Equiv.addRight
      (((∑ y ∈ univ.erase x, number (u y) : ℕ) : ZMod 16) + e.arc r r₂ B l (J * 2 ^ (r - r₂))))) b := fun b => by
    rw [topAt, ok.top B l J _ h, ← add_sum_erase _ _ (mem_univ x), update_self,
      sum_congr rfl fun y hy => by rw [update_of_ne (ne_of_mem_erase hy)]]
    simp [add_assoc]
  rw [funext this]
  exact unif_map_equiv _
end Tops

/-- **Control.** If the bits that stand for a dealer's value do not give its residue, the functionality allows no pass. -/
theorem false_tie {B : (F.setting C C').Record} (hB : B.req.prog = o.program' L) {c : F.Column} (new : o.New c.1 (F.home c.2.1)) (t x e)
    (ne : (B.req.prog.num (B.hand t) (B.run t x) (o.dealer c) c : Fq) ≠
      B.req.prog.wire (o.dealtWire c) none (B.hand t) (B.req.prog.before 2 (B.run t x))) : ¬ B.Allows t x e := fun al => by
  have g := al.2.2.2.2.2.2.1
  generalize B.run t x = run at ne g
  generalize B.hand t = h at ne g
  rw [hB] at ne g
  have mem : o.dealer c ∈ (o.program' L).dealers := mem_image.2 ⟨c, by simpa using new, rfl⟩
  have := congrFun (g ⟨_, mem⟩) ⟨(), c⟩
  refine ne (sub_eq_zero.1 (Eq.trans ?_ this))
  have fac (j l e) : (o.program' L).factor j l ⟨(), c⟩ e = if l = c then 1 else 0 := rfl
  have side : (o.program' L).side ⟨(), c⟩ = o.dealtWire c := if_pos new
  unfold Program.gap
  rw [sum_eq_single_of_mem _ mem fun j _ hj => sum_eq_zero fun l hl => ?_, sum_eq_single_of_mem c ?_ fun l _ hl => ?_, fac, if_pos rfl,
    one_mul, side]
  · rfl
  · exact mem_filter.2 ⟨mem_univ _, new, rfl⟩
  · rw [fac, if_neg hl, zero_mul]
  · rw [fac, if_neg fun e : l = c => hj (e ▸ (mem_filter.1 hl).2.2.symm), zero_mul]

/-! ## Squares and covered places -/
theorem lifted_two {n : ℕ} : 3 * lifted (n := n) 0 2 = 2 := by
  have two : parity (n := n) (-2) = 0 := by
    have := map_neg (ZMod.castHom (dvd_pow_self 2 n.succ_ne_zero) (ZMod 2)) 2
    rw [map_ofNat, ZMod.castHom_apply, ← ZMod.natCast_val] at this
    exact this.trans (by decide)
  have r : root (n := n) 2 = -2 := by rw [← root_even two]; exact congrArg _ (by unfold Circuits.square; norm_num)
  have u := (Proof.lifted n).2.2.2 (-2) (-2) 0 two rfl |>.1
  rw [lifted, r, show (-1 - 2 * -2 : ZMod (2 ^ (n + 1))) = 3 by norm_num] at *
  linear_combination 2 * Ring.mul_inverse_cancel _ u
theorem two_thirds (m : Fin 32) : 31 < |((m.val : Short) - 31 * lifted (n := 16) 0 2).valMinAbs| := by
  have : lifted (n := 16) 0 2 = 87382 := by
    have u : IsUnit (3 : ZMod (2 ^ (16 + 1))) := ⟨⟨3, 43691, by decide +kernel, by decide +kernel⟩, rfl⟩
    exact u.mul_left_cancel (lifted_two.trans (by decide +kernel))
  rw [this]; revert m; decide +kernel
/-- **Control.** Let all pieces of the sign be zero, so that the true reply to its square is 0. The false reply 2 passes the public test, and only
the check refuses it. On it the lifted sign is no bit, and `m - 31 s` lies outside `[-31, 31]` for each magnitude `m`. -/
theorem false_square (P : (F.setting C C').Program) (h : (F.setting C C').Hand) {a : F.Index} {i} (z : ∀ U, (h.t U).1.sign a i = 0) {e : F.Values}
    (he : e (.sign a i) = (2 : Short)) : parity (n := 16) (e (.sign a i)) = 0 ∧
    let s := F.short.pr (P.wire (liftedBit (draw (F.nonceSlot a) (Spot.sign (F := F) a i).sort (·.sign a i)) (· (.sign a i))) none h e)
    ∀ m : Fin 32, 31 < |((m.val : Short) - 31 * s).valMinAbs| := by
  refine ⟨he ▸ (by decide +kernel : parity (n := 16) 2 = 0), ?_⟩
  rw [pr_lifted (n := 16) P h e (draw_zero P h e _ z (up_zero _ _)), he]
  exact two_thirds

/-- The program with another role at one place. -/
def recast (P : (F.setting C C').Program) (x : F.Spot) (r : (F.setting C C').Role (F.kind x.sort)) : (F.setting C C').Program :=
  { P with role := update P.role x r }
theorem role_recast (P : (F.setting C C').Program) (x r) : (recast P x r).role x = r := by
  unfold recast; simp
theorem truth_recast (P : (F.setting C C').Program) (x : F.Spot) (S φ how h y e) : (recast P x (.opened S φ how)).truth h y e x =
    (F.kind x.sort).pr ((φ.prods.map fun t => P.wire t.1 none h (P.before (P.round x) e) * P.wire t.2 none h (P.before (P.round x) e)).sum +
      (φ.lin.map fun w => P.wire w none h (P.before (P.round x) e)).sum) := by
  rw [Program.truth, Program.masked, role_recast]
  exact congrArg _ ((sub_zero _).trans (form_one ..))

/-- **Control.** If the difference of a kit is marked as a fixed place, the rule on fixed places fails under each matching. Its true reply reads
the replies to the squares. -/
theorem fixed_difference {a : F.Index} (ha : o.Has .kits a) (S) (M : (F.setting C C').Matching) :
    ¬ (recast (o.program' L) (.difference a) (.opened S (differenceForm a) .fixed)).Unread M := fun u => by
  let P := o.program' L
  let h := plain P fun _ => (default, 0)
  have e := (u.1 h h (plain_values P _) ⟨rfl, rfl, rfl, rfl⟩).1 0 0 0 (update 0 (.root a 0) (2 : ZMod (2 ^ 41))) (.difference a)
    ⟨S, _, role_recast ..⟩
  have r (x : F.Spot) (hx : o.role L x ≠ .idle) : P.round x = o.round x := by
    change (match o.role L x with | .idle => 0 | _ => o.round x) = _
    split
    · contradiction
    · rfl
  have r₂ : P.round (.difference a) = 2 := r _ (by simp [role, ha])
  have r₁ (b) : P.round (.root a b) = 1 := r _ (by simp [role, ha])
  have zero (b : Fin 41) (y : F.Values) (hy : y (.root a b) = 0) : P.wire
      (liftedBit (draw (F.kitSlot a) (Spot.root (F := F) a b).sort (·.beta a b)) (· (.root a b))) none h y = 0 := by
    rw [wire_lifted P h y (draw_zero P h y _ (fun _ => rfl) (up_zero _ _)), hy, show root 0 = 0 from
      (congrArg root (by simp [Circuits.square])).trans (root_even (x := 0) (by simp [parity]))]
    simp
  have sum (y : F.Values) (hy : ∀ b ≠ 0, y (.root a b) = 0) : F.long.pr (((differenceForm a).lin.map fun w => P.wire w none h y).sum) =
      -lifted (n := 40) 0 (y (.root a 0)) := by
    rw [differenceForm, List.map_cons, List.sum_cons, draw_zero P h y _ (fun _ => by simp [h, plain, down, default]) (up_zero _ _), zero_add,
      List.map_map, List.finRange_succ, List.map_cons, List.sum_cons, List.sum_eq_zero, add_zero, comp, wire_map]
    · refine Eq.trans ?_ (congrArg Neg.neg (pr_lifted (n := 40) P h y
        (draw_zero (a := F.kitSlot a) P h y (Spot.root (F := F) a 0).sort (g := (·.beta a 0)) (fun _ => rfl) (up_zero _ _)) (· (.root a 0))))
      rw [← map_neg]
      exact congrArg _ (by simp [Words.scale])
    · intro z hz
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
      rw [comp, wire_map, zero _ _ (hy _ c.succ_ne_zero), map_zero]
  rw [truth_recast, truth_recast, r₂] at e
  replace e := (pr_top (n := 40) F.long _).symm.trans (e.trans (pr_top (n := 40) F.long _))
  change F.long.pr (0 + _) = F.long.pr (0 + _) at e
  rw [zero_add, zero_add, sum _ fun b _ => by simp [Program.before], sum _ fun b hb => by simp [Program.before, hb]] at e
  simp only [Program.before, update_self, neg_inj, Pi.zero_apply, show (o.program' L).round (.root a 0) < 2 by rw [r₁]; decide, if_true] at e
  have := lifted_two (n := 40)
  rw [← e, lifted, show root 0 = 0 from (congrArg root (by simp [Circuits.square])).trans (root_even (x := 0) (by simp [parity]))] at this
  simp only [sub_zero, zero_mul, mul_zero] at this
  revert this; decide +kernel

/-- **Control.** If `r` is left out of the place that opens `u - r`, this place is not one to one in its matched piece, so rule (W2) fails. -/
theorem bare_cover {a} (ha : o.Has .nonces a) (c S) :
    ¬ (recast (o.program' L) (.cover a c) (.opened S ⟨(coverForm a c).prods, []⟩ .covered)).Ordered (matching (o.program' L)) := fun u => by
  let P := o.program' L
  let t (v : Short) : F.Streams := update (fun _ => (default, 0)) C' ({ (default : F.Sources) with r := Pi.single a (Pi.single c v) }, 0)
  have same {β : Type} (g : F.Sources × F.Values → β) (hg : ∀ v, g (t v C') = g (default, 0)) (v U) : g (t v U) = g (default, 0) := by
    by_cases e : U = C'
    · exact e ▸ hg v
    · simp only [t, update_of_ne e]
  have at' (v) : t v C' = ({ (default : F.Sources) with r := Pi.single a (Pi.single c v) }, 0) := update_self ..
  have key := u (plain P (t 0)) (plain P (t 1)) 0 0 (.cover a c) (plain_values P _) ⟨?_, ?_, rfl, rfl⟩ rfl (by rw [Program.Matched, role_recast]; trivial) ?_
  · have zero (v) : (recast P (.cover a c) (.opened S ⟨(coverForm a c).prods, []⟩ .covered)).truth (plain P (t v)) 0 0 (.cover a c) = 0 := by
      rw [truth_recast, List.map_nil, List.sum_nil, add_zero, List.sum_eq_zero, map_zero]
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      simp only [coverForm, List.mem_map] at hy
      obtain ⟨i, -, rfl⟩ := hy
      rw [wire_times, wire_last]
      exact (congrArg _ (mul_zero _)).trans (mul_zero _)
    have := key.1 ((zero 0).trans (zero 1).symm)
    change (t 0 C').1.r a c = (t 1 C').1.r a c at this
    rw [at', at'] at this
    simp only [Pi.single_eq_same] at this
    revert this; decide +kernel
  · exact funext fun U => by
      by_cases e : U = C'
      · simp only [known, Frame.plus_eq, if_pos e]
      · simp only [known, Frame.plus_eq, if_neg e, plain, t, update_of_ne e]
  · simp only [matching, plain, same (·.1.roots) (fun _ => by rw [at']), same (·.1.beta) (fun _ => by rw [at']), at']
    congr 3
    funext b
    by_cases e : b = a
    · subst e
      funext c'
      have : (o.program' L).Opens (.cover b c') .covered := ⟨_, _, if_pos ha⟩
      rw [if_pos this, if_pos this]
    · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e]
  · intro x _ lt
    change piece (t 0) x = piece (t 1) x
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨a', c'⟩ | _ | _ | _ | _ <;>
      simp only [piece, same (·.1.roots) (fun _ => by rw [at']), same (·.1.beta) (fun _ => by rw [at']), at']
    have r (x : F.Spot) (hx : o.role L x ≠ .idle) : P.round x = o.round x := by
      change (match o.role L x with | .idle => 0 | _ => o.round x) = _
      split
      · contradiction
      · rfl
    by_cases hb : o.Has .nonces a'
    · exact absurd ((r (.cover a' c') (by simp [role, hb])).symm.trans_lt (lt.trans_eq (r (.cover a c) (by simp [role, ha])))) (lt_irrefl _)
    · have ne : a' ≠ a := fun e => hb (e ▸ ha)
      rw [Pi.single_eq_of_ne ne, Pi.single_eq_of_ne ne]

/-- **Control.** If two coefficients of `u` open under one value `r`, the difference of the two true replies reads no piece of `r`. -/
theorem shared_cover (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : F.Values) (a c c') :
    P.form ⟨(coverForm a c').prods, (coverForm a c).lin⟩ 1 none h e - P.form (coverForm a c) 1 none h e =
      P.form ⟨(coverForm a c').prods, []⟩ 1 none h e - P.form ⟨(coverForm a c).prods, []⟩ 1 none h e := by
  simp only [form_one, List.map_nil, List.sum_nil]; ring

/-- **Control.** If all parties are corrupt and a dealer of a new block lies outside `C⁺`, the rule on gaps fails. So the rules do not hold for each `C`. -/
theorem not_gaps (o : F.Order) (L : F.Layout univ C') (c : F.Column) (hc : o.New c.1 (F.home c.2.1)) (hd : o.dealer c ∉ C'.1) :
    ¬ (o.program' L).Gaps (matching (o.program' L)) := by
  intro G
  let P := o.program' L
  have sealed : P.Sealed := fun x => by cases x <;> simp only [P, Order.program', Order.role] <;> split_ifs <;> trivial
  have link : P.Linked := ⟨o.dealer c, mem_image.2 ⟨c, by simpa using hc, rfl⟩⟩
  let H (v : Fq) : (F.setting univ C').Hand :=
    ⟨fun U => ({ (default : F.Sources) with xi := fun _ => if U = C' then v else 0 }, 0), fun s c => (P.reads s c).map fun _ => 0, 0, 0⟩
  have val (v) : P.Values (H v) := ⟨fun s c => ⟨Subring.zero_mem _, rfl⟩, fun s l => Subring.zero_mem _⟩
  have z (v) : P.gap (H v) 0 ⟨(), c⟩ = 0 := by
    have := congrFun (G link (H v) 0 (fun _ _ => ()) 0 (val v) (fun j _ h => (h (mem_univ j)).elim) (fun h => (h sealed).elim)) ⟨(), c⟩
    exact this.trans (if_neg fun ⟨j, hj, hn⟩ => hd ((mem_filter.1 hn).2.2 ▸ hj))
  have n (v j l) : P.num (H v) 0 j l = P.num (H 0) 0 j l := rfl
  have s (v) : P.wire (P.side ⟨(), c⟩) none (H v) (P.before (P.tied + 1) 0) = v := by
    have : P.side ⟨(), c⟩ = o.dealtWire c := if_pos hc
    rw [this]
    simp only [Program.wire, Order.dealtWire, Wire.known, Wire.family, Wire.seeds, Points.at, Option.map_none, Option.getD_none,
      sum_const_zero, add_zero, Pi.zero_apply, H]
    rw [Fintype.sum_eq_single C']
    · simp [hd, Run.val]
    · intro U hU; split_ifs <;> simp_all [Run.val]
  have h0 := z 0; have h1 := z 1
  simp only [Program.gap, n, s] at h0 h1
  rw [sub_zero] at h0; rw [h0, zero_sub, neg_eq_zero] at h1
  exact absurd h1 (by decide : ¬ (1 : Fq) = 0)

end MoulinCores.Run.Controls
