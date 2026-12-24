import OutsideTables.Proof.Engine.Over.Late
import OutsideTables.Proof.Engine.Over.LawTouch
import OutsideTables.Proof.Engine.Over.Values
import OutsideTables.Proof.Engine.Over.Plain
import OutsideTables.Proof.Engine.Runs.ToRuns
import OutsideTables.Proof.Engine.Rules
import OutsideTables.Proof.Honest.Wire.Host
import OutsideTables.Witness.Controls.SumsLocks
import MoulinTables.Witness.Engine.Controls

/-! # Controls on the program of a batch and on the game around the engine -/
noncomputable section
namespace OutsideTables.Run.Controls
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Wire Frame Frame.Order
open MoulinCores.Run (val total drawn const times Words)
open MoulinCores.Circuits (Bit root lifted)
open MoulinTables (Name Short Dial Fp scaled)
open MoulinTables.Run.Controls (pr_kind root_zero)
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {o : F.Order} {L : F.Layout C C'}

/-! ## Values of written wires -/
/-- The lift of a bit in the ring of index `n`, from the pieces `g` and the reply `θ` to the square. -/
def liftAt (s : Slot F.R) (n : Fin 22) (g : F.Sources → ZMod (2 ^ (n.val + 1))) (θ : F.Values → ZMod (2 ^ (n.val + 1))) : F.Line C C' (.ring n) :=
  times (fun e => Ring.inverse (-1 - 2 * root (θ e))) ((draw s (.ring n) g).add (const s _ fun e => -root (θ e)))
/-- The written lift is this one, in the ring of its root. -/
theorem up_eq (r : F.Root) : upWire (C := C) (C' := C') r = liftAt (slotAt r.item) r.size (·.root r) (· (.square r)) := rfl
section Values
variable (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : F.Values)
theorem wire_times {k : SeedEngine.Kind p.Helper (Slot F.R)} (c : F.Values → k.V) (w : (F.setting C C').Wire k) :
    P.wire (times c w) none h e = k.up (c e) * P.wire w none h e := wire_map P none h e w _
theorem wire_draw {z : Slot F.R} (s : Sort') (g : F.Sources → (F.kind s).V) :
    P.wire (draw (C := C) (C' := C') z s g) none h e = ∑ U, (F.kind s).up (g (h.t U).1) := wire_drawn_none P h e _ _
theorem wire_scale {m : Fin 22} (n : Fin 22) (c : ℤ) (w : F.Line C C' (.ring m)) :
    P.wire (scaleTo n c w) none h e = (c : F.words.R) * P.wire w none h e := wire_map P none h e w _
theorem wire_lift (s n g θ) : P.wire (liftAt (C := C) (C' := C') s n g θ) none h e =
    F.words.alg ((Ring.inverse (-1 - 2 * root (θ e))).val * (∑ U, (g (h.t U).1).val + (-root (θ e)).val)) := by
  rw [liftAt, wire_times, wire_add_none, wire_draw, map_mul, map_add, Nat.cast_sum, map_sum]
  exact congrArg _ (congrArg _ (wire_public P none h e _ _))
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

/-! ## Fixed and covered places -/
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
theorem hiddenAs_known (g g' : F.Sources) : Setting.known (G := F.setting C C') (hiddenAs (C' := C') g) = Setting.known (hiddenAs (C' := C') g') := funext fun U => by
  by_cases e : U = C'
  · simp only [Setting.known, Frame.plus_eq, if_pos e]
  · simp only [Setting.known, Frame.plus_eq, if_neg e, hiddenAs, update_of_ne e]

/-- **Control.** If `r` is left out of the place that opens `u - r`, this place is not one to one in its matched piece, so rule (W2) fails. -/
theorem bare_cover {a : F.Index} (ha : a.val < o.attempts) (c S) :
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

/-- **The rules, kept.** The written program meets both rules. -/
theorem rules_kept (X : F.Rules C C') (ok : F.Ok) (hX : X.Ok) (fit : o.toOrder.Fits) : let P := o.program (X.layout o)
    P.Unread (matching P) ∧ P.Ordered (matching P) :=
  have g := ((programGood p F C C' X ok hX).1.good (.inl o) _ (if_pos fit)).1
  ⟨g.unread, g.ordered⟩

/-! ## Refusals -/
section Refusals
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (Cs : Finset p.Holder) (cap : ℕ) (E : Ports F C C' Q A Z β B) (key : Key) (υ : F.Dg → F.Rounds)
/-- **Control.** The pieces `υ_U` cannot be read before the other streams are named. Once they are named, a later naming changes nothing. -/
theorem read_waits (s : F.Home) : (¬ s.fixed → ∀ rid, turn Cs cap E key υ (.read rid) s = pure (none, s)) ∧
    (s.fixed → ∀ k, turn Cs cap E key υ (.fix k) s = pure ((), s)) :=
  ⟨fun h _ => congrArg (fun y => pure (y, s)) (if_neg fun e => h e.1), fun h _ => if_pos h⟩
end Refusals
/-- **Control.** A batch with a nonce is refused, in the engine and in its functionality, while a coefficient of the key was not stored in some slot at the
helper's salt. -/
theorem no_key (X : F.Rules C C') (hn : 0 < o.attempts) {j} {s : (F.setting C C').Real} {s' : (F.setting C C').Func} {i : Slot F.R × Entry}
    (h : s.stood j (.ring 16) i = none) (h' : s'.stood j (.ring 16) i = none) :
    engine X.profile (.start j (.inl o) ()) s = pure (none, s) ∧ user X.profile (.start j (.inl o) ()) s' = pure (none, s') := by
  by_cases e : o.toOrder.Fits
  · have : X.profile.parse (.inl o) = some ⟨o.program (X.layout o), o.fresh, fun _ c => c.elim⟩ := if_pos e
    simp only [engine, user, this]
    exact ⟨if_neg fun f => Option.isSome_iff_ne_none.1 (f.2.2.2.1 (.ring 16) i ⟨hn, rfl⟩) h,
      if_neg fun f => Option.isSome_iff_ne_none.1 (f.2.2.2.1 (.ring 16) i ⟨hn, rfl⟩) h'⟩
  · have : X.profile.parse (.inl o) = none := if_neg e
    simp only [engine, user, this, and_self]

/-! ## The name of a request -/
section Names
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type} (Cs : Finset p.Holder) (cap : ℕ) (key : Key)
variable (C C') in
/-- Join, where the signer is told the name and keeps its request under this name, with no call of the hash. -/
def joinTold (j : p.Holder) (o : F.Order) (b : Name) (s : F.Home) : F.Code Q A (Prop × F.Home) :=
  (fun r => (r.1.1, r.2)) <$> wired C C' Cs cap key (.call (.join j b))
    { s with desk := { s.desk with book := { s.desk.book with orders := update s.desk.book.orders b (some o.toOrder) } } }
variable (G : (z : (Q ⊕ Bytes) ⊕ Wire.Table F.R) → Two (Two A fun _ => Out) Table.Val z)
theorem fixed_outer {α : Type} (c : With F.R Bytes (fun _ => Out) α) :
    fixed G (outer c : F.Code Q A α) = fixed (Wire.oracles (fun z => G (.inl (.inr z))) fun z => G (.inr z)) c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => cases z <;> exact ih _
variable {s : F.Home} {j : p.Holder} {b : Name} {x : OutsideTables.Order p}
theorem join_leaves (hk : s.desk.book.key ≠ none) (b') : Leaves (fun r => r.2.clash = s.clash ∧ (b ∈ r.2.desk.book.live j → b ∈ s.desk.book.live j ∨
      b = b' ∧ ∃ y ∈ s.desk.book.orders b', s.desk.book.newest j = some (y.salt j))) (wired C C' Cs cap key (.call (.join j b')) s : F.Code Q A _) := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  simp only [wired_eq, move, Wire.Plain, if_true, sending, booked, Book.step, hk, Book.act, serve_pure, map_pure, pure_bind, Wire.sends, Option.elim_none, outer_pure]
  refine ⟨rfl, fun h => ?_⟩
  dsimp only at h
  split_ifs at h with c
  · obtain ⟨y, hy, -, -, e⟩ := c
    simp only [update_self, Set.mem_insert_iff] at h
    exact h.symm.imp_right fun h => ⟨h, y, hy, e⟩
  · exact .inl h
/-- **Control.** A request `x` stands under the name `b`, which is no longer live at the signer `j`, and `j` has a new salt. If `j` is told the name, a request `o` with this salt and the
sizes of `x` makes `b` live again, the MACs of the old hand-offs pass Take, and all items of the batch are free again, also the spent ones. If `j` hashes the request, each
join leaves `b` dead or gives two requests one name, and Take on a dead batch changes no mark. -/
theorem told_name (hk : s.desk.book.key = some key.pub) (hx : s.desk.book.orders b = some x) (dead : b ∉ s.desk.book.live j)
    (old : s.desk.book.newest j ≠ some (x.salt j)) (fit : o.toOrder.Fits) (hj : j ∈ o.signers) (new : s.desk.book.newest j = some (o.salt j))
    (same : o.attempts = x.attempts ∧ o.coins = x.coins) (w c) :
    (∀ r ∈ (fixed G (do
        let r ← joinTold C C' Cs cap key j o b s
        wired C C' Cs cap key (.take j b w c (∑ a, if a ∈ C then 0 else G (.inr (.mac b a j (own c b x a))))) r.2)).support,
      r.1 ∧ ∀ y, o.toOrder.Has b y → r.2.desk.book.mark j y = .free) ∧
    (∀ (E : Ports F C C' Q A Z β B) υ o', Leaves (fun r => r.2.clash ∨ b ∉ r.2.desk.book.live j) (turn Cs cap E key υ (.join j o') s)) ∧
    ∀ (t : F.Home) mac, t.desk.book.key ≠ none → b ∉ t.desk.book.live j →
      Leaves (fun r => ¬ r.1 ∧ r.2.desk.book.mark = t.desk.book.mark) (wired C C' Cs cap key (.take j b w c mac) t : F.Code Q A _) := by
  letI := exactDraws
  refine ⟨fun r hr => ?_, fun E υ o' => ?_, fun t mac tk td => ?_⟩
  · have e : own c b o.toOrder = own c b x := by funext a; simp only [own, same.1, same.2]
    have can : ∃ y ∈ update s.desk.book.orders b (some o.toOrder) b, y.Fits ∧ j ∈ y.signers ∧ s.desk.book.newest j = some (y.salt j) :=
      ⟨_, update_self .., fit, hj, new⟩
    simp only [joinTold, wired_eq, move, Wire.Plain, if_true, sending, booked, Book.step, hk, Book.act, if_pos can, serve_pure, map_pure, pure_bind, Wire.sends,
      Option.elim_none, outer_pure] at hr
    simp only [LowBits.fixed_map, fixed_outer, LowBits.fixed_bind, macsHold, update_self, Option.elim_some, LowBits.fixed_each,
      Calm.fixed_ite, Calm.fixed_look, LowBits.fixed_pure, Calm.ite_pure, Calm.each_pure', PMF.pure_map, PMF.pure_bind, e, Set.mem_insert_iff, true_or, if_true] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr, if_pos (by erw [e])]
    exact ⟨trivial, fun y hy => by simp [Book.setMarks, hy]⟩
  · rw [turn, if_neg (by rw [hk]; nofun)]
    refine Kernel.leaves_bind (Kernel.leaves_true _) fun rid _ => Kernel.leaves_map (Kernel.leaves_mono
      (join_leaves Cs cap key (b := b) (by rw [Swap.file_key, hk]; nofun) _) fun r ⟨e, h⟩ => ?_)
    by_contra! z
    unfold Home.file at e h
    dsimp only at e h
    split at e <;> rename_i hy <;> simp only [hy] at h
    · exact (h z.2).elim dead fun y => by rw [← y.1, hx] at hy; cases hy
    · rename_i y
      obtain ⟨rfl, y', hy', n⟩ := (h z.2).resolve_left dead
      obtain rfl : y' = x := Option.some.inj (hy'.symm.trans (hy.symm.trans hx))
      exact old n
  · obtain ⟨k, tk⟩ := Option.ne_none_iff_exists'.1 tk
    rw [wired_eq, move]
    refine Kernel.leaves_map (Kernel.leaves_via (Kernel.leaves_bind (Kernel.leaves_true _) fun g _ => ?_) _)
    simp only [booked, Book.step, tk, Book.act, if_neg td, serve_pure, map_pure]
    exact ⟨id, rfl⟩
/-- The premises are met by a written state, in which all items are spent. It is not shown to come from a run. -/
theorem told_met {S : Finset p.Holder} (hS : #S = p.T) (hj : j ∈ S) (n : ℕ) (hn : n ≤ p.most) (d : F.Dg) : ∃ (s : F.Home) (x : OutsideTables.Order p) (o : F.Order),
    s.desk.book.key = some key.pub ∧ s.desk.book.orders b = some x ∧ b ∉ s.desk.book.live j ∧ s.desk.book.newest j ≠ some (x.salt j) ∧ o.toOrder.Fits ∧
    j ∈ o.signers ∧ s.desk.book.newest j = some (o.salt j) ∧ (o.attempts = x.attempts ∧ o.coins = x.coins) ∧ o.attempts = n ∧ ∀ y, s.desk.book.mark j y = .spent :=
  ⟨{ desk := { book := { key := some key.pub, keyed := True, orders _ := some ⟨S, n, n, n, 1⟩, newest _ := some 2, mark _ _ := .spent } } }, ⟨S, n, n, n, 1⟩,
    ⟨⟨S, n, n, n, 2⟩, fun _ => d⟩, rfl, rfl, id, by simp, ⟨hS, hn, hn, hn⟩, hj, rfl, ⟨rfl, rfl⟩, rfl, fun _ => rfl⟩
end Names

/-! ## Screens and factors -/
section Guards
open Over Laws Wire.Controls.Sums
/-- The screens and factors of all kits, on the streams `t`. -/
def guardsOf (t : F.Streams) : F.Index → GuardP F.R × Guard2 F.R := fun a =>
  let g (x) := ∑ U, (t U).1.guard a x; let g' (x) := ∑ U, (t U).1.key a x
  ((g none, fun t => (g (some (t, false)), g (some (t, true)))), g' none, fun t b => g' (some (t, b)))
/-- **The rule, kept.** On a true run each place that opens has the value `shown`. Over a uniform hidden stream, beside any known streams, the screens and factors of all
kits are uniform and independent of these values and of all nonces and kits. -/
theorem guards_hidden (ok : F.Ok) (s : Pair) :
    (∀ h x named r, (0 < o.attempts → Fair s h) → ∀ y how, (o.program L).Opens y how → (o.program L).round y ≤ r + 1 →
      (o.program L).truth h x ((o.program L).run h x named r) y = Over.shown h.t s y) ∧
    ∀ (k : F.Streams) (φ : F.Values × (F.Index → MoulinTables.Nonce p.seeds × MoulinTables.Kit p.seeds) → (F.Index → GuardP F.R × Guard2 F.R) → ENNReal),
      let t (h) := Setting.pick (G := F.setting C C') h k
      let seen (h) := (Over.shown (t h) s, fun a => (nonceOf C' (t h) s 0 a, kitOf C' (t h) a))
      mean (unif (F.Sources × F.Values)) (fun h => φ (seen h) (guardsOf (t h))) =
        mean (unif (F.Sources × F.Values)) fun h => mean (unif _) (φ (seen h)) := by
  letI := exactDraws
  refine ⟨fun h x named r fair y how hy le => (valuesShown p F C C' L o s h x named r ok fair).1 y how hy le, fun k φ => ?_⟩
  intro t seen
  have a (gk h) : seen (keyed C' k gk h) = seen h := by
    have e (U) : t (keyed C' k gk h) U = ({ (t h U).1 with key := (t (keyed C' k gk h) U).1.key, guard := (t (keyed C' k gk h) U).1.guard }, (t h U).2) := by
      simp only [t, pick_eq, put']; split_ifs <;> rfl
    have f : t (keyed C' k gk h) = fun U => ({ (t h U).1 with key := (t (keyed C' k gk h) U).1.key, guard := (t (keyed C' k gk h) U).1.guard }, (t h U).2) := funext e
    simp only [seen]
    rw [f]; rfl
  have b (gk h) : guardsOf (t (keyed C' k gk h)) = gk := by
    funext i
    have q (x) : ∑ U, (t (keyed C' k gk h) U).1.guard i x = guardAt (gk i).1 x ∧ ∑ U, (t (keyed C' k gk h) U).1.key i x = keyAt (gk i).2 x := by
      simp only [t, pick_eq]
      exact ⟨(sum_put _ _ (·.guard i x)).trans (sub_add_cancel ..), (sum_put _ _ (·.key i x)).trans (sub_add_cancel ..)⟩
    simp only [guardsOf, q, guardAt, keyAt, if_true, Bool.false_eq_true, if_false]
  rw [← Late.keyed_unif (C' := C') k, mean_comm]
  simp only [a, b]
variable {R : Rings p} {s : Scene R} {g : Tables R} {ε ε' : ℝ} {l : Listing p} {i : ℕ} {π : Pick} {v : Fp}
/-- **Control,** on the sums that a coordinator reads. Let the batch open a screen or a factor of the kit. The screen in `K` tells the verdict at each told number, if
`λ' ≠ 0`. The screen modulo `P` shows `λ` at a false number. A nonzero factor of the token against the verdict shows `λ'` at the place of a corrupt keeper, on true sums. -/
theorem opened_guards (h : Fine s.C s.C' s.Cs R ε ε') (k : s.Has (l.at i).kit) : let y := g (.guards (l.at i).kit); let e := s.read g (.open l i π v)
    ((g .locks).2 ≠ 0 → (e.2 + y.2.1 = 0 ↔ s.verdict (l.at i).kit v)) ∧
    (let d : Fp := s.read g (.mask l i π); v ≠ d → (algebraMap Fp R.L (d - v))⁻¹ * (e.1 + y.1.1) = (g .locks).1) ∧
    ∀ t, p.keeper (.attempt (l.at i).attempt) t ∈ s.C → let b := !s.verdict (l.at i).kit v; y.2.2 t b ≠ 0 →
      ((s.answered g l i π v 0 t).2 b - s.wraps g l.signers (l.at i).attempt t b) / y.2.2 t b = (g .locks).2 := by
  refine ⟨fun ne => ?_, fun ne => ?_, fun t ht hf => ?_⟩
  · rw [read_open h k]
    cases s.verdict (l.at i).kit v <;> simp [ne, CharTwo.add_self_eq_zero]
  · rw [read_mask h k] at ne ⊢
    rw [read_open h k, sub_add_cancel, Algebra.smul_def,
      inv_mul_cancel_left₀ fun z => ne (sub_eq_zero.1 (h.rings.up (z.trans (map_zero _).symm))).symm]
  · rw [answered_eq h k, corrupt_hidden ht]
    simp [mul_div_cancel_left₀ _ hf]
end Guards

end OutsideTables.Run.Controls
