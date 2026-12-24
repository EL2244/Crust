import Rep3.Protocol.Causal
import Rep3.Protocol.TagHash
/-! Forged tags are rare (Step 1 of the paper). -/
namespace Faest.Rep3.Three
namespace Tags
open List (range)
open Order Causal
variable {F : Full} {C : Choice} {P : Program} {B r : Nat} {a : Sent} {κ : Nat → Bits}

/-! ## The keys of the hidden stream affect only the hidden running sums -/

def withKeys (d : Use → Bits) (k : Bits) : Use → Bits | .keys => k | .main => d .main | .pad => d .pad
def rekey (h : Hand) (k : Bits) (H : K) : Hand := { h with H := H, drawn := withKeys h.drawn k }
def keyOwn (me : Me) (k : Bits) (H : K) : Me := { me with own := rekey me.own k H }
def keyNxt (me : Me) (k : Bits) (H : K) : Me := { me with nxt := rekey me.nxt k H }
def ifLayer (v : Bits) : Op → Bits | .layer _ m => m.hashed v | _ => []

section
variable (h : Hand) (me : Me) (k : Bits) (H : K) (op : Op)

theorem rekey_j : (rekey h k H).j = h.j := rfl
theorem rekey_main : (rekey h k H).drawn .main = h.drawn .main := rfl
theorem rekey_pad : (rekey h k H).drawn .pad = h.drawn .pad := rfl
theorem rekey_state : (rekey h k H).state = h.state := rfl
theorem rekey_memory : (rekey h k H).memory = h.memory := rfl
theorem rekey_tosses : (rekey h k H).tosses = h.tosses := rfl
theorem rekey_get : (rekey h k H).get = h.get := rfl
theorem rekey_mask : (rekey h k H).mask = h.mask := rfl
theorem rekey_operand : (rekey h k H).operand = h.operand := by unfold Hand.operand; rw [rekey_get]
theorem rekey_secret (i) : (rekey h k H).secret i op = h.secret i op := by cases op <;> simp only [Hand.secret, rekey_get, rekey_main]

theorem rekey_update (w v) : (rekey h k H).update w v op = { h.update w v op with H := H + hash k (ifLayer v op) } := by
  cases op <;> simp only [ifLayer, hash_nil, K.add_zero, Hand.update, rekey_get, rekey_mask, rekey_main, rekey_memory, rekey_state, rekey_tosses] <;> rfl

theorem nxt_toPrev : (keyNxt me k H).toPrev op = me.toPrev op := by
  cases op <;> simp only [Me.toPrev, keyNxt, Me.operand, Me.shares, Me.i, rekey_main, rekey_pad, rekey_memory, rekey_operand, rekey_secret]

theorem own_toPrev (n : op.shows (me.i + 2) = none) : (keyOwn me k H).toPrev op = me.toPrev op := by
  cases op <;> simp only [Me.toPrev, keyOwn, Me.operand, Me.shares, Me.i, rekey_main, rekey_j, rekey_memory, rekey_operand, rekey_mask,
    rekey_tosses, n, Option.isSome_none, Bool.false_eq_true, ite_false]

theorem nxt_toNext : (keyNxt me k H).toNext op = me.toNext op := by simp only [Me.toNext, nxt_toPrev]; rfl

theorem own_toNext : (keyOwn me k H).toNext op = me.toNext op := by
  unfold Me.toNext
  split
  · rw [own_toPrev _ _ _ _ rfl]
  · rw [own_toPrev _ _ _ _ rfl]
  · simp only [keyOwn, Me.i, rekey_j, rekey_secret, rekey_pad]

theorem own_value (x y) : (keyOwn me k H).value op x y = me.value op x y := by
  simp only [Me.value, own_toNext]; simp only [keyOwn, Me.i, rekey_j, rekey_secret]

theorem nxt_value (l k' H' x) : (keyNxt me k H).value op x ((keyOwn l k' H').toPrev op) = me.value op x (l.toPrev op) := by
  unfold Me.value
  split
  · rw [own_toPrev _ _ _ _ rfl, nxt_toNext]
  · rw [own_toPrev _ _ _ _ rfl, nxt_toNext]
  · simp only [keyNxt, Me.i, rekey_secret]

theorem update_own (v) : h.update ((keyOwn me k H).toPrev op) v op = h.update (me.toPrev op) v op := by
  cases op
  case toss | opening => simp only [Hand.update]
  all_goals rw [own_toPrev _ _ _ _ rfl]

theorem own_accepts (x y) : (keyOwn me k H).accepts op x y = me.accepts op x y := by
  have : (keyOwn me k H).tagMatches op x y = me.tagMatches op x y := rfl
  simp only [Me.accepts, Me.passes, own_value, own_toNext, this]

theorem nxt_passes (l k' H' x) : (keyNxt me k H).passes op x ((keyOwn l k' H').toPrev op) = me.passes op x (l.toPrev op) := by
  simp only [Me.passes, nxt_value, nxt_toNext]
  split
  · rfl
  · rw [own_toPrev _ _ _ _ rfl]
  · rfl

end

def keyed (F : Full) (κ : Nat → Bits) : Full :=
  { F with blocks := fun j r => if j = F.c + 2 then withKeys (F.blocks j r) (κ r) else F.blocks j r }

/-- The values `m` of `L` and of `R`. -/
def mL (F : Full) (r : Nat) : Bits := ifLayer ((F.left r).value (F.op r) ((F.right r).toNext (F.op r)) (F.got (F.c + 2) r)) (F.op r)
def mR (F : Full) (r : Nat) : Bits := ifLayer ((F.right r).value (F.op r)
  (if ((F.op r).shows (F.c + 1)).isSome then (F.nominal r).toNext (F.op r) else F.got (F.c + 1) r) ((F.left r).toPrev (F.op r))) (F.op r)
def sum (κ y : Nat → Bits) (r : Nat) : K := total (range r) fun s => hash (κ s) (y s)

theorem keyed_c : (keyed F κ).c = F.c := rfl
theorem keyed_op : (keyed F κ).op r = F.op r := rfl
theorem keyed_got : (keyed F κ).got = F.got := rfl
theorem keyed_path : (keyed F κ).path = F.path := rfl
theorem keyed_out : (keyed F κ).out = F.out := rfl
theorem keyed_agreed : (keyed F κ).agreed r = F.agreed r := rfl
theorem keyed_gets : (keyed F κ).Gets = F.Gets := rfl

theorem keyed_me (F : Full) (κ r) : (keyed F κ).left r = keyOwn (F.left r) (κ r) (sum κ (mL F) r) ∧
    (keyed F κ).right r = keyNxt (F.right r) (κ r) (sum κ (mR F) r) := by
  have l (r) (s : Share × Share) (H) : (keyed F κ).leftOf r ({ s.1 with H := H }, s.2) = keyOwn (F.leftOf r s) (κ r) H := by
    simp [Full.leftOf, Full.hand, keyed, keyOwn, rekey]
  have m (r) (s : Share × Share) (H) : (keyed F κ).rightOf r (s.1, { s.2 with H := H }) = keyNxt (F.rightOf r s) (κ r) H := by
    simp [Full.rightOf, Full.hand, keyed, keyNxt, rekey]
  induction r with
  | zero => exact ⟨l 0 ({}, {}) 0, m 0 ({}, {}) 0⟩
  | succ r ih =>
    have n : (keyed F κ).nominal r = F.nominal r := by simp only [Full.nominal, ih.1, ih.2, keyOwn, keyNxt]
    rw [Full.left, Full.left, Full.right, Full.right, ← l, ← m]
    simp only [shares_left, shares_right, n, ih.1, ih.2, keyed_op, keyed_c, keyed_got, Me.update, nxt_toNext, nxt_toPrev, own_value, nxt_value,
      update_own]
    simp only [keyOwn, keyNxt, rekey_update, sum, total_range_succ, mL, mR, and_self]

theorem keyed_nominal : (keyed F κ).nominal r = F.nominal r := by simp only [Full.nominal, keyed_me, keyOwn, keyNxt]

theorem keyed_line (i) : (keyed F κ).line i r = F.line i r := by
  have d : (keyed F κ).dead r = F.dead r := by simp only [Full.dead, keyed_op, keyed_agreed, keyed_me, keyOwn, rekey_tosses]
  have f : (keyed F κ).forced r = F.forced r := by simp only [Full.forced, keyed_nominal, keyed_op, keyed_c, keyed_path, keyed_out]
  simp only [Full.line, d, Full.leftLine, Full.rightLine, f, keyed_c, keyed_op, keyed_me, keyed_nominal, keyed_agreed, own_accepts, own_toNext,
    nxt_toNext, nxt_toPrev, nxt_passes]
  simp only [keyOwn, keyNxt, rekey_pad]

theorem keyed_reach : (keyed F κ).reach a r = F.reach a r := by
  induction r with
  | zero => rfl
  | succ r ih => funext i; simp only [Full.reach, ih, keyed_line, keyed_c, keyed_op, keyed_path, keyed_gets]

theorem keyed_seen : (keyed F κ).seen a = F.seen a := by
  funext i r; unfold Full.seen; rw [keyed_reach, keyed_line, keyed_op, keyed_c, keyed_path]

/-! ## The one attempt -/

/-- The ideal test of `R` fails on `m` in the reveal `r`. -/
def Attempt (F : Full) (a : Sent) (r : Nat) (m : Bits) : Prop := ((F.op r).shows (F.c + 1)).isSome ∧ F.reach a r (F.c + 1) ∧
  F.Gets a (F.c + 1) r m ∧ ¬ (F.agreed r = true ∧ m = (F.nominal r).toNext (F.op r))

theorem Attempt.last (g : F.Good C P B) {m s} (h : Attempt F a r m) (k : F.reach a s (F.c + 1)) : s ≤ r := Nat.le_of_not_lt fun l => by
  obtain ⟨-, -, -, m', e, ok⟩ := reach_le k l
  cases e.1.symm.trans h.2.2.1.1
  obtain ⟨n, e⟩ := Option.isSome_iff_exists.1 h.1
  simp [line_right (alive g ⟨_, h.2.1⟩), Full.rightLine, e] at ok
  exact h.2.2.2 ok.1

theorem of_forged (h : (keyed F κ).Forged a) : ∃ r m, Attempt F a r m ∧ (keyed F κ).tagOk r m = true := by
  simp only [Full.Forged, keyed_reach, keyed_c, keyed_op, keyed_gets, keyed_agreed, keyed_nominal] at h
  obtain ⟨r, m, s, x, -, e, ok, no⟩ := h
  exact ⟨r, m, ⟨s, x, e, no⟩, ok⟩

theorem reveal {op : Op} {c : Party} {n} (h : op.shows (c + 1) = some n) :
    op.size c (c + 1) = some (n + 128) ∧ op.need (c + 2) .keys = keySize n ∧
    (∀ me : Me, me.i = c → me.toNext op = me.own.secret (c + 1) op ++ me.own.drawn .pad) ∧
    ∀ me : Me, me.i = c + 2 → me.toPrev op = me.own.tag (me.nxt.drawn .pad) (me.nxt.secret (c + 1) op) := by
  cases op
  case toss | opening => simp +contextual [Len.size_next, Op.sizeToNext, Op.need, Me.toNext, Me.toPrev, h]
  all_goals cases h

theorem layer_values (g : F.Good C P B) {ps sh} (e : F.op r = .layer ps sh) :
    let n := if packedSize (maskedOf ps) = 0 then 0 else packedSize (maskedOf ps) + sh.extra
    (mL F r).length = n ∧ (mR F r).length = n ∧ (mL F r = mR F r → F.got (F.c + 1) r = maskedPart ps (F.got (F.c + 2) r)) := by
  have l := g.length_gotRight r
  rw [e, Len.layerNext] at l
  obtain ⟨a, b, eb, -, rfl⟩ := g.place e (Paths.lt_of_opAt e nofun)
  have keeps := g.valid.keeps a ps b (eb ▸ Paths.follow_branch ..)
  simp only [mL, mR, e, ifLayer, Me.value, Me.toNext, Op.shows, Option.isSome_none, Bool.false_eq_true, ite_false]
  refine ⟨by simp [length_hashed], by simp [length_hashed, l], fun h => ?_⟩
  replace h := keeps _ _ (by simp) (by simp [l]) h
  rw [xorBits_comm _ (maskedPart ps ((F.left r).toPrev _)), ← xorBits_assoc, xorBits_comm, xorBits_comm _ (F.got (F.c + 1) r)] at h
  exact (xor_right_cancel (by simp) (by simp [l]) h).symm

theorem values (g : F.Good C P B) (r) : (mL F r).length = (mR F r).length ∧
    ((mR F r).length ≠ 0 → (F.op r).need (F.c + 2) .keys = keySize (mR F r).length) := by
  cases e : F.op r with
  | layer ps sh =>
    obtain ⟨x, y, -⟩ := layer_values g e
    rw [x, y]
    refine ⟨rfl, fun h => ?_⟩
    have z : packedSize (maskedOf ps) ≠ 0 := fun z => h (ite_eq_left z)
    rw [ite_eq_right z]
    exact ite_eq_right fun k => z (by rw [List.isEmpty_iff.1 k]; rfl)
  | _ => simp [mL, mR, e, ifLayer]

theorem regroup {b x H b' x' H' : K} (h : b + x + H = b' + x' + H') : H + H' + (x + x') = b + b' := by grind
theorem eq_of_sum {x y : K} (h : x + y = 0) : x = y := by grind

theorem forged_le (g : F.Good C P B) (hB : bitsRead F.path (F.c + 2) ≤ B) :
    avg (fun τ : BitVec B => ind ((keyed F (block F.path (F.c + 2) τ.getLsbD · .keys)).Forged a)) ≤ 2 / 2 ^ 128 := by
  refine Classical.byCases (p := ∃ r m, Attempt F a r m) (fun ⟨r, m, at'⟩ => ?_) fun no => by
    rw [never fun τ h => have ⟨r, m, x, _⟩ := of_forged h; no ⟨r, m, x⟩]; decide +kernel
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 at'.1
  obtain ⟨size, need, toNext, toPrev⟩ := reveal hn
  have lm : m.length = n + 128 := by rw [at'.2.2.1.2, size]; rfl
  have lx : ((F.left r).nxt.secret (F.c + 1) (F.op r)).length = n := by rw [(g.leftSized r).nxt.secret, hn]; rfl
  have lb : ((F.left r).nxt.drawn .pad).length = 128 := (g.leftSized r).nxt.pad.trans (congrArg (·.elim 0 fun _ => 128) hn)
  obtain ⟨u, ur, us⟩ : ∃ u : Nat → Bits, u r = (F.left r).nxt.secret (F.c + 1) (F.op r) ∧ ∀ s, s ≠ r → u s = mL F s :=
    ⟨fun s => if s = r then _ else _, ite_eq_left rfl, fun _ h => ite_eq_right h⟩
  obtain ⟨v, vr, vs⟩ : ∃ v : Nat → Bits, v r = m.take n ∧ ∀ s, s ≠ r → v s = mR F s :=
    ⟨fun s => if s = r then _ else _, ite_eq_left rfl, fun _ h => ite_eq_right h⟩
  have len (s) : (u s).length = (v s).length ∧ ((v s).length ≠ 0 → (F.op s).need (F.c + 2) .keys = keySize (v s).length) := by
    by_cases e : s = r
    · simp [e, ur, vr, lx, lm, need]
    · rw [us s e, vs s e]; exact values g s
  have eqn {κ} (h : (keyed F κ).Forged a) :
      sum κ (fun s => u s ⊻ v s) (r + 1) = element ((F.left r).nxt.drawn .pad) 0 + element (m.drop n) 0 := by
    obtain ⟨r', m', x, ok⟩ := of_forged h
    obtain rfl : r = r' := Nat.le_antisymm (x.last g at'.2.1) (at'.last g x.2.1)
    obtain rfl : m = m' := Option.some.inj (at'.2.2.1.1.symm.trans x.2.2.1.1)
    rw [Full.tagOk, (keyed_me ..).1, (keyed_me ..).2, keyed_op, toPrev _ rfl, Me.tagMatches, show (keyNxt (F.right r) _ _).i = F.c + 1 from rfl,
      hn, Option.all_some, decide_eq_true_eq, Hand.tag, Hand.tag, elements_single_inj] at ok
    simp only [keyOwn, keyNxt, rekey, withKeys, sum] at ok
    rw [sum, total_range_succ, hash_xor (len r).1, ur, vr, total_congr (g := fun s => hash (κ s) (mL F s) + hash (κ s) (mR F s)) fun s h => by
      have := Nat.ne_of_lt (List.mem_range.1 h)
      rw [hash_xor (len s).1, us s this, vs s this], total_add]
    exact regroup ok
  by_cases nz : ∃ s l, s < r + 1 ∧ element (u s ⊻ v s) l ≠ 0
  · obtain ⟨s, l, hs, nz⟩ := nz
    have e : (u s ⊻ v s).length = (v s).length := by simp [(len s).1]
    exact Rat.le_trans (avg_mono fun τ => ind_mono eqn)
      (hashes_rare hB (fun s => u s ⊻ v s) hs (e ▸ (len s).2 fun z => nz (element_of_le (by omega))) nz _)
  have same (s) (hs : s < r + 1) : u s = v s := element_ext (len s).1 fun l _ =>
    eq_of_sum (by rw [← element_xor (len s).1]; exact Classical.not_not.1 fun h => nz ⟨s, l, hs, h⟩)
  rw [never fun τ h => at'.2.2.2 ⟨agreed_iff.2 fun s ps sh l e => (layer_values g e).2.2 ?_, ?_⟩]
  · decide +kernel
  · rw [← us s (by omega), ← vs s (by omega), same s (by omega)]
  · have := eqn h
    rw [sum, total_eq_zero fun s h => by rw [hash_xor (len s).1, same s (List.mem_range.1 h), K.add_self]] at this
    have pad : (F.left r).nxt.drawn .pad = m.drop n := element_ext (by simp [lb, lm]) fun l h => by
      rw [show l = 0 by omega]; exact eq_of_sum this.symm
    rw [toNext _ rfl, Full.nominal, pad, ← ur, same r (by omega), vr, List.take_append_drop]

/-! ## Drawing the keys afresh -/

noncomputable def shift (I : Inst) (out : Result) (τ σ : BitVec I.B) : BitVec I.B :=
  patch (I.path out) (I.c + 2) (fun r => withKeys (fun _ => []) (block (I.path out) (I.c + 2) τ.getLsbD r .keys)) σ

theorem full_shift (I : Inst) (τ σ input a out) : I.full (shift I out τ σ) input a out =
    keyed (I.full σ input a out) (block (I.path out) (I.c + 2) (σ ^^^ τ).getLsbD · .keys) := by
  simp only [keyed, Inst.full, Choice.full, Full.mk.injEq, true_and, and_true]
  funext j r u
  show block (I.path out) j (I.streams _ j) r u =
    (if j = I.c + 2 then withKeys (block (I.path out) j (I.streams σ j) r) _ else block (I.path out) j (I.streams σ j) r) u
  by_cases e : j = I.c + 2 <;> simp only [Inst.streams, e, ite_true, ite_false]
  cases u
  case keys => exact (block_patch (I.path_reads ..) ..).trans (by simp only [withKeys]; rw [fit_self (length_block ..), block_xor])
  all_goals exact block_patch_nil (I.path_reads ..) σ rfl

end Tags
open Tags

theorem tagStep : TagStep := by
  intro I box final adaptive
  let out (a : Sent) := box (extract (I.P.inputs I.c) (I.known (I.c + 1)) (a (I.c + 2)))
  have run (τ σ a) : I.sim box (shift I (out a) τ σ) a =
    keyed (I.sim box σ a) (block (I.path (out a)) (I.c + 2) (σ ^^^ τ).getLsbD · .keys) := full_shift ..
  have same (τ σ) : final (shift I (out (final σ)) τ σ) = final σ := (adaptive σ _).resolve_right fun ⟨a, sub, _, ne⟩ =>
    ne (by rw [← Causal.sim _ _ _ sub, ← Causal.sim _ _ _ sub, run, keyed_seen])
  have inj (τ x y) (e : shift I (out (final x)) τ x = shift I (out (final y)) τ y) : x = y := by
    have := congrArg (fun σ => shift I (out (final σ)) τ σ) e
    simp only [same] at this
    simpa only [shift, patch_patch] using this
  rw [← avg_const (α := BitVec I.B) (avg _), ← avg_congr fun τ => avg_inj _ (inj τ) fun σ => ind ((I.sim box σ (final σ)).Forged (final σ)),
    avg_comm]
  refine avg_le fun σ => ?_
  simp only [same, run]
  rw [Reg.xor_left σ fun τ => ind ((keyed (I.sim box σ (final σ)) (block (I.path (out (final σ))) (I.c + 2) τ.getLsbD · .keys)).Forged (final σ))]
  exact forged_le (F := I.sim box σ (final σ)) (I.good ..) (I.path_reads ..)

end Faest.Rep3.Three
