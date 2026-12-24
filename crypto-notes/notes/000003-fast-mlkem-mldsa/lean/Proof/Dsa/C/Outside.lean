import Proof.Dsa.C.Sponge
import NistP.Edge.QuietDef
import Proof.Top.Past
/-! # The routine that message_state calls -/
namespace PQ.Dsa.C
open NistP.Edge Spec.Keccak
variable [Perm]

variable {P : Program} {X : Outside}

theorem length_permute (a : Spec.Keccak.State) : (permute a).length = 25 := by
  simp [permute, roundConstants, Perm.length]

/-- The calls that the functions make: arguments that fit the signature, 1 to 12 blocks, and all inputs initialized. -/
def Proper (a64 : Bool) (s : Nat) (a : List Val) (m : Mem) : Prop :=
  ∃ n ins, 1 ≤ n ∧ n ≤ 12 ∧ (Keccak.oneSig a64 s 17 n).Fits m a ∧ (Keccak.oneSig a64 s 17 n).inCells m a = List.map cells ins

open Classical in
noncomputable def only (X : Outside) (f : String) (a64 : Bool) (s : Nat) : Outside := fun g a m => 
  if g = f ∧ Proper a64 s a m then (X g a m).map fun r => (r.1, keep m r.2) else none

omit [Perm] in
theorem fills_iff {ins ins' : List Bytes} : Fills (ins.map cells) ins' ↔ ins' = ins := by
  refine ⟨fun ⟨l, h⟩ => List.ext_getElem (by simpa using l.symm) fun i h1 h2 => ?_, fun e => e ▸ ⟨by simp, fun i hi => ?_⟩⟩
  · have := h i h1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h2, Option.map_some, Option.getD_some] at this
    refine List.ext_getElem (by simpa [cells] using this.1.symm) fun j j1 j2 => ?_
    rcases this.2 j j1 with e | e <;> simp [cells, j2] at e
    exact e.symm
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact ⟨by simp [cells], fun j hj => .inl (by simp [cells, hj])⟩

omit [Perm] in
theorem fits_wide {g : Sig} {m a} (h : g.Fits m a) : g.Fits m a true := by
  obtain ⟨l, x, e, ok, ap⟩ := h
  refine ⟨l, x, e, fun y hy => ?_, ap⟩
  have w {n al} (k : m.ok y.at' n al = true) : m.ok (widen true m y.at') n al = true := by
    have f := Ly.ok_facts k
    exact Ly.ok_intro f.1 (Nat.le_refl _) ⟨Nat.zero_le _, Nat.le_trans f.2.2.1 f.2.2.2, Nat.le_refl _⟩ (Ly.ok_aligned k)
  exact ⟨w (ok y hy).1, fun z => Ly.room_intro (w (ok y hy).1) (Ly.room_opened (p := y.at') ((ok y hy).2 z))⟩

omit [Perm] in
/-- The form of the arguments. -/
theorem proper_args {a64 s n m a} (h : (Keccak.oneSig a64 s 17 n).Fits m a) :
    ∃ p q, a = [.ptr p, .ptr q, .int n] ∧ m.room p 200 1 = true := by
  obtain ⟨len, l, e, ok, -⟩ := h
  match a, len with
  | [u, v, w], _ =>
  simp only [Keccak.oneSig, List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, e1, _, ⟨_, e2, _, ⟨_, e3, _, rfl, rfl⟩, rfl⟩, rfl⟩ := e
  cases u <;> simp only [Param.both, Param.areas, reduceCtorEq, Option.some.injEq] at e1
  cases v <;> simp only [Param.input, Param.areas, reduceCtorEq, Option.some.injEq] at e2
  cases w <;> simp only [Param.areas, reduceCtorEq, Option.ite_none_right_eq_some] at e3
  subst e1
  rw [e3.1]
  exact ⟨_, _, rfl, (ok _ (List.mem_cons_self ..)).2 rfl⟩

omit [Perm] in
theorem lanes_words {y : List Isa.W} (h : y.length = 25) : lanes (Isa.bytesOf y 200) = y := by
  refine List.ext_getElem (by simp [lanes, h]) fun k h1 h2 => BitVec.eq_of_toNat_eq ?_
  have e := little_part (Isa.bytesOf y 200) (8 * k) 8
  rw [unle_slice, unle_raw, Lanes.bytesOf_eq, Math.Dsa.little_wordBytes, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul] at e
  have d := Math.Dsa.digit_mod (c := 64) (x := Math.Dsa.value y) (i := k) (n := 8 * 200) (by omega)
  rw [Math.Dsa.digit_value, Math.Dsa.digit, show 64 * k = 8 * (8 * k) by omega] at d
  simp only [lanes, List.getElem_map, List.getElem_range, BitVec.toNat_ofNat]
  rw [Math.Dsa.part] at e
  rw [Lanes.bytesOf_eq, e, d, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  exact Nat.mod_eq_of_lt y[k].isLt

omit [Perm] in
theorem word_at (b : List UInt8) {j : Nat} (h : 8 * j + 8 ≤ b.length) : (Top.toWords (cooked b)).getD j 0 = BitVec.ofNat 64 (wd b j) := by
  have : j < (cooked b).length / 8 := by simp; omega
  rw [wd, ← raw_cooked b, ← little_part, raw_cooked]
  simp only [Top.toWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this]; rfl

theorem taken_succ (a : Spec.Keccak.State) (d : List UInt8) (b : Nat) :
    taken a d (b + 1) = permute (List.zipWith (· ^^^ ·) (taken a d b) (state (slice d (136 * b) 136))) := by
  rw [taken, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, absorbBlock, taken, state]

theorem after_taken {a64 n} {s d : List UInt8} (hs : s.length = 200) (hd : d.length = 136 * n) : ∀ b ≤ n,
    (Keccak.lone a64).after 17 n (Top.toWords (cooked (s ++ d))) 0 b = taken (state s) d b
  | 0, _ => by
    rw [Keccak.Pool.after, taken, List.range_zero, List.foldl_nil, state_eq]
    exact List.map_congr_left fun k hk => by
      have := List.mem_range.1 hk
      rw [show (Keccak.lone a64).place k 0 = k from rfl, word_at _ (by simp; omega), wd, slice_left (by omega), wd]
  | b + 1, h => by
    have len : ∀ b, (taken (state s) d b).length = 25 := fun b => by
      cases b with
      | zero => simp [taken, state, lanes]
      | succ b => rw [taken_succ]; exact length_permute _
    have step := taken_succ (state s) d b
    rw [Keccak.Pool.after, after_taken hs hd b (by omega), step, state_eq (slice ..)]
    have len := len b
    generalize taken (state s) d b = A at len ⊢
    refine congrArg permute ?_
    refine List.ext_getElem (by simp [Keccak.xorIn, len]) fun k h1 h2 => ?_
    have k25 : k < 25 := by simpa [Keccak.xorIn] using h1
    simp only [Keccak.xorIn, List.getElem_map, List.getElem_range, List.getElem_zipWith, show (0 : Nat) < 2 by decide, ite_true]
    congr 1
    · simp [len, k25]
    · by_cases c : k < 17
      · have := Nat.mul_le_mul_left 136 h
        simp only [Keccak.section_, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c, Option.map_some, Option.getD_some]
        rw [← List.getD_eq_getElem?_getD, word_at _ (by simp [Keccak.lone]; omega), wd, wd, slice_right (by simp [Keccak.lone]; omega), slice_slice (by omega)]
        congr 3; simp [Keccak.lone]; omega
      · rw [wd_far (by rw [length_slice]; omega)]; simp [Keccak.section_, c]

section
variable {a64 : Bool} {s : Nat} {f : String}

abbrev one (a64 : Bool) (s n : Nat) : Meaning := (Top.Common.one a64 17 n).meaning s

theorem after_call (ho : ∀ n, 1 ≤ n → n ≤ 12 → Obeys X f (one a64 s n)) {a m n ins} (h1 : 1 ≤ n) (h2 : n ≤ 12)
    (fit : (Keccak.oneSig a64 s 17 n).Fits m a) (e : (Keccak.oneSig a64 s 17 n).inCells m a = List.map cells ins) :
    ∃ p r, a = [.ptr p, .ptr r, .int n] ∧ m.room p 200 1 = true ∧ ∃ m', X f a m = some (.unset, m') ∧ Alike m' (m.write p (bytes (raw
      (Isa.bytesOf (Keccak.oneResult a64 17 n (Top.toWords ins.flatten)) 200)))) := by
  obtain ⟨p, r, rfl, room⟩ := proper_args fit
  obtain ⟨ins', outs, v, m', fl, x, po, oc, hv, sz, fm, fr⟩ := ho n h1 h2 m _ (fits_wide fit) ⟨ins, e ▸ fills_iff.2 rfl⟩ fun _ _ => trivial
  obtain rfl := fills_iff.1 (e ▸ fl)
  obtain ⟨_, rfl, rfl⟩ := po
  obtain rfl : v = .unset := hv
  refine ⟨p, r, rfl, room, m', x, ?_⟩
  have oc : m'.read p 200 = cells (Isa.bytesOf (Keccak.oneResult a64 17 n (Top.toWords ins'.flatten)) 200) := List.head_eq_of_cons_eq oc
  generalize ho : Isa.bytesOf _ 200 = o at oc ⊢
  have lo : o.length = 200 := by simp [← ho]
  rw [cells_eq] at oc
  have f := Ly.ok_facts (Ly.room_ok room)
  refine alike_of (fun b => (fm b).trans (Mem.shape_write ..).symm) fun b x => ?_
  rw [Mem.cell_write]
  split
  · rename_i h
    have l : x - p.off < 200 := by simpa [bytes, lo] using h.2.2.1
    rw [← oc, h.1]; simp [Mem.read, l, show p.off + (x - p.off) = x by omega]
  · rename_i h
    refine (fr b x).resolve_right fun ⟨⟨_, _, _, _, _, _, p', s', k, k', w⟩, _⟩ => h ?_
    simp [Top.Common.meaning, Top.onWords, Keccak.oneSig, Param.both, Param.input] at k
    rcases k with ⟨⟨-, -, -, rfl, rfl, -⟩, rfl⟩ | ⟨⟨-, -, -, rfl, rfl, -⟩, rfl⟩ <;> simp at k'
    subst k'
    obtain ⟨rfl, w⟩ := w
    simp [bytes, lo] at w ⊢; omega

theorem only_call (ho : ∀ n, 1 ≤ n → n ≤ 12 → Obeys X f (one a64 s n)) {a m n ins} (h1 : 1 ≤ n) (h2 : n ≤ 12)
    (fit : (Keccak.oneSig a64 s 17 n).Fits m a) (e : (Keccak.oneSig a64 s 17 n).inCells m a = List.map cells ins) :
    ∃ p r, a = [.ptr p, .ptr r, .int n] ∧ m.room p 200 1 = true ∧ only X f a64 s f a m = some (.unset, m.write p (bytes (raw
      (Isa.bytesOf (Keccak.oneResult a64 17 n (Top.toWords ins.flatten)) 200)))) := by
  obtain ⟨p, r, z, room, m', x, al⟩ := after_call ho h1 h2 fit e
  exact ⟨p, r, z, room, (ite_eq_left ⟨rfl, n, ins, h1, h2, fit, e⟩).trans (by rw [x, Option.map_some, keep_write al])⟩

omit [Perm] in
theorem proper {g a m r} (h : only X f a64 s g a m = some r) : g = f ∧ Proper a64 s a m := by
  unfold only at h; split at h
  · assumption
  · cases h

theorem absorbing (hf : P.funcs.lookup f = none) (ho : ∀ n, 1 ≤ n → n ≤ 12 → Obeys X f (one a64 s n)) :
    Absorbing P (only X f a64 s) f := fun {m p r n c d} lc ld hn room hc hd ap => by
  have fit : (Keccak.oneSig a64 s 17 n).Fits m [.ptr p, .ptr r, .int n] := by
    refine ⟨rfl, [[⟨p, 200, 1, true⟩], [⟨r, 8 * 17 * n, 1, false⟩], []], by simp [Keccak.oneSig, Param.both, Param.input, Param.areas], ?_, ?_⟩
    · have := hd.1; rw [ld] at this
      simp [widen, room, Ly.room_ok room, this]
    · simpa using ap
  have e : (Keccak.oneSig a64 s 17 n).inCells m [.ptr p, .ptr r, .int n] = List.map cells [cooked c, cooked d] := by
    have h1 := hc.2; have h2 := hd.2
    rw [lc] at h1; rw [ld] at h2
    simp [Sig.inCells, Keccak.oneSig, Param.both, Param.input, spanCells, plus, cells_eq, raw_cooked, bytes, ← h1, ← h2]
  obtain ⟨_, _, z, -, x⟩ := only_call ho hn.1 hn.2 fit e
  cases z
  refine Call.outside hf x ⟨_, by simp, rfl, rfl, ?_⟩
  have : [cooked c, cooked d].flatten = cooked (c ++ d) := by simp [cooked]
  rw [state, cooked_raw, lanes_words (by simp [Keccak.oneResult, Keccak.Pool.final]), this, ← after_taken (a64 := a64) lc ld n (Nat.le_refl _)]
  have find : ∀ k < 25, (Keccak.lone a64).find 1 k = some (0, k) := by cases a64 <;> decide +kernel
  have len : ((Keccak.lone a64).after 17 n (Top.toWords (cooked (c ++ d))) 0 n).length = 25 := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact length_permute _
  refine List.ext_getElem (by simp [Keccak.oneResult, Keccak.Pool.final, len]) fun k h1 h2 => ?_
  have k25 : k < 25 := len ▸ h2
  simp [Keccak.oneResult, Keccak.Pool.final, find k k25, h2]

omit [Perm] in
theorem tame {ι : Type} {π : ι → Perm} {X : ι → Outside} (ho : ∀ w n, 1 ≤ n → n ≤ 12 → Obeys (X w) f (@one (π w) a64 s n)) :
    Tame (∃ w, · = only (X w) f a64 s) [f] [] := by
  rintro _ ⟨w, rfl⟩ g _ a m v m' h
  · obtain ⟨rfl, n, ins, h1, h2, fit, e⟩ := proper h
    obtain ⟨p, r, rfl, room, x⟩ := @only_call (π w) _ _ _ _ (ho w) _ _ _ _ h1 h2 fit e
    rw [x] at h; cases h
    have f := Ly.ok_facts (Ly.room_ok room)
    refine ⟨by simp, fun b hb => ?_, fun b o ne => ⟨p, by simp, ?_⟩, nofun⟩
    · have op := Ly.room_opened room
      rw [Mem.getElem?_write]
      by_cases z : b = p.blk
      · subst z; cases y : m[p.blk]? <;> simp_all [Mem.opened]
      · cases m[b]? <;> simp [z]
    · rw [Mem.cell_write] at ne
      split at ne
      · rename_i h; simp [bytes] at h; omega
      · exact absurd rfl ne

def touches (a64 : Bool) (s : Nat) (_ : String) : List Val → List Event
  | [u, v, .int n] => (Keccak.oneSig a64 s 17 n).touched #[] [u, v, .int n]
  | _ => []

omit [Perm] in
theorem Proper.alike {a m m2 n ins} (al : Alike m m2) (fit : (Keccak.oneSig a64 s 17 n).Fits m a)
    (e : (Keccak.oneSig a64 s 17 n).inCells m a = List.map cells ins) :
    (Keccak.oneSig a64 s 17 n).Fits m2 a ∧ (Keccak.oneSig a64 s 17 n).inCells m2 a = List.map cells ins := by
  obtain ⟨p, r, rfl, -⟩ := proper_args fit
  refine ⟨?_, by simpa only [Sig.inCells, Keccak.oneSig, Param.both, Param.input, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, spanCells, al.read] using e⟩
  obtain ⟨l, x, e, ok, ap⟩ := fit
  exact ⟨l, x, e, fun y hy => by simpa only [widen, Bool.false_eq_true, ite_false, al.ok, al.room] using ok y hy, ap⟩

theorem follows {Λ} (ho : ∀ n, 1 ≤ n → n ≤ 12 → Obeys X f (one a64 s n)) (hs : ∀ n, 1 ≤ n → n ≤ 12 → Shows Λ f (one a64 s n)) :
    Follows X Λ (only X f a64 s) fun g a _ => touches a64 s g a := fun g a m r m2 h al => by
  obtain ⟨rfl, n, ins, h1, h2, fit, e⟩ := proper h
  obtain ⟨p, q, rfl, -, x⟩ := only_call ho h1 h2 fit e
  rw [x] at h; cases h
  obtain ⟨fit, e⟩ := Proper.alike al fit e
  obtain ⟨_, _, z, -, m', x, k⟩ := after_call ho h1 h2 fit e
  cases z
  refine ⟨m', (al.write ..).trans k.symm, x, (hs n h1 h2 m2 _ [] (fits_wide fit) ⟨ins, e ▸ fills_iff.2 rfl⟩ fun i _ => ?_).trans ?_⟩
  · rcases i with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [Meaning.seen, Sig.inPublic, Top.Common.meaning, Top.onWords, Keccak.oneSig, Param.both, Param.input]
  · simp [spelled, touches, Sig.touched, Top.Common.meaning, Top.onWords, Keccak.oneSig, Param.both, Param.input, Param.areas]
end

end PQ.Dsa.C
