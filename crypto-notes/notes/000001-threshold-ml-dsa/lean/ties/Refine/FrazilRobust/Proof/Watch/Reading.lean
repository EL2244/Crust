import Refine.FrazilRobust.Proof.Watch.Parts
/-! # The messages of a pass, attempt by attempt -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Watcher
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open frazil_robust.watch (Watch Next Kept Members Reading)
open Refine.FrazilRobust.Proof.Ahead
open Refine.FrazilRobust.Proof.Bureau hiding mem_rising rising_lt has_spec deref_val
open Refine.FrazilRobust.Proof.Lists (vec_tail slice_part)
open Refine.Frazil.Batch (at_vec at_slice take_next)
open Watching

open Refine.SeedEngine.Proof.Roots (sget vget vmut set_same set_other)

/-- The value of a script that gives one. -/
def valueOf {α : Type} [Nonempty α] (x : Calling α) : α := epsilon fun a => x.run = ok (.ok a)
theorem valueOf_eq {α : Type} [Nonempty α] {x : Calling α} {a} (h : x.run = ok (.ok a)) : valueOf x = a :=
  Except.ok.inj (ok_inj ((epsilon_spec (p := fun a => x.run = ok (.ok a)) ⟨a, h⟩).symm.trans h))

section
variable (g : Group) (w : Watch) (x : ℕ × Bytes)
def sends (y : ℕ) : Bool := (site g w y).members.testBit x.1
/-- The part of sender x.1 in the message x.2 on attempt y, its parts on the attempts under c, and what it adds to attempt y. -/
def part (y : ℕ) : Option (Bytes × Item) := valueOf (partIn g w x.1 y x.2)
def rows (c : ℕ) : List (Option (Bytes × Item)) := ((List.range c).filter (sends g w x)).map (part g w x)
def item (y : ℕ) : List Item := if sends g w x y then ((part g w x y).map (·.2)).toList else []
theorem rows_succ (y : ℕ) : rows g w x (y + 1) = rows g w x y ++ if sends g w x y then [part g w x y] else [] := by
  by_cases c : sends g w x y <;> simp [rows, List.range_succ, List.filter_append, c]
/-- The senders with their messages, whose parts all have a value. -/
structure Parted (l : List (ℕ × Bytes)) : Prop where
  apart : ∀ r < l.length, ∀ r' < l.length, l[r]!.1 = l[r']!.1 → r = r'
  runs : ∀ x ∈ l, ∀ y < count w, sends g w x y → (partIn g w x.1 y x.2).run = ok (.ok (part g w x y))
/-- The message of rank r is read up to attempt cut r. -/
structure Reads (l : List (ℕ × Bytes)) (cut : ℕ → ℕ) (R : Reading) : Prop where
  len : R.from.val.length = l.length ∧ R.leaves.val.length = l.length
  start : ∀ r < l.length, (R.from.val[r]!).val = start g w l[r]!.1 (cut r)
  bad : ∀ j, R.bad.val.testBit j ↔ ∃ r < l.length, l[r]!.1 = j ∧ none ∈ rows g w l[r]! (cut r)
  leaves : ∀ r < l.length, (R.leaves.val[r]!).val.length ≤ cut r ∧
    (none ∉ rows g w l[r]! (cut r) → (R.leaves.val[r]!).val.map (bytes ·.val) = (rows g w l[r]! (cut r)).reduceOption.map (·.1))
end

variable {g : Group} {w : Watch} {l : List (ℕ × Bytes)} {cut cut' : ℕ → ℕ} {R : Reading}
theorem Reads.congr (h : Reads g w l cut R) (e : ∀ r < l.length, cut' r = cut r) : Reads g w l cut' R :=
  ⟨h.len, fun r hr => e r hr ▸ h.start r hr, fun j => (h.bad j).trans (exists_congr fun r => and_congr_right fun hr => by rw [e r hr]),
    fun r hr => e r hr ▸ h.leaves r hr⟩
theorem Reads.next (h : Reads g w l cut R) {k : Usize} (hk : k.val < l.length) (c : cut' k.val = cut k.val + 1) (same : ∀ r ≠ k.val, cut' r = cut r) {f : Usize} {v Lv} {bad : U32}
    (hf : f.val = Watching.start g w l[k.val]!.1 (cut' k.val)) (hb : ∀ j, bad.val.testBit j ↔ R.bad.val.testBit j ∨ l[k.val]!.1 = j ∧ none ∈ rows g w l[k.val]! (cut' k.val))
    (hv : v.val.length ≤ cut' k.val ∧ (none ∉ rows g w l[k.val]! (cut' k.val) → v.val.map (bytes ·.val) = (rows g w l[k.val]! (cut' k.val)).reduceOption.map (·.1)))
    (eL : Lv.val = R.leaves.val.set k.val v) : Reads g w l cut' ⟨R.from.set k f, Lv, bad⟩ := by
  have eF : (R.from.set k f).val = R.from.val.set k.val f := by simp
  refine ⟨by simpa [eL] using h.len, fun r hr => ?_, fun j => (hb j).trans ⟨?_, ?_⟩, fun r hr => ?_⟩
  · by_cases e : k.val = r
    · subst e; rw [eF, set_same (h.len.1 ▸ hr), hf]
    · rw [eF, set_other _ e, same r (Ne.symm e), h.start r hr]
  · rintro (b | b)
    · obtain ⟨r, hr, e, n⟩ := (h.bad j).1 b
      refine ⟨r, hr, e, ?_⟩
      by_cases u : r = k.val
      · subst u; rw [c, rows_succ]; exact List.mem_append_left _ n
      · rwa [same r u]
    · exact ⟨_, hk, b⟩
  · rintro ⟨r, hr, e, n⟩
    by_cases u : r = k.val
    · exact .inr (u ▸ ⟨e, n⟩)
    · exact .inl ((h.bad j).2 ⟨r, hr, e, same r u ▸ n⟩)
  · dsimp only
    by_cases e : k.val = r
    · subst e; rwa [eL, set_same (h.len.2 ▸ hr)]
    · rw [eL, set_other _ e, same r (Ne.symm e)]; exact h.leaves r hr

variable [X : Ext] [L : Laws] {aes : Cipher}
theorem part_spec (E : Sound aes) (G : FirmGroup g) (K : Kept' g w) (P : Parted g w l) {a y} (hy : y < count w) (ea : siteIn a = site g w y)
    (F : (siteIn a).Fits g.profile) (c : Bool) (hc : c = true ↔ y ∈ audited w) (k j : Usize) (hk : k.val < l.length) (hj : j.val < 32) (b : Slice U8)
    (ex : l[k.val]! = (j.val, bytes b.val)) (D : Reads g w l cut R) (c1 : cut k.val = y) (c2 : cut' k.val = y + 1) (same : ∀ r ≠ k.val, cut' r = cut r)
    {n M} (H : Holds g.profile n M) (hn : n < 32) : Reading.part R (g, a, c) (k, j) b M ⦃ R' M' => Reads g w l cut' R' ∧ Holds g.profile (n + 1) M' ∧
      (R'.bad.val = 0 → R.bad.val = 0 ∧ ∀ i, Has M i → Has M' (i ++ item g w l[k.val]! y)) ⦄ := by
  have W := E.words
  have N : count w ≤ 128 := K.count
  have := share_le K j.val y; have := start_le K j.val y; have := usize_big
  have := opening_le K.row (siteIn a) j.val; have := size_le K.row (siteIn a) j.val
  have es : (siteIn a).members.testBit j.val = sends g w l[k.val]! y := by rw [sends, ex, ea]
  have st := D.start _ hk
  obtain ⟨l1, l2⟩ := D.leaves _ hk
  have next := rows_succ g w l[k.val]! y
  rw [c1] at st l1 l2
  replace st : (R.from.val[k.val]!).val = start g w j.val y := by rw [st, ex]
  unfold Reading.part
  simp only [uncurry_apply_pair, sends_eq W G.row F hj, bind_tc_ok, lift_eq, es]
  refine spec_bind (Pₘ := fun u : Usize => u.val = if c then openingSize g.profile (siteIn a) j.val else 32 + (siteIn a).size g.profile j.val) ?_ fun u hu => ?_
  · cases c
    · exact spec_bind ((((L.sites W g G.row).2 a F).2 j hj).1) fun z hz => spec_mono (Usize.add_spec (by simp; omega)) fun _ e => by simp [e, hz]
    · exact (L.openings W _ a j G.row hj).1
  have sh : share g w j.val y = u.val * (sends g w l[k.val]! y).toNat := by
    simp only [share, ← ea, es, hu, ← hc]; cases sends g w l[k.val]! y <;> simp
  refine spec_bind (Pₘ := fun z : Reading × Members => ∃ Lv v, z.1 = ⟨R.from, Lv, z.1.bad⟩ ∧ Lv.val = R.leaves.val.set k.val v ∧
    (∀ i, z.1.bad.val.testBit i ↔ R.bad.val.testBit i ∨ l[k.val]!.1 = i ∧ none ∈ rows g w l[k.val]! (y + 1)) ∧
    (v.val.length ≤ y + 1 ∧ (none ∉ rows g w l[k.val]! (y + 1) → v.val.map (bytes ·.val) = (rows g w l[k.val]! (y + 1)).reduceOption.map (·.1))) ∧
    Holds g.profile (n + 1) z.2 ∧ (z.1.bad.val = 0 → R.bad.val = 0 ∧ ∀ i, Has M i → Has z.2 (i ++ item g w l[k.val]! y))) ?_ ?_
  swap
  · rintro ⟨⟨_, _, bad⟩, M'⟩ ⟨Lv, v, ⟨⟩, eL, hb, hv, h⟩
    simp only [uncurry_apply_pair, vmut _ k (D.len.1 ▸ hk), bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by rw [bool_val]; omega)) fun z hz => spec_bind (Usize.add_spec (by rw [hz, bool_val]; omega)) fun f hf => ?_
    exact (spec_ok _).2 ⟨D.next hk (by omega) same (by rw [c2, ex, start_succ, hf, hz, bool_val, st, sh]) (c2 ▸ hb) (c2 ▸ hv) eL, h⟩
  have keep : R.leaves.val = R.leaves.val.set k.val R.leaves.val[k.val]! := by rw [getElem!_pos _ _ (D.len.2 ▸ hk), List.set_getElem_self]
  have mine : R.bad.val.testBit j.val ↔ none ∈ rows g w l[k.val]! y :=
    (D.bad _).trans ⟨fun ⟨r, hr, e, u⟩ => by rwa [P.apart r hr _ hk (by rw [e, ex]), c1] at u, fun u => ⟨_, hk, by rw [ex], c1 ▸ u⟩⟩
  have old (i) (h : l[k.val]!.1 = i ∧ none ∈ rows g w l[k.val]! y) : R.bad.val.testBit i := by rw [← h.1, ex]; exact mine.2 h.2
  split <;> rename_i s
  swap
  · rw [if_neg s, List.append_nil] at next
    exact (spec_ok _).2 ⟨_, _, rfl, keep, fun i => next ▸ (or_iff_left_of_imp (old i)).symm, ⟨by omega, next ▸ l2⟩, H.next, fun e => ⟨e, by rw [item, if_neg s]; simp⟩⟩
  rw [if_pos s] at next
  refine spec_bind (Bureau.has_spec R.bad j hj) fun t ⟨_, ht⟩ => ?_
  rw [mine] at ht
  split <;> rename_i d
  swap
  · have f : none ∈ rows g w l[k.val]! y := by simpa [ht] using d
    simp only [bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, _, rfl, keep, fun i => (or_iff_left_of_imp fun h => old i ⟨h.1, f⟩).symm, ⟨by omega, fun h => absurd (next ▸ List.mem_append_left _ f) h⟩,
      H.next, fun e => by have := mine.2 f; simp [show R.bad.val = 0 from e] at this⟩
  have f := ht.1 d
  have run := P.runs _ (by rw [getElem!_pos l _ hk]; exact List.getElem_mem hk) y hy s
  simp only [vget _ k (D.len.1 ▸ hk), vmut _ k (D.len.2 ▸ hk), bind_tc_ok, uncurry_apply_pair, bind_assoc]
  refine spec_bind (read_spec E G K (by omega) ea F j hj (es ▸ s) b _ u st (by rw [sh, s]; simp) c hc _ (by omega) H hn (x := part g w l[k.val]! y) (by rwa [ex] at run ⊢)) ?_
  rintro ⟨good, M', v⟩ ⟨h1, h2, h3, h4⟩
  simp only [uncurry_apply_pair, bind_assoc, bind_tc_ok] at *
  refine spec_bind (flag_spec _ j hj) fun z hz => (spec_ok _).2 ⟨_, v, rfl, by simp, fun i => ?_, ⟨h3.trans (by omega), fun h => ?_⟩, h2, fun e => ?_⟩
  · rw [UScalar.val_or, hz, next, Nat.testBit_or, Bool.or_eq_true, List.mem_append, or_iff_right f, List.mem_singleton, eq_comm (a := none), ← not_ne_iff (b := none), ← h1, ex]
    cases good <;> simp [Nat.testBit_two_pow]
  · rw [next] at h ⊢
    rcases e : part g w l[k.val]! y with _ | x
    · exact absurd (List.mem_append_right _ (List.mem_singleton.2 e.symm)) h
    · rw [(h4 x e).1, l2 f]; simp [List.reduceOption]
  · rw [UScalar.val_or, hz, Nat.or_eq_zero_iff] at e
    obtain ⟨x, ex⟩ := Option.ne_none_iff_exists'.1 (h1.1 (by simpa using e.2))
    exact ⟨e.1, by rw [item, if_pos s, ex]; exact (h4 x ex).2⟩

theorem attempt_spec (E : Sound aes) (G : FirmGroup g) (K : Kept' g w) (v : Slice Usize) (V : Lists g w v.val) (m : Slice (alloc.vec.Vec U8))
    (hm : m.val.length = (all w).length) (el : l = (all w).zip (owned m.val)) (P : Parted g w l) {a y} (hy : y < count w) (ea : siteIn a = site g w y)
    (F : (siteIn a).Fits g.profile) (c : Bool) (hc : c = true ↔ y ∈ audited w) (D : Reads g w l (fun _ => y) R) :
    Reading.attempt R (g, a, c) v m ⦃ M R' => Reads g w l (fun _ => y + 1) R' ∧ Holds g.profile 32 M ∧
      (R'.bad.val = 0 → R.bad.val = 0 ∧ Has M (l.flatMap (item g w · y))) ⦄ := by
  have := V.len
  have ll : l.length = v.val.length := by simp [el, owned]; omega
  unfold Reading.attempt Reading.attempt_loop
  refine index_loop _ (fun k (z : Reading × Members) => Reads g w l (fun r => if r < k then y + 1 else y) z.1 ∧ Holds g.profile k z.2 ∧
    (z.1.bad.val = 0 → R.bad.val = 0 ∧ Has z.2 ((l.take k).flatMap (item g w · y)))) _ _ _ _ (by simp) ⟨D, ⟨by simp, by simp⟩, fun e => ⟨e, rfl, rfl⟩⟩ ?_ ?_
  · rintro i it it' ⟨R', M⟩ hi e ⟨D', H, h⟩
    have hi : i.val < v.val.length := by simpa using hi
    obtain ⟨ej, -, lt⟩ := V.at' _ hi
    simp only [Reading.attempt_loop.body, e, bind_tc_ok, uncurry_apply_pair, at_slice v i hi, at_slice m i (by omega)]
    refine spec_bind (part_spec (cut' := fun r => if r < i.val + 1 then y + 1 else y) E G K P hy ea F c hc i _ (by omega) lt _
      (by rw [getElem!_pos l _ (by omega), ej, deref_val]; simp [el, owned]) D' (by simp) (by simp) (fun r hr => by simp only [Nat.lt_succ_iff, Nat.le_iff_lt_or_eq, hr, or_false]) H (by omega)) ?_
    rintro ⟨R'', M'⟩ ⟨D'', H', h'⟩
    refine (spec_ok _).2 ⟨_, rfl, D'', H', fun e => ⟨(h (h' e).1).1, ?_⟩⟩
    rw [take_next l (by omega), List.flatMap_append, List.flatMap_singleton, ← getElem!_pos l _ (by omega)]
    exact (h' e).2 _ (h (h' e).1).2
  · rintro it it' ⟨R', M⟩ e ⟨D', H, h⟩
    simp only [Reading.attempt_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, D'.congr fun r hr => (if_pos (by simp; omega)).symm, ⟨⟨H.len.1.trans (by simp; omega), H.len.2.trans (by simp; omega)⟩, H.sized⟩, ?_⟩
    rwa [List.take_of_length_le (by simp; omega)] at h

end Refine.FrazilRobust.Proof.Watcher
