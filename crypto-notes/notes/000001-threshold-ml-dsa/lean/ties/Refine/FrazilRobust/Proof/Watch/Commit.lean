import Refine.FrazilRobust.Proof.Watch.Reading
/-! # Commit and (A1) at the coordinator -/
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

open Refine.SeedEngine.Proof.Roots (sget vget)

theorem mapM_values {α β : Type} [Nonempty β] {f : α → Calling β} {l : List α} {z} (h : (l.mapM f).run = ok (.ok z)) :
    z = l.map (fun a => valueOf (f a)) ∧ ∀ a ∈ l, (f a).run = ok (.ok (valueOf (f a))) := by
  induction l generalizing z with
  | nil => cases ok_inj h; simp
  | cons a l ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_, _, ⟨⟩⟩ | ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨_, _, ⟨⟩⟩ | ⟨k, hk, h⟩ := bind_ok h
    cases ok_inj h
    exact ⟨by rw [List.map_cons, valueOf_eq hb, (ih hk).1], List.forall_mem_cons.2 ⟨valueOf_eq hb ▸ hb, (ih hk).2⟩⟩
theorem opt_mapM {α β : Type} (f : α → Option β) (k : List α) : k.mapM f = if none ∈ k.map f then none else some (k.map f).reduceOption := by
  induction k with
  | nil => rfl
  | cons a k ih => rw [List.mapM_cons, ih, List.map_cons]; cases f a <;> split <;> simp_all
theorem pick_one {β : Type} {k : List ℕ} (h : k.Nodup) (F : ℕ → Option β) (y : ℕ) :
    k.filterMap (fun a => if a = y then F a else none) = if y ∈ k then (F y).toList else [] := by
  induction k with
  | nil => rfl
  | cons a k ih =>
    rw [List.nodup_cons] at h
    rw [List.filterMap_cons, ih h.2]
    by_cases c : a = y
    · subst c; cases F a <;> simp [h.1]
    · simp [c, Ne.symm c]
theorem zip_four {α β γ δ : Type} [Inhabited α] [Inhabited β] [Inhabited δ] {a : List α} {b : List β} (F : α × β → γ) {d : List δ} (hb : b.length = a.length)
    (hd : d.length = a.length) : a.zip (b.zip (((a.zip b).map F).zip d)) =
      (List.range a.length).map fun r => ((a.zip b)[r]!.1, (a.zip b)[r]!.2, F (a.zip b)[r]!, d[r]!) :=
  List.ext_getElem (by simp [hb, hd]) fun i _ h => by have : i < a.length := by simpa using h
                                                      simp [hb, hd, this]

variable {g : Group} {w : Watch} {l : List (ℕ × Bytes)}
theorem items_eq {y} (hy : y < count w) : (l.map fun x => ((List.range (count w)).filter (sends g w x)).map fun y => (y, part g w x y)).flatten.filterMap
    (fun a => if a.1 = y then a.2.map (·.2) else none) = l.flatMap (item g w · y) := by
  rw [← List.flatMap_def, List.filterMap_flatMap]
  refine List.flatMap_congr fun x _ => ?_
  rw [List.filterMap_map, item]
  simpa [hy] using pick_one ((List.nodup_range (n := count w)).filter (sends g w x)) (fun y => (part g w x y).map (·.2)) y
theorem parts_of {parts} (h : (l.mapM fun x => ((List.range (count w)).filter fun y => (site g w y).members.testBit x.1).mapM fun y =>
    (y, ·) <$> partIn g w x.1 y x.2).run = ok (.ok parts)) : parts = l.map (fun x => ((List.range (count w)).filter (sends g w x)).map fun y => (y, part g w x y)) ∧
      ∀ x ∈ l, ∀ y < count w, sends g w x y → (partIn g w x.1 y x.2).run = ok (.ok (part g w x y)) := by
  obtain ⟨e, r⟩ := mapM_values h
  have one (x) (hx : x ∈ l) (y) (hy : y ∈ (List.range (count w)).filter (sends g w x)) :
      (partIn g w x.1 y x.2).run = ok (.ok (part g w x y)) ∧ valueOf ((y, ·) <$> partIn g w x.1 y x.2) = (y, part g w x y) := by
    obtain ⟨_ | z, hz, e⟩ := run_map_ok ((mapM_values (r x hx)).2 y hy)
    · cases e
    · rw [part, valueOf_eq hz]; exact ⟨hz, Except.ok.inj e⟩
  exact ⟨e.trans (List.map_congr_left fun x hx => (mapM_values (r x hx)).1.trans (List.map_congr_left fun y hy => (one x hx y hy).2)),
    fun x hx y hy s => (one x hx y (List.mem_filter.2 ⟨List.mem_range.2 hy, s⟩)).1⟩
/-- On an audited attempt the members give openings that fit. -/
theorem items_fit {y} (hy : y ∈ audited w) (h : ∀ x ∈ l, sends g w x y → ∃ z, part g w x y = some z ∧ (partIn g w x.1 y x.2).run = ok (.ok (some z))) :
    List.Forall₂ (fun j (o : Shown) => o.Fits g.profile (site g w y) j) ((l.map (·.1)).filter (site g w y).members.testBit)
      ((l.flatMap (item g w · y)).filterMap Sum.getLeft?) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    obtain ⟨h, h'⟩ := List.forall_mem_cons.1 h
    rw [List.flatMap_cons, List.filterMap_append, List.map_cons, List.filter_cons, item]
    split <;> rename_i s
    swap; · rw [sends, if_neg s]; exact ih h'
    obtain ⟨z, e, r⟩ := h s
    rw [sends, if_pos s, e]
    unfold partIn at r
    dsimp only at r
    split at r
    · cases ok_inj r
    rcases u : shownOf g.profile (site g w y) x.1 _ with _ | o <;> rw [u] at r
    · cases ok_inj r
    obtain ⟨_ | c, -, ⟨⟩⟩ := run_map_ok r
    exact .cons (shown_fits u) (ih h')

variable (g w l) in
/-- What is kept of attempt y. -/
def sumOf (y : ℕ) : Option (alloc.vec.Vec U32 × alloc.vec.Vec U16) := if y ∈ audited w then none else
  let x := added g ((l.flatMap (item g w · y)).filterMap Sum.getRight?); some (numbers32 (asList x.1), numbers16 (List.ofFn fun i => (x.2 i).val))
variable (g w l) in
def openOf (y : ℕ) : List Shown := (l.flatMap (item g w · y)).filterMap Sum.getLeft?
variable (g w l) in
/-- The attempts under k are read. -/
def Upto (k : ℕ) (z : Watch × Reading) : Prop := Reads g w l (fun _ => k) z.2 ∧ ∃ S O, z.1 = { w with sums := S, opened := O } ∧ S.val.length = k ∧ O.val.length ≤ k ∧
  (∀ x, some x ∈ S.val → Sized 1280 q x.1.val ∧ Sized 1536 (2 ^ 14) x.2.val) ∧
  (z.2.bad.val = 0 → S.val = (List.range k).map (sumOf g w l) ∧ O.val.map (·.val.map shownIn) = ((List.range k).filter (· ∈ audited w)).map (openOf g w l))

variable [X : Ext] [L : Laws] {aes : Cipher}
theorem upto_spec (E : Sound aes) (G : FirmGroup g) (K : Kept' g w) (v : Slice Usize) (V : Lists g w v.val) (m : Slice (alloc.vec.Vec U8))
    (hm : m.val.length = (all w).length) (el : l = (all w).zip (owned m.val)) (P : Parted g w l) (y : Usize) (hy : y.val < count w) {A R} (h : Upto g w l y.val (A, R)) :
    Watch.read A g y (v, m) R ⦃ Upto g w l (y.val + 1) ⦄ := by
  have W := E.words
  have N : count w ≤ 128 := K.count
  obtain ⟨D, S, O, rfl, ls, lo, sized, h⟩ := h
  unfold Watch.read
  refine spec_bind (site_spec W G.row K.source y (by omega)) fun a ⟨ea, F⟩ => spec_bind (has_spec W _ y) fun c hc => ?_
  rw [deref_val] at hc
  refine spec_bind (attempt_spec E G K v V m hm el P hy ea F c hc D) ?_
  rintro ⟨M, R'⟩ ⟨D', H, h'⟩
  have vS (x) : (vec (S.val ++ [x])).val = S.val ++ [x] := toVec_val (by simp; omega)
  have none' (x) (hx : some x ∈ (vec (S.val ++ [none])).val) := sized x (by simpa [vS] using hx)
  simp only [uncurry_apply_pair, push_eq S _ (by omega), push_eq O _ (by omega), bind_tc_ok]
  cases c
  · have c : y.val ∉ audited w := fun c => nomatch hc.2 c
    have rest (e : R'.bad.val = 0) : O.val.map (·.val.map shownIn) = ((List.range (y.val + 1)).filter (· ∈ audited w)).map (openOf g w l) := by
      simpa [List.range_succ, List.filter_append, c] using (h (h' e).1).2
    simp only [Bool.false_eq_true, if_false, bind_assoc]
    split <;> rename_i b
    · simp only [bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨D', _, _, rfl, by simp [vS, ls], lo.trans (Nat.le_succ _), none', fun e => absurd e ((nonzero rfl).1 b)⟩
    have b : R'.bad.val = 0 := by simpa [nonzero rfl] using b
    simp only [bind_assoc, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind ((L.adds aes E g G).2 _ (by simpa using H.len.1) (by simpa using H.sized)) ?_
    rintro ⟨e, d⟩ ⟨he, hd⟩
    rw [deref_val, (h' b).2.1] at he hd
    refine (spec_ok _).2 ⟨D', _, _, rfl, by simp [vS, ls], lo.trans (Nat.le_succ _), fun x hx => ?_, fun _ => ⟨?_, rest b⟩⟩
    · obtain u | u := List.mem_append.1 (vS _ ▸ hx)
      · exact sized x u
      cases List.mem_singleton.1 u
      exact ⟨sized_of (he ▸ ⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 fun _ => ZMod.val_lt _⟩),
        sized_of (hd ▸ ⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 fun _ => ZMod.val_lt _⟩)⟩
    · rw [vS, (h (h' b).1).1, List.range_succ, List.map_append, List.map_singleton, sumOf, if_neg c, ← numbers32_of he, ← low_of hd]; rfl
  have c : y.val ∈ audited w := hc.1 rfl
  have vO : (vec (O.val ++ [M.opened])).val = _ := toVec_val (by simp; omega)
  simp only [if_true, bind_tc_ok, uncurry_apply_pair]
  refine (spec_ok _).2 ⟨D', _, _, rfl, by simp [vS, ls], by simp [vO]; exact lo, none', fun e => ⟨?_, ?_⟩⟩
  · rw [vS, (h (h' e).1).1, List.range_succ, List.map_append, List.map_singleton, sumOf, if_pos c]
  · rw [vO, List.map_append, (h (h' e).1).2, List.range_succ, List.filter_append, List.map_append, List.filter_cons_of_pos (by simpa using c), List.filter_nil,
      List.map_singleton, List.map_singleton, openOf, (h' e).2.2]

theorem unrooted_spec (E : Sound aes) (v : Slice Usize) (V : Lists g w v.val) (m : Slice (alloc.vec.Vec U8)) (hm : m.val.length = (all w).length)
    (lr : w.roots.val.length = (all w).length) (R : Reading) (l1 : R.from.val.length = (all w).length) (l2 : R.leaves.val.length = (all w).length)
    (l3 : ∀ r < (all w).length, (R.leaves.val[r]!).val.length ≤ 128) : Watch.unrooted w v m R ⦃ u => ∀ j, u.val.testBit j ↔ ∃ r < (all w).length, (all w)[r]! = j ∧
      ¬ ((m.val[r]!).val.length = (R.from.val[r]!).val ∧ (count w = 0 ∨
        rootOf (bytes w.source.rid.val) (all w)[r]! ((R.leaves.val[r]!).val.map (bytes ·.val)) = bytes (w.roots.val[r]!).val)) ⦄ := by
  have := V.len
  obtain ⟨x, ex⟩ := rule_root
  let Good (r : ℕ) := (m.val[r]!).val.length = (R.from.val[r]!).val ∧ (count w = 0 ∨
    rootOf (bytes w.source.rid.val) (all w)[r]! ((R.leaves.val[r]!).val.map (bytes ·.val)) = bytes (w.roots.val[r]!).val)
  unfold Watch.unrooted Watch.unrooted_loop
  refine index_loop _ (fun k (z : Reading × U32) => z.1 = R ∧ ∀ j, z.2.val.testBit j ↔ ∃ r < k, (all w)[r]! = j ∧ ¬ Good r) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨R', u⟩ hi e ⟨eR, h⟩
    obtain rfl : R = R' := eR.symm
    have hi : i.val < v.val.length := by simpa using hi
    obtain ⟨ej, -, lt⟩ := V.at' _ hi
    rw [← getElem!_pos (all w) _ (by omega)] at ej
    simp only [Watch.unrooted_loop.body, e, bind_tc_ok, uncurry_apply_pair, at_slice v i hi, sget m i (by omega), vget R.leaves i (by omega), vget w.roots i (by omega),
      array_eq, ex, rule_eq, lift_eq]
    refine spec_bind (Pₘ := fun z : Reading × Bool => z.1 = R ∧ (z.2 = true ↔ count w = 0 ∨
      rootOf (bytes w.source.rid.val) (all w)[i.val]! ((R.leaves.val[i.val]!).val.map (bytes ·.val)) = bytes (w.roots.val[i.val]!).val)) ?_ ?_
    · split <;> rename_i c
      · exact (spec_ok _).2 ⟨rfl, by simp [show count w = 0 by unfold count; scalar_tac]⟩
      refine spec_bind ((L.commits aes E).2.1 _ _ _ (by have := l3 i.val (by omega); rw [deref_val]; omega)) fun d hd => (spec_ok _).2 ⟨rfl, ?_⟩
      rw [deref_val] at hd
      rw [or_iff_right (by unfold count; scalar_tac), ← ej, ← hd, decide_eq_true_eq, bytes_inj]
      exact ⟨congrArg _, Std.Array.ext _ _⟩
    rintro ⟨R', b⟩ ⟨eR, hb⟩
    obtain rfl : R = R' := eR.symm
    simp only [uncurry_apply_pair, vget R.from i (by omega), bind_tc_ok]
    refine spec_bind (Pₘ := fun c : Bool => c = true ↔ Good i.val) (by
      simp only [Good, ← hb]; generalize m.val[i.val]! = s, R.from.val[i.val]! = t; split_ifs <;> simp <;> scalar_tac) fun c hc => ?_
    refine spec_bind (flag_spec _ _ lt) fun z hz => (spec_ok _).2 ⟨_, rfl, rfl, fun j => ?_⟩
    rw [UScalar.val_or, hz, Nat.testBit_or, Bool.or_eq_true, h, Nat.exists_lt_succ_right, ← hc, ← ej]
    cases c <;> simp [Nat.testBit_two_pow]
  · rintro it it' ⟨_, u⟩ e ⟨rfl, h⟩
    simp only [Watch.unrooted_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [← this.1]⟩

theorem committed_spec (E : Sound aes) (G : FirmGroup g) {w} (K : Kept' g w) (lk : Locked w)
    (sh : w.shown.val.length = count w ∧ ∀ s ∈ w.shown.val, Sized 256 (2 ^ 17) s.val) (e1 : w.sums.val = []) (e2 : w.opened.val = [])
    (m : Slice (alloc.vec.Vec U8)) (hm : m.val.length = (all w).length) : Leads (Watch.committed w g m) (Went g) (committed g (owned m.val)) w := by
  have W := E.words
  have N : count w ≤ 128 := K.count
  have lr := lk.1
  unfold committed Watch.committed Watch.committed_loop
  refine .get (.inside fun parts hp => ?_)
  obtain ⟨rfl, runs⟩ := parts_of hp
  obtain ⟨l, el⟩ : ∃ l, l = (all w).zip (owned m.val) := ⟨_, rfl⟩
  dsimp only
  rw [zip_four _ (by simp [owned, hm]) lr, ← el]
  rw [← el] at runs
  have ll : l.length = (all w).length := by simp [el, owned, hm]
  have at' (r) (hr : r < (all w).length) : l[r]! = ((all w)[r]!, bytes (m.val[r]!).val) := by simp [el, owned, hr, hm]
  have P : Parted g w l := ⟨fun r hr u hu e => by
    rw [at' r (by omega), at' u (by omega), getElem!_pos _ r (by omega), getElem!_pos _ u (by omega)] at e
    exact (rising_nodup _).getElem_inj_iff.1 e, runs⟩
  simp only [preparers_eq, bind_tc_ok]
  refine .step (all_spec K) fun v V => .step (alloc.vec.from_elem_spec _ _ _ rfl) fun f ⟨hf, _⟩ => ?_
  refine .step (alloc.vec.from_elem_spec _ _ _ (clone_eq _ array_clone _)) fun u ⟨hu, _⟩ => ?_
  have := V.len
  have V' : Lists g w v.deref.val := by rwa [deref_val]
  refine .step (index_loop _ (Upto g w l) (Upto g w l (count w)) _ _ _ (by simp) ⟨⟨by simp [hf, hu]; omega, fun r hr => ?_, by simp [rows], fun r hr => ?_⟩,
    _, _, rfl, by simp [e1], by simp [e2], by simp [e1], fun _ => ⟨e1, by simp [e2]⟩⟩ (fun i it it' ⟨A, R⟩ hi e h => ?_) fun it it' ⟨A, R⟩ e h => ?_) ?_
  · rw [hf, getElem!_pos _ _ (by simp; omega)]; simp [start]
  · rw [hu, getElem!_pos _ _ (by simp; omega)]; simp [rows]
  · simp only [Watch.committed_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact spec_bind (upto_spec E G K _ V' m hm el P i hi h) fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
  · simp only [Watch.committed_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  rintro ⟨_, R⟩ ⟨D, S, O, rfl, ls, -, sized, h⟩
  refine .step (c := Watch.unrooted w v.deref m R) (unrooted_spec E _ V' m hm lr R (D.len.1.trans ll) (D.len.2.trans ll)
    fun r hr => (D.leaves r (ll ▸ hr)).1.trans N) fun b hb => ?_
  dsimp only at D h hb ⊢
  generalize eb : setOf _ = bad
  have none' (r : ℕ) : (∃ k ∈ (((List.range (count w)).filter (sends g w l[r]!)).map fun y => (y, part g w l[r]! y)).mapM (·.2), count w = 0 ∨
      rootOf (bytes w.source.rid.val) l[r]!.1 (k.map (·.1)) = bytes (w.roots.val[r]!).val) ↔ none ∉ rows g w l[r]! (count w) ∧ (count w = 0 ∨
      rootOf (bytes w.source.rid.val) l[r]!.1 ((rows g w l[r]! (count w)).reduceOption.map (·.1)) = bytes (w.roots.val[r]!).val) := by
    rw [opt_mapM, List.map_map, show List.map (Prod.snd ∘ _) _ = rows g w l[r]! (count w) from rfl]
    split <;> rename_i c
    exacts [iff_of_false nofun (·.1 c), by simp only [Option.mem_def, Option.some.injEq, exists_eq_left', c, not_false_iff, true_and]]
  replace eb : (R.bad ||| b).val = bad := bits_ext fun j => by
    rw [← eb, testBit_setOf, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, D.bad, hb, ← exists_or]
    simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, List.mem_range, and_assoc, exists_exists_and_eq_and, none', ll, ← and_or_left]
    refine exists_congr fun r => and_congr_right fun hr => ?_
    rw [D.start r (ll ▸ hr), and_comm (b := _ = j), ← bytes_length, show (all w)[r]! = l[r]!.1 by rw [at' r hr], show bytes _ = l[r]!.2 by rw [at' r hr], ← and_or_left]
    refine and_congr_right fun _ => ?_
    by_cases c : none ∈ rows g w l[r]! (count w)
    · simp only [c, true_or, not_true, false_and, and_false, not_false_iff]
    · simp only [c, false_or, not_false_iff, true_and, (D.leaves r (ll ▸ hr)).2 c]
  simp only [lift_eq, bind_tc_ok, empty_eq, unwrap_eq, send_eq, copy_eq core.clone.CloneU8 fun _ => rfl, one_vec]
  split <;> rename_i c
  · rw [if_pos ((nonzero eb).1 c)]; exact .pure ((spec_ok _).2 (ends_of eb rfl ▸ went_end rfl ⟨_, _, rfl⟩))
  rw [if_neg (mt (nonzero eb).2 c)]
  have z : R.bad.val = 0 := (Nat.or_eq_zero_iff.1 ((UScalar.val_or ..).symm.trans (by simpa [nonzero rfl] using c))).1
  obtain ⟨eS, eO⟩ := h z
  rw [sorted_ext (List.pairwise_lt_range.filter _) K.audited.1 fun j => by simpa using K.audited.2.2 j] at eO
  have eO' : O.val = (audited w).map ((fun k => vec (k.map fun o => epsilon (shownIn · = o))) ∘ openOf g w l) := by
    rw [← List.map_map, ← eO]; simp [Function.comp_def, shown_of]
  rw [List.map_congr_left (g := sumOf g w l) fun y hy => by rw [items_eq (List.mem_range.1 hy)]; rfl, ← toVec_of eS,
    ← toVec_of (eO'.trans (List.map_congr_left fun y hy => by rw [items_eq (K.audited.2.2 y hy)]; rfl))]
  have K' : Kept' g { w with sums := S, opened := O } := ⟨K.row, K.source, K.audited⟩
  split <;> rename_i d
  · rw [if_pos (by simpa [audited, nats] using d)]; exact .pure (done_spec W K' lk ls sh sized)
  have d : audited w ≠ [] := by simpa [audited, nats] using d
  rw [if_neg (by exact d)]
  refine .becomes (.pure (spec_bind (SeedEngine.Proof.short_spec _ _ _ (by unfold Label; decide +kernel)) fun a ha => ?_))
  rw [show joined _ = [1] by simp [joined, parts]; rfl] at ha
  simp only [ct.open, bind_tc_ok]
  rw [salted_of ha, ← ha, kinds.2.1]
  refine (spec_ok _).2 ⟨by simp [strings, bytesOf_eq]; rfl, rfl, rfl, K.base, K.audited, lk, ls, sh.1, sh.2, sized, d, by simp [eO']; rfl, fun y hy => ?_⟩
  obtain ⟨hi, ey⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 (show y ∈ (audited w).zipIdx from hy))
  have hy : y.1 ∈ audited w := ey ▸ List.getElem_mem hi
  have lt := K.audited.2.2 _ hy
  have sub := ((((L.sources W).2.2.2 g G.row).2.2 _ K.source).2.2.2.2 (word y.1) (by rw [word_val] <;> omega)).2.1 1#usize (by simp)
  rw [word_val (by omega)] at sub
  have fit := items_fit (l := l) hy fun x hx s => by
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
    have : part g w l[r] y.1 ≠ none := fun e => by
      have := (D.bad _).2 ⟨r, hr, rfl, by rw [getElem!_pos l r hr, ← e]; exact List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 lt, s⟩)⟩
      simp [z] at this
    obtain ⟨u, e⟩ := Option.ne_none_iff_exists'.1 this
    exact ⟨u, e, e ▸ P.runs _ hx _ lt s⟩
  rw [el, List.map_fst_zip (by simp [owned, hm]), ← el, show List.filter _ (all w) = rising (site g w y.1).members from sorted_ext ((rising_sorted _).filter _)
    (rising_sorted _) fun j => by simpa [all, mem_rising] using fun _ (c : (site g w y.1).members.testBit j) => sub_iff.1 sub.2.2 j c] at fit
  have lo : y.2 < O.val.length := by simpa [eO'] using hi
  rw [openings, getElem!_pos O.val _ lo, map_at eO _ lo, List.getElem_map, ey]
  exact fit

end Refine.FrazilRobust.Proof.Watcher
