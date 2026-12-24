import Refine.StatelessKeygen.Proof.Constants
import Refine.StatelessKeygen.Proof.KeyTags
import Refine.StatelessKeygen.Proof.SeedsMake3
import Refine.StatelessKeygen.Proof.WriteWire
/-! # The writer of the disk, its digests, and the lists that it names -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (vec_wipe)

theorem Puts.of_spec {α : Type} {m : Result α} {P : α → Prop} {g : α → alloc.vec.Vec U8 → Result (alloc.vec.Vec U8)} {x}
    (hm : m ⦃ P ⦄) (hg : ∀ a, P a → Puts (g a) x) : Puts (fun o => m >>= fun a => g a o) x := fun o h =>
  spec_bind hm fun a ha => hg a ha o h
/-- The call appends x to a vector that stays within n bytes, and goes on to a result that K relates to all the bytes. -/
def PutsThen {β : Type} (n : ℕ) (f : alloc.vec.Vec U8 → Result β) (x : Bytes) (K : Bytes → β → Prop) : Prop :=
  n < 2 ^ 32 → ∀ o, o.val.length + x.length ≤ n → f o ⦃ K (bytes o.val ++ x) ⦄
theorem PutsThen.of_eq {β n} {f : _ → Result β} {x y K} (h : PutsThen n f x K) (e : x = y) : PutsThen n f y K := e ▸ h
theorem Puts.andThen {β n f} {g : _ → Result β} {x y K} (hf : Puts f x) (hg : PutsThen n g y K) :
    PutsThen n (fun o => f o >>= g) (x ++ y) K := fun hn o h => by
  have := usize_big
  rw [List.length_append] at h
  refine spec_bind (hf o (by omega)) fun r e => ?_
  rw [← List.append_assoc, ← e]
  exact hg hn r (by rw [length_of e]; omega)
theorem at_four {α : Type} [Inhabited α] (a : Std.Array α 4#usize) (i : Usize) (h : i.val < 4) :
    Array.index_usize a i = ok a.val[i.val]! := by
  have l : i.val < a.val.length := by simpa using h
  rw [array_at a i l, getElem!_pos a.val _ l]
/-- The bytes of the sets about W. -/
def setBytes (me : ℕ) (s : Sets) (W : ℕ) : Bytes :=
  flagged (fun x => x.1 ++ x.2) (s W (givers me W).1) ++
    if ∃ x ∈ s W (givers me W).1, ∃ y ∈ s W (givers me W).2, x.2 = y.2 then n1 2
    else flagged (fun x => x.1 ++ x.2) (s W (givers me W).2)
theorem set_le {t s} (h : GoodSets t s) (W g : ℕ) : (flagged (fun x => x.1 ++ x.2) (toSets t s W g)).length ≤ 1 + 76096 :=
  flagged_le fun x hx => by
    simp only [toSets, Option.mem_def] at hx
    split at hx
    · next c =>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
      have := h W c.1 g c.2
      simp only [hy, reduceCtorEq, if_false] at this
      simp only [List.length_append, tagged_length, this.1, bytes_length]; simp
    · cases hx
theorem last_le {l} (me : ℕ) (h : GoodLast l) : ((toLast l).bytes me).length ≤ 2 ^ 20 := by
  have := length_flatMap_le (l := vectors l.replies.val) (f := valueBytes) (n := 49156) fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact vector_le (h.1.2 a ha)
  have : (vectors l.replies.val).length = 4 := by simp [vectors, h.1.1]
  have := h.2.1.length_le
  have := length_flatMap_le (l := others me me) (f := setBytes me (toSets l.tags l.sums)) (n := 152194) fun W _ => by
    have := set_le h.2.2 W (givers me W).1; have := set_le h.2.2 W (givers me W).2
    simp only [setBytes, List.length_append]
    split
    · simp only [le_length]; omega
    · omega
  have : (others me me).length ≤ 4 := (List.length_filter_le ..).trans (by simp)
  show (_ ++ _ ++ (others me me).flatMap (setBytes me (toSets l.tags l.sums)) ++ bit _).length ≤ _
  simp only [toLast, bit, List.length_append, le_length]
  omega
variable [Outside]
theorem held_le {L b} (me : ℕ) (hL : (toList L).Fits) (h : GoodHeld b) : (heldBytes me (toList L) (toHeld b)).length ≤ 15425 := by
  have := list_le hL; have := needed_le _ me hL
  have := length_flatMap_le (l := needed (toList L) me) (f := (toHeld b).get) (n := 32) fun x hx => by
    rw [← h _ (needed_lt hL x hx).1 _ (needed_lt hL x hx).2]; simp
  simp only [heldBytes, List.length_append]; omega
theorem held_puts (L : alloc.vec.Vec keygen.seeds.Header) (me : Usize) (b) (hL : (toList L).Fits) (h : GoodHeld b) :
    Puts (keygen.disk.put_bytes L me b) ((needed (toList L) me.val).flatMap (toHeld b).get) := by
  unfold keygen.disk.put_bytes keygen.disk.put_bytes_loop
  refine Puts.of_spec (needed_spec L me (by simpa [toList] using hL.1)) fun need ⟨e, _⟩ => ?_
  refine (Puts.each need.val (fun x => (toHeld b).get (x.1.val, x.2.val)) _ _ (by simp) ?_ ?_).of_eq
    (by rw [← e, toPairs, List.flatMap_map])
  · intro k it it' hk e'
    have lt := needed_lt (j := me.val) hL (need.val[k.val].1.val, need.val[k.val].2.val)
      (by rw [← e]; exact List.mem_map.2 ⟨_, List.getElem_mem hk, rfl⟩)
    simp only [keygen.disk.put_bytes_loop.body, e', bind_tc_ok, uncurry_apply_pair, vec_at _ k hk, lift]
    revert lt
    rcases need.val[k.val] with ⟨i, l⟩
    rintro ⟨hi, hl⟩
    simp only [uncurry_apply_pair, massert, show i < 4#usize from hi, if_true, bind_tc_ok, at_four _ i hi, at_four _ l hl]
    exact (Puts.array _).last.of_eq (h _ hi _ hl)
  · intro it it' o e; simp [keygen.disk.put_bytes_loop.body, e]
theorem set_puts (l : keygen.disk.Last) (h : GoodSets l.tags l.sums) (W g : Usize) (hW : W.val < 4) (hg : g.val < 4) :
    Puts (keygen.disk.Last.put_set l W g) (flagged (fun x => x.1 ++ x.2) (toSets l.tags l.sums W.val g.val)) := by
  have good := h _ hW _ hg
  unfold keygen.disk.Last.put_set
  simp only [at_four _ W hW, at_four _ g hg, bind_tc_ok, toSets, hW, hg, and_self, if_true, lift, vec_wipe] at good ⊢
  revert good
  cases (l.sums.val[W.val]!).val[g.val]! with
  | none => exact fun _ => Puts.push 0#u8
  | some s =>
    simp only [reduceCtorEq, if_false]
    intro good
    exact (Puts.push 1#u8).bind (Puts.of_spec (tag_bytes_spec _ (by rw [deref_val, good.1]) (by rw [deref_val]; exact good.2))
      fun v e => ((Puts.vec v).bind (Puts.array s)).of_eq (by rw [e.1, deref_val]))
theorem last_puts (l : keygen.disk.Last) (me : Usize) (hme : me.val < 4) (h : GoodLast l) :
    Puts (keygen.disk.Last.put l me) ((toLast l).bytes me.val) := by
  unfold keygen.disk.Last.put keygen.disk.Last.put_loop0 keygen.disk.Last.put_loop1
  simp only [lift, bind_tc_ok]
  refine ((Puts.each l.replies.val (fun x => valueBytes (vals x.val)) _ _ (by simp) ?_ ?_).bind ((sigs_puts _).bind
    ((Puts.others me (setBytes me.val (toSets l.tags l.sums)) _ ?_ ?_ ?_).bind (Puts.bool _)))).of_eq ?_
  · intro i it it' hi e
    simp only [keygen.disk.Last.put_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vec_at _ i hi]
    exact (vector_puts _ (h.1.2 _ (List.getElem_mem hi)).1).last
  · intro it it' o e; simp [keygen.disk.Last.put_loop0.body, e]
  · intro W it it' hW ne e
    have ne' : W.val ≠ me.val := fun c => ne (UScalar.eq_of_val_eq c)
    obtain ⟨g, eg, g0, g1⟩ := spec_imp_exists (givers_spec me W hme hW ne')
    obtain ⟨-, lt, lt', -⟩ := givers_facts hme hW ne'
    have a0 : Array.index_usize g 0#usize = ok g.val[0]! := by
      rw [array_at g _ (by simp), getElem!_pos g.val 0 (by simp)]; rfl
    have a1 : Array.index_usize g 1#usize = ok g.val[1]! := by
      rw [array_at g _ (by simp), getElem!_pos g.val 1 (by simp)]; rfl
    have h0 : (g.val[0]!).val < 4 := by omega
    have h1 : (g.val[1]!).val < 4 := by omega
    have p0 := set_puts l h.2.2 W _ hW h0
    have p1 := set_puts l h.2.2 W _ hW h1
    simp only [keygen.disk.Last.put_loop1.body, e, bind_tc_ok, uncurry_apply_pair, bne_iff_ne, ne_eq, ne, not_false_eq_true,
      if_true, eg, a0, a1, at_four _ W hW, at_four _ _ h0, at_four _ _ h1, lift, setBytes, ← g0, ← g1]
    refine p0.bindTo ?_
    simp only [toSets, hW, h0, h1, and_self, if_true] at p1 ⊢
    revert p1
    rcases (l.sums.val[W.val]!).val[(g.val[0]!).val]! with _ | a <;> rcases (l.sums.val[W.val]!).val[(g.val[1]!).val]! with _ | b <;>
      intro p1
    iterate 3 exact p1.last.of_eq (by simp)
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (Stateless.code_same_spec a.to_slice b.to_slice)
    simp only [ec, bind_tc_ok]
    cases c with
    | true => exact (Puts.push 2#u8).last.of_eq (by simpa using fun c => absurd (by simpa using hc) c)
    | false => exact p1.last.of_eq (by rw [if_neg (by simpa using hc)])
  · intro it it' o e; simp [keygen.disk.Last.put_loop1.body, e]
  · intro it it' o e; simp [keygen.disk.Last.put_loop1.body, e]
  · simp only [Last.bytes, toLast, vectors, List.flatMap_map, List.append_assoc]; rfl
@[step] theorem disk_start_spec (rules π me draw lost σ) : keygen.disk.Disk.start rules π me draw lost σ ⦃ d =>
    toDisk d = .start rules.val (bytes π.val) me.val draw.val lost (bytes σ.val) ∧ (me.val < 4 → GoodDisk d) ∧
      d.rules = rules ∧ d.purpose = π ∧ d.me = me ⦄ := by
  unfold keygen.disk.Disk.start
  refine (spec_ok _).2 ⟨?_, fun h => ⟨h, by simp, by simp, by simp, by simp⟩, rfl, rfl, rfl⟩
  simp only [toDisk, Disk.start, Option.map_none, Disk.mk.injEq, true_and, and_true]
  refine ⟨rfl, funext fun i => ?_⟩
  simp only [toParts, Array.repeat_val, List.getElem?_replicate]
  split <;> rfl

section
variable {C : Calls} (law : Laws C)
include law
theorem head_digest_spec (v : U32) (x : Slice U8) (h : x.val.length < 2 ^ 60) :
    keygen.disk.head_digest v x ⦃ r => bytes r.val = C.Gat v.val "disk-head" (bytes x.val) ⦄ := by
  unfold keygen.disk.head_digest
  simp only [lift, bind_tc_ok]
  exact spec_mono (view_at_spec law v _ x (by simp) h) fun _ e => e _ rfl
theorem disk_digest_spec (v : U32) (x : Slice U8) (h : x.val.length < 2 ^ 60) :
    keygen.disk.digest v x ⦃ r => bytes r.val = C.Gat v.val "disk" (bytes x.val) ⦄ := by
  unfold keygen.disk.digest
  simp only [lift, bind_tc_ok]
  exact spec_mono (view_at_spec law v _ x (by simp) h) fun _ e => e _ rfl
end

/-- The bytes of the disk after its head. -/
def bodyBytes (d : Disk) : Bytes :=
  counted id d.named ++ ((others d.me d.me).flatMap (fun j => flagged (fun y => n1 y.draw ++ y.p) (d.parts j)) ++
    (flagged (fun m => heldBytes d.me m.1 m.2.1 ++ m.2.2.bytes) d.mark ++
    (flagged (fun m => heldBytes d.me m.1 m.2.1 ++ m.2.2.bytes) d.commits ++ flagged (Last.bytes d.me) d.last)))
theorem body_le {d} (h : GoodDisk d) : (bodyBytes (toDisk d)).length ≤ 2 ^ 21 := by
  have := counted_le (l := (toDisk d).named) (f := id) (n := 64) (m := 64) (by simpa [toDisk, strings] using h.named) fun y hy => by
    simp only [toDisk, strings, List.mem_map] at hy; obtain ⟨a, -, rfl⟩ := hy; simp
  have := length_flatMap_le (l := others (toDisk d).me (toDisk d).me)
    (f := fun j => flagged (fun y => n1 y.draw ++ y.p) ((toDisk d).parts j)) (n := 1 + 33) fun j _ => flagged_le fun y hy => by
      obtain ⟨a, -, rfl⟩ := Option.mem_map.1 hy
      simp [toPart]
  have : (others (toDisk d).me (toDisk d).me).length ≤ 4 := (List.length_filter_le ..).trans (by simp)
  have := flagged_le (x := (toDisk d).mark) (f := fun m => heldBytes (toDisk d).me m.1 m.2.1 ++ m.2.2.bytes) (n := 33927) fun y hy => by
    obtain ⟨a, ha, rfl⟩ := Option.mem_map.1 hy
    have := held_le (toDisk d).me (h.mark a ha).1 (h.mark a ha).2.1; have := (h.mark a ha).2.2.length_le
    simp only [List.length_append]; omega
  have := flagged_le (x := (toDisk d).commits) (f := fun m => heldBytes (toDisk d).me m.1 m.2.1 ++ m.2.2.bytes) (n := 28666) fun y hy => by
    obtain ⟨a, ha, rfl⟩ := Option.mem_map.1 hy
    have := held_le (toDisk d).me (h.commits a ha).1 (h.commits a ha).2.1; have := (h.commits a ha).2.2.length_le
    simp only [List.length_append]; omega
  have := flagged_le (x := (toDisk d).last) (f := Last.bytes (toDisk d).me) (n := 2 ^ 20) fun y hy => by
    obtain ⟨a, ha, rfl⟩ := Option.mem_map.1 hy
    exact last_le _ (h.last a ha)
  simp only [bodyBytes, List.length_append]; omega
theorem disk_bytes_spec {C : Calls} (law : Laws C) (d) (h : GoodDisk d) :
    keygen.disk.Disk.bytes d ⦃ r => bytes r.val = C.diskBytes (toDisk d) ⦄ := by
  have big := usize_big; have bl := body_le h
  have sets : keygen.disk.SET_BYTES ⦃ r => r.val = 76032 ⦄ := by unfold keygen.disk.SET_BYTES; step*
  have room : (if core.option.Option.is_some d.last then keygen.disk.SET_BYTES >>= fun i => 6#usize * i else ok 0#usize)
      ⦃ r => r.val ≤ 456192 ⦄ := by
    split
    · step with sets as ⟨i, hi⟩; step as ⟨j, hj⟩; scalar_tac
    · simp
  have mark : Puts (fun o => match d.marked with
      | none => ok o
      | some m => keygen.seeds.put_list m.list o >>= fun o => keygen.disk.put_bytes m.list d.me m.bytes o >>=
        keygen.seeds.Certificate.put m.certificate)
      (d.marked.elim [] fun m => heldBytes d.me.val (toList m.list) (toHeld m.bytes) ++ (toCertificate m.certificate).bytes) := by
    have := h.mark
    revert this
    cases d.marked with
    | none => exact fun _ => .skip
    | some m =>
      exact fun g => ((list_puts _).bind ((held_puts _ _ _ (g m rfl).1 (g m rfl).2.1).bind (certificate_puts _))).of_eq
        (by simp [heldBytes])
  have commits : Puts (fun o => match d.committed with
      | none => ok o
      | some m => keygen.seeds.put_list m.list o >>= fun o => keygen.disk.put_bytes m.list d.me m.bytes o >>=
        keygen.wire.put_sigs m.commits)
      (d.committed.elim [] fun m => heldBytes d.me.val (toList m.list) (toHeld m.bytes) ++ (toSigs m.commits).bytes) := by
    have := h.commits
    revert this
    cases d.committed with
    | none => exact fun _ => .skip
    | some m =>
      exact fun g => ((list_puts _).bind ((held_puts _ _ _ (g m rfl).1 (g m rfl).2.1).bind (sigs_puts _))).of_eq
        (by simp [heldBytes])
  have last : Puts (fun o => match d.last with
      | none => ok o
      | some l => keygen.disk.Last.put l d.me o) (d.last.elim [] fun l => (toLast l).bytes d.me.val) := by
    have := h.last
    revert this
    cases d.last with
    | none => exact fun _ => .skip
    | some l => exact fun g => last_puts l _ h.me (g l rfl)
  unfold keygen.disk.Disk.bytes keygen.disk.Disk.bytes_loop0 keygen.disk.Disk.bytes_loop1
  simp only [lift, bind_tc_ok, room_eq]
  refine spec_bind room fun i hi => ?_
  step as ⟨n, hn⟩
  have tail : PutsThen (2 ^ 22) (fun o => keygen.disk.digest d.rules o.deref >>= fun v =>
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o v.to_slice) [] fun y r => bytes r.val = y ++ C.Gat d.rules.val "disk" y :=
    fun _ o ho => spec_bind (disk_digest_spec law _ _ (by simp at ho ⊢; omega)) fun v e =>
      spec_mono (Puts.array v o (by simp at ho ⊢; omega)) fun r er => by simpa [e] using er
  refine spec_mono (((Puts.extend (core.num.U32.to_le_bytes d.rules).to_slice).of_eq (Stateless.u32_bytes _)).andThen (n := 135)
    (K := fun y (r : alloc.vec.Vec U8) => bytes r.val = y ++ C.Gat d.rules.val "disk-head" y ++ bodyBytes (toDisk d) ++
      C.Gat d.rules.val "disk" (y ++ C.Gat d.rules.val "disk-head" y ++ bodyBytes (toDisk d)))
    ((Puts.array d.purpose).andThen ((Puts.cast d.me).andThen ((Puts.push d.draw).andThen ((Puts.bool d.lost).andThen
    ((Puts.array d.sigma).andThen (y := []) fun _ o ho => ?_))))) (by norm_num) _ (by simp [bit, alloc.vec.Vec.with_capacity])) fun r e => by
      rw [e]; simp [Calls.diskBytes, bodyBytes, toDisk, alloc.vec.Vec.with_capacity]
  refine spec_bind (head_digest_spec law d.rules o.deref (by simp at ho ⊢; omega)) fun v e => ?_
  refine spec_mono ((Puts.array v).andThen (((Puts.cast d.named.len).andThen
    ((Puts.each d.named.val (bytes ·.val) _ _ (by simp) ?_ ?_).andThen
    ((Puts.others d.me (fun j => flagged (fun y => n1 y.draw ++ y.p) (toParts d.parts j)) _ ?_ ?_ ?_).andThen
    ((Puts.bool d.marked.isSome).andThen (mark.andThen ((Puts.bool d.committed.isSome).andThen (commits.andThen
    ((Puts.bool d.last.isSome).andThen (last.andThen tail))))))))).of_eq (y := bodyBytes (toDisk d)) ?_) (by norm_num) o
    (by simp at ho ⊢; omega)) fun r er => by simpa [e] using er
  · intro i it it' hi e
    simp only [keygen.disk.Disk.bytes_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vec_at _ i hi, lift]
    exact (Puts.array _).last
  · intro it it' o e; simp [keygen.disk.Disk.bytes_loop0.body, e]
  · intro i it it' hi ne e
    have li : i.val < d.parts.val.length := by simpa using hi
    simp only [keygen.disk.Disk.bytes_loop1.body, e, bind_tc_ok, uncurry_apply_pair, bne_iff_ne, ne_eq, ne, not_false_eq_true,
      if_true, array_at _ i li, lift, toParts, List.getElem?_eq_getElem li, Option.join_some]
    cases d.parts.val[i.val] with
    | none => exact (Puts.bool false).last
    | some x => exact (Puts.bool true).bindTo ((Puts.push x.draw).bindTo (Puts.array x.p).last)
  · intro it it' o e; simp [keygen.disk.Disk.bytes_loop1.body, e]
  · intro it it' o e; simp [keygen.disk.Disk.bytes_loop1.body, e]
  · simp only [bodyBytes, toDisk, counted, strings, List.flatMap_map, List.length_map, List.append_assoc, List.append_nil, id,
      vec_len_val]
    cases d.marked <;> cases d.committed <;> cases d.last <;> simp [flagged, bit, heldBytes]
theorem disk_encode_spec {C : Calls} (law : Laws C) (d) (h : GoodDisk d) :
    keygen.disk.Disk.encode d ⦃ r => bytes r.val.val = C.diskBytes (toDisk d) ⦄ := by
  unfold keygen.disk.Disk.encode
  exact spec_bind (disk_bytes_spec law d h) fun _ e => (spec_ok _).2 e

section
variable {E : Setting} (law : Laws E.toCalls) (d : keygen.disk.Disk) (hp : bytes d.purpose.val = E.π) (h : GoodDisk d)
include law hp h
theorem disk_mark_spec : keygen.disk.Disk.mark d ⦃ r => r.map (bytes ·.val) = (toDisk d).mark.map (E.lambda ·.1) ⦄ := by
  unfold keygen.disk.Disk.mark
  have := h.mark
  simp only [toDisk]
  revert this
  cases d.marked with
  | none => simp
  | some m =>
    exact fun g => spec_bind (list_digest_spec law _ _ hp (by simpa [toList] using (g m rfl).1.1)) fun a e => by simpa using e
theorem disk_bound_spec : keygen.disk.Disk.bound d ⦃ r => r.map (bytes ·.val) = (toDisk d).commits.map (E.lambda ·.1) ⦄ := by
  unfold keygen.disk.Disk.bound
  have := h.commits
  simp only [toDisk]
  revert this
  cases d.committed with
  | none => simp
  | some m =>
    exact fun g => spec_bind (list_digest_spec law _ _ hp (by simpa [toList] using (g m rfl).1.1)) fun a e => by simpa using e
end

end Refine.StatelessKeygen
