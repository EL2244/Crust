import Refine.Seed.Proof.Batch.Record

/-! # What the replay finds, as sets -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

/-- The code's lists hold the sets N, S and Ab of active parties, the named and the silent each once. -/
structure Rep (A : Finset F) (f : varve_keys.blame.Found) (N S Ab : Finset F) : Prop where
  named : f.named.val.Nodup ∧ pts f.named.val = N
  silent : f.silent.val.Nodup ∧ pts f.silent.val = S
  absent : pts f.absent.val = Ab
  inA : ∀ j ∈ f.named.val ++ f.silent.val ++ f.absent.val, j.val ∈ numbers A

theorem pts_nil : pts [] = ∅ := rfl
theorem pts_concat (l : List U16) (j : U16) : pts (l ++ [j]) = insert (pt j) (pts l) := by
  ext x; simp [pts, or_comm]
theorem pts_eq_empty {l : List U16} : pts l = ∅ ↔ l = [] := by simp [pts]
theorem mem_pts_of {l : List U16} {j : U16} (h : j ∈ l) : pt j ∈ pts l := by simp only [pts, List.mem_toFinset]; exact List.mem_map_of_mem h

theorem numbers_small {A : Finset F} {k : ℕ} (h : k ∈ numbers A) : k < 3329 := by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 h; exact ZMod.val_lt x
theorem pt_mem {A : Finset F} {j : U16} (h : j.val ∈ numbers A) : pt j ∈ A := by
  rw [mem_numbers (numbers_small h)] at h; exact h
theorem pt_inj {j j' : U16} (h1 : j.val < 3329) (h2 : j'.val < 3329) (e : pt j = pt j') : j = j' :=
  UScalar.eq_of_val_eq (by rw [← val_cast h1, ← val_cast h2]; exact congrArg ZMod.val e)

theorem nodup_length {A : Finset F} {l : List U16} (hn : l.Nodup) (h : ∀ j ∈ l, j.val ∈ numbers A) : l.length ≤ #A := by
  have := (List.subperm_of_subset ((hn.map_on fun a _ b _ e => UScalar.eq_of_val_eq e) : (l.map (·.val)).Nodup)
    (fun k hk => by obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk; exact h j hj)).length_le
  rwa [List.length_map, numbers_length] at this

theorem card_small (A : Finset F) : #A ≤ 3329 := by
  have := card_le_univ A; rwa [ZMod.card] at this

/-- The set N with a if P holds. -/
noncomputable def addIf (P : Prop) (a : F) (N : Finset F) : Finset F := by classical exact if P then insert a N else N
theorem addIf_pos {P : Prop} (h : P) (a : F) (N : Finset F) : addIf P a N = insert a N := by unfold addIf; rw [if_pos h]
theorem addIf_neg {P : Prop} (h : ¬ P) (a : F) (N : Finset F) : addIf P a N = N := by unfold addIf; rw [if_neg h]
theorem addIf_addIf (P Q : Prop) (a : F) (N : Finset F) : addIf Q a (addIf P a N) = addIf (P ∨ Q) a N := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [addIf, hP, hQ]
theorem addIf_congr {P Q : Prop} (h : P ↔ Q) (a : F) (N : Finset F) : addIf P a N = addIf Q a N := by
  rw [show P = Q from propext h]
theorem addIf_true (a : F) (N : Finset F) : addIf True a N = insert a N := addIf_pos trivial a N
theorem addIf_false (a : F) (N : Finset F) : addIf False a N = N := addIf_neg id a N

section
variable {A : Finset F} {f : varve_keys.blame.Found} {N S Ab : Finset F} (h : Rep A f N S Ab)
include h

theorem Rep.named_mem {j} (hj : j ∈ f.named.val) : j.val ∈ numbers A := h.inA j (by simp [hj])
theorem Rep.silent_mem {j} (hj : j ∈ f.silent.val) : j.val ∈ numbers A := h.inA j (by simp [hj])
theorem Rep.absent_mem {j} (hj : j ∈ f.absent.val) : j.val ∈ numbers A := h.inA j (by simp [hj])
theorem Rep.sub : N ⊆ A ∧ S ⊆ A ∧ Ab ⊆ A := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← h.named.2] at hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx); exact pt_mem (h.named_mem hj)
  · rw [← h.silent.2] at hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx); exact pt_mem (h.silent_mem hj)
  · rw [← h.absent] at hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx); exact pt_mem (h.absent_mem hj)

theorem name_spec (j : U16) (hj : j.val ∈ numbers A) :
    varve_keys.blame.Found.name f j ⦃ f' => Rep A f' (insert (pt j) N) S Ab ∧ f'.absent = f.absent ⦄ := by
  unfold varve_keys.blame.Found.name
  (try dsimp only); refine spec_bind (place_spec _ j) ?_; rintro o ho
  have e := place_none ho
  rw [deref_eq, slice_val] at e
  cases o with
  | none =>
    have hn : j.val ∉ nats f.named.val := by simpa using e
    have l := nodup_length h.named.1 fun _ => h.named_mem
    have := card_small A
    have := usize_big
    simp only [core.option.Option.is_none, Option.isNone_none, if_true]
    step as ⟨v, hv⟩
    refine ⟨⟨?_, ?_⟩, h.silent, h.absent, fun x hx => ?_⟩
    · rw [hv]; exact List.nodup_append.2 ⟨h.named.1, List.nodup_singleton _, fun a ha b hb e => by
        rw [List.mem_singleton.1 hb] at e; exact hn (e ▸ List.mem_map_of_mem ha)⟩
    · rw [hv, pts_concat, h.named.2]
    · simp only [hv, List.append_assoc, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl | hx | hx
      · exact h.named_mem hx
      · exact hj
      · exact h.silent_mem hx
      · exact h.absent_mem hx
  | some a =>
    have hn : j.val ∈ nats f.named.val := by simpa using e
    obtain ⟨k, hk, e'⟩ := List.mem_map.1 hn
    obtain rfl := UScalar.eq_of_val_eq e'
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
    refine ret ⟨?_, rfl⟩
    rw [Finset.insert_eq_of_mem (h.named.2 ▸ mem_pts_of hk)]; exact h

theorem miss_spec (j : U16) (hj : j.val ∈ numbers A) :
    varve_keys.blame.Found.miss f j ⦃ f' => Rep A f' N (insert (pt j) S) Ab ∧ f'.absent = f.absent ∧
      f'.named = f.named ⦄ := by
  unfold varve_keys.blame.Found.miss
  (try dsimp only); refine spec_bind (place_spec _ j) ?_; rintro o ho
  have e := place_none ho
  rw [deref_eq, slice_val] at e
  cases o with
  | none =>
    have hn : j.val ∉ nats f.silent.val := by simpa using e
    have l := nodup_length h.silent.1 fun _ => h.silent_mem
    have := card_small A
    have := usize_big
    simp only [core.option.Option.is_none, Option.isNone_none, if_true]
    step as ⟨v, hv⟩
    refine ⟨h.named, ⟨?_, ?_⟩, h.absent, fun x hx => ?_⟩
    · rw [hv]; exact List.nodup_append.2 ⟨h.silent.1, List.nodup_singleton _, fun a ha b hb e => by
        rw [List.mem_singleton.1 hb] at e; exact hn (e ▸ List.mem_map_of_mem ha)⟩
    · rw [hv, pts_concat, h.silent.2]
    · simp only [hv, List.append_assoc, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx | rfl | hx
      · exact h.named_mem hx
      · exact h.silent_mem hx
      · exact hj
      · exact h.absent_mem hx
  | some a =>
    have hn : j.val ∈ nats f.silent.val := by simpa using e
    obtain ⟨k, hk, e'⟩ := List.mem_map.1 hn
    obtain rfl := UScalar.eq_of_val_eq e'
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
    refine ret ⟨?_, rfl, rfl⟩
    rw [Finset.insert_eq_of_mem (h.silent.2 ▸ mem_pts_of hk)]; exact h

theorem lack_spec (j : U16) (hj : j.val ∈ numbers A) (hl : f.absent.val.length < 2 ^ 20) :
    varve_keys.blame.Found.lack f j ⦃ f' => Rep A f' N (insert (pt j) S) (insert (pt j) Ab) ∧
      f'.absent.val.length = f.absent.val.length + 1 ⦄ := by
  unfold varve_keys.blame.Found.lack
  (try dsimp only); refine spec_bind (miss_spec h j hj) ?_; rintro f1 ⟨h1, e1, -⟩
  have := usize_big
  step as ⟨v, hv⟩
  refine ⟨⟨h1.named, h1.silent, by rw [hv, pts_concat, e1, h.absent], fun x hx => ?_⟩, by simp [hv, e1]⟩
  simp only [hv, List.append_assoc, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | hx | hx | rfl
  · exact h1.named_mem hx
  · exact h1.silent_mem hx
  · exact h.absent_mem (e1 ▸ hx)
  · exact hj

theorem any_spec : varve_keys.blame.Found.any f ⦃ b => b = true ↔ N ≠ ∅ ∨ S ≠ ∅ ⦄ := by
  unfold varve_keys.blame.Found.any
  rw [← h.named.2, ← h.silent.2, Ne, Ne, pts_eq_empty, pts_eq_empty]
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  rcases f.named.val with _ | ⟨a, l⟩ <;> rcases f.silent.val with _ | ⟨b, l'⟩ <;> simp
end

/-! ## Comparing with the record -/

section
variable {st : setup.Setup} {first : Step → F → Option Log.Message} {tw : Finset F} {x : varve_keys.blame.Record}

/-- Each entry of the record is a first post of a noted step. -/
theorem rec_entry (hs : SetupOk st) (h : Rec st first tw x) {e} (he : e ∈ x.val) :
    ∃ s j y, first s j = some y ∧ j ∈ parties st ∧ e.sender.val = j.val ∧ e.step.val = number s ∧ dig e.id = y.id ∧
      octets e.body = y.body := by
  have := h.1.mem_iff.1 (List.mem_map_of_mem (f := fun e : varve_keys.blame.Seen => (e.step.val, e.sender.val, dig e.id,
    octets e.body)) he)
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at this
  obtain ⟨s, -, ⟨j, y⟩, hy, e1⟩ := this
  obtain ⟨a1, a2⟩ := mem_present.1 hy
  simp only [Prod.mk.injEq] at e1
  exact ⟨s, j, y, a2, a1, e1.2.1.symm, e1.1.symm, e1.2.2.1.symm, e1.2.2.2.symm⟩

variable [varve_keys.Ext] {A : Finset F} {f : varve_keys.blame.Found} {N S Ab : Finset F}

theorem compare_spec (hs : SetupOk st) (hf : ∀ s j y, first s j = some y → j ∈ committee st) (hR : Rec st first tw x)
    (h : Rep A f N S Ab) (s : varve_keys.batch.Step) (hn : (toStep s).noted) (j : U16) (hj : j.val ∈ numbers A)
    (id : Std.Array U8 48#usize) (hl : f.absent.val.length < 2 ^ 20) :
    varve_keys.blame.Found.compare f x s j id ⦃ f' => let y := first (toStep s) (pt j)
      Rep A f' (addIf (∃ z ∈ y, z.id ≠ dig id) (pt j) N) (addIf (y = none) (pt j) S)
        (addIf (y = none) (pt j) Ab) ∧ f'.absent.val.length ≤ f.absent.val.length + 1 ⦄ := by
  unfold varve_keys.blame.Found.compare
  (try dsimp only); refine spec_bind (find_spec hs.2.1 hf hR s hn j (numbers_small hj)) ?_; rintro o ho
  cases o with
  | none =>
    refine spec_mono (lack_spec h j hj hl) fun f' ⟨h1, h2⟩ => ?_
    rw [ho, addIf_neg (by simp), addIf_pos rfl, addIf_pos rfl]
    exact ⟨h1, by omega⟩
  | some i =>
    obtain ⟨hi, y, e1, e2, e3, e4⟩ := ho
    step as ⟨z, hz⟩
    rw [array_ne]
    simp only [bind_tc_ok]
    have : (decide (z.id ≠ id) = true) ↔ ∃ z ∈ first (toStep s) (pt j), z.id ≠ dig id := by
      rw [e1, hz]; simp only [decide_eq_true_eq, Option.mem_def, Option.some.injEq, exists_eq_left', ← e3]
      exact ⟨fun a b => a (dig_inj b), fun a b => a (b ▸ rfl)⟩
    split
    · rename_i c
      refine spec_mono (name_spec h j hj) fun f' ⟨h1, h2⟩ => ?_
      rw [addIf_pos (this.1 c), e1, addIf_neg (by simp), addIf_neg (by simp)]
      exact ⟨h1, by rw [h2]; omega⟩
    · rename_i c
      refine ret ?_
      rw [addIf_neg (fun a => c (this.2 a)), e1, addIf_neg (by simp), addIf_neg (by simp)]
      exact ⟨h, by omega⟩

/-- The record's marked senders are named. -/
theorem named_twice (hs : SetupOk st) (hA : ∀ s j y, first s j = some y → j ∈ A) (hR : Rec st first tw x)
    (h : Rep A f N S Ab) :
    varve_keys.blame.replay_loop0 { start := 0#usize, «end» := x.len } x f ⦃ f' => Rep A f' (N ∪ tw) S Ab ∧
      f'.absent = f.absent ⦄ := by
  unfold varve_keys.blame.replay_loop0
  have inA : ∀ e ∈ x.val, e.sender.val ∈ numbers A := fun e he => by
    obtain ⟨s, j, y, a1, a2, a3, -⟩ := rec_entry hs hR he
    rw [a3, mem_numbers (ZMod.val_lt j), cast_val]; exact hA s j y a1
  refine index_loop _ (fun k (g : varve_keys.blame.Found) => Rep A g (N ∪ (((x.val.take k).filter (·.twice)).map
    (fun e => pt e.sender)).toFinset) S Ab ∧ g.absent = f.absent) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro k it it' g hk e ⟨a1, a2⟩
    have hk : k.val < x.val.length := by simpa using hk
    unfold varve_keys.blame.replay_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨y, hy⟩
    have tk : x.val.take (k.val + 1) = x.val.take k.val ++ [x.val[k.val]] := take_succ _ hk
    split
    · rename_i c
      step as ⟨y', hy'⟩
      have yy : y' = y := by rw [hy, hy']
      rw [yy]
      (try dsimp only); refine spec_bind (name_spec a1 y.sender (inA y (hy ▸ List.getElem_mem _))) ?_; rintro g' ⟨b1, b2⟩
      refine ret ⟨_, rfl, ?_, b2.trans a2⟩
      rw [tk, List.filter_append, List.filter_singleton, ← hy]
      simp only [c, cond_true]
      rw [List.map_append, List.toFinset_append]
      simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty]
      rwa [← Finset.union_assoc, Finset.union_singleton]
    · rename_i c
      refine ret ⟨_, rfl, ?_, a2⟩
      rw [tk, List.filter_append, List.filter_singleton, ← hy]
      simpa [c] using a1
  · rintro it it' g e ⟨a1, a2⟩
    unfold varve_keys.blame.replay_loop0.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, ?_, a2⟩
    convert a1 using 2
    rw [List.take_of_length_le (by simp)]
    ext j
    simp only [mem_union, List.mem_toFinset, List.mem_map, List.mem_filter]
    rw [hR.2 j]
    exact ⟨fun ⟨e, h1, h2⟩ => ⟨e, ⟨h1, h2.1⟩, h2.2⟩, fun ⟨e, ⟨h1, h2⟩, h3⟩ => ⟨e, h1, h2, h3⟩⟩
end

/-! ## A seed that is shown -/

/-- The seeds that the posts x show. -/
noncomputable def seedsOf (x : F → Option Log.Message) (j : F) : Option Key :=
  (x j).map fun y => if y.body.length = 32 then keyIn y.body 0 else 0

section
variable {H : Calls} {st : setup.Setup} {first : Step → F → Option Log.Message} {tw : Finset F} {x : varve_keys.blame.Record}
variable [varve_keys.Ext] {A : Finset F} {f : varve_keys.blame.Found} {N S Ab : Finset F}

/-- Party x is named at its seed: its join is malformed, or its seed post is marked or gives another join. -/
def ShownBad (H : Calls) (first : Step → F → Option Log.Message) (xp : F → Option Log.Message) (base : Dig) (x : F) : Prop :=
  (∃ y ∈ first .join x, ¬ H.S.kemValid y.body) ∨ ∃ y ∈ xp x, y.twice ∨ ∃ z ∈ first .join x,
    z.id ≠ Log.idOf H.S.toCalls base x.val 17 (H.S.kemKey (H.S.drawWide ((seedsOf xp x).getD 0) x.val base 0 0)) []
/-- Party x lacks at its seed: no seed or no join came. -/
def ShownLacks (first : Step → F → Option Log.Message) (xp : F → Option Log.Message) (x : F) : Prop :=
  xp x = none ∨ first .join x = none

theorem source_new (a : Std.Array U8 32#usize) (j : U16) (base : Std.Array U8 48#usize) :
    source.Source.new a j base ⦃ s => sourceOf s = (key a, j.val, dig base) ∧ s.owner = j ⦄ := by
  unfold source.Source.new; simp only [wraps, bind_tc_ok, uncurry_apply_pair]; exact ret ⟨rfl, rfl⟩

/-- What party j shows: its seed, tested on the key with which it joined. -/
theorem seed_spec (hH : CallsAre H) (hL : Session.Laws H.S) (hs : SetupOk st) (hA : A ⊆ committee st)
    (hf : ∀ s j y, first s j = some y → j ∈ committee st) (hR : Rec st first tw x) (h : Rep A f N S Ab)
    (base : Std.Array U8 48#usize) (j : U16) (hj : j.val ∈ numbers A) (ps : Slice log.Post) (b : Slice U8) {xp}
    (hp : Sees st A b ps.val xp) (hl : f.absent.val.length + 1 < 2 ^ 20) :
    varve_keys.blame.seed base j x ps b f ⦃ o =>
      sourceOf o.1 = ((seedsOf xp (pt j)).getD 0, j.val, dig base) ∧ o.1.owner = j ∧
      Rep A o.2 (addIf (ShownBad H first xp (dig base) (pt j)) (pt j) N) (addIf (ShownLacks first xp (pt j)) (pt j) S)
        (addIf (ShownLacks first xp (pt j)) (pt j) Ab) ∧
      o.2.absent.val.length ≤ f.absent.val.length + 1 ⦄ := by
  have jv' : (pt j).val = j.val := val_cast (numbers_small hj)
  unfold ShownBad ShownLacks
  rw [jv']
  have hn := hs.2.1
  have jA := pt_mem hj
  have j128 : j.val ≤ 128 := by have := (mem_committee' hn).1 (hA jA); rw [show (pt j).val = j.val from val_cast (numbers_small hj)] at this; omega
  obtain ⟨⟨H', run, step, keys, hr⟩, -⟩ := hp
  unfold varve_keys.blame.seed
  -- the test of the join
  (try dsimp only); refine spec_bind (find_spec hn hf hR .Join rfl j (numbers_small hj)) ?_; rintro o ho
  refine spec_bind (Pₘ := fun z => z.1 = x ∧ Rep A z.2 (addIf (∃ y ∈ first .join (pt j), ¬ H.S.kemValid y.body)
    (pt j) N) S Ab ∧ z.2.absent = f.absent) ?_ ?_
  · cases o with
    | none =>
      refine ret ⟨rfl, ?_, rfl⟩
      rw [show toStep .Join = .join from rfl] at ho
      rw [ho, addIf_neg (by simp)]; exact h
    | some i =>
      obtain ⟨hi, y, e1, e2, e3, e4⟩ := ho
      step as ⟨z, hz⟩
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      (try dsimp only); refine spec_bind (CallsAre.kemValid_is hH.1 _) ?_; rintro v hv
      have : v = H.S.kemValid y.body := by rw [hv, slice_val, hz, ← e4]; rfl
      subst this
      rw [show toStep .Join = .join from rfl] at e1
      split
      · rename_i c
        simp only [bind_tc_ok]
        refine ret ?_
        refine ⟨rfl, ?_, rfl⟩
        rw [addIf_neg (by rw [e1]; simpa using c)]; exact h
      · rename_i c
        refine spec_bind (name_spec h j hj) fun g ⟨g1, g2⟩ => ret ?_
        refine ⟨rfl, ?_, g2⟩
        rwa [addIf_pos (by rw [e1]; simpa using c)]
  rintro ⟨x1, f1⟩ ⟨rfl, h1, a1⟩
  have hw := fun (a : Std.Array U8 32#usize) (ha : key a = (seedsOf xp (pt j)).getD 0) (g : varve_keys.blame.Found)
      (hg : Rep A g (addIf ((∃ y ∈ first .join (pt j), ¬ H.S.kemValid y.body) ∨
        ∃ y ∈ xp (pt j), y.twice ∨ ∃ z ∈ first .join (pt j), z.id ≠
          Log.idOf H.S.toCalls (dig base) j.val 17 (H.S.kemKey (H.S.drawWide ((seedsOf xp (pt j)).getD 0) j.val (dig base) 0 0)) [])
        (pt j) N)
        (addIf (xp (pt j) = none ∨ first .join (pt j) = none) (pt j) S)
        (addIf (xp (pt j) = none ∨ first .join (pt j) = none) (pt j) Ab))
      (gl : g.absent.val.length ≤ f.absent.val.length + 1) =>
    spec_bind (source_new a j base) fun s ⟨e1, e2⟩ => ret (x := (s, g)) (p := fun o : source.Source × varve_keys.blame.Found =>
      sourceOf o.1 = ((seedsOf xp (pt j)).getD 0, j.val, dig base) ∧ o.1.owner = j ∧ Rep A o.2 _ _ _ ∧
        o.2.absent.val.length ≤ f.absent.val.length + 1) ⟨by rw [e1, ha], e2, hg, gl⟩
  (try dsimp only); refine spec_bind (hr.by_spec hn ps rfl j (numbers_small hj)) ?_; rintro o ho
  cases o with
  | none =>
    simp only [bind_assoc, bind_tc_ok]
    (try dsimp only); refine spec_bind (lack_spec h1 j hj (by rw [a1]; omega)) ?_; rintro g ⟨g1, g2⟩
    rw [a1] at g2
    refine hw _ (by rw [seedsOf, ho, key_zero]; rfl) g ?_ (by omega)
    rw [addIf_congr (Q := ∃ y ∈ first .join (pt j), ¬ H.S.kemValid y.body) (by simp [ho]), addIf_pos (P := xp (pt j) = none ∨ _) (.inl ho),
      addIf_pos (P := xp (pt j) = none ∨ _) (.inl ho)]
    exact g1
  | some i =>
    obtain ⟨hi, e1, e2⟩ := ho
    simp only [bind_assoc, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨p', hp'⟩
    obtain rfl : p = p' := by rw [hp, hp']
    have hwp := hr.within p (hp ▸ List.getElem_mem _)
    (try dsimp only); refine spec_bind (cut_span b p.body hwp.1) ?_; rintro bd hbd
    have ebody : nats bd.val = (msgOf b.val p).body := hbd
    rw [← hp] at e1 e2
    -- the seed
    refine spec_bind (Pₘ := fun a : Std.Array U8 32#usize => key a = (seedsOf xp (pt j)).getD 0) ?_ ?_
    · split
      · rename_i c
        have c' : bd.val.length = 32 := by have := congrArg UScalar.val c; simpa using this
        have cn : (nats bd.val).length = 32 := by simpa using c'
        simp only [lift, bind_tc_ok, Array.to_slice_mut]
        (try dsimp only); refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ bd (by simp [c'])) ?_; rintro s1 rfl
        refine ret ?_
        rw [seedsOf, e2, Option.map_some, Option.getD_some, if_pos (by rw [← ebody]; exact cn), ← ebody]
        exact key_in _ _ 0 (by rw [Array.from_slice_val _ _ (by simp [c'])]; simp [List.take_of_length_le c'.le]) (by omega)
      · rename_i c
        have c' : bd.val.length ≠ 32 := fun e => c (by scalar_tac)
        refine ret ?_
        rw [seedsOf, e2, Option.map_some, Option.getD_some, if_neg (by rw [← ebody]; simpa using c'), key_zero]
    intro a ha
    (try dsimp only); refine spec_bind (source_new a j base) ?_; rintro s ⟨s1, s2⟩
    unfold count.kem_seed
    (try dsimp only); refine spec_bind (source_wide_spec H.S hH.1 s 0#u8 0#u16 (by rw [s2]; omega)) ?_; rintro z hz
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (CallsAre.kemKey_is hH.1 _) ?_; rintro k hk
    have q1 : key s.seed.val = key a := congrArg Prod.fst s1
    have q3 : dig s.context = dig base := congrArg (·.2.2) s1
    rw [hz, q1, q3, s2, ha] at hk
    simp only [show ((0#u8 : U8).val) = 0 from rfl, show ((0#u16 : U16).val) = 0 from rfl] at hk
    step as ⟨p2, hp2⟩
    obtain rfl : p = p2 := by rw [hp, hp2]
    have tw' : p.twice = (msgOf b.val p).twice := rfl
    -- the mark
    refine spec_bind (Pₘ := fun g : varve_keys.blame.Found => Rep A g (addIf ((∃ y ∈ first .join (pt j),
      ¬ H.S.kemValid y.body) ∨ (msgOf b.val p).twice) (pt j) N) S Ab ∧ g.absent = f.absent) ?_ ?_
    · split
      · rename_i c
        refine spec_mono (name_spec h1 j hj) fun g ⟨g1, g2⟩ => ⟨?_, g2.trans a1⟩
        rw [← addIf_addIf, addIf_pos (tw' ▸ c)]
        convert g1 using 2
        all_goals (unfold addIf; split_ifs <;> simp)
      · rename_i c
        refine ret ⟨?_, a1⟩
        rw [addIf_congr (Q := ∃ y ∈ first .join (pt j), ¬ H.S.kemValid y.body) (by simp [show (msgOf b.val p).twice = false by
          simpa [tw'] using c])]
        exact h1
    rintro g ⟨g1, g2⟩
    (try dsimp only); refine spec_bind (step_add 0#isize (by simp)) ?_; rintro i2 hi2
    have h17 : (IScalar.hcast .U8 i2).val = 17 := by
      have : ((0#isize : Isize).val) = 0 := by simp
      rw [this] at hi2; exact_mod_cast hi2
    (try dsimp only); refine spec_bind (((log_claim.2.1.2.1 H.S.toCalls (CallsAre.log_is hH.1)).2 base j _ k.slice (Std.Array.empty _).to_slice
      (by
        have := usize_big
        have kl : k.val.length = 1568 := by rw [← Rust.nats_length, hk]; exact (hL.1 _).1
        simp [Std.Array.empty, kl]; omega)).1) ?_; rintro d hd
    rw [h17, slice_val, hk, Log.strings, no_parts, List.map_nil] at hd
    refine spec_bind (compare_spec hs hf hR g1 .Join rfl j hj d (by rw [g2]; omega)) fun g' ⟨g3, g4⟩ => ?_
    refine spec_bind (source_new a j base) fun s' ⟨e3, e4⟩ => ret ⟨by rw [e3, ha], e4, ?_, by rw [g2] at g4; omega⟩
    have ex : (seedsOf xp (pt j)).getD 0 = key a := ha.symm
    simp only [show toStep .Join = .join from rfl] at g3
    rw [hd, addIf_addIf] at g3
    have eS : ∀ M : Finset F, addIf (first .join (pt j) = none) (pt j) M =
        addIf (xp (pt j) = none ∨ first .join (pt j) = none) (pt j) M := fun M => addIf_congr (by simp [e2]) _ _
    rw [eS, eS] at g3
    refine (congrArg (fun X => Rep A g' X _ _) (addIf_congr ?_ _ _)).mpr g3
    rw [e2, ex]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', or_assoc]


omit [varve_keys.Ext] in
theorem pts_take_succ (l : List U16) {k : ℕ} (hk : k < l.length) : pts (l.take (k + 1)) = insert (pt l[k]) (pts (l.take k)) := by
  rw [take_succ _ hk, pts_concat]
omit [varve_keys.Ext] in
theorem pts_numbers {A : Finset F} {l : List U16} (h : nats l = numbers A) : pts l = A := by
  ext x
  simp only [pts, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact pt_mem (h ▸ List.mem_map_of_mem hj : j.val ∈ numbers A)
  · intro hx
    have : x.val ∈ nats l := h ▸ (mem_numbers (ZMod.val_lt x)).2 (by rwa [cast_val])
    obtain ⟨j, hj, e⟩ := List.mem_map.1 this
    exact ⟨j, hj, by rw [pt, fv, e, cast_val]⟩
omit [varve_keys.Ext] in
theorem filter_insert_union {N X : Finset F} (P : F → Prop) (a : F) :
    N ∪ (insert a X).filter P = addIf (P a) a (N ∪ X.filter P) := by
  rw [Finset.filter_insert]; unfold addIf; split <;> simp [Finset.union_insert]

/-- The seeds loop: each active party's seed, and the parties named and lacking at their seeds. -/
theorem seeds_spec (hH : CallsAre H) (hL : Session.Laws H.S) (hs : SetupOk st) (hA : A ⊆ committee st)
    (hf : ∀ s j y, first s j = some y → j ∈ committee st) (hR : Rec st first tw x) (h : Rep A f N S Ab)
    (base : Std.Array U8 48#usize) (act : Slice U16) (ha : nats act.val = numbers A) (ps : Slice log.Post) (b : Slice U8) {xp}
    (hp : Sees st A b ps.val xp) (hl : f.absent.val.length + act.val.length < 2 ^ 20) :
    varve_keys.blame.replay_loop1 { start := 0#usize, «end» := act.len } base act x ps b f (alloc.vec.Vec.new _) ⦃ o =>
      Rep A o.1 (N ∪ A.filter (ShownBad H first xp (dig base))) (S ∪ A.filter (ShownLacks first xp))
        (Ab ∪ A.filter (ShownLacks first xp)) ∧ o.1.absent.val.length ≤ f.absent.val.length + act.val.length ∧
      o.2.val.length = act.val.length ∧ ∀ k (hk : k < act.val.length), ∃ s, o.2.val[k]? = some s ∧
        sourceOf s = ((seedsOf xp (pt act.val[k])).getD 0, act.val[k].val, dig base) ∧ s.owner = act.val[k] ⦄ := by
  have inA : ∀ j ∈ act.val, j.val ∈ numbers A := fun j hj => ha ▸ List.mem_map_of_mem hj
  unfold varve_keys.blame.replay_loop1
  refine index_loop _ (fun k (o : varve_keys.blame.Found × alloc.vec.Vec source.Source) =>
    Rep A o.1 (N ∪ (pts (act.val.take k)).filter (ShownBad H first xp (dig base)))
      (S ∪ (pts (act.val.take k)).filter (ShownLacks first xp)) (Ab ∪ (pts (act.val.take k)).filter (ShownLacks first xp)) ∧
    o.1.absent.val.length ≤ f.absent.val.length + k ∧ o.2.val.length = k ∧ ∀ i (hi : i < k) (hi' : i < act.val.length),
      ∃ s, o.2.val[i]? = some s ∧ sourceOf s = ((seedsOf xp (pt act.val[i])).getD 0, act.val[i].val, dig base) ∧
        s.owner = act.val[i])
    _ _ _ _ (by simp) ⟨by simpa [pts_nil] using h, by simp, by simp, fun i hi => absurd hi (by simp)⟩ ?_ ?_
  · rintro k it it' ⟨g, sv⟩ hk e ⟨a1, a2, a3, a4⟩
    have hk : k.val < act.val.length := by simpa using hk
    unfold varve_keys.blame.replay_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    have jA := inA j (hj ▸ List.getElem_mem _)
    have jv : (pt j).val = j.val := val_cast (numbers_small jA)
    (try dsimp only); refine spec_bind (seed_spec hH hL hs hA hf hR a1 base j jA ps b hp (by dsimp only at a2 ⊢; omega)) ?_; rintro ⟨s, g'⟩ ⟨b1, b2, b3, b4⟩
    have := usize_big
    step as ⟨sv', hsv⟩
    dsimp only at a1 a2 a3 a4 b1 b2 b3 b4 ⊢
    refine ⟨_, rfl, ⟨?_, by dsimp only; omega, by simp [hsv, a3], fun i hi hi' => ?_⟩⟩
    · rw [pts_take_succ _ hk, ← hj, filter_insert_union, filter_insert_union, filter_insert_union]
      exact b3
    · rw [hsv]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [List.getElem?_append_left (by omega)]; exact a4 i hi hi'
      · rw [List.getElem?_append_right (by omega), show k.val - sv.val.length = 0 by omega]
        refine ⟨s, rfl, ?_⟩
        rw [← hj]; exact ⟨b1, b2⟩
  · rintro it it' ⟨g, sv⟩ e ⟨a1, a2, a3, a4⟩
    unfold varve_keys.blame.replay_loop1.body
    simp only [e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    have l : act.len.val = act.val.length := by simp
    rw [l, List.take_of_length_le le_rfl, pts_numbers ha] at a1
    exact ⟨a1, by rw [l] at a2; exact a2, by rw [l] at a3; exact a3, fun k hk => a4 k (by rw [l]; exact hk) hk⟩
end
end Refine.Seed.Batch.Proof
