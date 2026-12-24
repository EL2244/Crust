import Refine.SeedEngine.Proof.Relay.Place
import Refine.SeedEngine.Proof.Tags
/-! # The coordinator takes seals off -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)
variable {P : Plan}

/-- The messages have the lengths of round r, with their tags. -/
def Tagged (P : Plan) (r : ℕ) (m : List Bytes) : Prop := ∀ j ∈ ranks P, m[j]!.length = sentIn P r (holder P j) + tagBytes P r (holder P j)
theorem underSeal_length (U r j : ℕ) (g t b : Bytes) : (underSeal U r j g t b).length = b.length := by
  simp [underSeal, xorBytes, Refine.Mldsa.read]
theorem tagBytes_zero (h : guards P = 0) (r j : ℕ) : tagBytes P r j = 0 := by simp [tagBytes, h]
theorem unsealed_at (hg : guards P ≠ 0) (r : ℕ) (g : Bytes) (m : List Bytes) {i : ℕ} (hi : i ∈ ranks P) : (unsealed P r g m)[i]! =
    if m[i]!.length ≠ sentIn P r (holder P i) + tagBytes P r (holder P i) then List.replicate (sentIn P r (holder P i) + 1) 0
    else if (sealers P r).testBit (holder P i) then
      underSeal (guards P) r (holder P i) g (tagsToward P r m (holder P i)) (m[i]!.take (sentIn P r (holder P i)))
    else m[i]!.take (sentIn P r (holder P i)) := by
  rw [unsealed, if_neg hg, getElem!_pos _ _ (by simpa [ranks] using hi)]
  simp only [ranks, List.getElem_map, List.getElem_range]
/-- A message has its length just if its plain form has. -/
theorem unsealed_length (r : ℕ) (g : Bytes) (m : List Bytes) {i : ℕ} (hi : i ∈ ranks P) : (unsealed P r g m)[i]!.length = sentIn P r (holder P i) ↔
    m[i]!.length = sentIn P r (holder P i) + tagBytes P r (holder P i) := by
  by_cases hg : guards P = 0
  · rw [unsealed, if_pos hg, tagBytes_zero hg, Nat.add_zero]
  rw [unsealed_at hg r g m hi]
  split
  · rw [List.length_replicate]; omega
  · split <;> simp only [underSeal_length, List.length_take] <;> omega
theorem listed_without {U V j : ℕ} (h : members V = (members U).erase j) : listed V = besides U j :=
  List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ x y => by omega) (listed_sorted _) ((listed_sorted U).sublist List.erase_sublist)
    ((List.perm_ext_iff_of_nodup (listed_nodup _) (besides_nodup _ _)).2 fun l => by
      rw [← List.mem_toFinset, listed_toFinset, h, mem_besides]; simp [mem_members])
/-- The tag of rank i toward holder j, and those of the ranks under n. -/
def tagFrom (P : Plan) (r : ℕ) (m : List Bytes) (j i : ℕ) : Bytes := let l := holder P i
  if (guards P).testBit l ∧ j ∈ besides (sealers P r) l then piece m[i]! (sentIn P r l + 32 * (besides (sealers P r) l).idxOf j) 32 else []
theorem tagsToward_eq (r : ℕ) (m : List Bytes) (j : ℕ) : tagsToward P r m j = (ranks P).flatMap (tagFrom P r m j) := rfl
theorem tagFrom_length {r : ℕ} {m : List Bytes} (hm : Tagged P r m) (j : ℕ) {i : ℕ} (hi : i ∈ ranks P) :
    (tagFrom P r m j i).length = if (guards P).testBit (holder P i) ∧ j ∈ besides (sealers P r) (holder P i) then 32 else 0 := by
  unfold tagFrom
  dsimp only
  split
  · rename_i c
    have := List.idxOf_lt_length_iff.2 c.2
    exact piece_length (by rw [hm i hi, tagBytes, if_pos c.1]; omega)
  · rfl
theorem tags_length {r : ℕ} {m : List Bytes} (hm : Tagged P r m) (j n : ℕ) (hn : n ≤ (allTargets P).length) :
    32 ∣ ((List.range n).flatMap (tagFrom P r m j)).length ∧ ((List.range n).flatMap (tagFrom P r m j)).length ≤ 32 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, tagFrom_length hm j (in_ranks.2 hn)]
    split <;> omega

/-- The tags at the end of one message go to their holders. -/
theorem spread_spec (W : Words64) (m : Messages) (tags : alloc.vec.Vec (alloc.vec.Vec U8)) (i a n : Usize) (dst : alloc.vec.Vec Usize) {T : ℕ → Bytes}
    {L : List ℕ} (hi : i.val < m.val.length) (ht : owned tags.val = (List.range 32).map T) (hT : ∀ j, (T j).length ≤ 2 ^ 20) (hl : nats dst.val = L)
    (nd : L.Nodup) (h32 : ∀ j ∈ L, j < 32) (hn : n.val ≤ L.length) (ha : a.val + 32 * n.val ≤ (owned m.val)[i.val]!.length) :
    relay.sealed.Relay.unseal_loop0_loop0 ⟨0#usize, n⟩ m tags i a dst ⦃ u => owned u.val = (List.range 32).map fun j =>
      T j ++ if j ∈ L.take n.val then piece (owned m.val)[i.val]! (a.val + 32 * L.idxOf j) 32 else [] ⦄ := by
  have M := umax W
  rw [owned_at hi, bytes_length] at ha
  have := (m.val[i.val]).property
  unfold relay.sealed.Relay.unseal_loop0_loop0
  refine index_loop _ (fun k (u : alloc.vec.Vec (alloc.vec.Vec U8)) => owned u.val = (List.range 32).map fun j =>
    T j ++ if j ∈ L.take k then piece (owned m.val)[i.val]! (a.val + 32 * L.idxOf j) 32 else []) _ _ _ _ (by simp) (by simpa using ht) ?_ ?_
  · intro k it it' u hk e I
    have hk' : k.val < L.length := by omega
    have lu : u.val.length = 32 := by simpa using congrArg List.length I
    simp only [relay.sealed.Relay.unseal_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (nats_at hl k hk') fun j hj => ?_
    have j32 : j.val < 32 := hj ▸ h32 _ (List.getElem_mem hk')
    have new : j.val ∉ L.take k.val := fun c => by
      obtain ⟨x, hx, q⟩ := List.getElem_of_mem c
      rw [List.getElem_take, hj, nd.getElem_inj_iff] at q
      simp at hx; omega
    step as ⟨y, back, y1, y2⟩
    have ey : bytes y.val = T j.val := by simpa [y1, new] using map_at _ I j.val (by omega)
    step as ⟨v, hv⟩
    subst hv
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    refine spec_bind (range_spec _ i3 i6 (len := 32) (by omega) (by omega)) fun s ⟨s1, s2⟩ => ?_
    have := hT j.val
    rw [← ey, bytes_length] at this
    step with extend_spec y s (by omega) as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    have := map_set (fun s : alloc.vec.Vec U8 => bytes s.val) I j.val z
    simp only [y2, alloc.vec.Vec.set_val_eq]
    refine this.trans (List.map_congr_left fun x _ => ?_)
    rw [List.take_succ_eq_append_getElem hk', ← hj]
    by_cases c : x = j.val
    · subst c
      rw [Function.update_self, hz, bytes_append, ey, s1, if_pos (by simp), owned_at hi, e3, e2, hj, nd.idxOf_getElem]
    · simp [c]
  · intro it it' u e I
    simp only [relay.sealed.Relay.unseal_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

variable (W : Words64) (h : Regular P) (c : relay.Relay) (m : Messages) (h1 : 1 ≤ c.next.val) (h2 : c.next.val ≤ rounds P)
  (ht : nats c.targets.val = allTargets P) (hm : m.val.length = (allTargets P).length) (hs : Tagged P c.next.val (owned m.val))
include W h h1 h2 ht hm hs
/-- The messages without their tags, and the tags toward each holder. -/
theorem strip_spec (all : U32) (ha : all.val = sealers P c.next.val) (tags : alloc.vec.Vec (alloc.vec.Vec U8))
    (h0 : owned tags.val = (List.range 32).map fun _ => []) :
    relay.sealed.Relay.unseal_loop0 c ⟨0#usize, c.targets.len⟩ P c.targets m all (alloc.vec.Vec.with_capacity _ c.targets.len) tags ⦃ out u =>
      owned out.val = (ranks P).map (fun i => (owned m.val)[i]!.take (sentIn P c.next.val (holder P i))) ∧
      owned u.val = (List.range 32).map (tagsToward P c.next.val (owned m.val)) ⦄ := by
  have M := umax W
  have lt : c.targets.val.length = (allTargets P).length := by rw [← ht, nats_length]
  have l32 : (allTargets P).length ≤ 32 := listed_le _
  unfold relay.sealed.Relay.unseal_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8)) =>
    owned x.1.val = (List.range k).map (fun i => (owned m.val)[i]!.take (sentIn P c.next.val (holder P i))) ∧
    owned x.2.val = (List.range 32).map fun j => (List.range k).flatMap (tagFrom P c.next.val (owned m.val) j)) _ _ _ _ (by simp) ⟨rfl, h0⟩ ?_ ?_
  · rintro i it it' ⟨o, u⟩ hi e ⟨g1, g2⟩
    dsimp only at g1 g2
    have hi : i.val < c.targets.val.length := by simpa using hi
    obtain ⟨t1, t2⟩ := target_at ht hi
    have len := hs i (in_ranks.2 (lt ▸ hi))
    have lo : o.val.length = i.val := by simpa using congrArg List.length g1
    have mi : i.val < m.val.length := by omega
    simp only [relay.sealed.Relay.unseal_loop0.body, e, bind_tc_ok]
    step as ⟨l, hl⟩
    rw [← hl] at t1 t2
    rw [← t1, owned_at mi, bytes_length] at len
    step as ⟨v, hv⟩
    subst hv
    step with tags_sent_spec c.next l h h1 h2 t2 as ⟨n, hn⟩
    step as ⟨a, ea⟩
    have ea : a.val = sentIn P c.next.val l.val := by simp at ea; omega
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨dst, eto⟩
    rw [listed_without (without_eq t2 e2 e3 (by rw [e4])), ha] at eto
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    have e6 : i6.val = if (guards P).testBit l.val then (besides (sealers P c.next.val) l.val).length else 0 := by
      have : i5.val = tagBytes P c.next.val l.val := by simp at e5; omega
      rw [e6, this, tagBytes]; split <;> simp
    refine spec_bind (spread_spec W m u i a i6 dst mi g2 (fun j => (tags_length hs j i.val (by omega)).2.trans (by omega)) eto
      (besides_nodup _ _) (fun j hj => (mem_besides.1 hj).2.1) (by rw [e6]; split <;> omega)
      (by rw [owned_at mi, bytes_length, len, ea, e6, tagBytes]; split <;> omega)) fun u' hu => ?_
    step as ⟨v, hv⟩
    subst hv
    step as ⟨s, s1, s2⟩
    step as ⟨w, hw⟩
    step as ⟨o', ho⟩
    refine ⟨_, rfl, ?_, hu.trans (List.map_congr_left fun j _ => ?_)⟩
    · simp only [ho, owned, List.map_append, List.range_succ, List.map_singleton] at g1 ⊢
      rw [g1, ← owned, owned_at mi, ← t1, ← ea, ← bytes_take, hw, s1]
      simp [List.slice]
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, tagFrom, ← t1, e6, ea]
      split <;> rename_i q <;> simp [q]
  · rintro it it' ⟨o, u⟩ e g
    simp only [relay.sealed.Relay.unseal_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [show c.targets.len.val = (allTargets P).length by simpa using lt] at g; exact g⟩

/-- The bytes of sums that may be missing. -/
def given (l : List (Option (Array U8 32#usize))) : List Bytes := l.map fun s => s.elim [] (bytes ·.val)
omit hm in
theorem open_spec (G all lists : U32) (hG : G.val = guards P) (ng : guards P ≠ 0) (ha : all.val = sealers P c.next.val)
    (hl : lists.val = listers P c.next.val) (out tags : alloc.vec.Vec (alloc.vec.Vec U8)) (sums : alloc.vec.Vec (Option (Array U8 32#usize)))
    (ho : owned out.val = (ranks P).map fun i => (owned m.val)[i]!.take (sentIn P c.next.val (holder P i)))
    (hT : owned tags.val = (List.range 32).map (tagsToward P c.next.val (owned m.val))) (h0 : given sums.val = (ranks P).map fun _ => []) :
    relay.sealed.Relay.unseal_loop1 c ⟨0#usize, c.targets.len⟩ c.targets c.g false G all lists out tags sums ⦃ out' sums' =>
      owned out'.val = unsealed P c.next.val (bytes c.g.val) (owned m.val) ∧
      given sums'.val = (ranks P).map (sumTo P c.next.val (owned m.val)) ⦄ := by
  have M := umax W
  have lt : c.targets.val.length = (allTargets P).length := by rw [← ht, nats_length]
  have lT : tags.val.length = 32 := by simpa using congrArg List.length hT
  unfold relay.sealed.Relay.unseal_loop1
  refine index_loop _ (fun k (x : Bool × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (Option (Array U8 32#usize))) => x.1 = false ∧
    owned x.2.1.val = (ranks P).map (fun i => if i < k then (unsealed P c.next.val (bytes c.g.val) (owned m.val))[i]!
      else (owned m.val)[i]!.take (sentIn P c.next.val (holder P i))) ∧
    given x.2.2.val = (ranks P).map fun i => if i < k then sumTo P c.next.val (owned m.val) i else []) _ _ _ _ (by simp)
    ⟨rfl, by simpa using ho, by simpa using h0⟩ ?_ ?_
  · rintro i it it' ⟨b, o, u⟩ hi e ⟨rfl, g1, g2⟩
    dsimp only at g1 g2
    have hi : i.val < c.targets.val.length := by simpa using hi
    have mem := in_ranks.2 (lt ▸ hi)
    obtain ⟨t1, t2⟩ := target_at ht hi
    have lo : o.val.length = (allTargets P).length := by simpa [ranks] using congrArg List.length g1
    have lu : u.val.length = (allTargets P).length := by simpa [ranks, given] using congrArg List.length g2
    have next {F G : ℕ → Bytes} {y : Bytes} (ey : y = F i.val) : (ranks P).map (Function.update (fun x => if x < i.val then F x else G x) i.val y) =
        (ranks P).map fun x => if x < i.val + 1 then F x else G x := List.map_congr_left fun x _ => by
      by_cases q : x = i.val
      · subst q; simp [ey]
      · simp only [Function.update_of_ne q, show x < i.val + 1 ↔ x < i.val by omega]
    have same {F G : ℕ → Bytes} (ey : G i.val = F i.val) : ((ranks P).map fun x => if x < i.val then F x else G x) =
        (ranks P).map fun x => if x < i.val + 1 then F x else G x := by
      rw [← next ey]; congr 1; exact (Function.update_eq_self_iff.2 (by simp)).symm
    simp only [relay.sealed.Relay.unseal_loop1.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    rw [← hj] at t1 t2
    have tg : cell tags j ⦃ v => bytes v.val = tagsToward P c.next.val (owned m.val) j.val ⦄ := by
      step as ⟨v, hv⟩
      exact hv ▸ map_at _ hT j.val (by omega)
    have un := unsealed_at ng c.next.val (bytes c.g.val) (owned m.val) mem
    rw [if_neg (not_not.2 (hs i mem)), ← t1] at un
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have b1 := bit_one e1 (by rw [e2])
    refine spec_bind (Pₘ := fun z : Bool × alloc.vec.Vec (alloc.vec.Vec U8) × Span => z.1 = false ∧ z.2.2 = it' ∧ owned z.2.1.val =
      (ranks P).map fun x => if x < i.val + 1 then (unsealed P c.next.val (bytes c.g.val) (owned m.val))[x]!
        else (owned m.val)[x]!.take (sentIn P c.next.val (holder P x))) (spec_ite (fun d => ?_) fun d => ?_) ?_
    · have d : (sealers P c.next.val).testBit j.val := by
        have : i2.val = 1 := by rw [d]; rfl
        rw [← ha]; cases q : all.val.testBit j.val <;> simp_all
      obtain ⟨v, ev, hv⟩ := spec_imp_exists tg
      have ev : tags.index_usize j = ok v := ev
      simp only [Bool.false_eq_true, if_false, ev, bind_tc_ok]
      step as ⟨s, s1, s2⟩
      have s1 : bytes s.val = tagsToward P c.next.val (owned m.val) j.val := by rw [← hv, s1]; simp [List.slice]
      step as ⟨y, back, y1, y2⟩
      have ey : bytes y.val = (owned m.val)[i.val]!.take (sentIn P c.next.val j.val) := by simpa [y1, t1] using map_at _ g1 i.val (by omega)
      simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
      have ly : y.val.length < 2 ^ 62 := by
        have := h.sentIn_lt h1 h2 j.val
        rw [← bytes_length, ey, List.length_take]; omega
      refine spec_bind (((tags_holds W).2.2 s).2 G c.next j c.g y.slice ly) fun z hz => (spec_ok _).2 ⟨rfl, rfl, ?_⟩
      simp only [y2, alloc.vec.Vec.set_val_eq]
      exact (map_set (fun s : alloc.vec.Vec U8 => bytes s.val) g1 i.val ⟨z⟩).trans (next (by rw [un, if_pos d, ← ey, ← s1, ← hG]; exact hz))
    · have d : ¬ (sealers P c.next.val).testBit j.val := fun q => d (UScalar.eq_of_val_eq (by rw [b1, ha, q]; rfl))
      exact (spec_ok _).2 ⟨rfl, rfl, g1.trans (same (by rw [un, if_neg d, t1]))⟩
    rintro ⟨b, o', it2⟩ ⟨rfl, rfl, g3⟩
    simp only [uncurry_apply_pair]
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have b2 := bit_one e3 (by rw [e4])
    refine spec_ite (fun d => ?_) fun d => ?_
    · have d : (listers P c.next.val).testBit j.val := by
        have : i4.val = 1 := by rw [d]; rfl
        rw [← hl]; cases q : lists.val.testBit j.val <;> simp_all
      refine spec_bind tg fun v hv => spec_bind (((tags_holds W).2.2 v.deref).1 (by
        rw [deref_val, ← bytes_length, hv]; exact (tags_length hs j.val _ le_rfl).1)) fun s hs' => ?_
      step as ⟨y, back, y1, y2⟩
      refine ⟨_, rfl, rfl, g3, ?_⟩
      simp only [y2, alloc.vec.Vec.set_val_eq]
      exact (map_set (fun s : Option (Array U8 32#usize) => s.elim [] (bytes ·.val)) g2 i.val (some s)).trans
        (next (by rw [sumTo, ← t1, if_pos ⟨ng, d⟩, ← hv, ← deref_val v]; exact hs'))
    · have d : ¬ (listers P c.next.val).testBit j.val := fun q => d (UScalar.eq_of_val_eq (by rw [b2, hl, q]; rfl))
      exact (spec_ok _).2 ⟨_, rfl, rfl, g3, g2.trans (same (by rw [sumTo, ← t1, if_neg fun q => d q.2]))⟩
  · rintro it it' ⟨b, o, u⟩ e ⟨-, g1, g2⟩
    simp only [relay.sealed.Relay.unseal_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, g1.trans ?_, g2.trans (List.map_congr_left fun x hx => if_pos (by simpa [lt] using in_ranks.1 hx))⟩
    refine List.ext_getElem (by simp [unsealed, ng]) fun x a b => ?_
    have : x < (allTargets P).length := by simpa [ranks] using a
    simp [ranks, lt, this, b]

theorem unseal_spec (hp : c.plan = P) (hb : c.bare = false) : relay.sealed.Relay.unseal c m ⦃ out sums =>
    (guards P ≠ 0 → owned out.val = unsealed P c.next.val (bytes c.g.val) (owned m.val)) ∧
      given sums.val = (ranks P).map (sumTo P c.next.val (owned m.val)) ⦄ := by
  have lt : c.targets.val.length = (allTargets P).length := by rw [← ht, nats_length]
  have none : alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone (core.clone.CloneArray 32#usize core.clone.CloneU8)) none c.targets.len
      ⦃ v => given v.val = (ranks P).map fun _ => [] ⦄ := spec_mono (fromElem_spec _ _ rfl _) fun v hv => by simp [given, hv, ranks, lt]
  unfold relay.sealed.Relay.unseal
  rw [hp, hb]
  refine spec_bind (guards_spec P) fun G hG => spec_ite (fun d => ?_) fun d => ?_
  · have z : guards P = 0 := by rw [← hG, d]; rfl
    exact spec_bind none fun v hv => (spec_ok _).2 ⟨fun q => absurd z q, hv.trans (List.map_congr_left fun _ _ => by simp [sumTo, z])⟩
  have ng : guards P ≠ 0 := fun z => d (UScalar.eq_of_val_eq (hG.trans z))
  step with sealers_spec c.next h h1 h2 as ⟨all, lists, ha, hl⟩
  refine spec_bind (fromElem_spec _ _ (vecClone_eq _ (fun _ => rfl) _) _) fun tags h0 => spec_bind none fun sums hu => ?_
  step with strip_spec W h c m h1 h2 ht hm hs all ha tags (by simp [h0, owned]) as ⟨out, u, e1, e2⟩
  exact spec_mono (open_spec W h c m h1 h2 ht hs G all lists hG ng ha hl out u sums e1 e2 hu) fun ⟨_, _⟩ e => ⟨fun _ => e.1, e.2⟩

omit h h1 h2 ht hm hs in
/-- The sums of tags end the replies. -/
theorem sums_spec (sums : Slice (Option (Array U8 32#usize))) (out : Messages) {t : ℕ} {R S : ℕ → Bytes} (hS : given sums.val = (List.range t).map S)
    (hR : owned out.val = (List.range t).map R) (hb : ∀ v < t, (R v).length < 2 ^ 62) :
    relay.sealed.append sums out ⦃ u => owned u.val = (List.range t).map fun v => R v ++ S v ⦄ := by
  have ls : sums.val.length = t := by simpa [given] using congrArg List.length hS
  unfold relay.sealed.append relay.sealed.append_loop
  refine index_loop _ (fun k (u : Messages) => owned u.val = (List.range t).map fun v => R v ++ if v < k then S v else []) _ _ _ _ (by simp)
    (by simpa using hR) ?_ ?_
  · intro j it it' u hj e I
    have hj : j.val < sums.val.length := by simpa using hj
    have es := map_at _ hS j.val hj
    have next {y : Bytes} (ey : y = R j.val ++ S j.val) : (List.range t).map (Function.update (fun v => R v ++ if v < j.val then S v else []) j.val y) =
        (List.range t).map fun v => R v ++ if v < j.val + 1 then S v else [] := List.map_congr_left fun x _ => by
      by_cases q : x = j.val
      · subst q; simp [ey]
      · simp only [Function.update_of_ne q, show x < j.val + 1 ↔ x < j.val by omega]
    simp only [relay.sealed.append_loop.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    rw [← ho] at es
    cases o with
    | none =>
      refine (spec_ok _).2 ⟨_, rfl, I.trans ?_⟩
      rw [← next (y := R j.val ++ []) (by rw [← es]; rfl)]
      congr 1; exact (Function.update_eq_self_iff.2 (by simp)).symm
    | some s =>
      simp only [lift, bind_tc_ok]
      refine append_spec W u j s.to_slice I (f := fun o => ok (ControlFlow.cont (it', o))) (ls ▸ hj) (by simpa using hb _ (ls ▸ hj)) (by simp) fun u' hu => (spec_ok _).2 ⟨_, rfl, hu.trans (next ?_)⟩
      simp [← es]
  · intro it it' u e I
    simp only [relay.sealed.append_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.trans (List.map_congr_left fun v hv => by rw [if_pos (by simpa [ls] using hv)])⟩

end Refine.SeedEngine.Batch.Proof.Relay
