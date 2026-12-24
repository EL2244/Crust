import Refine.MoulinHelped.Proof.Committee.Small
open Common MoulinHelped
/-! # committee.rs of helped Moulin: batches that name their signers -/
noncomputable section
namespace Refine.Helped.Own
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority Refine.Helped.Code
variable {G : Setup} (X : Tables)
attribute [-simp] List.ofFn_succ
variable {on : committee.Shared} {view y : Bytes} {key : KeyInfo}

/-- The arguments ask for the batch on S of size K. A plain batch reads no count of holders. -/
def Asks (key : KeyInfo) (set signers : Slice U8) (attempts k w : Usize) (S : Finset (Party G)) (K : Size) : Prop :=
  (Task.batch S key K : MoulinHelped.Task G).Ok ∧ nats set.val = (Task.batch S key K : MoulinHelped.Task G).partyList.map G.point ∧
    nats signers.val = K.signers.sort (· ≤ ·) ∧ attempts.val = K.attempts ∧ k.val = K.slots ∧ (K.slots ≠ 0 → w.val = K.holderCount)
/-- r holds a task for each batch that Takes names, and is none if there is no such batch. -/
def Gives (Takes : Finset (Party G) → Size → Prop) (Is : Finset (Party G) → Size → committee.Task → Prop) (r : Option committee.Task) : Prop :=
  (∀ S K, Takes S K → ∃ c ∈ r, Is S K c) ∧ (r.isSome → ∃ S K, Takes S K)
theorem mem_nats {l : List U8} {x : U8} : x.val ∈ nats l ↔ x ∈ l :=
  ⟨fun h => let ⟨_, a, e⟩ := List.mem_map.1 h; UScalar.eq_of_val_eq e ▸ a, List.mem_map_of_mem⟩
theorem holders_places {S : Finset (Party G)} {K : Size} (s : Sound (.batch S key K : MoulinHelped.Task G)) (hk : K.slots ≠ 0) {set signers : List U8}
    (e : nats set = (Task.batch S key K : MoulinHelped.Task G).partyList.map G.point) (e' : nats signers = K.signers.sort (· ≤ ·)) :
    ((List.range set.length).filter fun i => set.getD i 0#u8 ∈ signers ∨ signers.length + (set.take i).countP (· ∉ signers) < K.holderCount) =
      placesOf (Task.batch S key K : MoulinHelped.Task G) ((Task.batch S key K : MoulinHelped.Task G).holders.sort (· ≤ ·)) := by
  set t : MoulinHelped.Task G := .batch S key K
  have len : set.length = t.partyList.length := by simpa using congrArg List.length e
  have pt (i) (hi : i < set.length) : set[i].val = G.point (t.partyList[i]'(len ▸ hi)) := by simpa [nats, hi, len ▸ hi] using congrArg (·[i]?) e
  have kp (i) (hi : i < set.length) : set[i] ∈ signers ↔ t.partyList[i]'(len ▸ hi) ∈ t.signers := by
    rw [← mem_nats, e', mem_sort, pt i hi]; exact ⟨fun h => mem_filter.2 ⟨(mem_olds (t := t)).1 (List.getElem_mem _), h⟩, fun h => (mem_filter.1 h).2⟩
  have card : signers.length = #t.signers := by
    rw [show signers.length = #K.signers by simpa using congrArg List.length e', ← card_image_of_injOn (f := G.point)
      ((s.setup.2 _).1.injOn.mono fun j hj => s.task.1 (t.keepers_old hj))]
    congr 1; ext x
    simp only [mem_image, Task.signers, t, mem_filter]
    exact ⟨fun h => let ⟨j, a, b⟩ := mem_image.1 (s.task.2.2.1.2.2 h); ⟨j, ⟨a, b ▸ h⟩, b⟩, fun ⟨j, a, b⟩ => b ▸ a.2⟩
  have rest : (S \ t.signers).sort (· ≤ ·) = t.partyList.filter (· ∉ t.signers) :=
    List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) (pairwise_sort _ _) ((pairwise_sort _ _).filter _)
      ((List.perm_ext_iff_of_nodup (sort_nodup _ _) ((sort_nodup _ _).filter _)).2 fun j => by simp [Task.partyList, Task.parties, t])
  have hold : t.holders = t.signers ∪ (((S \ t.signers).sort (· ≤ ·)).take (K.holderCount - #t.signers)).toFinset := by
    obtain ⟨a, _ | k, w, T⟩ := K
    exacts [absurd rfl hk, rfl]
  have cnt (i) : (set.take i).countP (· ∉ signers) = (t.partyList.take i).countP (· ∉ t.signers) := by
    have a : (set.take i).countP (· ∉ signers) = ((nats set).take i).countP (· ∉ K.signers) := by
      rw [nats, ← List.map_take, List.countP_map]; exact List.countP_congr fun x _ => by simp [← mem_nats, e']
    rw [a, e, ← List.map_take, List.countP_map]
    exact List.countP_congr fun j hj => by have : j ∈ S := (mem_olds (t := t)).1 (List.mem_of_mem_take hj); simp [Task.signers, t, this]
  refine rises_eq (List.pairwise_lt_range.filter _) (List.pairwise_map.2 ((t.holders.sortedLT_sort).pairwise.imp_of_mem fun a b c =>
    (s.place_lt_old (mem_olds.1 (holders_olds t a)) (mem_olds.1 (holders_olds t b))).2 c)) fun i => ?_
  have main (hi : i < set.length) : (set.getD i 0#u8 ∈ signers ∨ signers.length + (set.take i).countP (· ∉ signers) < K.holderCount) ↔ t.partyList[i]'(len ▸ hi) ∈ t.holders := by
    rw [List.getD_eq_getElem _ _ hi, kp i hi, hold, mem_union, List.mem_toFinset, rest, cnt, card]
    by_cases c : t.partyList[i]'(len ▸ hi) ∈ t.signers
    · simp [c]
    · rw [mem_take_filter (L := t.partyList) (p := (· ∉ t.signers)) (sort_nodup _ _) i (len ▸ hi) _ (by simpa using c)]
      simp only [c, false_or]; exact ⟨fun h => by omega, fun h => by omega⟩
  have at' (hi : i < set.length) : placeOf t (t.partyList[i]'(len ▸ hi)) = i := by
    have h : i < (partyList t).length := by simp [partyList]; omega
    exact (congrArg (placeOf t) (List.getElem_append_left (len ▸ hi)).symm).trans (s.placeOf_at h)
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨fun ⟨hi, h⟩ => List.mem_map.2 ⟨_, (mem_sort _).2 ((main hi).1 h), at' hi⟩, fun h => ?_⟩
  obtain ⟨j, hj, ej⟩ := List.mem_map.1 h
  have old := mem_olds.1 (holders_olds t hj)
  have hi : i < set.length := len ▸ ej ▸ (s.place_old (mem_partiesOf.2 (.inl old))).2 old
  exact ⟨hi, (main hi).2 (placeOf_inj (mem_partiesOf.2 (.inl old)) (ej.trans (at' hi).symm) ▸ (mem_sort _).1 hj)⟩
variable (hw : System.Platform.numBits = 64) (hG : Laid G) (hs : SharedIs (G := G) X on view key y)
include hw hG hs
theorem batch_spec (set signers : Slice U8) (attempts k w : Usize) (hk : k.val < 2 ^ 31) :
    moulin_helped.committee.batch (X := X.ext) on set signers attempts k w ⦃ r =>
      (∀ S K, Asks key set signers attempts k w S K → ∃ c ∈ r, TaskIs c (.batch S key K : MoulinHelped.Task G) (taskParts X y [] view (.batch S key K : MoulinHelped.Task G))) ∧
      (r.isSome → ∃ S K, Asks (G := G) key set signers attempts k w S K) ⦄ := by
  have := usize_big
  have hc := hs.2.1.indexed hG
  have hv : view.length = 64 := by rw [← hs.1]; simp
  have sized {S K} (a : Asks (G := G) key set signers attempts k w S K) :
      SizedOn S key attempts.val k.val w.val ∧ 4 ∣ attempts.val ∧ attempts.val ≤ 32 ∧ nats set.val = (S.sort (· ≤ ·)).map G.point := by
    obtain ⟨⟨a1, -, ⟨a2, -⟩, a3, a4, a5, a6⟩, e, -, e1, e2, e3⟩ := a
    rw [e1, e2]
    exact ⟨⟨a1, a2, by omega, by omega, a6.imp (·.1) fun u => by rw [e3 (by omega)]; exact u⟩, a5, a4, e⟩
  unfold moulin_helped.committee.batch
  simp only [ours_eq, bind_tc_ok, show Ours on.committee from hc.form.2.2.2.1, decide_true, if_true]
  refine spec_bind (Helped.batch_spec X hw hG hs set attempts k w hk) fun o ⟨h1, h2⟩ => ?_
  cases o with
  | none => exact try_none rfl ((spec_ok _).2 ⟨fun S K a => by simpa using h1 S (sized a).1 (sized a).2.1 (sized a).2.2.1 (sized a).2.2.2, by simp⟩)
  | some c =>
  obtain ⟨S, z1, z2, z3, eS⟩ := h2 rfl
  obtain ⟨c', e', z⟩ := h1 S z1 z2 z3 eS
  obtain rfl : c = c' := by simpa using e'
  have old : c.group.old.val = set.val := List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (z.old.trans eS.symm)
  refine try_some (spec_bind hc.t_spec fun n hn => ?_)
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ signers.val.length = G.threshold key.committee ∧ (0 :: nats signers.val).Pairwise (· < ·) ∧
    ∀ x ∈ nats signers.val, x ≤ #(G.members key.committee)) ?_ fun b hb => ?_
  · split
    · have : signers.val.length = G.threshold key.committee := by scalar_tac
      exact spec_mono (hc.admits_spec signers) fun b e => e.trans (by simp [this])
    · rw [spec_ok]; exact iff_of_false (by simp) fun u => by have := u.1; scalar_tac
  refine spec_bind (Pₘ := fun r : committee.Task × Bool => r.1 = c ∧ (r.2 = true ↔ b = true ∧ ∀ x ∈ signers.val, x ∈ set.val)) ?_ ?_
  · unfold moulin_helped.committee.batch_loop
    refine index_loop _ (fun p (r : Bool) => r = true ↔ b = true ∧ ∀ x ∈ signers.val.take p, x ∈ set.val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro p it it' r hp e J
      have hp : p.val < signers.val.length := by simpa using hp
      simp only [moulin_helped.committee.batch_loop.body, e, bind_tc_ok, List.take_succ_eq_append_getElem hp, List.forall_mem_append, List.forall_mem_singleton]
      split
      · step as ⟨x, hx⟩
        refine spec_bind (place_in c.group x) fun q hq => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [old] at hq
        rw [← and_assoc, ← J, and_iff_right ‹_›, ← hx, ← hq]; scalar_tac
      · exact (spec_ok _).2 ⟨_, rfl, by rw [← and_assoc, ← J]; simp [*]⟩
    · intro it it' r e J
      simp only [moulin_helped.committee.batch_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using J⟩
  rintro ⟨c', ins⟩ ⟨rfl, hi⟩
  have same {S' K} (a : Asks (G := G) key set signers attempts k w S' K) : S' = S := same_set hG.ok a.1.1 z1.1 (a.2.1.symm.trans eS)
  dsimp only at hi
  simp only [uncurry_apply_pair]
  by_cases hin : ins = true
  swap
  · rw [if_neg hin]
    refine (spec_ok _).2 ⟨fun S' K a => absurd (hi.2 ?_) hin, by simp⟩
    obtain rfl := same a
    have sub (x) (hx : x ∈ nats signers.val) : x ∈ nats set.val := by
      rw [a.2.2.1, mem_sort] at hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 (a.1.2.2.1.2.2 hx)
      exact eS ▸ List.mem_map_of_mem ((mem_sort _).2 hj)
    refine ⟨hb.2 ⟨?_, List.pairwise_cons.2 ⟨fun x hx => (List.pairwise_cons.1 (sorted_points hG.ok z1.1)).1 x (eS ▸ sub x hx), ?_⟩,
      fun x hx => hG.points_le z1.1 x (eS ▸ sub x hx)⟩, fun x hx => mem_nats.1 (sub _ (mem_nats.2 hx))⟩
    · rw [← a.1.2.2.1.2.1]; simpa using congrArg List.length a.2.2.1
    · rw [a.2.2.1]; exact K.signers.sortedLT_sort.pairwise
  rw [if_pos hin]
  obtain ⟨g1, g2⟩ := hi.1 hin
  obtain ⟨g1, g3, -⟩ := hb.1 g1
  have nd : (nats signers.val).Nodup := g3.of_cons.imp ne_of_lt
  let K : Size := ⟨attempts.val, k.val, if k.val = 0 then 0 else w.val, (nats signers.val).toFinset⟩
  have eK : nats signers.val = K.signers.sort (· ≤ ·) := rises_eq g3.of_cons K.signers.sortedLT_sort.pairwise fun x => by simp [K]
  have n128 : #S ≤ 128 := (card_le_card z1.1).trans hc.high
  have t128 : signers.val.length ≤ 128 := by have := hc.mid; have := hc.high; omega
  have ok : (Task.batch S key K : MoulinHelped.Task G).Ok := by
    have := hc.low; have := z1.2.1; have := le_max_left (G.threshold key.committee) (2 * G.f key.committee + 1)
    refine ⟨z1.1, card_pos.1 (by show 0 < #S; unfold Setup.minBatch at *; omega), ⟨z1.2.1, ?_, fun x hx => ?_⟩, by have := z1.2.2.1; omega, z3, z2, ?_⟩
    · rw [List.toFinset_card_of_nodup nd, ← g1]; simp [nats]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      obtain ⟨j, hj, e⟩ := List.mem_map.1 (eS ▸ mem_nats.2 (g2 u hu))
      exact mem_image.2 ⟨j, (mem_sort _).1 hj, e⟩
    · by_cases c : k.val = 0
      · exact .inl ⟨c, if_pos c⟩
      · exact .inr (by rw [if_neg c]; exact z1.2.2.2.2.resolve_left c)
  have ask : Asks (G := G) key set signers attempts k w S K := ⟨ok, eS, eK, rfl, rfl, fun c => (if_neg c).symm⟩
  have snd : Sound (.batch S key K : MoulinHelped.Task G) := ⟨hG.ok, ok, hw⟩
  have lp : 7 ≤ c'.parts.val.length ∧ c'.parts.val.length ≤ 8 := by
    have := congrArg List.length z.parts; simp [owned] at this; split at this <;> simp at this <;> omega
  step as ⟨s, es⟩
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec (alloc.vec.Vec U8) => v.val = s.val) ?_ fun p ep => spec_bind (counted_spec _ (by omega)) fun v ev => ?_
  · obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec (core.clone.CloneallocvecVec core.clone.CloneU8) s fun x _ => vec_clone x)
    rw [e]; exact (spec_ok _).2 rfl
  have ls : p.val.length = 6 := by rw [ep, es]; simp; omega
  step as ⟨p1, e1⟩
  step as ⟨s1, es1⟩
  refine spec_bind (extend_spec' _ (fun x => vec_clone x) p1 s1 (by rw [e1, es1]; simp; omega)) fun p2 e2 =>
    spec_bind (Pₘ := fun g : group.Group => GroupIs g (.batch S key K : MoulinHelped.Task G)) ?_ fun g hg => ?_
  · have base {v : alloc.vec.Vec Usize} (h : nats v.val = placesOf (.batch S key K : MoulinHelped.Task G) ((Task.batch S key K : MoulinHelped.Task G).holders.sort (· ≤ ·))) :
        GroupIs { c'.group with holders := v } (.batch S key K : MoulinHelped.Task G) :=
      ⟨snd, z.kind, z.old, z.new, z.f, z.newF, z.k, h, by simp [z.joining, nats, Task.receiverList, Task.receivers]⟩
    split
    · have k0 : k.val ≠ 0 := by scalar_tac
      refine spec_bind (holders_spec set signers w (by have := congrArg List.length eS; simp [nats] at this; omega) t128) fun v hv =>
        (spec_ok _).2 (base (hv.trans ?_))
      have := holders_places snd k0 eS eK
      rwa [show K.holderCount = w.val from if_neg k0] at this
    · have k0 : k.val = 0 := by scalar_tac
      refine (spec_ok _).2 (base ?_)
      rw [z.holders, if_pos k0, show (Task.batch S key K : MoulinHelped.Task G).holders = (Task.batch S key K : MoulinHelped.Task G).parties by simp only [K, k0]; rfl]
      exact (snd.places_olds.trans (by simp [Task.partyList, Task.parties])).symm
  refine spec_bind (guard_spec attempts signers.len z1.2.2.2.1 (by simpa using t128)) fun a ha => (spec_ok _).2 ⟨fun S' K' b => ?_, fun _ => ⟨S, K, ask⟩⟩
  obtain rfl := same b
  obtain rfl : K = K' := by
    obtain ⟨b0, -, b2, b3, b4, b5⟩ := b
    obtain ⟨a', k', w', T⟩ := K'
    have eT : (nats signers.val).toFinset = T := by rw [b2, sort_toFinset]
    have ew : (if k.val = 0 then 0 else w.val) = w' := by
      split
      · exact (b0.2.2.2.2.2.2.resolve_right fun u => by have := u.1; dsimp only at b4; omega).2.symm
      · exact b5 (b4 ▸ ‹_›)
    exact eT ▸ ew ▸ (show k.val = k' from b4) ▸ (show attempts.val = a' from b3) ▸ rfl
  have short := parts_short X y [] view (.batch S' key K : MoulinHelped.Task G) hv snd.olds_le fun _ _ _ e => by
    cases e; rw [List.toFinset_card_of_nodup nd]; simpa [nats] using t128
  have card : #(Task.batch S' key K : MoulinHelped.Task G).signers = signers.val.length := by
    rw [← card_image_of_injOn (f := G.point) (s := (Task.batch S' key K : MoulinHelped.Task G).signers)
      ((hG.ok.2 _).1.injOn.mono fun j hj => z1.1 (mem_filter.1 hj).1),
      show signers.val.length = #K.signers by simpa [nats] using congrArg List.length eK]
    congr 1; ext x
    simp only [mem_image, Task.signers, mem_filter]
    exact ⟨fun ⟨j, a, b⟩ => b ▸ a.2, fun h => let ⟨j, a, b⟩ := mem_image.1 (ok.2.2.1.2.2 h); ⟨j, ⟨a, b ▸ h⟩, b⟩⟩
  refine ⟨_, rfl, hg, z.attempts, by rw [ha, extraOf, Task.macCount, card]; simp [Task.attempts, K], z.audits, z.params, hs.2.1.2.2.2.2 ▸ z.row, ?_,
    short.1, short.2, z.sealed⟩
  have t6 : owned (c'.parts.val.take 6) = (owned c'.parts.val).take 6 := List.map_take ..
  have d6 : owned (c'.parts.val.drop 6) = (owned c'.parts.val).drop 6 := List.map_drop ..
  show owned p2.val = _
  rw [e2, e1, ep, es, es1, owned, List.map_append, List.map_append]
  simp only [List.slice, List.drop_zero, Nat.sub_zero]
  refine (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) t6 rfl) d6).trans ?_
  rw [z.parts, taskParts, ← eK]
  by_cases k0 : k.val = 0 <;> simp [K, k0, ev, Task.attempts, Task.partyList, Task.parties]
theorem read_batch_spec (b : Slice U8) : moulin_helped.committee.read_batch (X := X.ext) b on ⦃ r =>
    let Takes (S K) := (Task.batch S key K : MoulinHelped.Task G).Ok ∧ bytes b.val = encode (taskParts X y [] view (.batch S key K : MoulinHelped.Task G))
    (∀ S K, Takes S K → ∃ c ∈ r, TaskIs c (.batch S key K : MoulinHelped.Task G) (taskParts X y [] view (.batch S key K : MoulinHelped.Task G))) ∧
    (r.isSome → ∃ S K, Takes S K) ⦄ := by
  have hv : view.length = 64 := by rw [← hs.1]; simp
  have short {S K} (a : (Task.batch S key K : MoulinHelped.Task G).Ok) := parts_short X y [] view (.batch S key K : MoulinHelped.Task G) hv (Sound.olds_le ⟨hG.ok, a, hw⟩)
    fun _ _ _ e => by cases e; exact (card_le_card a.2.2.1.2.2).trans (card_image_le.trans ((card_le_card a.1).trans (hG.card_le _)))
  have shape {S K} (a : (Task.batch S key K : MoulinHelped.Task G).Ok) : let p := taskParts X y [] view (.batch S key K : MoulinHelped.Task G)
      p.getD 2 [] = le 1 K.attempts ∧ p.getD 4 [] = counted ((Task.batch S key K : MoulinHelped.Task G).partyList.map G.point) ∧ p.getD 6 [] = counted (K.signers.sort (· ≤ ·)) ∧
      (K.slots = 0 ∧ p.length = 8 ∨ K.slots ≠ 0 ∧ K.slots < 256 ∧ K.holderCount < 256 ∧ p.length = 9 ∧ p.getD 7 [] = le 1 K.slots ++ le 1 K.holderCount) := by
    have h128 : #S ≤ 128 := (card_le_card a.1).trans (hG.card_le _)
    rcases a.2.2.2.2.2.2 with u | u
    · simp [taskParts, u.1, Task.attempts]
    · have : K.slots ≠ 0 := by omega
      simp [taskParts, this, Task.attempts]; omega
  let Takes (S K) := (Task.batch S key K : MoulinHelped.Task G).Ok ∧ bytes b.val = encode (taskParts X y [] view (.batch S key K : MoulinHelped.Task G))
  let Is (S K c) := TaskIs c (.batch S key K : MoulinHelped.Task G) (taskParts X y [] view (.batch S key K : MoulinHelped.Task G))
  show _ ⦃ Gives Takes Is ⦄
  have no (h : ∀ S K, ¬ Takes S K) : (ok none : Result (Option committee.Task)) ⦃ Gives Takes Is ⦄ :=
    (spec_ok _).2 ⟨fun S K a => absurd a (h S K), by simp⟩
  unfold moulin_helped.committee.read_batch
  step as ⟨o, ho⟩
  cases o with
  | none => exact try_none rfl (no fun S K a => absurd a.2.symm (ho _ (fun s u => ((short a.1).2 s u).trans_lt (by norm_num)) (short a.1).1.2))
  | some l =>
  obtain ⟨p, hp, hsh, h9, he⟩ := ho
  have is {S K} (a : Takes S K) : p = taskParts X y [] view (.batch S key K : MoulinHelped.Task G) := Decodes.unique hsh he (short a.1).2 a.2
  have hl := hp.length
  refine try_some ?_
  dsimp only
  split
  · exact no fun S K a => by have := (shape a.1).2.2.2; rw [← is a] at this; scalar_tac
  have h8 : 8 ≤ p.length := by scalar_tac
  refine vec_part_bind hp _ (by simp; omega) fun s1 e1 => vec_part_bind hp _ (by simp; omega) fun s2 e2 => vec_part_bind hp _ (by simp; omega) fun s3 e3 =>
    spec_bind (Pₘ := fun s : alloc.vec.Vec U8 => bytes s.val = if p.length = 9 then p.getD 7 [] else [0, 0]) ?_ fun sh hsh' => ?_
  · split
    · rw [if_pos (by scalar_tac)]
      exact vec_part_bind hp _ (by simp; scalar_tac) fun s e => by rw [to_vec_eq]; exact (spec_ok _).2 e
    · rw [if_neg (by scalar_tac)]
      simp only [Std.lift, bind_tc_ok, to_vec_eq]; exact (spec_ok _).2 rfl
  have parts {S K} (a : Takes S K) : bytes s1.val = le 1 K.attempts ∧ bytes s2.val = counted ((Task.batch S key K : MoulinHelped.Task G).partyList.map G.point) ∧
      bytes s3.val = counted (K.signers.sort (· ≤ ·)) ∧ ∃ w, nats sh.val = [K.slots, w] ∧ (K.slots ≠ 0 → w = K.holderCount) := by
    obtain ⟨t1, t2, t3, t4⟩ := shape a.1
    rw [← is a] at t1 t2 t3 t4
    refine ⟨e1.trans t1, e2.trans t2, e3.trans t3, ?_⟩
    rw [← nats_bytes, hsh']
    rcases t4 with ⟨u1, u3⟩ | ⟨-, u1, u2, u3, u4⟩
    · exact ⟨0, by rw [if_neg (by omega), u1]; rfl, fun c => absurd u1 c⟩
    · exact ⟨K.holderCount, by rw [if_pos u3, u4]; simp [le, Nat.mod_eq_of_lt u1, Nat.mod_eq_of_lt u2], fun _ => rfl⟩
  simp only [core.slice.Slice.is_empty, bind_tc_ok, Std.lift]
  split
  · exact no fun S K a => by have := congrArg List.length (parts a).1; simp [le] at this; scalar_tac
  split
  · exact no fun S K a => by have := congrArg List.length (parts a).2.1; simp [counted, le] at this; simp_all
  split
  · exact no fun S K a => by have := congrArg List.length (parts a).2.2.1; simp [counted, le] at this; simp_all
  split
  · exact no fun S K a => by obtain ⟨w, e, -⟩ := (parts a).2.2.2; have := congrArg List.length e; simp [nats] at this; scalar_tac
  have l1 : s1.val.length = 1 := by scalar_tac
  have l2 : 1 ≤ s2.val.length := List.length_pos_iff.2 (by simp_all)
  have l3 : 1 ≤ s3.val.length := List.length_pos_iff.2 (by simp_all)
  have lsh : sh.val.length = 2 := by scalar_tac
  step as ⟨set, hset⟩
  step as ⟨sg, hsg⟩
  step as ⟨i4, h4⟩
  step as ⟨i6, h6⟩
  step as ⟨i8, h8'⟩
  have asks {S K} (a : Takes S K) : Asks (G := G) key set sg (UScalar.cast .Usize i4) (UScalar.cast .Usize i6) (UScalar.cast .Usize i8) S K := by
    obtain ⟨t1, t2, t3, w, u, t4⟩ := parts a
    obtain ⟨x0, x1, ex⟩ := List.length_eq_two.1 lsh
    simp only [ex, nats, List.map_cons, List.map_nil, List.cons.injEq, and_true, List.getElem_cons_zero, List.getElem_cons_succ] at u h6 h8'
    have pts (x) (hx : x ∈ (S.sort (· ≤ ·)).map G.point) : x < 256 := by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact (hG.ok.1 j).2.trans_lt (by norm_num)
    refine ⟨a.1, ?_, ?_, ?_, by rw [← u.1, h6]; scalar_tac, fun c => by rw [← t4 c, ← u.2, h8']; scalar_tac⟩
    · rw [← nats_bytes, hset, bytes_drop, t2, counted]; exact flat_val pts
    · rw [← nats_bytes, hsg, bytes_drop, t3, counted]
      refine flat_val fun x hx => ?_
      obtain ⟨j, hj, rfl⟩ := mem_image.1 (a.1.2.2.1.2.2 ((mem_sort _).1 hx))
      exact (hG.ok.1 j).2.trans_lt (by norm_num)
    · have e := congrArg (fun z : Bytes => (z.getD 0 0).val) t1
      have := a.1.2.2.2.2.1
      rw [bytes_getD (by omega)] at e
      rw [show (UScalar.cast .Usize i4).val = i4.val by scalar_tac, h4, e]; simp [le]; omega
  refine spec_bind (batch_spec X hw hG hs set sg _ _ _ (by scalar_tac)) fun o1 ⟨h1, h2⟩ => ?_
  cases o1 with
  | none => exact try_none rfl (no fun S K a => by simpa using h1 S K (asks a))
  | some c =>
  obtain ⟨S, K, a⟩ := h2 rfl
  obtain ⟨c', e', hc⟩ := h1 S K a
  obtain rfl : c = c' := by simpa using e'
  refine try_some (spec_bind (task_write hc) fun v hv' => ?_)
  simp only [vec_eq, bind_tc_ok]
  split
  · rename_i hb
    exact (spec_ok _).2 ⟨fun S' K' a' => h1 S' K' (asks a'), fun _ => ⟨S, K, a.1, by rw [← hv']; exact Eq.symm (of_decide_eq_true hb)⟩⟩
  · rename_i hb
    refine no fun S' K' a' => ?_
    obtain ⟨c', e', hc'⟩ := h1 S' K' (asks a')
    obtain rfl : c = c' := by simpa using e'
    exact hb (decide_eq_true (by rw [hv', ← hc.bytes, hc'.bytes, a'.2]))
end Refine.Helped.Own
