import Refine.OutsideTables.Proof.Coordinator.Keeps
import Refine.OutsideTables.Proof.Calls.Shares
import Refine.OutsideTables.Proof.Sums
import Refine.Frazil.Proof.Coordinator.Signature
import Refine.Frazil.Proof.Profile.Served
import Refine.SeedEngine.Proof.K
/-! # Readings in parts, and the small calls -/
noncomputable section
namespace Refine.OutsideTables.Desk.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.OutsideTables.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.key (Record)
open outside_tables.forms (Both)
open outside_tables.coordinator (Coordinator Schedule)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsChosen residues ceilDiv chunk)
open Refine.SeedEngine.Proof
open Refine.Mldsa (IsPublic)
open Refine.Frazil (HasTable Serves)
open Refine.Frazil.Desk (shownBytes)

/-- The coordinator holds the board, which may be out of shape. -/
structure Core (c : Coordinator) (b : Board) : Prop where
  fixed : FitRecord c.record ∧ Serves c.terms c.record.profile.inner ∧ HasTable c.table c.record.group ∧ c.verifier.set = .MlDsa65 ∧
    IsPublic c.verifier (bytes c.record.group.pk.val)
  plain : b.schedule = c.schedule ∧ b.counts = tally c.counts ∧ b.turn = c.turn.val ∧
    b.work = c.work.map (fun w => (w.1, bytes w.2.1.val, w.2.2)) ∧ b.message = c.message.map fun t => (t.1.val, bytes t.2.val)
  pools : List.Forall₂ IsPool c.pools.val b.pools
  batches : List.Forall₂ (IsStored c.record.profile) c.batches.val b.batches
  run : Option.Rel (IsLive c.record.profile) c.run b.run
/-- The lasting fields are equal. -/
def Same (c c' : Coordinator) : Prop :=
  c'.record = c.record ∧ c'.terms = c.terms ∧ c'.table = c.table ∧ c'.verifier = c.verifier ∧ c'.without = c.without
def Goes (c c' : Coordinator) (b' : Board) : Prop := Core c' b' ∧ Same c c'
variable {c c' c'' : Coordinator} {b b' : Board} {p : Profile}
theorem _root_.Refine.OutsideTables.Desk.At.core (h : At c b) : Core c b := ⟨h.fixed, h.plain, h.pools, h.batches, h.run⟩
theorem Core.at (h : Core c b) (f : FitBoard c.record.profile b) : At c b := ⟨h.fixed, h.plain, h.pools, h.batches, h.run, f⟩
theorem Same.refl (c : Coordinator) : Same c c := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Same.trans (h : Same c c') (k : Same c' c'') : Same c c'' :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.1.trans h.2.2.2.1, k.2.2.2.2.trans h.2.2.2.2⟩
theorem Goes.moved (h : Goes c c' b') (f : FitBoard c.record.profile b') : Moved c c' b' := ⟨h.1.at (h.2.1 ▸ f), h.2⟩
theorem moved_refl (h : At c b) : Moved c c b := ⟨h, Same.refl c⟩
theorem gave_after {α β : Type} {ρ : α → β} {x : Move β} {r} (h : Same c c') (k : Gave ρ c' x r) : Gave ρ c x r := ⟨k.1, k.2.1, h.trans k.2.2⟩
theorem Core.row (h : Core c b) : Row c.record.profile := h.fixed.1.row
theorem Core.named (h : Core c b) : Named b := fun s hs => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  have : bytes _ = b.batches[i].rid := ((List.forall₂_iff_get.1 h.batches).2 i (h.batches.length_eq ▸ hi) hi).1
  rw [← this]; simp
theorem Core.spent (h : Core c b) : b.counts.spent.length = 3 := by rw [h.plain.2.1]; simp [tally]
/-- Counts lie under 2^62 + n, and lists and debts under n. -/
def Room (n : ℕ) (b : Board) : Prop := (∀ x ∈ [b.counts.lists, b.counts.masked, b.counts.tested, b.counts.passed] ++ b.counts.spent, x < 2 ^ 62 + n) ∧
  b.pools.length < n ∧ b.batches.length < n ∧ ∀ x ∈ b.pools, x.owed.length < n ∧ x.attempts.length < n ∧ x.kits.length < n ∧ x.coins.length < n
theorem Room.mono {n m} (h : Room n b) (e : n ≤ m) : Room m b :=
  ⟨fun x hx => by have := h.1 x hx; omega, h.2.1.trans_le e, h.2.2.1.trans_le e, fun x hx => by have := h.2.2.2 x hx; omega⟩
theorem small_room (h : Small b) : Room (2 ^ 32) b := ⟨fun x hx => Nat.lt_add_right _ (h.1 x hx), h.2⟩

/-! ## Lists that read as lists -/
section
variable {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
theorem forall₂_at (h : List.Forall₂ R l m) {i : ℕ} {y} (e : m[i]? = some y) : ∃ hi : i < l.length, R l[i] y := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact ⟨h.length_eq ▸ hi, (List.forall₂_iff_get.1 h).2 i (h.length_eq ▸ hi) hi⟩
theorem forall₂_at' (h : List.Forall₂ R l m) {i : ℕ} (hi : i < l.length) : ∃ y, m[i]? = some y ∧ R l[i] y :=
  ⟨_, List.getElem?_eq_getElem (h.length_eq ▸ hi), (List.forall₂_iff_get.1 h).2 i hi (h.length_eq ▸ hi)⟩
theorem forall₂_set (h : List.Forall₂ R l m) {i : ℕ} {x y} {f : β → β} (e : m[i]? = some y) (k : R x (f y)) :
    List.Forall₂ R (l.set i x) (m.modify i f) := by
  refine List.forall₂_iff_get.2 ⟨by simpa using h.length_eq, fun j h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_set, List.getElem_modify]
  split
  · subst_vars; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 e; exact k
  · exact (List.forall₂_iff_get.1 h).2 j _ _
theorem forall₂_push (h : List.Forall₂ R l m) {x y} (k : R x y) : List.Forall₂ R (l ++ [x]) (m ++ [y]) := List.rel_append h (.cons k .nil)
theorem modify_same {i : ℕ} {y} {f : β → β} (e : m[i]? = some y) (k : f y = y) : m.modify i f = m := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  rw [List.getElem_modify]
  split
  · subst_vars; exact k
  · rfl
end
theorem remove_spec {T : Type} (A : Type) (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.remove A v i ⦃ x r => x = v.val[i.val] ∧ r.val = v.val.eraseIdx i.val ⦄ := by
  simp [alloc.vec.Vec.remove, List.getElem?_eq_getElem h]
theorem split_spec {T A : Type} (I : core.clone.Clone A) (v : alloc.vec.Vec T) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.split_off I v n ⦃ a r => a.val = v.val.drop n.val ∧ r.val = v.val.take n.val ⦄ := by
  rw [alloc.vec.Vec.split_off, if_pos h, spec_ok]
  exact ⟨by simp [List.take_of_length_le], by simp⟩
theorem arr_eq {T : Type} {N : Usize} {a b : Std.Array T N} : a = b ↔ a.val = b.val := ⟨fun e => e ▸ rfl, Std.Array.ext _ _⟩
theorem low_byte (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq, ← le_mod 1 x.val]; rfl
theorem grown {a b : List U8} {x : Bytes} (h : bytes a = bytes b ++ x) : a.length = b.length + x.length := by
  simpa using congrArg List.length h
theorem IsPool.free {s x} (h : IsPool s x) : ∃ a k n, s.free.val = [a, k, n] ∧ items a = x.attempts ∧ items k = x.kits ∧ items n = x.coins := by
  have e := h.2.2.1
  obtain ⟨a, k, n, hs⟩ := List.length_eq_three.1 (show s.free.val.length = 3 from s.free.property)
  rw [hs] at e
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e; exact ⟨a, k, n, hs, e⟩
theorem short_length (x : view.Name) : (item x).short.length = 10 := by simp [Item.short, item]
theorem owed_le (hp : Row p) {l : List Bytes} (h : ∀ e ∈ l, Owed p e) : l.flatten.length ≤ 301 * l.length := by
  have := sizes hp
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨kind, k, -, z⟩ := h e (List.mem_cons_self ..)
    have := ih fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with rfl | rfl | rfl <;> simp only [List.flatten_cons, List.length_append, List.length_cons, z, toldBytes] <;> omega

theorem everyone_eq (hp : Row p) : Frazil.everyone p.inner = setOf (everyone p) := by
  have := hp.base.2.2.2
  simp only [nats, List.map_cons, List.map_nil, List.cons.injEq] at this
  rw [Frazil.everyone, this.2.1, setOf, everyone, List.toFinset_range, Nat.geomSum_eq le_rfl]; simp

variable (W : Words64)
include W
theorem entry_spec (kind : U8) (x : view.Name) (i : Usize) (told : Slice U8) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 60)
    (ht : told.val.length < 2 ^ 60) :
    coordinator.entry kind x i told out ⦃ r => bytes r.val = bytes out.val ++ entry kind.val (item x) i.val (bytes told.val) ⦄ := by
  have := umax W
  unfold coordinator.entry
  step as ⟨o1, h1⟩
  step with short_spec W x as ⟨a, ha⟩
  have la : a.val.length = 10 := a.property
  step as ⟨s, hs⟩
  have : o1.val.length + s.val.length ≤ Usize.max := by simp [h1, hs]; omega
  step as ⟨o2, h2⟩
  step as ⟨j, hj⟩
  have : o2.val.length < Usize.max := by simp [h1, h2, hs]; omega
  step as ⟨o3, h3⟩
  have : o3.val.length + told.val.length ≤ Usize.max := by simp [h1, h2, h3, hs]; omega
  step as ⟨o4, h4⟩
  simp [h4, h3, h2, h1, hs, entry, ← ha, hj, ← low_byte, le_one]
theorem entry_length (kind x i told) : (entry kind (item x) i told).length = 12 + told.length := by simp [entry, short_length]; omega
theorem showing_spec (hp : Row p) (v : Usize) (κ : Both) {K} (hv : v.val < 2) (h : Has (6 * keepers p, 2 * keepers p) κ K) :
    coordinator.showing v κ ⦃ r => bytes r.val = showBytes p v.val K ⦄ := by
  have := umax W; have := sizes hp
  have lk : κ.k.val.length = 2 * keepers p := by simpa [elsK] using congrArg List.length h.2
  unfold coordinator.showing coordinator.showing_loop
  simp only [lift, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn : n.val = keepers p := by simp [hn, lk]
  refine index_loop _ (fun j (s : alloc.vec.Vec U8) => bytes s.val = le 1 v.val ++ (List.range j).flatMap fun k => kBytes (K.2 (2 * k + v.val)))
    _ _ _ _ (by simp) (by simp [alloc.slice.Slice.into_vec, Array.make, ← low_byte]) ?_ ?_
  · intro j it it' s hj e hs
    have ls : s.val.length = 1 + 32 * j.val := by
      simpa [List.length_flatMap, kBytes, mul_comm] using congrArg List.length hs
    simp only [coordinator.showing_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨d, hd⟩
    step as ⟨y, hy⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    have := congrArg (·[d.val]?) h.2
    simp only [elsK, List.getElem?_map, List.getElem?_eq_getElem (show d.val < κ.k.val.length by omega),
      List.getElem?_range (show d.val < 2 * keepers p by omega), Option.map_some, Option.some.injEq] at this
    rw [ho, hs, List.range_succ, List.flatMap_append, hy, this, hd, ha]; simp
  · intro it it' s e hs
    simp only [coordinator.showing_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [hs, hn]; rfl⟩
theorem commitment_spec (w : Slice U16) {D} (h : Frazil.IsDigits w.val D) : coordinator.commitment w ⦃ r => bytes r.val = shownBytes D ⦄ := by
  have lw : w.val.length = 1536 := by have := congrArg List.length h; rwa [nats_length, List.length_ofFn] at this
  unfold coordinator.commitment coordinator.commitment_loop
  step as ⟨v, hv⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U32 => nats r.val = nats w.val) ?_ fun r hr => ?_
  · refine index_loop _ (fun j (s : alloc.vec.Vec U32) => s.val.length = 1536 ∧ (nats s.val).take j = (nats w.val).take j) _ _ _ _ (by simp)
      ⟨by rw [hv, List.length_replicate]; exact lw, rfl⟩ ?_ ?_
    · rintro j it it' s hj e ⟨h1, h2⟩
      have hj : j.val < 1536 := by simpa [lw] using hj
      simp only [coordinator.commitment_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨z, back, hz, hb⟩
      step as ⟨d, hd⟩
      subst hb
      refine ⟨_, rfl, by simp [h1], ?_⟩
      simp only [nats] at h2 ⊢
      rw [alloc.vec.Vec.set_val_eq, List.map_set, List.take_succ_eq_append_getElem (by simp; omega),
        List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le le_rfl, h2, List.getElem_set_self]
      simp only [List.getElem_map, ← ha, hd]
      congr 2
    · rintro it it' s e ⟨h1, h2⟩
      simp only [coordinator.commitment_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [h1, lw]), List.take_of_length_le (by simp)] at h2⟩
  have lr : r.val.length = 1536 := by simpa [lw] using congrArg List.length hr
  refine spec_mono (put_values_spec W _ r.deref 14#usize (by simp) (by simp [lr]) (by simp) fun x hx => ?_) fun y hy => ?_
  · have : x.val ∈ nats w.val := hr ▸ List.mem_map_of_mem (by simpa using hx)
    rw [h] at this
    obtain ⟨i, e⟩ := List.mem_ofFn.1 this
    exact e ▸ ZMod.val_lt _
  · rw [hy, deref_val, hr, h, shownBytes]; exact List.nil_append _
theorem fill_spec (free : alloc.vec.Vec view.Name) (rid : Digest) (kind n : Usize) (hk : kind.val < 3) (hf : free.val.length + n.val < 2 ^ 60) :
    coordinator.fill free rid kind n ⦃ r => items r = items free ++ itemsOf (bytes rid.val) kind.val n.val ⦄ := by
  have := umax W
  unfold coordinator.fill coordinator.fill_loop
  refine index_loop _ (fun j (s : alloc.vec.Vec view.Name) => items s = items free ++ itemsOf (bytes rid.val) kind.val j) _ _ _ _ (by simp)
    (by simp [itemsOf]) ?_ ?_
  · intro j it it' s hj e hs
    have : s.val.length = free.val.length + j.val := by simpa [items, itemsOf] using congrArg List.length hs
    simp only [coordinator.fill_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    have : a.val = kind.val := by scalar_tac
    simp only [items, itemsOf] at hs ⊢
    simp [ho, hs, List.range_succ, item, this]
  · intro it it' s e hs
    simp only [coordinator.fill_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hs⟩
theorem told_bytes_spec (hp : Row p) (kind : U8) : signer.told_bytes p kind ⦃ r => r.val = toldBytes p kind.val ⦄ := by
  have := umax W; have := sizes hp
  have k := keepers_spec W hp
  unfold signer.told_bytes
  split
  · step with k as ⟨a, ha⟩; step as ⟨d, hd⟩; rw [hd, ha]; rfl
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 rfl
  · step with k as ⟨a, ha⟩; step as ⟨d, hd⟩; step as ⟨e, he⟩; rw [he, hd, ha]; rfl
  · rename_i a b c d
    rw [spec_ok, toldBytes]
    · rfl
    all_goals intro e; first | exact a (UScalar.eq_of_val_eq e) | exact b (UScalar.eq_of_val_eq e) | exact c (UScalar.eq_of_val_eq e) | exact d (UScalar.eq_of_val_eq e)
omit W in
theorem pool_spec (h : Core c b) (n : (sets b).Nodup) (S : U64) : Coordinator.pool c S ⦃ r => match b.poolOf S.val with
    | some i => ∃ j : Usize, r = .Ok j ∧ j.val = i
    | none => r = .Err .Order ⦄ := by
  have l := h.pools.length_eq
  have at' : ∀ j (hj : j < c.pools.val.length), (sets b)[j]? = some c.pools.val[j].signers.val := fun j hj =>
    let ⟨y, e, k⟩ := forall₂_at' h.pools hj; sets_get.2 ⟨y, e, k.1.symm⟩
  unfold Coordinator.pool Coordinator.pool_loop
  refine index_loop _ (fun k (r : core.result.Result Usize Abort) => r = .Err .Order ∧ S.val ∉ (sets b).take k ∨
    ∃ j : Usize, r = .Ok j ∧ (sets b)[j.val]? = some S.val) _ _ _ _ (by simp) (.inl ⟨rfl, by simp⟩) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < c.pools.val.length := by simpa using hk
    simp only [Coordinator.pool_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    split
    · exact ⟨_, rfl, .inr ⟨k, rfl, by rw [at' _ hk, ← hx, ‹x.signers = S›]⟩⟩
    · refine ⟨_, rfl, hr.imp_left fun ⟨a, d⟩ => ⟨a, ?_⟩⟩
      rw [List.take_add_one, at' _ hk, ← hx]
      simpa [d] using fun e => ‹¬ _› (UScalar.eq_of_val_eq e.symm)
  · intro it it' r e hr
    simp only [Coordinator.pool_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rcases hr with ⟨rfl, d⟩ | ⟨j, rfl, d⟩
    · rw [List.take_of_length_le (by simp [sets, l])] at d
      rw [poolOf_none.2 d]
    · rcases e : b.poolOf S.val with _ | i
      · exact absurd (List.mem_of_getElem? d) (poolOf_none.1 e)
      · obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.1 d
        obtain ⟨h2, e2⟩ := List.getElem?_eq_some_iff.1 (sets_get.2 (poolOf_some e))
        exact ⟨j, rfl, (List.Nodup.getElem_inj_iff n).1 (e1.trans e2.symm)⟩
theorem of_spec (h : Core c b) (x : view.Name) {s} (e : b.batchOf (item x) = some s) :
    Coordinator.of c x ⦃ r => IsStored c.record.profile r s ⦄ := by
  have := umax W
  obtain ⟨i, hi, rfl, yes, no⟩ : ∃ i, ∃ hi : i < b.batches.length, b.batches[i] = s ∧ s.rid = (item x).rid ∧
      ∀ j (hj : j < i), b.batches[j].rid ≠ (item x).rid := by
    obtain ⟨a, i, hi, e, n⟩ := List.find?_eq_some_iff_getElem.1 e
    exact ⟨i, hi, e, by simpa using a, fun j hj => by simpa using n j hj⟩
  have l := h.batches.length_eq
  have rd := (List.forall₂_iff_get.1 h.batches).2
  have := c.batches.property
  unfold Coordinator.of Coordinator.of_loop
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec coordinator.Batch × Usize => r.1 = c.batches ∧ r.2.val = i) ?_ ?_
  · refine loop.spec_decr_nat (fun k => i - k.val) (fun k => k.val ≤ i) _ _ _ (fun k hk => ?_) (by simp)
    unfold Coordinator.of_loop.body
    step as ⟨y, hy⟩
    rw [array_ne, bind_tc_ok]
    have ey : bytes y.rid.val = b.batches[k.val].rid := hy ▸ (rd k.val (by omega) (by omega)).1
    split
    · have : k.val ≠ i := fun e => by
        subst e; rename_i c; simp only [ne_eq, decide_eq_true_eq] at c; exact c (Std.Array.ext _ _ (bytes_inj.1 (ey.trans yes)))
      step as ⟨k', hk'⟩
      omega
    · refine (spec_ok _).2 ⟨rfl, ?_⟩
      by_contra ne
      rename_i c
      simp only [ne_eq, decide_eq_true_eq, not_not] at c
      exact no k.val (by dsimp only at ne; omega) (by rw [← ey, c]; rfl)
  · rintro ⟨_, k⟩ ⟨rfl, rfl⟩
    step as ⟨y, hy⟩
    exact hy ▸ rd _ _ hi

end Refine.OutsideTables.Desk.Proof
