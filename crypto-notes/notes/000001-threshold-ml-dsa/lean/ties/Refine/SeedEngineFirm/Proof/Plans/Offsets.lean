import Refine.SeedEngineFirm.Proof.Plans.Loads
/-! # Places in messages and streams, and tails -/
noncomputable section
namespace Refine.SeedEngineFirm.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word vec most card word_val word_eq vec_eq vec_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx)
open Refine.SeedEngine.Batch.Check (upto)
open Proof.Vectors (Spaced spaced)
variable (W : Words64) {P : Plan} {r : ℕ}

/-- The reading of a vector. -/
def loadOf (a : firm.Load) : Load :=
  ⟨carryOf a.carry, a.ring, a.senders.val, a.ask.count.val, (a.ask.slots.1.val, a.ask.slots.2.val), a.word.map (·.val), a.bytes.val⟩
theorem are_loads {l : List firm.Load} {L : List Load} (h : List.Forall₂ IsLoad l L) :
    L = l.map loadOf ∧ ∀ a ∈ l, classNo a.ask.class = classOf a.ring := by
  induction h with
  | nil => simp
  | cons h _ ih => exact ⟨by rw [ih.1, h.2]; rfl, List.forall_mem_cons.2 ⟨by have := h.1; rwa [h.2] at this, ih.2⟩⟩
theorem packed_iff (a : firm.Load) : (loadOf a).Packed ↔ ∃ s, a.carry = .Packed s := by
  unfold Load.Packed loadOf; cases a.carry <;> simp [carryOf]
theorem plain_iff (a : firm.Load) : (loadOf a).Plain ↔ ∃ s, a.carry = .Plain s := by
  unfold Load.Plain loadOf; cases a.carry <;> simp [carryOf]
deriving instance Inhabited for firm.Carry, firm.Load
/-- A loop that adds g over those of the first n vectors that meet q. -/
theorem sum_loop (l : List firm.Load) (body : Span × Usize → Result (ControlFlow (Span × Usize) Usize)) (q : Load → Bool) (g : Load → ℕ) (B : ℕ)
    (n : Usize) (hn : n.val ≤ l.length) (hB : ((l.map loadOf).map g).sum ≤ B)
    (hs : ∀ (i : Usize) it it' (s : Usize) x, i.val < l.length → l[i.val]! = x → x ∈ l → nextOf it = ok (some i, it') → s.val + g (loadOf x) ≤ B →
      body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ s'.val = s.val + if q (loadOf x) then g (loadOf x) else 0 ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done s)) :
    loop body (⟨0#usize, n⟩, 0#usize) ⦃ x => x.val = ((((l.map loadOf).take n.val).filter q).map g).sum ⦄ := by
  refine index_loop _ (fun k (x : Usize) => x.val = ((((l.map loadOf).take k).filter q).map g).sum) _ _ _ _ (by simp) rfl
    (fun i it it' s hi e h => ?_) fun it it' s e h => of_eq (hd it it' s e) ⟨_, rfl, h⟩
  have lt : i.val < (l.map loadOf).length := by simp; omega
  have a := (((List.take_sublist (i.val + 1) (l.map loadOf)).map g).sum_le_sum fun _ _ => Nat.zero_le _).trans hB
  have b := ((List.filter_sublist (p := q) (l := (l.map loadOf).take i.val)).map g).sum_le_sum fun _ _ => Nat.zero_le _
  rw [List.take_succ_eq_append_getElem lt, List.getElem_map] at a ⊢
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, List.filter_append] at a ⊢
  refine spec_mono (hs i it it' s _ (by omega) (getElem!_pos l i.val (by omega)) (List.getElem_mem _) e (by omega)) fun _ ⟨s', e1, e2⟩ => ⟨s', e1, ?_⟩
  rw [e2, h, List.filter_singleton]
  split <;> simp [*]
theorem toNat_mul (b : Bool) (n : ℕ) {i : Decidable (b = true)} : b.toNat * n = @ite _ (b = true) i n 0 := by cases b <;> simp
theorem sum_part {L : List Load} {g : Load → ℕ} {B : ℕ} (c : ℕ) (h : (L.map fun l => l.bytes + l.count).sum < B)
    (hg : ∀ l ∈ L, g l ≤ c * (l.bytes + l.count)) : (L.map g).sum ≤ c * B :=
  (List.sum_le_sum hg).trans (by rw [List.sum_map_mul_left]; exact Nat.mul_le_mul_left _ h.le)

include W
section
variable {l : Slice firm.Load} {L : List Load} (h : List.Forall₂ IsLoad l.val L) (hL : (L.map fun l => l.bytes + l.count).sum < 2 ^ 58)
  (i : Usize) (hi : i.val ≤ l.val.length)
include h hL hi
theorem load_at_spec (j : Usize) (hj : j.val < 32) : firm.Plan.load_at P l i j ⦃ x => x.val = loadAt L i.val j.val ⦄ := by
  have := umax W
  obtain ⟨rfl, -⟩ := are_loads h
  refine sum_loop l.val _ _ _ _ i hi (sum_part 1 hL fun _ _ => by omega) (fun k it it' s x hk hx _ e b => ?_)
    fun it it' s e => by simp only [firm.Plan.load_at_loop.body, e, bind_tc_ok, unc]
  simp only [firm.Plan.load_at_loop.body, e, bind_tc_ok, unc, sidx _ _ hk, hx]
  dsimp only [loadOf] at b ⊢
  step as ⟨a1, e1⟩
  step as ⟨a2, e2⟩
  step as ⟨a3, e3⟩
  have e3 : a3.val = (x.senders.val.testBit j.val).toNat := by rw [e3, U32.cast_Usize_val_eq]; exact bit_one e1 (by rw [e2])
  have := Nat.mul_le_mul_right x.bytes.val (e3 ▸ Bool.toNat_le _)
  step as ⟨a4, e4⟩
  step as ⟨y, hy⟩
  exact ⟨_, rfl, by rw [hy, e4, e3]; exact congrArg _ (toNat_mul ..)⟩
theorem cover_at_spec (ht : Valid P.terms) (hr : ∀ a ∈ L, RingOk a.ring) : firm.Plan.cover_at P l i ⦃ x => x.val = coverAt (deg P) L i.val ⦄ := by
  have := umax W
  have d := deg_bounds ht
  obtain ⟨rfl, -⟩ := are_loads h
  refine sum_loop l.val _ _ _ _ i hi (sum_part 24 hL fun a ha => ?_) (fun k it it' s x hk hx m e b => ?_)
    fun it it' s e => by simp only [firm.Plan.cover_at_loop.body, e, bind_tc_ok, unc]
  · split
    · have := Nat.mul_le_mul_right a.count (Nat.mul_le_mul (units_le (.inl (‹_ = _› ▸ hr a ha))) d.2)
      unfold deg; omega
    · omega
  have ok := hr _ (List.mem_map_of_mem m)
  simp only [firm.Plan.cover_at_loop.body, e, bind_tc_ok, unc, sidx _ _ hk, hx, packed_iff]
  dsimp only [loadOf] at b ok ⊢
  cases x.carry <;> try exact (spec_ok _).2 ⟨_, rfl, by simp⟩
  cases c : x.ring <;> rw [c] at b ok <;> try exact (spec_ok _).2 ⟨_, rfl, by simp⟩
  refine spec_bind (units_spec _) fun u hu => spec_bind (small_spec _ ht) fun t he => ?_
  have he : t.m.val = deg P := he.2.1
  have := Nat.mul_le_mul (hu ▸ units_le (.inl ok)) d.2
  step as ⟨a1, e1⟩
  dsimp only at b
  rw [← hu, ← he, ← e1] at b
  step as ⟨a2, e2⟩
  step as ⟨y, hy⟩
  exact ⟨_, rfl, by simp [hy, e2, e1, hu, he]⟩
theorem pad_at_spec (lt : i.val < l.val.length) (pair : U32) : firm.Plan.pad_at P l i pair ⦃ x => x.val = padAt L i.val pair.val ⦄ := by
  have := umax W
  obtain ⟨rfl, cl⟩ := are_loads h
  refine sum_loop l.val _ _ _ _ i hi (sum_part 1 hL fun _ _ => by omega) (fun k it it' s x hk hx m e b => ?_)
    fun it it' s e => by simp only [firm.Plan.pad_at_loop.body, e, bind_tc_ok, unc]
  have ei : (l.val.map loadOf)[i.val]!.ring = l.val[i.val]!.ring := by simp [lt, loadOf]
  simp only [firm.Plan.pad_at_loop.body, e, bind_tc_ok, unc, sidx _ _ hk, sidx _ _ lt, hx, plain_iff, classEq_eq, cl x m, ei, lift,
    cl l.val[i.val]! (by rw [getElem!_pos l.val _ lt]; exact List.getElem_mem lt)]
  dsimp only [loadOf] at b ⊢
  cases x.carry <;> simp only [bind_tc_ok, if_true, decide_eq_true_eq, UScalar.eq_equiv, UScalar.val_and, Bool.false_eq_true, if_false] <;>
    try exact (spec_ok _).2 ⟨_, rfl, by simp⟩
  refine ite_spec (fun c => ite_spec (fun d => ?_) fun d => (spec_ok _).2 ⟨_, rfl, by simp only [d, and_false]; rfl⟩)
    fun c => (spec_ok _).2 ⟨_, rfl, by simp [c]⟩
  step as ⟨y, hy⟩
  exact ⟨_, rfl, hy.trans (congrArg _ (if_pos (@decide_eq_true _ (_) ⟨⟨_, rfl⟩, c, d⟩)).symm)⟩
end
omit W in
theorem rings_of_spec (c : Usize) (hc : c.val < (tallies P).length) : firm.Plan.rings_of P c ⦃ x => x.val = ringsOf P c.val ⦄ := by
  unfold firm.Plan.rings_of firm.Plan.rings_of_loop ringsOf
  rw [tallies_eq, bind_tc_ok, sidx _ _ (by simpa using hc), bind_tc_ok, tallySlice_val]
  generalize (tallies P)[c.val]!.tests = v
  have := v.property
  refine each_loop v.val _ (fun k (x : alloc.vec.Vec Ring) => x.val = k.map (·.ring)) _ _ _ (by simp) rfl
    (fun i it it' s k t hi ht hk _ e hs => ?_) fun it it' s e hs => ?_
  · simp only [firm.Plan.rings_of_loop.body, e, bind_tc_ok, unc, idx _ _ hi, ht]
    have : s.val.length = i.val := by simp [hs, hk]
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by simp [hy, hs]⟩
  · simp only [firm.Plan.rings_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
omit W in
theorem ringsOf_ok (h : Laid P) {c : ℕ} (hc : c < (tallies P).length) : (ringsOf P c).length ≤ 4 ∧ ∀ x ∈ ringsOf P c, CheckRing x := by
  obtain ⟨a, b⟩ := h.tallies.2 _ (List.getElem_mem hc)
  rw [ringsOf, getElem!_pos (tallies P) c hc]
  exact ⟨by simpa using a, fun x hx => by obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx; exact b t ht⟩
omit W in
theorem revealIn_lt {c : ℕ} (h : revealIn P r = some c) : c < (tallies P).length := by
  unfold revealIn at h
  split at h
  · cases h
  · exact (commitIn_lt P h).1
omit W in
theorem tails_le (h : Laid P) (r : ℕ) : (tails P r).1 ≤ 5280 ∧ (tails P r).2 ≤ 32 * 5280 := by
  unfold tails
  split
  · obtain ⟨a, b⟩ := ringsOf_ok h (revealIn_lt ‹_›)
    have e := (eachBytes_le fun x hx => (b x hx).ok).trans (Nat.mul_le_mul_left _ a)
    have := Nat.mul_le_mul ((Nat.sub_le _ 1).trans (members_le (preparers P))) (Nat.add_le_add_right e 32)
    dsimp only
    split <;> omega
  · split <;> simp
theorem tails_spec (h : Laid P) (r : Usize) : firm.Plan.tails P r ⦃ a b => (a.val, b.val) = tails P r.val ⦄ := by
  have := umax W
  have top := tails_le h r.val
  unfold firm.Plan.tails
  unfold tails at top ⊢
  refine spec_bind (reveal_in_spec P r) fun o ho => ?_
  rw [← ho] at top ⊢
  cases o with
  | none =>
    rw [commit_in_eq, bind_tc_ok]
    cases commitIn P r.val <;> simp
  | some c =>
    have lt : c.val < _ := revealIn_lt ho.symm
    obtain ⟨a, b⟩ := ringsOf_ok h lt
    have := h.toFramed.preparers_card
    simp only [Option.map_some] at top ⊢
    refine spec_bind (rings_of_spec c lt) fun v hv => spec_bind (elements_spec W _ (by rwa [deref_val, hv]) (by rw [deref_val, hv]; omega)) fun x hx => ?_
    rw [deref_val, hv] at hx
    step as ⟨y, hy⟩
    step as ⟨n, hn⟩
    step as ⟨m, hm⟩
    have hm : m.val = (members (preparers P)).card := by rw [hm, U32.cast_Usize_val_eq, hn]; rfl
    step as ⟨o, eo⟩
    rw [is_audit_eq, bind_tc_ok, ← hx, ← hy, ← hm, ← eo]
    rw [← hx, ← hy, ← hm, ← eo] at top
    refine ite_spec (fun c => (spec_ok _).2 (by simp [of_decide_eq_true c])) fun c => ?_
    rw [if_neg (mt decide_eq_true c)] at top ⊢
    step as ⟨z, hz⟩
    rw [hz]
omit W in
theorem loads_ring (h : Spaced P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {l : Load} (hl : l ∈ loads P r) : RingOk l.ring := by
  obtain ⟨s, m, q⟩ | ⟨p, q⟩ := Proof.Vectors.load_cases h h1 h2 hl
  · exact q.ring.elim (·.ok) fun ⟨n, e, a, b⟩ => e ▸ okZ a b
  · exact q.ring ▸ (h.steps _ (step_eq q.place.1 ▸ List.getElem_mem _)).1

omit W in
theorem _root_.Refine.SeedEngineFirm.loads_holds : Loads := fun W _ h => ⟨rings_of_spec, tails_spec W h, fun r h1 h2 =>
  have top := (loads_lt (spaced h) h1 h2).1
  ⟨loads_spec W (spaced h) r h1 h2, fun _ i hl hi => ⟨load_at_spec W hl top i hi,
    cover_at_spec W hl top i hi h.terms fun _ => loads_ring (spaced h) h1 h2, pad_at_spec W hl top i hi⟩⟩⟩

end Refine.SeedEngineFirm.Plans
