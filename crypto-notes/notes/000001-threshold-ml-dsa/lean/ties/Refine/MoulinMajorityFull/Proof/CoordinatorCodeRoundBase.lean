import Refine.MoulinMajorityFull.Proof.CoordinatorIs
import Refine.MoulinMajorityFull.Proof.CoordinatorOutWire
import Refine.MoulinMajorityFull.Proof.PackedDealBase
import Refine.MoulinMajorityFull.Proof.PackedDealBounds
import Refine.MoulinMajorityFull.Proof.WireReaders
import Rust.MoulinMajorityFull.Funs.CoordinatorRound
open Common Refine.MoulinMajorityFull.Packed Moulin MoulinMajority MoulinMajority.Packed moulin_majority_full.coordinator
open _root_.Rust moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Cf
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Shared.Games Moulin.Proof moulin_majority_full
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Fills)
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G} {n : ℕ} {kept : Bool} {fl : wire.Field} {f : MoulinMajority.Field G}
variable {F : coordinator.Round} {M : Round G} {b : Board G}

theorem olds_nodup : t.partyList.Nodup := Finset.sort_nodup _ _
theorem mem_olds : j ∈ t.partyList ↔ j ∈ t.parties := Finset.mem_sort _
theorem point_inj (h : QuorumFits c t) (hi : i ∈ t.partyList) (hj : j ∈ t.partyList) (e : G.point i = G.point j) : i = j :=
  (h.ok.2 t.committee).1.injOn (h.batch.1.1 (mem_olds.1 hi)) (h.batch.1.1 (mem_olds.1 hj)) e
theorem olds_le (h : QuorumFits c t) : t.partyList.length ≤ 128 := by
  have : (t.partyList.map G.point).toFinset ⊆ Finset.Icc 1 128 := fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx); exact Finset.mem_Icc.2 (h.ok.1 j)
  have u := Finset.card_le_card this
  rwa [List.toFinset_card_of_nodup (olds_nodup.map_on fun _ a _ b => point_inj h a b), List.length_map, Nat.card_Icc] at u
theorem at_mem {p} (hp : At t p j) : j ∈ t.partyList := List.mem_of_getElem? hp
theorem at_lt {p} (hp : At t p j) : p.val < t.partyList.length := (List.getElem?_eq_some_iff.1 hp).1
theorem at_idx {p} (hp : At t p j) : t.partyList.idxOf j = p.val := by
  obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 hp; exact olds_nodup.idxOf_getElem _ a
theorem at_of {p : Usize} (h : p.val < t.partyList.length) : At t p t.partyList[p.val] := List.getElem?_eq_getElem h
theorem at_eq {p p'} (hp : At t p i) (hp' : At t p' j) : i = j ↔ p = p' :=
  ⟨fun e => UScalar.eq_of_val_eq (by rw [← at_idx hp, e, at_idx hp']), fun e => Option.some.inj (hp.symm.trans (e ▸ hp'))⟩
theorem usize_wide (hw : System.Platform.numBits = 64) : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, hw]
theorem new_empty (h : QuorumFits c t) : t.receivers = ∅ := by obtain ⟨-, b⟩ := h.batch; cases t <;> simp_all [Task.receivers]
theorem Spans.mem {r l p} (s : Spans t r l) (hp : At t p j) : j ∈ l ↔ r.start.val ≤ p.val ∧ p.val < r.end.val := by
  obtain ⟨h1, h2, rfl⟩ := s
  constructor
  · intro m
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
    simp only [List.getElem_drop, List.getElem_take] at hp
    simp only [List.length_drop, List.length_take] at hk
    have := at_idx hp
    rw [olds_nodup.idxOf_getElem] at this; omega
  · rintro ⟨a, b⟩
    refine List.mem_of_getElem? (i := p.val - r.start.val) ?_
    rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega), show r.start.val + (p.val - r.start.val) = p.val by omega]; exact hp

def Fit (l : List (Form × ℕ)) (d : Bytes) : Prop := ∃ p, List.Forall₂ Fills l p ∧ p.flatten = d
theorem fills_of_cut {l d p} (h : cutBy l d = some p) : List.Forall₂ Fills l p ∧ p.flatten = d :=
  ⟨(Byte.cut_sound _ _ _ h).2.imp fun x y u => ⟨_, _, u.2, by rw [List.length_drop, u.1]; omega⟩, (Byte.cut_sound _ _ _ h).1⟩
theorem cut_iff {l d} : (cutBy l d).isSome ↔ Fit l d :=
  ⟨fun h => by obtain ⟨p, h⟩ := Option.isSome_iff_exists.1 h; exact ⟨p, fills_of_cut h⟩,
    fun ⟨p, a, e⟩ => by rw [← e, Byte.cut_complete _ _ a]; rfl⟩
theorem plen (f : Form) (v : Vals) : (MoulinMajority.pack f v).length = f.size := Byte.pack_length f v
theorem usize_at {k : ℕ} (h : k ≤ 128) : ∃ p : Usize, p.val = k := ⟨Usize.ofNatCore k (by scalar_tac), by simp⟩
theorem fills_length {x y} (h : Fills x y) : y.length = x.1.size + x.2 := by
  obtain ⟨v, e, rfl, h⟩ := h; rw [List.length_append, Byte.pack_length, h]
@[simp] theorem size_nil : sizeOf' [] = 0 := rfl
@[simp] theorem size_cons (x l) : sizeOf' (x :: l) = x.1.size + x.2 + sizeOf' l := by simp [sizeOf']
@[simp] theorem size_append (a b) : sizeOf' (a ++ b) = sizeOf' a + sizeOf' b := by simp [sizeOf']
theorem fills_flat {l p} (h : List.Forall₂ Fills l p) : p.flatten.length = sizeOf' l := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.flatten_cons, List.length_append, ih, fills_length a, size_cons]
theorem fit_append {a b d} : Fit (a ++ b) d ↔ Fit a (d.take (sizeOf' a)) ∧ Fit b (d.drop (sizeOf' a)) := by
  constructor
  · rintro ⟨p, h, rfl⟩
    have h1 := List.forall₂_take a.length h
    have h2 := List.forall₂_drop a.length h
    rw [List.take_left] at h1; rw [List.drop_left] at h2
    rw [← List.take_append_drop a.length p, List.flatten_append]
    exact ⟨⟨_, h1, (List.take_left' (fills_flat h1)).symm⟩, _, h2, (List.drop_left' (fills_flat h1)).symm⟩
  · rintro ⟨⟨p, h, e⟩, q, h', e'⟩
    exact ⟨p ++ q, List.rel_append h h', by rw [List.flatten_append, e, e', List.take_append_drop]⟩
theorem shaped_nil : Shaped [] [] := ⟨by simp, rfl, fun _ => rfl⟩
theorem Shaped.append {a b l l'} (h : Shaped a l) (h' : Shaped b l') : Shaped (a ++ b) (l ++ l') := by
  refine ⟨fun v m => (List.mem_append.1 m).elim (h.1 v) (h'.1 v), by rw [List.map_append, size_append, size_append, h.2.1, h'.2.1], fun d => ?_⟩
  have u (d) : Fit (a.map formOf) d ↔ Fit l d := by rw [← cut_iff, ← cut_iff, h.2.2]
  have u' (d) : Fit (b.map formOf) d ↔ Fit l' d := by rw [← cut_iff, ← cut_iff, h'.2.2]
  rw [Bool.eq_iff_iff, cut_iff, cut_iff, List.map_append, fit_append, fit_append, h.2.1, u, u']
theorem formOf_vec {v x} (h : VecIs v x) : formOf v = ([x], 0) := by
  obtain ⟨a, n⟩ := x
  obtain ⟨h1, -, h3⟩ := h
  have a0 : Moulin.P ≠ 0 ∧ q ≠ 0 ∧ Moulin.P ≠ q := by decide
  cases a <;> simp [formOf, h1, h3, modulus, a0]
theorem formOf_octets {v n} (h : OctetsIs v n) : formOf v = ([], n) := by simp [formOf, h.1, h.2.2]
theorem vec_small {v : wire.Vector} (h : Plain v) (hv : v.count.val < 2 ^ 22) : sizeOf' [formOf v] < 2 ^ 25 := by
  rcases h with ⟨x, h⟩ | ⟨n, h⟩
  · rw [formOf_vec h]; have := h.1; simp only [size_cons, size_nil, Form.size, List.map, List.sum_cons, List.sum_nil, MoulinMajority.width]
    split <;> omega
  · rw [formOf_octets h]; have := h.1; simp [Form.size]; omega
theorem short_small {m} : ∀ {l : List wire.Vector}, (∀ v ∈ l, Plain v) → Short m l → sizeOf' (l.map formOf) ≤ m * 2 ^ 25 := by
  intro l h s
  suffices sizeOf' (l.map formOf) ≤ l.length * 2 ^ 25 from this.trans (Nat.mul_le_mul_right _ s.1)
  replace s := s.2
  induction l with
  | nil => simp
  | cons v l ih =>
    have := vec_small (h v (by simp)) (s v (by simp))
    have := ih (fun x m => h x (by simp [m])) fun x m => s x (by simp [m])
    simp only [List.map_cons, size_cons, size_nil, List.length_cons] at *; omega
theorem Short.mono {m m' l} (h : Short m l) (e : m ≤ m') : Short m' l := ⟨h.1.trans e, h.2⟩
theorem form_small (h : QuorumFits c t) (e : Stands t n kept fl f) (hj : j ∈ t.partyList) (q : ∀ m, f ≠ .packed m := by nofun) : sizeOf' (sentForm (bareLink t n j) j f) ≤ 2 ^ 34 := by
  have lt := List.idxOf_lt_length_of_mem hj
  have le := olds_le h
  obtain ⟨r, -, -, u, s⟩ := spec_imp_exists (Out.sent_in h e (p := Usize.ofNatCore (t.partyList.idxOf j) (by scalar_tac)) (j := j) (by simp [At, lt]))
  rw [← u.2.1]; exact short_small u.1 (s q)
theorem size_one_le (x : Bool × ℕ) : Form.size [x] ≤ 6 * x.2 := by
  simp only [Form.size, List.map, List.sum_cons, List.sum_nil, MoulinMajority.width]; split <;> omega
theorem form_long (h : QuorumFits c t) (e : Stands t n kept fl f) (hj : j ∈ t.partyList) : sizeOf' (sentForm (bareLink t n j) j f) ≤ 2 ^ 40 := by
  by_cases q : ∃ m, f = .packed m
  swap; · push Not at q; exact (form_small h e hj q).trans (by norm_num)
  obtain ⟨m, rfl⟩ := q
  obtain ⟨z, m2, m11⟩ := e.formal
  have ok := Out.packed_ok h z
  have S := Packed.sizes G t ok
  have k2 := S.sizes.2.1; have k63 := S.sizes.2.2.1
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := S.counts
  rw [show sentForm (bareLink t n j) j (.packed m) = (packing t j m {}).map fun x => ([x.1], 0) from if_neg (not_not.2 hj)]
  by_cases two : m = 2
  · subst two
    have pl (c : ℕ) (hc : c ≤ 2 ^ 21) (y1 y2 : Bool) : Form.size [(y2, (toldAt t j (y1, y2, c)).length)] ≤ 6 * (128 * 2 ^ 21) :=
      (size_one_le _).trans (Nat.mul_le_mul_left _ ((toldAt_len_le ok j _).trans (Nat.mul_le_mul_left _ ((per_le_self _ _ (bounds ok).1).trans hc))))
    have h0 := pl _ c5 false false
    have h1 := pl _ c2 true false
    have h2 := pl _ (c4.trans (by norm_num)) true true
    have h3 : Form.size [(false, (t.slots - 1) * coverDealings t)] ≤ 6 * (62 * 2 ^ 21) := (size_one_le _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) c6))
    simp only [packing, vectors, ne_eq, not_true, if_false, if_true, gives, List.map_append, List.map_cons, List.map_nil, size_append, size_cons, size_nil]
    omega
  · have : openedIn t m ≤ (count t false).1 := by
      rw [show (count t false).1 = rest t false + start t 11 + 24 from rfl, start_11]
      have : 3 ≤ m := by omega
      interval_cases m <;> simp <;> omega
    have := size_one_le (false, openedIn t m)
    simp only [packing, ne_eq, two, not_false_eq_true, if_true, List.map_cons, List.map_nil, size_cons, size_nil]
    dsimp only at this; omega

theorem nothing_spec : nothing ⦃ y => toldOf y = {} ⦄ := by simp [nothing, toldOf, nats]
theorem join_spec (y more : plan.Finding) (h : y.cheaters.val.length + more.cheaters.val.length ≤ Usize.max) :
    coordinator.join y more ⦃ r => toldOf r = (toldOf y).join (toldOf more) ⦄ := by
  unfold coordinator.join
  step with Plan.extend8 y.cheaters more.cheaters.deref (by simpa using h) as ⟨v, hv⟩
  cases e : more.misfit <;> simp [toldOf, Told.join, hv, e, core.option.Option.is_some]
theorem whole_spec (e : RoundAt c t F M) : F.whole ⦃ r => r = decide (M.owing t = []) ⦄ := by
  unfold Round.whole Round.whole_loop
  have l : F.taken.val.length = t.partyList.length := by rw [e.taken, List.length_map]
  refine scan_loop _ (fun k => ∀ x ∈ t.partyList.take k, M.taken x = true) _ _ _ (by simp) (by simp) (fun k it it' _ hk en I => ?_) fun it en I => ?_
  · simp only [Round.whole_loop.body, en, bind_tc_ok]
    have hk : k.val < t.partyList.length := by simpa [l] using hk
    step as ⟨x, hx⟩
    have : x = M.taken t.partyList[k.val] := by simp [hx, e.taken]
    split
    · refine (spec_ok _).2 ⟨rfl, fun y m => ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hk, List.mem_append] at m
      exact m.elim (I y) fun m => by simp_all
    · refine (spec_ok _).2 (decide_eq_false fun u => ?_).symm
      simp only [Round.owing, List.filter_eq_nil_iff] at u
      simp_all
  · simp only [Round.whole_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 (decide_eq_true (List.filter_eq_nil_iff.2 fun y m => ?_)).symm
    simpa using I y (by simpa [l] using m)
theorem round_owing_spec (h : QuorumFits c t) (e : RoundAt c t F M) : F.owing ⦃ r => nats r.val = (M.owing t).map t.partyList.idxOf ⦄ := by
  unfold coordinator.Round.owing Round.owing_loop
  have l : F.taken.val.length = t.partyList.length := by rw [e.taken, List.length_map]
  have le := olds_le h
  refine span_loop _ (fun k (v : alloc.vec.Vec Usize) => v.val.length ≤ k ∧
    nats v.val = ((t.partyList.take k).filter (¬ M.taken ·)).map t.partyList.idxOf) _ _ _ _ (by simp) (by simp [nats])
    (fun k it it' v _ hk en I => ?_) fun it v en I => ?_
  · simp only [Round.owing_loop.body, en, bind_tc_ok]
    have hk : k.val < t.partyList.length := by simpa [l] using hk
    step as ⟨x, hx⟩
    have : x = M.taken t.partyList[k.val] := by simp [hx, e.taken]
    rw [List.take_add_one, List.getElem?_eq_getElem hk, List.filter_append, List.map_append, ← I.2]
    split
    · exact (spec_ok _).2 ⟨rfl, I.1.trans (Nat.le_succ _), by simp_all⟩
    · step as ⟨w, hw⟩
      exact ⟨by simp [hw]; omega, by simp_all [nats, olds_nodup.idxOf_getElem]⟩
  · simp only [Round.owing_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 (by simpa [l, Round.owing] using I.2)
end Refine.MoulinMajorityFull.Coordinator.Cf
