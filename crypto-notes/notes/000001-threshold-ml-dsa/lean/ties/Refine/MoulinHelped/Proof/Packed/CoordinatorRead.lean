import Refine.MoulinHelped.Proof.Packed.CoordinatorBase
import Refine.MoulinHelped.Proof.Packed.Interp
import Refine.MoulinHelped.Proof.Packed.Weights
open Moulin MoulinMajority MoulinHelped MoulinHelped.ByteBlame MoulinHelped.Packed
/-! # The coordinator reads the values that a round opens -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority
open Moulin.Engine (nth)
open MoulinMajority.Check (le_per_mul)
open Refine.Helped.Audit (Tab Is IsP IsQ IsZ tab_slice tab_vec tab_iff tab_p tab_q)
open Refine.Helped.Coordinator (CutsAre MsgIs Parted entryOf formK)
open Refine.Helped.Pk (weightG)
variable {G : Setup} {t : MoulinHelped.Task G} {y : packed.layout.Layout} {l : Link G} {cuts : Slice wire.Cut} {m : Party G → ByteBlame.Parts G} {n : ℕ}

/-- The packed field of round n stands first, and second in round 7. -/
theorem packed_field (F : Facts t) (ht : l.task = t) (h0 : l.attempts = 0) (hl : l.n + 1 = n) (hn : 2 ≤ n ∧ n ≤ 11) :
    l.fields[if n = 7 then 1 else 0]? = some (.packed n) ∧ ∀ k < (if n = 7 then 1 else 0), ∀ f ∈ l.fields[k]?, (f matches .packed _) = false := by
  obtain ⟨S, key, K, k, w, T, e⟩ := Task.packed (show t.slots ≠ 0 by have := F.k2; omega)
  rw [Link.fields, if_pos h0, ht, show l.n = n - 1 by omega, e]
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> simp [Task.rounds]
theorem find_packed {j : Party G} {p : ByteBlame.Parts G} (h : Parted l j p) {a : ℕ} (hf : l.fields[a]? = some (.packed n))
    (hb : ∀ k < a, ∀ f ∈ l.fields[k]?, (f matches .packed _) = false) : ∃ z, p[a]? = some (.packed n, z) ∧
      p.find? (·.1 matches .packed _) = some (.packed n, z) ∧ List.Forall₂ FitsPiece (formK l j (.packed n)) z := by
  obtain ⟨z, e, f⟩ := h.at hf
  refine ⟨z, e, List.find?_eq_some_iff_getElem.2 ⟨rfl, a, (List.getElem?_eq_some_iff.1 e).1, (List.getElem?_eq_some_iff.1 e).2, fun k hk => ?_⟩, f⟩
  have lt : k < l.fields.length := hk.trans (List.getElem?_eq_some_iff.1 hf).1
  obtain ⟨w, e', -⟩ := h.at (List.getElem?_eq_getElem lt)
  rw [(List.getElem?_eq_some_iff.1 e').2]
  simpa using hb k hk _ (List.getElem?_eq_getElem lt)
theorem body_shown {j : Party G} {p : ByteBlame.Parts G} {z} (h : p.find? (·.1 matches .packed _) = some (.packed n, z)) (hn : n ≠ 2) :
    (p.body t j).covered = MoulinHelped.unpack [(false, openedIn t n)] (z.headD []) := by
  unfold Parts.body
  erw [h]
  split
  · rename_i q; cases q; omega
  · rename_i q; cases q; rfl
  · rename_i q; exact absurd rfl (q _ _)
theorem formK_packed (F : Facts t) (ht : l.task = t) {j : Party G} (hj : j ∈ partyList t) :
    formK l j (.packed n) = (packing t j n {}).map fun x => ([x.1], 0) := by
  subst ht; simp only [formK, sentForm, Field.senders, ← parties_eq F, hj, not_true, if_false]
theorem cut_at (hm : CutsAre l cuts.val m) (i : Usize) (hi : i.val < (partyList l.task).length) :
    Slice.index_usize cuts i ⦃ c => MsgIs l (partyList l.task)[i.val] c (m (partyList l.task)[i.val]) ⦄ := by
  have := hm.length
  step as ⟨c, e⟩
  exact e ▸ (List.forall₂_iff_get.1 hm).2 i.val _ hi
/-- The shows of all parties, row by row. -/
theorem rows_spec (h : LayoutIs y t) (ht : l.task = t) (h0 : l.attempts = 0) (k : Usize) (hl : l.n + 1 = k.val) (hn : 3 ≤ k.val ∧ k.val ≤ 11)
    (hm : CutsAre l cuts.val m) : packed.desk.Desk.read_loop0 ⟨0#usize, cuts.len⟩ k cuts (alloc.vec.Vec.new field.Fp) ⦃ r =>
      Tab IsP r.val (openedIn t k.val * t.partyList.length) (rowsOf t.partyList (openedIn t k.val) fun j g => (((m j).body t j).covered g).1) ⦄ := by
  have F := h.facts; have mx := h.max; have sl := shown_le F (mem_Icc.2 hn); have se := parties_eq F
  obtain ⟨f1, f2⟩ := packed_field F ht h0 hl ⟨by omega, hn.2⟩
  have lc : cuts.len.val = t.partyList.length := by simp [hm.length, ht, se]
  have lo : t.partyList.length ≤ 128 := by rw [Task.partyList, length_sort]; exact F.old128
  unfold packed.desk.Desk.read_loop0
  refine index_loop _ (fun p (r : alloc.vec.Vec field.Fp) => Tab IsP r.val (openedIn t k.val * p)
    (rowsOf t.partyList (openedIn t k.val) fun j g => (((m j).body t j).covered g).1)) _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
  · intro i it it' r hi e J
    rw [lc] at hi
    simp only [packed.desk.Desk.read_loop0.body, e, bind_tc_ok]
    refine spec_bind (cut_at hm i (by rwa [ht, se])) fun c hc => ?_
    simp only [ht, se] at hc
    obtain ⟨z, e1, e2, e3⟩ := find_packed hc.1 f1 f2
    rw [formK_packed F ht (good_olds.2 (List.getElem_mem hi)), packing, if_pos (by omega)] at e3
    obtain ⟨z0, rfl, fz⟩ : ∃ z0, z = [z0] ∧ FitsPiece ([(false, openedIn t k.val)], 0) z0 := by
      cases e3 with | cons a r => cases r; exact ⟨_, rfl, a⟩
    refine spec_bind (Pₘ := fun a => a.val = 2 * if k.val = 7 then 1 else 0) (by split <;> simp <;> scalar_tac) fun a ea =>
      spec_bind (hc.entry_spec (List.getElem?_eq_some_iff.1 f1).1 ea) fun s es => ?_
    simp only [entryOf, e1, Option.elim, Coordinator.entryPart, isTagged, Bool.false_eq_true, if_false, List.flatten_singleton] at es
    have ls : s.val.length = Form.size [(false, openedIn t k.val)] := by rw [← bytes_length, es, fz.length, Nat.add_zero]
    have := size_le_six [(false, openedIn t k.val)]
    have : openedIn t k.val * i.val ≤ 2 ^ 22 * 128 := Nat.mul_le_mul sl (by omega)
    refine spec_bind (side_p.into_spec s ls r (by simp at *; omega) (by rw [J.1]; omega)) fun r' ⟨w, ew, hw⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ew, Nat.mul_succ]
    refine J.append (((tab_iff (h := false)).2 hw).congr fun g hg => ?_)
    rw [rowsOf_at hi hg, es, body_shown e2 (by omega)]; rfl
  · intro it it' r e J
    simp only [packed.desk.Desk.read_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lc ▸ J⟩
theorem cover_place {w k c s : ℕ} (w0 : 0 < w) (C : ℕ) (hc : c < w * C) (hs : s < k) :
    w * k * (c / w) + c % w + w * s < w * (k * C) ∧ (w * k * (c / w) + c % w + w * s) % w = c % w ∧ (w * k * (c / w) + c % w + w * s) / w = k * (c / w) + s := by
  have e : w * k * (c / w) + c % w + w * s = w * (k * (c / w) + s) + c % w := by ring
  have a := Nat.mod_lt c w0
  have b : c / w < C := Nat.div_lt_of_lt_mul hc
  have : k * (c / w) + s + 1 ≤ k * C := by nlinarith
  rw [e, Nat.mul_add_mod, Nat.mod_mod, Nat.mul_add_div w0, Nat.div_eq_of_lt a]
  exact ⟨by nlinarith, rfl, rfl⟩
set_option maxHeartbeats 800000 in
/-- All slots of the values that round n opens. -/
theorem read_spec (h : LayoutIs y t) (ht : l.task = t) (h0 : l.attempts = 0) (k : Usize) (hl : l.n + 1 = k.val) (hn : 3 ≤ k.val ∧ k.val ≤ 11)
    (hm : CutsAre l cuts.val m) {d : packed.desk.Desk} {p : MoulinHelped.RoundLog G} (hd : Fps d.covers.val (Packed.width t * ((t.slots - 1) * coverDealings t))
      fun x => (outputs t (fun i => p.rounds[1]?.elim 0 fun y => (y.1 i).toCoordinator) x).1) (e : prepare.Early) (hg : GroupIs e.ch.group t)
    (h6 : k.val = 6 → LayoutIs.Lives t (p.rounds[2]?.elim {} (·.2.broadcast)) e.audit.live.val) :
    packed.desk.Desk.read d e y k cuts ⦃ v => Tab IsP v.val (t.slots * openedIn t k.val)
      fun x => p.read t k.val (fun j => (m j).body t j) (x / t.slots) (x % t.slots) ⦄ := by
  unfold packed.desk.Desk.read
  have F := h.facts; have mx := h.max; have sl := shown_le F (mem_Icc.2 hn); have k2 := F.k2; have k63 := F.k63; have ek := h.k
  have lo : t.partyList.length ≤ 128 := by rw [Task.partyList, length_sort]; exact F.old128
  have big : t.slots * openedIn t k.val ≤ 63 * 2 ^ 22 := Nat.mul_le_mul k63 sl
  set b : Party G → Message G := fun j => (m j).body t j
  refine spec_bind (h.shown_spec k hn.1 hn.2) fun cnt ec => spec_bind (h.start_spec k hn.1 (by omega)) fun st es =>
    spec_bind (rows_spec h ht h0 k hl hn hm) fun rows hr => spec_bind (points_numbers_spec fpLaws _) fun ns ⟨gn, en⟩ => ?_
  replace en : ns.val.map fpLaws.val = t.partyList.map fun j => (G.point j : Fp) := by
    rw [en, deref_val, show e.ch.group.old.val.map (·.val) = nats e.ch.group.old.val from rfl, hg.old, numL, List.map_map]; rfl
  have ln : ns.val.length = t.partyList.length := by simpa using congrArg List.length en
  step as ⟨i1, e1⟩
  rw [ek, ec] at e1
  refine spec_bind (zeros_fp i1) fun z hz => spec_bind (slots_spec fpLaws 0#usize y.k (by simp) (by omega)) fun sl' ⟨gs, esl⟩ =>
    spec_bind (weights_spec fpLaws ns.deref ns.len sl'.deref (by rwa [deref_val]) (by rwa [deref_val]) (by simp)) fun ws ⟨gw, ew⟩ => ?_
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (mix_tab mx (ls := t.partyList) (sort_nodup _ _) (by omega) (s := t.parties) (fun j => mem_olds.symm) (rows := rows.deref) (D := cnt) (W := y.k)
    (by rw [deref_val, ec]; exact hr) (ws := ws.deref) (w := fun r j => (weight G.point t.parties j (slotAt r)).1) (by rwa [deref_val]) ?_
    (out := z.slice) (tab_goods hz) (by rw [show z.slice.val.length = _ from hz.1, e1, ek, ec]) (by omega) (by omega)) fun v hv => ?_
  · rw [deref_val, ew, deref_val, deref_val, esl, en, List.map_map, show List.range' (0#usize : Usize).val (y.k.val - (0#usize : Usize).val) = List.range y.k.val from
      List.range_eq_range'.symm]
    refine List.map_congr_left fun r _ => List.ext_getElem (by simp [ln]) fun a h1 h2 => ?_
    simp only [Function.comp, List.getElem_map, List.getElem_range]
    exact (weight_fst_list G.point (L := t.partyList) (sort_nodup _ _) (fun j => mem_olds.symm) (by simpa using h2) _).symm
  rw [show z.slice.val.length = _ from hz.1, e1, ek] at hv
  set u : ℕ → Fp := fun x => (through G.point t.parties (fun i => (b i).covered) (slotAt (x % t.slots)) (x / t.slots)).1
  replace hv : Tab IsP v.val (t.slots * openedIn t k.val) u := hv.congr fun x _ => by
    simp only [u, through, Finset.sum_apply, Pi.smul_apply, Prod.fst_sum, smul_eq_mul, Prod.fst_mul, b]
  set f : ℕ → Fp := fun x => p.read t k.val b (x / t.slots) (x % t.slots)
  unfold packed.desk.Desk.read_loop1
  refine index_loop _ (fun q (s : packed.desk.Desk × alloc.vec.Vec field.Fp) => s.1 = d ∧ Tab IsP s.2.val (t.slots * openedIn t k.val)
    fun x => if x < t.slots * q then f x else u x) _ _ _ _ (by simp) ⟨rfl, hv.congr (by simp)⟩ ?_ ?_
  · rintro j it it' ⟨d', vs⟩ hj q ⟨ed, J⟩
    obtain rfl : d = d' := ed.symm
    rw [ec] at hj
    simp only [packed.desk.Desk.read_loop1.body, q, bind_tc_ok]
    refine spec_bind (h.cover_of_spec (r := p.rounds[2]?.elim {} (·.2.broadcast)) e.audit.live.deref k st j hn.1 hn.2 (by rwa [deref_val]) es hj) fun c ecv => ?_
    have cl := ecv ▸ cover_within F (p.rounds[2]?.elim {} (·.2.broadcast)) (mem_Icc.2 hn) hj
    have w1 := F.width_le; have ew := h.width; have cv := F.counts.2.2.2.2.2.1
    have top : Packed.width t * ((t.slots - 1) * coverDealings t) ≤ 128 * (63 * 2 ^ 21) := Nat.mul_le_mul w1.2.1 (Nat.mul_le_mul (by omega) cv)
    have c0 := (cover_place (k := t.slots - 1) (s := 0) w1.1 _ cl (by omega)).1
    have : Packed.width t * (t.slots - 1) ≤ 128 * 63 := Nat.mul_le_mul w1.2.1 (by omega)
    step as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    have a11 : i11.val = Packed.width t * (t.slots - 1) := by rw [e11, ew]; congr 1; omega
    rw [ew] at e12
    have a13 : i11.val * i12.val = Packed.width t * (t.slots - 1) * (c.val / Packed.width t) := by rw [a11, e12]
    refine spec_bind (Usize.mul_spec (x := i11) (y := i12) (by omega)) fun i13 e13 => ?_
    step as ⟨i14, e14⟩
    rw [ew] at e14
    refine spec_bind (Usize.add_spec (x := i13) (y := i14) (by omega)) fun at' eat => ?_
    have kj : t.slots * j.val + t.slots ≤ t.slots * openedIn t k.val := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    have dv {s} (hs : s < t.slots) : (t.slots * j.val + s) / t.slots = j.val ∧ (t.slots * j.val + s) % t.slots = s := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]; exact ⟨rfl, rfl⟩
    refine spec_bind (?_ : _ ⦃ (s : packed.desk.Desk × alloc.vec.Vec field.Fp) => s.1 = d ∧ Tab IsP s.2.val (t.slots * openedIn t k.val)
      fun x => if x < t.slots * j.val + t.slots then f x else u x ⦄) fun ⟨_, _⟩ a => (spec_ok _).2 ⟨_, rfl, a.1, Nat.mul_succ _ _ ▸ a.2⟩
    unfold packed.desk.Desk.read_loop1_loop0
    refine index_loop _ (fun s (vs : alloc.vec.Vec field.Fp) => 1 ≤ s ∧ Tab IsP vs.val (t.slots * openedIn t k.val)
      fun x => if x < t.slots * j.val + s then f x else u x) _ _ _ _ (by simp; omega) ⟨le_rfl, J.congr fun x _ => ?_⟩ ?_ ?_
    · by_cases a : x = t.slots * j.val
      · have := dv (s := 0) (by omega)
        subst a; simp only [Nat.add_zero] at this
        simp [f, u, RoundLog.read, this]
      · simp only [show x < t.slots * j.val + (1#usize : Usize).val ↔ x < t.slots * j.val by simp; omega]
    · rintro s it it' vs hs q ⟨s1, J⟩
      rw [ek] at hs
      obtain ⟨c1, c2, c3⟩ := cover_place (k := t.slots - 1) (s := s.val - 1) w1.1 _ cl (by omega)
      simp only [packed.desk.Desk.read_loop1_loop0.body, q, bind_tc_ok]
      refine spec_bind (Usize.mul_spec (x := y.k) (y := j) (by rw [ek]; omega)) fun i2 e2 => ?_
      rw [ek] at e2
      refine spec_bind (Usize.add_spec (x := i2) (y := s) (by omega)) fun i3 e3 => ?_
      refine spec_bind (tab_vec vs i3 J (by omega)) fun x hx => ?_
      refine spec_bind (Usize.sub_spec (x := s) (y := 1#usize) s1) fun i4 ⟨e4, _⟩ => ?_
      replace e4 : i4.val = s.val - 1 := e4
      have : y.width.val * i4.val = Packed.width t * (s.val - 1) := by rw [ew, e4]
      refine spec_bind (Usize.mul_spec (x := y.width) (y := i4) (by omega)) fun i5 e5 =>
        spec_bind (Usize.add_spec (x := at') (y := i5) (by omega)) fun i6 e6 => ?_
      refine spec_bind (fps_vec hd i6 (by omega)) fun z hz => spec_bind (fpLaws.add x z hx.1 hz.1) fun w hw => ?_
      refine spec_bind (Usize.mul_spec (x := y.k) (y := j) (by rw [ek]; omega)) fun i7 e7 => ?_
      rw [ek] at e7
      refine spec_bind (Usize.add_spec (x := i7) (y := s) (by omega)) fun i8 e8 => ?_
      refine spec_bind (put_vec vs i8 J (by omega) (g := fun x => if x < t.slots * j.val + (s.val + 1) then f x else u x) fun x _ c => by
        simp only [show x < t.slots * j.val + (s.val + 1) ↔ x < t.slots * j.val + s.val by omega]) ?_
      rintro ⟨_, back⟩ hb
      refine (spec_ok _).2 ⟨_, rfl, by omega, hb w ⟨hw.1, ?_⟩⟩
      have e6' : i6.val = Packed.width t * (t.slots - 1) * (c.val / Packed.width t) + c.val % Packed.width t + Packed.width t * (s.val - 1) := by omega
      rw [hw.2, hx.2, show fpLaws.val z = _ from hz.2, if_neg (by omega), if_pos (by omega), show i8.val = t.slots * j.val + s.val by omega,
        show i3.val = t.slots * j.val + s.val by omega, e6']
      simp only [f, u, RoundLog.read, dv hs, if_neg (show s.val ≠ 0 by omega), outputs, c2, c3, ← ecv]
      congr 2
      refine sum_congr rfl fun i _ => congrArg _ ?_
      rw [show (t.slots - 1) * (c.val / Packed.width t) + s.val - 1 = (t.slots - 1) * (c.val / Packed.width t) + (s.val - 1) by omega]
      cases p.rounds[1]? <;> rfl
    · rintro it it' vs q ⟨-, J⟩
      simp only [packed.desk.Desk.read_loop1_loop0.body, q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, ek ▸ J⟩
  · rintro it it' ⟨_, vs⟩ q ⟨-, J⟩
    simp only [packed.desk.Desk.read_loop1.body, q, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J.congr fun x hx => if_pos (ec ▸ hx)⟩
end Refine.Helped.Packed
