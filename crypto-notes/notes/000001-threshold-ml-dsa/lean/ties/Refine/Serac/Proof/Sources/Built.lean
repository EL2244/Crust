import Refine.Serac.Proof.Sources.Values
import Refine.SeedEngine.Statement.Program
import Rust.Std.SpecLoop
/-! # The program of a release -/
noncomputable section
namespace Refine.Serac.Proof.Sources
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Build
open Refine.SeedEngine.Proof serac
open seed_engine.program hiding Ring Unit
open Rust (nats index_loop)
variable {t : keys.Terms} {p : Parties} {c : Program} {L : List Entry}

theorem inAll_eq (W : Words64) (hC : Calls) (c : Program) (k : Usize) (h : May c (.sourceInAll k)) :
    Program.source_in_all_slots c k = ok (sourceInAll k c) := by
  have := (hC W).2 c
  casesm* _ ∧ _
  solve_by_elim
theorem source_step (W : Words64) (hC : Calls) {m : ℕ} (h : Laid t p c L) (hb : Built c m) (hm : m < 2 ^ 30) (hl : L.length < 2 ^ 20)
    (family : Family) {ring : Ring} (hr : ring = .K ∨ ring = .F ∨ ring = .P) (count : Usize) (hc : 0 < count.val ∧ count.val ≤ 64)
    (ha : Admits c family) (fresh : ∀ e ∈ L, e.apart = true ∨ e.family ≠ family ∨ unitOf e.ring ≠ unitOf ring) {s : Usize}
    (hs : slotOf c ring = s) : Program.source c family ring count ⦃ w c' => w = word L.length ∧ c'.slot = c.slot ∧
      Laid t p c' (L ++ [⟨family, ring, count, s, none, false⟩]) ∧ Built c' (m + 1000) ⦄ := by
  have ok' : (Call.source family ring count).Ok c := by rcases hr with rfl | rfl | rfl <;> simp [Call.Ok, Build.RingOk, PlainRing, WideRing]
  have cost : (Call.source family ring count).cost c ≤ 1000 := by rcases hr with rfl | rfl | rfl <;> simp only [Call.cost, room] <;> omega
  rw [((hC W).2 c).2.2.1 family ring count ⟨m, hb, ok', by omega⟩, spec_ok]
  obtain ⟨h1, h2, h3⟩ := h.source hl family hr count hc.1 ha fresh
  exact ⟨h1, h2, hs ▸ h3, .call (.source family ring count) hb ok' (by omega) (by omega)⟩

/-- All sources of a release, for count keepers. -/
def entries (κ : ℕ) (keepers : List Usize) (count wide slot : Usize) : List Entry := tops count κ ++ keepers.flatMap keyed ++
  [⟨.All, .F, count, 0#usize, none, false⟩, ⟨.All, .P, wide, 0#usize, none, false⟩, ⟨.All, .K, count, slot, none, false⟩]
theorem keyed_length (l : List Usize) : (l.flatMap keyed).length = 3 * l.length := by simp [List.length_flatMap, keyed, mul_comm]
theorem mem_front {n κ} {l : List Usize} {e} (h : e ∈ tops n κ ++ l.flatMap keyed) : e.apart = true ∨ ∃ v ∈ l, e.family = .Known v 0#u32 := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 h; exact .inl rfl
  · obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
    refine .inr ⟨v, hv, ?_⟩
    simp only [keyed, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
theorem copies_first {n κ R} (e : L = tops n κ ++ R) (h : ∀ x ∈ R, x.copy = none) (i) (hi : i < L.length) : ∀ j ∈ L[i].copy, j.val = 0 ∧ 0 < i := by
  subst e
  intro j hj
  rw [List.getElem_append] at hj
  split at hj
  · simp only [tops, List.getElem_map, List.getElem_range] at hj
    split at hj
    · cases hj; exact ⟨word_val (by norm_num), ‹_›⟩
    · cases hj
  · rw [h _ (List.getElem_mem _)] at hj; cases hj
def triple (a : ℕ) : Std.Array Wire 3#usize := Array.make 3#usize [word a, word (a + 1), word (a + 2)]

theorem keys_loop (W : Words64) (hC : Calls) (keepers : Slice Usize) (n : Usize) {κ : ℕ} (hκ : κ ≤ 32) (h : Laid t p c (tops n κ))
    (hb : Built c 2000) (hs : c.slot = 0#usize) (hl : keepers.val.length ≤ 32) (hn : keepers.val.Nodup)
    (ha : ∀ v ∈ keepers.val, v.val < 32 ∧ p.preparers.val.testBit v.val) :
    release.sources_loop ⟨0#usize, keepers.len⟩ keepers (alloc.vec.Vec.new _) c ⦃ keys c' =>
      keys.val = (List.range keepers.val.length).map (fun i => triple (κ + 3 * i)) ∧ c'.slot = 0#usize ∧
      Laid t p c' (tops n κ ++ keepers.val.flatMap keyed) ∧ Built c' (2000 + 3000 * keepers.val.length) ⦄ := by
  unfold release.sources_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec (Std.Array Wire 3#usize) × Program) => s.1.val = (List.range k).map (fun i => triple (κ + 3 * i)) ∧
    s.2.slot = 0#usize ∧ Laid t p s.2 (tops n κ ++ (keepers.val.take k).flatMap keyed) ∧ Built s.2 (2000 + 3000 * k)) _ _ _ _ (by simp)
    ⟨rfl, hs, by simpa using h, hb⟩ ?_ ?_
  · rintro i it it' ⟨keys, c⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < keepers.val.length := by simpa using hi
    dsimp only at h1 h2 h3 h4
    simp only [release.sources_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec keepers i hi) fun v ev => ?_
    have len : (tops n κ ++ (keepers.val.take i.val).flatMap keyed).length = κ + 3 * i.val := by
      rw [List.length_append, keyed_length]; simp [tops]; omega
    have adm {d : Program} {M} (hd : Laid t p d M) : Admits d (.Known v 0#u32) := by
      obtain ⟨a, b⟩ := ha v (ev ▸ List.getElem_mem hi)
      exact ⟨a, by rwa [hd.fixed.2.2], by simp [Within], by simp [card, SeedEngine.members], by simp⟩
    have old (u) : ∀ e ∈ tops n κ ++ (keepers.val.take i.val).flatMap keyed, e.apart = true ∨ e.family ≠ .Known v 0#u32 ∨ unitOf e.ring ≠ u :=
      fun e he => (mem_front he).imp_right fun ⟨v', hv', ef⟩ => .inl fun q => by
        obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hv'
        rw [List.getElem_take, (Family.Known.inj (ef.symm.trans q)).1, ev, hn.getElem_inj_iff] at ej
        simp at hj; omega
    refine spec_bind (source_step W hC h3 h4 (by omega) (by omega) _ (.inl rfl) 2#usize (by simp) (adm h3) (old _) (s := 0#usize)
      (by simp [slotOf, h2])) fun ⟨w0, c1⟩ ⟨a0, a1, a2, a3⟩ => ?_
    refine spec_bind (source_step W hC a2 a3 (by omega) (by simp only [List.length_append, len]; simp; omega) _ (.inr (.inl rfl)) 1#usize
      (by simp) (adm a2) (List.forall_mem_append.2 ⟨old _, by simp [unitOf]⟩) (s := 0#usize) (by simp [slotOf])) fun ⟨w1, c2⟩ ⟨b0, b1, b2, b3⟩ => ?_
    refine spec_bind (source_step W hC b2 b3 (by omega) (by simp only [List.length_append, len]; simp; omega) _ (.inr (.inr rfl)) 6#usize
      (by simp) (adm b2) (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨old _, by simp [unitOf]⟩, by simp [unitOf]⟩) (s := 0#usize)
      (by simp [slotOf])) fun ⟨w2, c3⟩ ⟨d0, d1, d2, d3⟩ => ?_
    refine spec_bind (alloc.vec.Vec.push_spec keys _ (by rw [h1]; simp; scalar_tac)) fun keys' ek => (spec_ok _).2
      ⟨_, rfl, ?_, ?_, ?_, by rw [show 2000 + 3000 * (i.val + 1) = 2000 + 3000 * i.val + 1000 + 1000 + 1000 by omega]; exact d3⟩
    · simp only [List.length_append, len, List.length_singleton] at a0 b0 d0
      rw [ek, h1, List.range_succ, List.map_append, a0, b0, d0]; rfl
    · exact d1.trans (b1.trans (a1.trans h2))
    · rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, ← ev, ← List.append_assoc]
      simpa [keyed] using d2
  · rintro it it' ⟨keys, c⟩ e h
    simp only [release.sources_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem sources_spec (W : Words64) (hC : Calls) (hA : Apart) (t : keys.Terms) (keepers : Slice Usize) (slot : Usize) (ht : Valid t)
    (h3 : t.slots.val = 1 ∨ 3 * t.f.val < t.n.val) (hl : keepers.val.length = t.f.val + 1) (hf : t.f.val ≤ 8) (hn : keepers.val.Nodup) (ha : ∀ v ∈ keepers.val, v.val < t.n.val)
    (hs : slot.val < t.slots.val) : release.sources t keepers slot ⦃ r => ∃ w wide, r = .Ok w ∧ wide.val = 6 * keepers.val.length ∧
      let κ := t.slots.val
      let n := keepers.val.length
      let L := entries κ keepers.val keepers.len wide slot
      Sourced w.plan ∧ DrawOk w.plan ∧ w.plan.covered = false ∧ w.plan.terms = t ∧ w.plan.publics.val = [] ∧ w.plan.steps.val = [] ∧ (∀ k, GuardedAs w.plan k) ∧ w.plan.nodes.val.length = L.length ∧
      (∀ A e B, L = A ++ e :: B → Fills w.plan A.length e (startOf A e)) ∧ w.top.val = (List.range κ).map word ∧
      w.keys.val = (List.range n).map (fun i => triple (κ + 3 * i)) ∧ w.blinds = triple (κ + 3 * n) ⦄ := by
  obtain ⟨v1, v2, v3, -, v5, v6, v7⟩ := id ht
  have big : 2 ^ t.n.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have pos := Nat.two_pow_pos t.n.val
  unfold release.sources
  step as ⟨x, hx⟩
  have ex : x.val = 2 ^ t.n.val := by rw [hx, Nat.one_shiftLeft, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt big
  step as ⟨all, ea⟩
  have ea : all.val = 2 ^ t.n.val - 1 := by omega
  have card' : card all = t.n.val := by
    rw [card, ea]
    exact (congrArg Finset.card (by ext j; simp [SeedEngine.members]; omega)).trans (Finset.card_range _)
  generalize hp : (⟨all, 0#u32, all, all, decide (t.slots = 1#usize)⟩ : Parties) = p
  have l0 : Laid t p (new t p) [] := by
    refine ⟨⟨?_, rfl, rfl⟩, ⟨vec_val (by simp), vec_val (by simp), vec_val (by simp), vec_val (by simp), vec_val (by simp), vec_val (by simp), rfl, rfl⟩,
      vec_val (by simp), by
      rw [show (new t p).plan.nodes.val = [] from vec_val (by simp)]; rfl⟩
    subst hp
    simp only [new, Within, card', Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, UScalar.eq_equiv (x := t.slots)]
    simp [ea]
    omega
  have b0 : Built (new t p) 0 := .new t p 0 ht (by subst hp; by_cases o : t.slots = 1#usize <;> simp [o]) (by norm_num)
  have cost : (Call.sourceInAll keepers.len).cost (new t p) ≤ 2000 := by simp only [Call.cost]; simp; omega
  rw [(hC W).1 t p ht, bind_tc_ok, inAll_eq W hC _ keepers.len ⟨0, b0, trivial, by omega⟩, bind_tc_ok]
  obtain ⟨a1, a2, a3⟩ := l0.inAll (by omega) keepers.len (by simp; omega)
  have b1 : Built (sourceInAll keepers.len (new t p)).2 2000 := .call (.sourceInAll keepers.len) b0 trivial (by omega) (by norm_num)
  generalize sourceInAll keepers.len (new t p) = a at a1 a2 a3 b1 ⊢
  obtain ⟨top, c1⟩ := a
  refine spec_bind (keys_loop W hC keepers keepers.len (by omega) a3 b1 a2 (by omega) hn fun v hv => ?_) fun ⟨keys, c2⟩ ⟨k1, k2, k3, k4⟩ => ?_
  · have := ha v hv
    exact ⟨by omega, by rw [← hp, ea]; simpa using this⟩
  have len : (tops keepers.len t.slots.val ++ keepers.val.flatMap keyed).length = t.slots.val + 3 * keepers.val.length := by
    rw [List.length_append, keyed_length]; simp [tops]
  have old (u) : ∀ e ∈ tops keepers.len t.slots.val ++ keepers.val.flatMap keyed, e.apart = true ∨ e.family ≠ .All ∨ unitOf e.ring ≠ u :=
    fun e he => (mem_front he).imp_right fun ⟨_, _, ef⟩ => .inl (by simp [ef])
  refine spec_bind (source_step W hC k3 k4 (by omega) (by omega) .All (.inr (.inl rfl)) keepers.len (by simp; omega) trivial (old _)
    (s := 0#usize) (by simp [slotOf])) fun ⟨w0, c3⟩ ⟨d0, _, d2, d3⟩ => ?_
  step as ⟨wide, ew⟩
  refine spec_bind (source_step W hC d2 d3 (by omega) (by simp only [List.length_append, len]; simp; omega) .All (.inr (.inr rfl)) wide
    (by simp at ew; omega) trivial (List.forall_mem_append.2 ⟨old _, by simp [unitOf]⟩) (s := 0#usize) (by simp [slotOf]))
    fun ⟨w1, c4⟩ ⟨g0, _, g2, g3⟩ => ?_
  have ok' : (Call.turnTo slot).Ok c4 := by rwa [Call.Ok, g2.fixed.2.1]
  have g4 : Built (turnTo slot c4) (2000 + 3000 * keepers.val.length + 3000) := .call (.turnTo slot) g3 ok' (by simp [Call.cost]) (by omega)
  simp only [uncurry_apply_pair]
  rw [((hC W).2 c4).1 slot ⟨_, g3, ok', by simp only [Call.cost]; omega⟩, bind_tc_ok]
  refine spec_bind (source_step W hC (c := turnTo slot c4) ⟨g2.fixed, g2.empty, g2.regions, g2.nodes⟩ g4 (by omega)
    (by simp only [List.length_append, len]; simp; omega) .All (.inl rfl) keepers.len (by simp; omega) trivial
    (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨old _, by simp [unitOf]⟩, by simp [unitOf]⟩) (s := slot) (by simp [slotOf, turnTo]))
    fun ⟨w2, c5⟩ ⟨m0, _, m2, m3⟩ => ?_
  have m2 : Laid t p c5 (entries t.slots.val keepers.val keepers.len wide slot) := by simpa [entries] using m2
  have all' : (entries t.slots.val keepers.val keepers.len wide slot).length = t.slots.val + 3 * keepers.val.length + 3 := by
    rw [entries, List.length_append, len]; rfl
  obtain ⟨P, hP, p1, p2, p3, pg, p4, p5⟩ := m2.outside (by omega) (copies_first (List.append_assoc ..) (List.forall_mem_append.2
    ⟨List.forall_mem_flatMap.2 (by simp [keyed]), by simp⟩))
  obtain ⟨e1, e2⟩ := hA W c5 _ m3
  simp only [uncurry_apply_pair, e1, Option.mem_def.1 hP, Option.elim_some, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  refine (spec_ok _).2 ⟨_, wide, rfl, by simpa using ew, (e2 P hP).1, (e2 P hP).2.1, (e2 P hP).2.2.1, p1, p2, p3, pg, p4, fun A e B q => ⟨?_, p5 A e B q⟩, a1, k1, ?_⟩
  · have := congrArg List.length q
    simp only [all', List.length_append] at this; omega
  · simp only [List.length_append, len, List.length_singleton] at d0 g0 m0
    rw [d0, g0, m0]; rfl

end Refine.Serac.Proof.Sources
