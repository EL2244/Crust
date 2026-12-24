import Refine.NunatakCores.Proof.Layout.Fresh.Ends
/-! # Algorithm 2 returns, and makes these wires -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build

/-- The fields of the result, from the lists. -/
theorem makes_of {P : Plan} {p : Profile} {r : Roles} {side s count : ℕ} {xi set kept : List Wire} {dealt : List (List Wire × List Wire)}
    {g : List Public} (hp : Row p) (hside : side = 0 ∨ side = 1) (hc : 0 < count) (h1 : count * placesIn p side s < 2 ^ 31)
    (h2 : count * groupsIn p side s < 2 ^ 31)
    (a : xi.length = (chain p).D ∧ ∀ i (h : i < xi.length), Source P xi[i] .Residue (count * groupsIn p side s) (family p r s i))
    (b : dealt.length = dealers p ∧ ∀ i (h : i < dealt.length), dealt[i].1.length = 22 + (3 + side) ∧
      ∀ w ∈ dealt[i].1, Input P w (dealer p r s i) (count * groupsIn p side s))
    (d : set.length = (if lines p = 1 then below p side + (3 + side) else 0) ∧ ∀ w ∈ set,
      Wired P w .Bit (count * groupsIn p side s) 0 (knowers P (.One (word32 (within p r s (dealers p))))) ∧
        (node P w.val).op = .OfSet (word32 (within p r s (dealers p))))
    (e : kept.length = (if side = 0 then 3 * T p else keeps p) ∧ ∀ w ∈ kept, Output P w (count * placesIn p side s))
    (f : side = 0 → ∀ i (h : i < kept.length), Wired P kept[i] .Bit (count * placesIn p side s) 0 (2 ^ signer r (i / 3)) ∧
      ∃ l, (node P kept[i].val).op = .Concat l ∧ ∀ y ∈ l.val, Source P y.1 .Bit (count * groupsIn p side s) (own (signer r (i / 3))))
    (o : g.length = (if side = 0 then 3 else 0) ∧ ∀ u ∈ g, Disclosed P u .Bit (count * placesIn p side s)) :
    let x : Fresh := ⟨word (placesIn p side s), word (groupsIn p side s), word (below p side), word (3 + side), vec xi,
      vec (dealt.map (vec ·.1)), vec set, vec kept, vec g⟩
    Makes P p r side s count x ∧ x.kept.val = kept := by
  have := hp.lines_le; have := hp.f_le; have := hp.digits; have := (chain_facts hp).2.2
  have := Nat.le_mul_of_pos_left (placesIn p side s) hc; have := Nat.le_mul_of_pos_left (groupsIn p side s) hc
  have hb : below p side ≤ 20 := by unfold below; split <;> omega
  have v1 : (vec xi).val = xi := vec_val (by omega)
  have v2 : (Batch.Build.vec (dealt.map fun x => Batch.Build.vec x.1)).val = dealt.map fun x => Batch.Build.vec x.1 := vec_val (by simp; omega)
  have v3 : (vec set).val = set := vec_val (by rw [d.1]; split <;> omega)
  have v4 : (vec kept).val = kept := vec_val (by rw [e.1]; unfold T keeps; split <;> omega)
  have v5 : (vec g).val = g := vec_val (by rw [o.1]; split <;> omega)
  refine ⟨⟨⟨word_val (by omega), word_val (by omega), word_val (by omega), word_val (by omega)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, v4⟩
  · simp only [v1]; exact a
  · simp only [v2, List.length_map, List.getElem_map]
    refine ⟨b.1, fun i hi => ?_⟩
    rw [vec_val (by rw [(b.2 i hi).1]; omega)]
    exact ⟨(b.2 i hi).1.trans (by omega), (b.2 i hi).2⟩
  · simp only [v3]; exact d
  · simp only [v4]; exact e
  · simp only [v4]; exact f
  · simp only [v5]; exact o

theorem fresh_ok (W : Words64) {p : Profile} {r : Roles} {count side s M n : ℕ} {c : circuit.Builder} (hp : Row p) (hr : IsRoles p r)
    (hside : side = 0 ∨ side = 1) (hs : s < p.slots.val) (ht : c.P.terms.n = p.n) (hc : 0 < count ∧ count ≤ 384) (hM : 10000 ≤ M)
    (h1 : count * placesIn p side s ≤ M) (h2 : count * groupsIn p side s ≤ M) (h : St M c n) (hn : n + 7000 * M < 2 ^ 31) :
    fresh p r count side s c ⦃ x c' => St M c' (n + 7000 * M) ∧ Ext c c' ∧ Makes c'.P p r side s count x ∧ ∀ w ∈ x.kept.val, Live c' w ⦄ := by
  have T' := @(countedSt M).trans
  have := hp.lines_le; have := hp.f_le; have dg := hp.digits; have cf := (chain_facts hp).2.2
  have hb : 14 ≤ below p side ∧ below p side ≤ 20 := by unfold below; split <;> omega
  unfold fresh
  dsimp only
  refine bind_then (xi_ok W h hM hp hr h2 s ht (by omega)) ?_; rintro xi d1 ⟨s1, e1, l1, b1⟩
  refine bind_then (dealts_ok W s1 hM hp hr h2 s (by omega) (by omega) l1 (fun w hw => ?_) (by omega)) ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact ⟨(b1 i hi).1, (b1 i hi).2.1.1⟩
  rintro dealt d2 ⟨s2, e2, l2, b2⟩
  refine bind_then (times_ok _ _ (fun w d => Bits (count * groupsIn p side s) d w ∧
      Wired d.P w .Bit (count * groupsIn p side s) 0 (knowers d.P (.One (word32 (within p r s (dealers p))))) ∧
      (node d.P w.val).op = .OfSet (word32 (within p r s (dealers p)))) (M + 1) 24 (25 * M) s2 (by split <;> omega) (by omega) (by omega)
    (fun _ _ _ e x => ⟨e.bits x.1, e.grows.knowers _ ▸ e.grows.wired x.2.1, (e.grows.op x.1.2.1.1).trans x.2.2⟩) fun d m e hd hm =>
      weaken (of_set_ok W hd (by omega) (by rw [within_val hp hr, (T' e1 (T' e2 e)).grows.terms, ht]; exact within_lt hp hr ..))
        fun _ _ ⟨a, b⟩ => ⟨(countedSt M).mono a (by omega), b⟩) ?_
  rintro set d3 ⟨s3, e3, l3, b3⟩
  rw [List.length_range]
  refine bind_then (dithers_ok W s3 hM hp hr h2 (by split <;> omega) (by omega)) ?_; rintro u d4 ⟨s4, e4, b4⟩
  refine bind_then (sums_ok W s4 hM hp h2 (d := below p side + (3 + side)) (by split <;> omega) (by omega)
    (by rw [List.length_append, List.length_map, l2, cf]; split <;> rfl) (fun l hl => ?_) b4 (by omega)) ?_
  · rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨(b2 i hi).2.2.1, fun w hw => (T' e3 e4).bits ((b2 i hi).2.2.2 w hw)⟩
    · split at hl
      · obtain rfl := List.mem_singleton.1 hl
        exact ⟨by rw [l3, if_pos ‹_›], fun w hw => e4.bits (b3 w hw).1⟩
      · simp at hl
  rintro sums d5 ⟨s5, e5, l5, b5⟩
  refine bind_then (digits_ok W s5 hM hp hs hc h1 h2 (by omega) l5 b5 (by omega)) ?_; rintro digits d6 ⟨s6, e6, l6, b6⟩
  have e36 := T' e4 (T' e5 e6)
  have fin : ∀ {kept g d7}, St M d7 (n + 6900 * M) → Ext d6 d7 → kept.length = (if side = 0 then 3 * T p else keeps p) →
      (∀ w ∈ kept, Bits (count * placesIn p side s) d7 w) →
      (side = 0 → ∀ i (h : i < kept.length), Wired d7.P kept[i] .Bit (count * placesIn p side s) 0 (2 ^ signer r (i / 3)) ∧
        ∃ l, (node d7.P kept[i].val).op = .Concat l ∧ ∀ y ∈ l.val, Source d7.P y.1 .Bit (count * groupsIn p side s) (own (signer r (i / 3)))) →
      (g.length = (if side = 0 then 3 else 0) ∧ ∀ u ∈ g, Disclosed d7.P u .Bit (count * placesIn p side s)) →
      (do kept.forM fun w => act (Program.output · w)
          pure ⟨word (placesIn p side s), word (groupsIn p side s), word (below p side), word (3 + side), vec xi,
            vec (dealt.map (vec ·.1)), vec set, vec kept, vec g⟩ : Build Fresh) d7
        ⦃ x c' => St M c' (n + 7000 * M) ∧ Ext c c' ∧ Makes c'.P p r side s count x ∧ ∀ w ∈ x.kept.val, Live c' w ⦄ := by
    intro kept g d7 s7 e7 l7 b7 f7 g7
    refine bind_then (outputs_ok W s7 hM (by rw [l7]; unfold T keeps; split <;> omega) b7 (by omega)) ?_
    rintro _ d8 ⟨s8, e8, b8⟩
    have e38 := T' e36 (T' e7 e8)
    have e28 := T' e3 e38
    obtain ⟨m1, m2⟩ := makes_of (P := d8.P) (r := r) hp hside hc.1 (by omega) (by omega) ⟨l1, fun i hi => (T' e2 e28).grows.source (b1 i hi).2⟩
      ⟨l2, fun i hi => ⟨(b2 i hi).1, fun w hw => e28.grows.input ((b2 i hi).2.1 w hw)⟩⟩
      ⟨l3, fun w hw => ⟨e38.grows.knowers _ ▸ e38.grows.wired (b3 w hw).2.1, (e38.grows.op (b3 w hw).1.2.1.1).trans (b3 w hw).2.2⟩⟩ ⟨l7, b8⟩
      (fun z i hi => let ⟨a, l, b, d⟩ := f7 z i hi; ⟨e8.grows.wired a, l, (e8.grows.op a.1.1).trans b, fun y hy => e8.grows.source (d y hy)⟩)
      ⟨g7.1, fun u hu => e8.grows.opened (g7.2 u hu)⟩
    exact pure_spec ⟨(countedSt M).mono s8 (by omega), T' e1 (T' e2 e28), m1, fun w hw => e8.live (b7 w (m2 ▸ hw)).1⟩
  rcases hside with rfl | rfl
  · simp only [if_true] at l6 b4 fin ⊢
    refine bind_then (g_ok W s6 hM _ h1 (by omega) b6 (by omega)) ?_; rintro g d7 ⟨s7, e7, l7, b7⟩
    refine bind_then (nonce_kept_ok W s7 hM hp hs hc h1 h2 hr (b4.ext (T' e5 (T' e6 e7))) (by omega)) ?_
    rintro kept d8 ⟨s8, e8, l8, b8, f8⟩
    rw [pure_bind]
    exact fin ((countedSt M).mono s8 (by omega)) (T' e7 e8) l8 b8 (fun _ => f8) ⟨l7, fun u hu => e8.grows.opened (b7 u hu)⟩
  · have hm : p.middle.val ≤ below p 1 := dg.2.2.2.2.2.2.1
    simp only [Nat.one_ne_zero, if_false] at l6 fin ⊢
    refine bind_then (pairs_ok W s6 hM h1 (by omega) (by omega) b6 (by omega)) ?_; rintro pairs d7 ⟨s7, e7, l7, b7⟩
    rw [pure_bind]
    refine fin ((countedSt M).mono s7 (by omega)) e7 (by simp [keeps, l6, l7]; omega) (fun w hw => ?_) (by simp) (by simp)
    simp only [List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    exacts [e7.bits (b6 w (List.mem_of_mem_drop hw)), e7.bits (b6 w (List.mem_of_mem_take hw)), b7 w hw]

end Refine.NunatakCores.Proof
