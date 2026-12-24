import Refine.NunatakCores.Proof.Layout.Passes.Ends
/-! # Algorithm 2 is not refused -/
noncomputable section
namespace Refine.NunatakCores.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring node step shown region IsWire IsShown sides listed RunOk FlowOk PlainRing formWires)
open Refine.SeedEngine.Batch.Build (word vec Built Extends Has word_val set_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable [Sl]

abbrev dpA : Dp := ⟨1, le_rfl⟩
abbrev dpB : Dp := ⟨217, by omega⟩
abbrev dpC : Dp := ⟨218, by omega⟩
theorem fresh_ok (W : Words64) {p : Profile} {r : Roles} {count side s M n j₀ : ℕ} {B : ℕ → ℕ} {c : circuit.Builder} (hp : Row p) (hr : IsRoles p r)
    (hside : side = 0 ∨ side = 1) (hs : s < p.slots.val) (ht : c.P.terms.n = p.n) (hc : 0 < count ∧ count ≤ 384) (hM : 10000 ≤ M)
    (h1 : count * placesIn p side s ≤ M) (h2 : count * groupsIn p side s ≤ M) (h : St ⟨p, r, j₀, B⟩ M c n) (hn : n + 7000 * M < 2 ^ 31)
    (tc : 218 ≤ Sl.cap) :
    fresh p r count side s c ⦃ x c' => St ⟨p, r, j₀, fun j => B j + count * groupsIn p side s⟩ M c' (n + 7000 * M) ∧ Ext c c' ∧ Makes c'.P p r side s count x ∧ ∀ w ∈ x.kept.val, LiveAt 218 c' w ⦄ := by
  have T' := @(countedSt ⟨p, r, j₀, fun j => B j + count * groupsIn p side s⟩ M).trans
  have := hp.lines_le; have := hp.f_le; have dg := hp.digits; have cf := (chain_facts hp).2.2
  have hb : 14 ≤ below p side ∧ below p side ≤ 20 := by unfold below; split <;> omega
  have g0 := hp.groups_le side hs
  have k0 := Nat.mul_pos hc.1 g0.1
  have k1 := Nat.mul_pos hc.1 (g0.1.trans_le g0.2)
  unfold fresh
  dsimp only
  letI := dpA
  refine bind_then (xi_ok W h hM hp hr h2 k0 s ht (by omega)) ?_; rintro xi d1 ⟨s1, e1, l1, b1⟩
  refine bind_then (dealts_ok W s1 hM hp hr h2 k0 s (by omega) (by omega) l1 (fun w hw => ?_) (by omega)) ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact ⟨(b1 i hi).1, (b1 i hi).2.1.1⟩
  rintro dealt d2 ⟨s2, e2, l2, b2⟩
  refine bind_then (P := fun set d3 => St ⟨p, r, j₀, fun j => B j + count * groupsIn p side s⟩ M d3 (n + 35 * M + 1037 * M + 25 * M) ∧ Ext d2 d3 ∧
    set.length = (if lines p = 1 then below p side + (3 + side) else 0) ∧ ∀ w ∈ set, Bits (count * groupsIn p side s) d3 w ∧
      Wired d3.P w .Bit (count * groupsIn p side s) 0 (knowers d3.P (.One (word32 (within p r s (dealers p))))) ∧
      (node d3.P w.val).op = .OfSet (word32 (within p r s (dealers p)))) ?_ ?_
  · split
    · exact times_ok _ _ _ (M + 1) 24 (25 * M) s2 (by omega) (by omega) (by omega)
        (fun _ _ _ e x => ⟨e.bits x.1, e.grows.knowers _ ▸ e.grows.wired x.2.1, (e.grows.op x.1.2.1.1).trans x.2.2⟩) fun d m e hd hm =>
        weaken (of_set_ok W hd (by omega) (by rw [within_val hp hr, (T' e1 (T' e2 e)).grows.terms, ht]; exact within_lt hp hr ..) k0 (hd.one s ‹_›))
          fun _ _ ⟨a, b⟩ => ⟨a.mono (by omega), b⟩
    · exact .ret ⟨s2.mono (by omega), .refl _, rfl, by simp⟩
  rintro set d3 ⟨s3, e3, l3, b3⟩
  rw [List.length_range]
  refine bind_then (dithers_ok W s3 hM hp hr h2 k0 (by split <;> omega) (by omega)) ?_; rintro u d4 ⟨s4, e4, b4⟩
  refine bind_then (sums_ok W s4 hM hp h2 k0 (d := below p side + (3 + side)) (by split <;> omega) (by omega)
    (by rw [List.length_append, List.length_map, l2, cf]; split <;> rfl) (fun l hl => ?_) b4 (by show 1 + 216 ≤ _; omega) (by omega)) ?_
  · rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨(b2 i hi).2.2.1, fun w hw => (T' e3 e4).bits ((b2 i hi).2.2.2 w hw)⟩
    · split at hl
      · obtain rfl := List.mem_singleton.1 hl
        exact ⟨by rw [l3, if_pos ‹_›], fun w hw => e4.bits (b3 w hw).1⟩
      · simp at hl
  rintro sums d5 ⟨s5, e5, l5, b5⟩
  refine bind_then (letI := dpB; digits_ok W s5 hM hp hs hc h1 h2 (by omega) l5 b5 (by omega)) ?_; rintro digits d6 ⟨s6, e6, l6, b6⟩
  have e36 := T' e4 (T' e5 e6)
  have fin : ∀ {kept g d7}, St ⟨p, r, j₀, fun j => B j + count * groupsIn p side s⟩ M d7 (n + 6900 * M) → Ext d6 d7 → kept.length = (if side = 0 then 3 * T p else keeps p) →
      (∀ w ∈ kept, BitsAt 218 (count * placesIn p side s) d7 w) →
      (side = 0 → ∀ i (h : i < kept.length), Wired d7.P kept[i] .Bit (count * placesIn p side s) 0 (2 ^ signer r (i / 3)) ∧
        ∃ l, (node d7.P kept[i].val).op = .Concat l ∧ ∀ y ∈ l.val, Source d7.P y.1 .Bit (count * groupsIn p side s) (own (signer r (i / 3)))) →
      (g.length = (if side = 0 then 3 else 0) ∧ ∀ u ∈ g, Disclosed d7.P u .Bit (count * placesIn p side s)) →
      (do kept.forM fun w => act (Program.output · w)
          pure ⟨word (placesIn p side s), word (groupsIn p side s), word (below p side), word (3 + side), vec xi,
            vec (dealt.map (vec ·.1)), vec set, vec kept, vec g⟩ : Build Fresh) d7
        ⦃ x c' => St ⟨p, r, j₀, fun j => B j + count * groupsIn p side s⟩ M c' (n + 7000 * M) ∧ Ext c c' ∧ Makes c'.P p r side s count x ∧ ∀ w ∈ x.kept.val, LiveAt 218 c' w ⦄ := by
    intro kept g d7 s7 e7 l7 b7 f7 g7
    refine bind_then (letI := dpC; outputs_ok W s7 hM (by rw [l7]; unfold T keeps; split <;> omega) b7 (by omega)) ?_
    rintro _ d8 ⟨s8, e8, b8⟩
    have e38 := T' e36 (T' e7 e8)
    have e28 := T' e3 e38
    obtain ⟨m1, m2⟩ := makes_of (P := d8.P) (r := r) hp hside hc.1 (by omega) (by omega) ⟨l1, fun i hi => (T' e2 e28).grows.source (b1 i hi).2⟩
      ⟨l2, fun i hi => ⟨(b2 i hi).1, fun w hw => e28.grows.input ((b2 i hi).2.1 w hw)⟩⟩
      ⟨l3, fun w hw => ⟨e38.grows.knowers _ ▸ e38.grows.wired (b3 w hw).2.1, (e38.grows.op (b3 w hw).1.2.1.1).trans (b3 w hw).2.2⟩⟩ ⟨l7, b8⟩
      (fun z i hi => let ⟨a, l, b, d⟩ := f7 z i hi; ⟨e8.grows.wired a, l, (e8.grows.op a.1.1).trans b, fun y hy => e8.grows.source (d y hy)⟩)
      ⟨g7.1, fun u hu => e8.grows.opened (g7.2 u hu)⟩
    exact pure_spec ⟨St.mono s8 (by omega), T' e1 (T' e2 e28), m1, fun w hw => e8.live (b7 w (m2 ▸ hw)).1⟩
  rcases hside with rfl | rfl
  · simp only [if_true] at l6 b4 fin ⊢
    refine bind_then (letI := dpB; g_ok W s6 hM _ h1 k1 (by show 217 < _; omega) (fun e => s6.2.opens hr e) (by omega) b6 (by omega)) ?_; rintro g d7 ⟨s7, e7, l7, b7⟩
    refine bind_then (nonce_kept_ok W s7 hM hp hs hc h1 h2 hr (b4.ext (T' e5 (T' e6 e7))) rfl (by omega)) ?_
    rintro kept d8 ⟨s8, e8, l8, b8, f8⟩
    rw [pure_bind]
    exact fin (St.mono s8 (by omega)) (T' e7 e8) l8 (fun w hw => (b8 w hw).up (by show 1 ≤ _; omega)) (fun _ => f8) ⟨l7, fun u hu => e8.grows.opened (b7 u hu)⟩
  · have hm : p.middle.val ≤ below p 1 := dg.2.2.2.2.2.2.1
    simp only [Nat.one_ne_zero, if_false] at l6 fin ⊢
    refine bind_then (letI := dpB; pairs_ok W s6 hM h1 k1 (by show 217 < _; omega) (by omega) (by omega) b6 (by omega)) ?_; rintro pairs d7 ⟨s7, e7, l7, b7⟩
    rw [pure_bind]
    refine fin (St.mono s7 (by omega)) e7 (by simp [keeps, l6, l7]; omega) (fun w hw => ?_) (by simp) (by simp)
    simp only [List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    exacts [(e7.bits (b6 w (List.mem_of_mem_drop hw))).up (by show 217 ≤ _; omega), (e7.bits (b6 w (List.mem_of_mem_take hw))).up (by show 217 ≤ _; omega),
      b7 w hw]

end Refine.NunatakCores.Proof.Pass
