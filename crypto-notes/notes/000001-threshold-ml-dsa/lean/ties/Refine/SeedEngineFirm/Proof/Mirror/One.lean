import Refine.SeedEngineFirm.Proof.Mirror.Needs
import Refine.SeedEngineFirm.Proof.Mirror.New
import Refine.SeedEngine.Proof.Terms
/-! # A mirror forms one wire -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.mirror (Mirror)
namespace Mirror
variable {M : Mirror} {g : Glass}

/-- The mirror after a call that gives o, or that fails and changes nothing. -/
def Gives (M : Mirror) (g : Glass) (o : Option Glass) (b : Bool) (M' : Mirror) : Prop :=
  b = o.isSome ∧ IsMirror M' (o.getD g) ∧ M'.provers = M.provers ∧ M'.words = M.words
theorem served (hP : Mirrored g.plan) {w} (hw : w < g.plan.nodes.val.length) : Served (node g.plan w).ring :=
  hP.served.1 _ (node_eq hw ▸ List.getElem_mem hw)
theorem unmask_spec (W : Words64) (hP : Mirrored g.plan) (h : IsMirror M g) (i p a : Usize) (j : ℕ) (e : keptAs g.plan i.val = some (p.val, a.val)) :
    firm.mirror.Mirror.unmask M i p a ⦃ b M' => Gives M g (g.formOne j i.val) b M' ⦄ := by
  obtain ⟨hp, hi, ha, -, u, eu, hu⟩ := kept_place hP.framed e
  have narrow := (hP.kept _ _ e).2.2
  have hv := point_of h ha.1
  have nk := hP.framed.nodes _ hi
  have li : i.val < M.store.points.val.length := points_len h ▸ hi
  have same := copy_same (not_six hv (served hP ha.1))
  rw [ha.2.1, ha.2.2] at hv
  obtain ⟨s, es, rfl⟩ := spec_imp_exists (step_at p hp)
  have es : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Step) M.plan.steps p = ok (step g.plan p.val) := by
    rw [plan_eq h, bent_steps, alloc.vec.Vec.index_slice_index]; exact es
  simp only [firm.mirror.Mirror.unmask, point_read h ha.1, same, es, eu, node_read h hi, bent_ring, bind_tc_ok, Glass.formOne, e,
    Check.shownAt, Option.elim_some]
  by_cases c : g.shadow = true
  swap
  · rw [if_neg (h.plan.2 ▸ c), if_neg c]
    exact write_in _ i li fun back hb => (spec_ok _).2 ⟨rfl, set_point h hv (hb _) (width hv narrow), rfl, rfl⟩
  · obtain ⟨l, el⟩ := bent_shownLow (b := g.shadow) hP hu.1
    obtain ⟨d, ed, hd⟩ := spec_imp_exists (public_is (stands h) u l (el ▸ hu.2.2.2))
    rw [el, hu.2.1, hu.2.2.1, bent_deg] at hd
    rw [if_pos (h.plan.2 ▸ c), if_pos c]
    simp only [ed, bind_tc_ok]
    refine spec_bind (Terms.there_spec hd) fun b hb => ?_
    cases b
    · rw [if_neg (by simp), if_neg (by simp [← hb])]
      exact (spec_ok _).2 ⟨rfl, h, rfl, rfl⟩
    · rw [if_pos rfl, if_pos (hb.1 rfl)]
      refine spec_bind ((lists_holds W _ _ _ _ _ _ _ nk.1 nk.2.2.1 hd (hb.1 rfl)).2 hP.framed.degree hv _ (fun n c => absurd c (narrow n))
        fun _ => rfl) fun r hr => ?_
      exact write_in _ i li fun back hb => (spec_ok _).2 ⟨rfl, set_point h hr (hb _) (width hr narrow), rfl, rfl⟩
/-- The bits in which points of a drawn wire modulo 2^n are held. -/
theorem held_bounds (hP : Mirrored g.plan) {w n} (hw : w < g.plan.nodes.val.length) (hd : IsDrawn g.plan w) (e : (node g.plan w).ring = .Z n) :
    1 ≤ n.val ∧ n.val ≤ heldBits g.plan w ∧ heldBits g.plan w ≤ 41 := by
  have b := RingOk.bits (.inl (e ▸ (hP.framed.nodes w hw).1))
  have := hP.draws.1.bits.1
  have no : ¬ FromSmall g.plan w := fun ⟨r, a, c, u⟩ => by simpa [Probed, u] using hP.draws.2 w r a hw c
  simp only [heldBits, e, no, if_false, held]
  split <;> omega
theorem zeroAt_spec (W : Words64) (hP : Mirrored g.plan) {w} (hw : w < g.plan.nodes.val.length) (m : Usize) (hm : m.val = deg g.plan)
    (hd : IsDrawn g.plan w ∨ (node g.plan w).ring = .Bit) : firm.mirror.zeros (node g.plan w).ring (node g.plan w).count m ⦃ d =>
      IsVec (deg g.plan) (deg g.plan) (node g.plan w).ring (node g.plan w).count.val d (zeroAt g.plan w) ∧
      ∀ k l, zeroAt g.plan w = .two k l → k = heldBits g.plan w ⦄ := by
  have ok := hP.framed.nodes _ hw
  have := hP.framed.deg_bounds
  have := ok.2.2.1
  rw [cap_eq] at this
  refine spec_mono (zeros_spec W _ _ m (deg g.plan) (by omega) ok.1 (served hP hw) (by omega)) fun d ⟨h1, h2⟩ => ?_
  rw [hm] at h1 h2
  by_cases c : ∃ n, (node g.plan w).ring = .Z n
  · obtain ⟨n, e⟩ := c
    obtain ⟨l, rfl, hl⟩ := h2 n e
    obtain ⟨k1, k2, k3⟩ := held_bounds hP hw (hd.resolve_right (by simp [e])) e
    simp only [zeroAt, e]
    exact ⟨zero_wide hl k1 k2 k3 (by omega), fun _ _ c => by cases c; rfl⟩
  · have : zeroAt g.plan w = .zero (node g.plan w).ring (node g.plan w).count.val := by
      unfold zeroAt; split
      · exact absurd ⟨_, ‹_›⟩ c
      · rfl
    rw [this]
    exact ⟨h1, width h1 (not_exists.1 c)⟩
theorem kind_spec (h : IsMirror M g) (i : Usize) (hi : i.val < g.plan.nodes.val.length) : firm.mirror.Mirror.kind M i ⦃ a b c =>
    (a = true ↔ IsDrawn g.plan i.val) ∧ (b = true ↔ IsDrawn g.plan i.val ∨ ∃ U, (node g.bent i.val).op = .OfSet U) ∧
      (c = true ↔ ¬ IsDrawn g.plan i.val ∧ ¬ Local (node g.bent i.val).op) ⦄ := by
  simp only [firm.mirror.Mirror.kind, node_read h hi, bind_tc_ok, IsDrawn, ← bent_drawn (P := g.plan) (b := g.shadow), Glass.bent]
  cases (node (bent g.plan g.shadow) i.val).op <;> simp [Local]
theorem one_spec (W : Words64) (hP : Mirrored g.plan) (h : IsMirror M g) (i : Usize) (me : Option Usize) (hi : i.val < g.plan.nodes.val.length)
    (hme : me.isNone = g.shadow) (hj : ∀ j ∈ me, j.val < g.plan.terms.n.val) :
    firm.mirror.Mirror.one M i me ⦃ b M' => Gives M g (g.formOne (me.elim 0 (·.val)) i.val) b M' ⦄ := by
  unfold firm.mirror.Mirror.one
  obtain ⟨e, he, small⟩ := small_read hP h
  obtain ⟨o, eo, ho⟩ := shown_read h hi
  simp only [he, eo, node_read h hi, bent_ring, bent_count, bind_tc_ok]
  step with kind_spec h i hi as ⟨a, b, c, ka, kb, kc⟩
  rcases o with _ | ⟨p, u⟩
  swap
  · exact unmask_spec W hP h i p u _ ho.symm
  have form (j : Usize) (hj : j.val < g.plan.terms.n.val) (nd : ¬ IsDrawn g.plan i.val) (nc : ¬ c = true)
      (ns : ¬ (g.shadow = true ∧ b = true)) : (do let (b, s) ← terms.form M.plan M.store i e j; ok (b, { M with store := s })) ⦃ b M' =>
        Gives M g (g.formOne j.val i.val) b M' ⦄ := by
    have lo : Local (node g.bent i.val).op := by simpa [kc, nd] using nc
    rw [plan_eq h]
    refine spec_bind (Terms.form_spec W (stands h) i j (bent_near hP hi fun s U c => ns ⟨s, kb.2 (.inr ⟨U, (bent_ofSet ..).2 c⟩)⟩) e
      (by rwa [bent_len]) lo (by simpa using hj) (by simpa using small)) ?_
    rintro ⟨r, s⟩ ⟨r1, r2⟩
    simp only [Glass.formOne, ← ho, Option.map_none, ← kb, ns, if_false, uncurry_apply_pair, spec_ok]
    rw [if_neg nd]
    by_cases f : Formable (bent g.plan g.shadow) g.mem i.val j.val
    · rw [if_pos ⟨lo, f⟩]
      exact ⟨r1.2 f, ⟨⟨rfl, h.plan.2⟩, h.kept, by rwa [if_pos f] at r2⟩, rfl, rfl⟩
    · rw [if_neg fun c => f c.2]
      exact ⟨by simpa using mt r1.1 f, ⟨⟨rfl, h.plan.2⟩, h.kept, by rwa [if_neg f] at r2⟩, rfl, rfl⟩
  have missing (yc : c = true) : Gives M g (g.formOne (me.elim 0 (·.val)) i.val) false M := by
    obtain ⟨nd, nl⟩ := kc.1 yc
    have ns : ¬ ∃ U, (node g.bent i.val).op = .OfSet U := fun ⟨U, c⟩ => nl (c ▸ trivial)
    simp only [Glass.formOne, ← ho, Option.map_none, ns, nd, nl, or_self, and_false, false_and, if_false]
    exact ⟨rfl, h, rfl, rfl⟩
  rw [h.plan.2]
  dsimp only
  cases s : g.shadow
  · obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.1 (show me.isSome = true by cases me <;> simp_all)
    rw [if_neg (by simp)]
    split
    · exact (spec_ok _).2 (missing ‹_›)
    · dsimp only
      split
      · simp only [Glass.formOne, ← ho, Option.map_none, s, ka.1 ‹_›, Bool.false_eq_true, false_and, if_false, if_true, spec_ok]
        exact ⟨rfl, h, rfl, rfl⟩
      · exact s ▸ h.plan.2 ▸ form j (hj j rfl) (mt ka.2 ‹_›) ‹_› (by simp [s])
  · obtain rfl : me = none := by cases me <;> simp_all
    rw [if_pos rfl]
    split
    · have yb := kb.1 ‹_›
      simp only [Glass.formOne, ← ho, Option.map_none, s, yb, and_self, if_true]
      refine spec_bind (zeroAt_spec W hP hi e.m small.2.1 (yb.imp_right fun ⟨U, hU⟩ => by
        have := (hP.framed.nodes _ hi).2.2.2.2
        rw [(bent_ofSet ..).1 hU] at this
        exact this.1)) fun d ⟨d1, d2⟩ => ?_
      exact write_at _ i (points_len h ▸ hi) fun back hb => (spec_ok _).2 ⟨rfl, s ▸ h.plan.2 ▸ set_point h d1 (hb _) d2, rfl, rfl⟩
    · split
      · exact (spec_ok _).2 (missing ‹_›)
      · have := hP.framed.terms.2.1
        exact s ▸ h.plan.2 ▸ form 0#usize (by simp; omega) (fun d => ‹¬ b = true› (kb.2 (.inl d))) ‹_› (by simp [*])

end Mirror

end Refine.SeedEngineFirm.Proof
