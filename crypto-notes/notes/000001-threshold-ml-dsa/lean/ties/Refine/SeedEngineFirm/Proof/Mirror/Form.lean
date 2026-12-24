import Refine.SeedEngineFirm.Proof.Mirror.One
import Refine.SeedEngineFirm.Proof.Probe
/-! # A mirror forms the wanted wires -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.mirror (Mirror)
namespace Mirror
variable {M : Mirror} {g : Glass}

theorem formOne_same {j w g'} (e : g.formOne j w = some g') : g'.plan = g.plan ∧ g'.shadow = g.shadow := by
  unfold Glass.formOne at e
  dsimp only at e
  split at e <;> split_ifs at e <;> cases e <;> exact ⟨rfl, rfl⟩
theorem add_there {m n n' ring c d d' u v} (h : IsVec m n ring c d u) (h' : IsVec m n' ring c d' v) (t : u.There) (t' : v.There) : (u.add v).There := by
  cases d <;> cases u <;> try first | exact h.elim | exact (t rfl).elim
  all_goals cases d' <;> cases v <;> first | exact h'.elim | exact (t' rfl).elim | (simp [Vec.add, Vec.There]; done) | simp_all [IsVec]
/-- A sum of bits is there if all that it reads is. -/
theorem linear_there {P : Plan} {s x w} (h : Stands P s x) (hw : w < P.nodes.val.length) (ok : NodeOk P w)
    (t1 : ∀ a ∈ operands (node P w).op, (x.points a).There) (t2 : ∀ p ∈ coefficients (node P w).op, (x.publics p).There) :
    (linear (node P w) x.points x.publics).There := by
  have wire {a} (f : Feeds P w a) (m : a ∈ operands (node P w).op) : ∃ l, x.points a = .k l :=
    let ⟨_, _, e, _⟩ := (f.2.1 ▸ h.point (f.1.trans hw)).bit (t1 a m); ⟨_, e⟩
  have pub {p c} (f : IsShown P p .Bit c) (m : p ∈ coefficients (node P w).op) : ∃ l, x.publics p = .k l :=
    let ⟨_, _, e, _⟩ := (f.2.1 ▸ h.publics.at f.1 f.2.2.2).bit (t2 p m); ⟨_, e⟩
  have ok := ok.2.2.2.2
  unfold linear
  generalize (node P w).op = op at *
  cases op with
  | Xor a b =>
    obtain ⟨⟨_, e⟩, _, e'⟩ := And.intro (wire ok.2.1.1 (by simp [operands])) (wire ok.2.2.1 (by simp [operands]))
    simp [e, e', Vec.add, Vec.There]
  | Not a => obtain ⟨_, e⟩ := wire ok.2.1 (by simp [operands]); simp [e, Vec.add, Vec.There]
  | And a p | Flip a p =>
    obtain ⟨⟨_, e⟩, _, e'⟩ := And.intro (wire ok.2.1.1 (by simp [operands])) (pub ok.2.2.1 (by simp [coefficients]))
    simp [e, e', Vec.add, Vec.mul, Vec.There]
  | Sum l one =>
    have all : ∀ a ∈ l.val, ∃ y, x.points a.val = .k y := fun a m => wire (ok.2.2 a m).1 (List.mem_map_of_mem m)
    dsimp only
    generalize List.replicate _ _ = z
    generalize l.val = l at all
    induction l generalizing z with
    | nil => simp [Vec.There]
    | cons a l ih =>
      obtain ⟨_, e⟩ := all a (by simp)
      rw [List.foldl_cons, e]; exact ih _ fun b m => all b (by simp [m])
  | _ => simp [Vec.There, Vec.zero]
theorem formOne_there (hP : Mirrored g.plan) (h : IsMirror M g) {j w g'} (hw : w < g.plan.nodes.val.length) (e : g.formOne j w = some g')
    (t : ∀ a ∈ g.reads w, (g.mem.points a).There) (td : g.shadow = false → IsDrawn g.plan w → (g.mem.points w).There) :
    (g'.mem.points w).There ∧ ∀ u ≠ w, g'.mem.points u = g.mem.points u := by
  have set (v : Vec) (t : v.There) : ((g.setPoint w v).mem.points w).There ∧ ∀ u ≠ w, (g.setPoint w v).mem.points u = g.mem.points u :=
    ⟨by simpa [Glass.setPoint], fun u c => Function.update_of_ne c ..⟩
  unfold Glass.formOne at e
  unfold Glass.reads at t
  dsimp only at e
  split at e <;> rename_i k <;> rw [k] at t <;> split_ifs at e <;> cases e
  · rename_i z _ _
    obtain ⟨-, -, ha, -, u, eu, hu⟩ := kept_place (p := z.1) (a := z.2) hP.framed k
    obtain ⟨l, el⟩ := bent_shownLow (b := g.shadow) hP hu.1
    have hd := (stands h).publics.at l (el ▸ hu.2.2.2)
    rw [el, hu.2.1, hu.2.2.1, bent_deg] at hd
    have r : Check.shownAt g.plan g.mem z.1 = g.mem.publics u.val := by rw [Check.shownAt, eu]; rfl
    exact set _ (r ▸ add_there (ha.2.1 ▸ ha.2.2 ▸ point_of h ha.1) hd (t _ (by simp)) (r ▸ ‹_›))
  · exact set _ (t _ (by simp))
  · refine set _ ?_
    unfold zeroAt; split
    · simp [Vec.There]
    · exact (Vec.has_zero _ _).there
  · exact ⟨td (by simp_all) ‹_›, fun _ _ => rfl⟩
  · rename_i ns _ f
    have near := bent_near (b := g.shadow) hP hw fun s U c => ns ⟨s, .inr ⟨U, (bent_ofSet ..).2 c⟩⟩
    have f := f.2
    unfold formed
    unfold Formable at f
    dsimp only
    split
    · exact ⟨by simp [Vec.There], fun u c => Function.update_of_ne c ..⟩
    · rename_i no
      split at f
      · exact (no _ ‹_›).elim
      · exact ⟨by simpa [Glass.bent] using linear_there (stands h) (by rwa [bent_len]) near.rules t f.2, fun u c => Function.update_of_ne c ..⟩
/-- One turn of the pass over all wires. -/
def turn (N : ℕ → Prop) (j : ℕ) (s : Bool × Glass) (w : ℕ) : Bool × Glass :=
  if s.1 = true ∧ N w then (s.2.formOne j w).elim (false, s.2) (true, ·) else s
theorem turn_false (N j) (l : List ℕ) : l.foldl (turn N j) (false, g) = (false, g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [turn] using ih
/-- All that the wires in N read is in N or there, and so are the drawn ones at a holder. -/
def Shut (g : Glass) (N : ℕ → Prop) : Prop := ∀ w, N w → (∀ a ∈ g.reads w, N a ∨ (g.mem.points a).There) ∧
  (g.shadow = false → IsDrawn g.plan w → (g.mem.points w).There)
theorem all_spec (W : Words64) (hP : Mirrored g.plan) (h : IsMirror M g) (need : Slice Bool) (me : Option Usize) (good : Bool) {N : ℕ → Prop}
    (hl : need.val.length = g.plan.nodes.val.length) (hN : ∀ w, need.val[w]! = true ↔ N w) (hme : good = true → me.isNone = g.shadow)
    (hj : ∀ j ∈ me, j.val < g.plan.terms.n.val) : firm.mirror.Mirror.all M need me good ⦃ b M' =>
      let y := (List.range g.plan.nodes.val.length).foldl (turn N (me.elim 0 (·.val))) (good, g)
      (b = y.1 ∧ IsMirror M' y.2 ∧ M'.provers = M.provers ∧ M'.words = M.words) ∧ (b = true → Shut g N → ∀ w, N w ∧ w < g.plan.nodes.val.length ∨
        (g.mem.points w).There → (y.2.mem.points w).There) ⦄ := by
  unfold firm.mirror.Mirror.all firm.mirror.Mirror.all_loop
  refine index_loop _ (fun k (s : Mirror × Bool) => let y := (List.range k).foldl (turn N (me.elim 0 (·.val))) (good, g)
    s.2 = y.1 ∧ IsMirror s.1 y.2 ∧ s.1.provers = M.provers ∧ s.1.words = M.words ∧ y.2.plan = g.plan ∧ y.2.shadow = g.shadow ∧
      (s.2 = true → good = true) ∧ (s.2 = true → Shut g N → ∀ w, N w ∧ w < k ∨ (g.mem.points w).There → (y.2.mem.points w).There))
    _ _ _ (M, good) (by simp) ⟨rfl, h, rfl, rfl, rfl, rfl, id, by simp⟩ ?_ ?_
  · rintro i it it' ⟨M1, b⟩ hi e ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩
    have hi : i.val < need.val.length := by simpa using hi
    simp only [firm.mirror.Mirror.all_loop.body, e, bind_tc_ok, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range i.val).foldl _ _ = y at *
    dsimp only at k1 k2 k3 k4 k7 k8
    step as ⟨c, hc⟩
    have hc : c = true ↔ N i.val := by rw [hc, ← hN, getElem!_pos need.val]
    split
    · split
      · have yes := k7 ‹_›
        step with one_spec W (k5 ▸ hP) k2 i me (by rw [k5]; omega) (k6 ▸ hme yes) (k5 ▸ hj) as ⟨b1, M2, r⟩
        obtain ⟨r1, r2, r3, r4⟩ := r
        rw [turn, if_pos ⟨k1 ▸ ‹b = true›, hc.1 ‹_›⟩]
        cases o : y.2.formOne (me.elim 0 (·.val)) i.val <;> rw [o] at r1 r2
        · exact ⟨_, rfl, r1, r2, r3.trans k3, r4.trans k4, k5, k6, fun _ => yes, by simp [r1]⟩
        · refine ⟨_, rfl, r1, r2, r3.trans k3, r4.trans k4, (formOne_same o).1.trans k5, (formOne_same o).2.trans k6, fun _ => yes,
            fun _ S w hw => ?_⟩
          have rd : y.2.reads i.val = g.reads i.val := by simp only [Glass.reads, Glass.bent, k5, k6]
          obtain ⟨s1, s2⟩ := S _ (hc.1 ‹_›)
          obtain ⟨t1, t2⟩ := formOne_there (k5 ▸ hP) k2 (by rw [k5]; omega) o
            (fun a m => k8 ‹_› S a ((s1 a (rd ▸ m)).imp_left (⟨·, reads_lt hP (by omega) (rd ▸ m)⟩)))
            fun s d => k8 ‹_› S _ (.inr (s2 (k6 ▸ s) (k5 ▸ d)))
          by_cases q : w = i.val
          · exact q ▸ t1
          · exact t2 w q ▸ k8 ‹_› S w (hw.imp_left fun c => ⟨c.1, by omega⟩)
      · rw [turn, if_neg fun c => ‹¬ b = true› (k1.trans c.1)]
        exact (spec_ok _).2 ⟨_, rfl, by simp_all, k2, k3, k4, k5, k6, by simp, by simp⟩
    · rw [turn, if_neg fun c => ‹¬ _› (hc.2 c.2)]
      exact (spec_ok _).2 ⟨_, rfl, k1, k2, k3, k4, k5, k6, k7, fun y S w hw => k8 y S w (hw.imp_left fun q =>
        ⟨q.1, lt_of_le_of_ne (by omega) fun e => ‹¬ _› (hc.2 (e ▸ q.1))⟩)⟩
  · rintro it it' ⟨M1, b⟩ e ⟨k1, k2, k3, k4, -, -, -, k8⟩
    simp only [firm.mirror.Mirror.all_loop.body, e, bind_tc_ok]
    rw [Slice.len_val, Slice.length, hl] at k1 k2 k8
    exact (spec_ok _).2 ⟨_, rfl, ⟨k1, k2, k3, k4⟩, k8⟩
theorem total_there {aes k rid G n a h f y} : (total aes k rid G n a h f y).There := by
  unfold total; dsimp only; split <;> simp [Vec.There]
theorem drawn_there {P w aes k nm} (h : IsDrawn P w) : ((allDrawn aes P k nm).points w).There := by
  obtain ⟨r, a, e⟩ := h
  simpa [allDrawn, drawnOn, e] using total_there
/-- A run of lanes of a named wire lies in the plan of the mirror. -/
theorem run_ok (hP : Mirrored g.plan) {names w a c} (hw : w < g.plan.nodes.val.length) (hn : HasName g.plan names w) (h0 : 0 < c)
    (hc : a + c ≤ (node g.plan w).count.val) : RunOk (bent g.plan g.shadow) names w a c :=
  ⟨by rwa [bent_len], fun r i e => by
    rw [bent_drawn] at e
    simpa using ⟨h0, hc, hn r i e, hP.draws.2 w r i hw e⟩⟩

theorem form_spec (W : Words64) [X : Ext] {aes} (hA : Aes X aes) (hX : Aligns X) (hP : Mirrored g.plan) (h : IsMirror M g) (keys names)
    (wanted : Slice Wire) (hk : Serves g.plan keys) (hw : ∀ w ∈ wanted.val, w.val < g.plan.nodes.val.length) :
    firm.mirror.Mirror.form M keys names wanted ⦃ b M' => let y := g.form aes keys (names.val.map (bytes ·.val)) (nats wanted.val)
      (b = y.1 ∧ IsMirror M' y.2 ∧ M'.provers = M.provers ∧ M'.words = M.words) ∧
        (b = true → ∀ w, w ∈ nats wanted.val ∨ (g.mem.points w).There → (y.2.mem.points w).There) ⦄ := by
  have hw' : ∀ w ∈ nats wanted.val, w < g.plan.nodes.val.length := by simpa [nats] using hw
  have n : M.plan.nodes.len.val = g.plan.nodes.val.length := by rw [plan_eq h]; simpa using bent_len
  unfold firm.mirror.Mirror.form firm.mirror.Mirror.formed
  refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => ?_
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
  have lv : v.slice.val = List.replicate g.plan.nodes.val.length false := n ▸ hv
  refine spec_bind (mark_spec v.slice wanted (by simpa [lv] using hw)) fun s ⟨s1, s2⟩ => ?_
  have s2 : ∀ w, s.val[w]! = true ↔ w ∈ nats wanted.val := fun w => by
    rw [s2, lv, or_iff_right]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp
  refine spec_bind (needs_spec hP h hw' names.len _ _ ⟨by simpa [lv] using s1, fun w c => ?_, fun w _ => ?_, by simp, fun w => ?_⟩) ?_
  · exact iff_of_false (fun m => by have := hw' w ((s2 w).1 m); omega) fun m => by have := needs_lt hP hw' m; omega
  · exact (s2 w).trans (or_iff_left fun ⟨u, a, m, _⟩ => by have := needs_lt hP hw' m; omega).symm
  · exact iff_of_false (by simp [nats]) fun ⟨a, m, _⟩ => by have := needs_lt hP hw' m; omega
  rintro ⟨good, N⟩ ⟨F, hg⟩
  have hg : good = true ↔ keys.isNone = g.shadow ∧ (g.shadow = false → ∀ w, Needs g (nats wanted.val) w →
      HasName g.plan (names.val.map (bytes ·.val)).length w) := by
    rw [hg, h.plan.2, List.length_map]
    exact and_congr_left' (by cases keys <;> cases g.shadow <;> simp)
  have all {M1 g1} (h1 : IsMirror M1 g1) (e : g1.plan = g.plan) me := all_spec W (e ▸ hP) h1 N.need.deref me good (by simpa [e] using F.len)
    (fun w => by simpa using F.high w (Nat.zero_le _))
  have reads (w) (m : Needs g (nats wanted.val) w) (a) (r : a ∈ g.reads w) : Needs g (nats wanted.val) a ∨ (g.mem.points a).There :=
    or_iff_not_imp_right.2 (.read m r)
  have ends (w) (m : w ∈ nats wanted.val ∨ (g.mem.points w).There) :
      Needs g (nats wanted.val) w ∧ w < g.plan.nodes.val.length ∨ (g.mem.points w).There :=
    or_iff_not_imp_right.2 fun t => ⟨.wanted (m.resolve_right t) t, hw' w (m.resolve_right t)⟩
  simp only [uncurry_apply_pair, firm.mirror.Mirror.draw, Glass.form, ← hg]
  cases good
  · have bad (me : Option Usize) (hj : ∀ j ∈ me, j.val < g.plan.terms.n.val) : firm.mirror.Mirror.all M N.need.deref me false ⦃ b M' =>
        (b = false ∧ IsMirror M' g ∧ M'.provers = M.provers ∧ M'.words = M.words) ∧
          (b = true → ∀ w, w ∈ nats wanted.val ∨ (g.mem.points w).There → (g.mem.points w).There) ⦄ :=
      spec_mono (all h rfl me (by simp) hj) fun ⟨b, M'⟩ ⟨r, _⟩ => by rw [turn_false] at r; exact ⟨r, by simp [show b = false from r.1]⟩
    rcases keys with _ | k
    · simpa using bad none (by simp)
    · obtain ⟨k1, k2⟩ := hk k rfl
      simpa using bad (some k.me) (by simpa [← k2] using k1.1.me)
  obtain ⟨g1, g2⟩ := hg.1 rfl
  rcases keys with _ | k
  · have sh : (g.shadow = false) = False := by simp [← g1]
    simp only [sh, false_and, if_false, if_true, branch_none, from_residual_eq, bind_tc_ok, uncurry_apply_pair]
    exact spec_mono (all h rfl none (fun _ => g1) (by simp)) fun ⟨b, M'⟩ ⟨r, t⟩ =>
      ⟨r, fun y w m => t y (fun u m => ⟨reads u m, by simp [sh]⟩) w (ends w m)⟩
  · obtain ⟨k1, k2⟩ := hk k rfl
    have sh : g.shadow = false := g1.symm
    have len := hP.framed.lengths.1
    have := F.drawn.1
    simp only [branch_some, bind_tc_ok, if_true, plan_eq h, bind_assoc]
    refine spec_bind ((probes_holds W X aes hA hX _ k names (bent_drawable hP.draws.1) k1 (by simpa using k2)).2 N.drawn.deref _ _ (stands h)
      (by simp; omega) fun w m => ?_) fun s1 hs => ?_
    · obtain ⟨-, m1, -⟩ := (F.drawn.2 w.val).1 (List.mem_map_of_mem (by simpa using m))
      have lt := needs_lt hP hw' m1
      exact run_ok hP lt (by simpa using g2 sh _ m1) (by simpa using (hP.framed.nodes _ lt).2.1) (by simp)
    · have set (w) : (w ∈ nats N.drawn.deref.val ∧ ((allDrawn aes g.plan k (names.val.map (bytes ·.val))).points w).There) ↔
          g.shadow = false ∧ Needs g (nats wanted.val) w ∧ IsDrawn g.plan w := by
        rw [deref_val, F.drawn.2]
        exact ⟨fun c => ⟨sh, c.1.2⟩, fun c => ⟨⟨Nat.zero_le _, c.2⟩, drawn_there c.2.2⟩⟩
      simp only [bent_allDrawn, set] at hs
      have m {x} (hs : Stands (bent g.plan g.shadow) s1 x) : IsMirror { M with store := s1, plan := bent g.plan g.shadow } ⟨g.plan, g.shadow, x⟩ :=
        ⟨⟨rfl, h.plan.2⟩, h.kept, hs⟩
      have keep (w) (t : (g.mem.points w).There) : (if g.shadow = false ∧ Needs g (nats wanted.val) w ∧ IsDrawn g.plan w then
          (allDrawn aes g.plan k (names.val.map (bytes ·.val))).points w else g.mem.points w).There := by
        split
        · exact drawn_there (by simp_all)
        · exact t
      exact spec_mono (all (m hs) rfl (some k.me) (fun _ => g1) (by simpa [← k2] using k1.1.me)) fun ⟨b, M'⟩ ⟨r, t⟩ =>
        ⟨r, fun y w m => t y (fun u m => ⟨fun a r => (reads u m a r).imp_right (keep a), fun s d => by
          dsimp only; rw [if_pos ⟨s, m, d⟩]; exact drawn_there d⟩) w ((ends w m).imp_right (keep w))⟩
/-- After form has passed, all wanted wires are there, and so is all that was there. -/
theorem form_there (W : Words64) [X : Ext] {aes} (hA : Aes X aes) (hX : Aligns X) (hP : Mirrored g.plan) (h : IsMirror M g) (keys)
    (names : Slice (Array U8 64#usize)) (wanted : Slice Wire) (hk : Serves g.plan keys) (hw : ∀ w ∈ wanted.val, w.val < g.plan.nodes.val.length) :
    let y := g.form aes keys (names.val.map (bytes ·.val)) (nats wanted.val)
    y.1 = true → ∀ w, w ∈ nats wanted.val ∨ (g.mem.points w).There → (y.2.mem.points w).There := by
  obtain ⟨⟨b, M'⟩, -, r, t⟩ := spec_imp_exists (form_spec W hA hX hP h keys names wanted hk hw)
  exact fun y => t (r.1.trans y)

end Mirror

theorem formsWires_holds : FormsWires := fun W _ _ hA hX _ _ keys names wanted hP h hk hw =>
  spec_mono (Mirror.form_spec W hA hX hP h keys names wanted hk hw) fun _ r => r.1

end Refine.SeedEngineFirm.Proof
