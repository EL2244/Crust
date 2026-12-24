import Rust.NunatakStatelessKeygen.Funs.Keygen
import Refine.StatelessKeygen.Proof.EngineCheckFit
import Refine.StatelessKeygen.Proof.Constants
/-! # Provers, windows that fit and points -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open Check

theorem three_val (p : Std.Array Usize 3#usize) : p.val = [p.val[0]!, p.val[1]!, p.val[2]!] := by
  have : p.val.length = 3 := by simp
  match h : p.val, this with | [_, _, _], _ => rfl
theorem three_parties (w : engine.Window) : ∃ a b c : Usize, w.parties.val = [a, b, c] ∧
    Array.index_usize w.parties 0#usize = ok a ∧ Array.index_usize w.parties 1#usize = ok b ∧
    Array.index_usize w.parties 2#usize = ok c := by
  refine ⟨_, _, _, three_val w.parties, ?_, ?_, ?_⟩ <;>
    exact eq_ok_of_spec (spec_mono (read_array w.parties _ (by simp)) fun _ h => h.1.symm)
@[step] theorem provers_of_spec (windows : Slice engine.Window) (hw : ∀ w ∈ windows.val, ∀ i ∈ w.parties.val, i.val < 4) :
    keygen.provers_of windows ⦃ r => nats r.val = provers (windows.val.map toWindow) ⦄ := by
  have p4 := parties
  have big := usize_big
  have inner (seen : Std.Array Bool 4#usize) (k : Usize) (hk : k.val < windows.val.length) :
      keygen.provers_of_loop0_loop0 ⟨0#usize, 3#usize⟩ windows seen k ⦃ s => ∀ i < 4,
        (s.val[i]! = true ↔ seen.val[i]! = true ∨ i ∈ nats (windows.val[k.val]).parties.val) ⦄ := by
    unfold keygen.provers_of_loop0_loop0
    refine index_loop _ (fun n (s : Std.Array Bool 4#usize) => ∀ i < 4,
      (s.val[i]! = true ↔ seen.val[i]! = true ∨ i ∈ nats ((windows.val[k.val]).parties.val.take n))) _ _ _ _ (by simp)
      (by simp [nats]) ?_ ?_
    · intro e it it' s he n h
      have he : e.val < (windows.val[k.val]).parties.val.length := by simpa using he
      simp only [keygen.provers_of_loop0_loop0.body, n, bind_tc_ok]
      step as ⟨w, ew⟩
      step as ⟨p, ep⟩
      have lp : p.val < 4 := hw w (ew ▸ List.getElem_mem hk) p (ep ▸ List.getElem_mem _)
      step as ⟨a, ea⟩
      refine ⟨_, rfl, fun i hi => ?_⟩
      rw [ea, Std.Array.set_val_eq, Nunatak.set_at _ _ _ _ (by simpa using lp), take_next _ he, nats_append, List.mem_append,
        ← or_assoc, ← h i hi]
      subst ew
      by_cases c : i = p.val <;> simp [c, nats, ← ep]
    · intro it it' s n h
      simp only [keygen.provers_of_loop0_loop0.body, n, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
  have outer : keygen.provers_of_loop0 ⟨0#usize, windows.len⟩ windows (Array.repeat 4#usize false) ⦃ s => ∀ i < 4,
      (s.val[i]! = true ↔ ∃ w ∈ windows.val.map toWindow, i ∈ w.parties) ⦄ := by
    unfold keygen.provers_of_loop0
    refine index_loop _ (fun n (s : Std.Array Bool 4#usize) => ∀ i < 4,
      (s.val[i]! = true ↔ ∃ w ∈ (windows.val.take n).map toWindow, i ∈ w.parties)) _ _ _ _ (by simp)
      (fun i hi => by interval_cases i <;> simp) ?_ ?_
    · intro k it it' s hk n h
      have hk : k.val < windows.val.length := by simpa using hk
      simp only [keygen.provers_of_loop0.body, n, bind_tc_ok]
      step with inner s k hk as ⟨s', es⟩
      refine ⟨_, rfl, fun i hi => ?_⟩
      rw [es i hi, h i hi, take_next _ hk, List.map_append]
      simp only [List.mem_append, or_and_right, exists_or, List.map_singleton, List.mem_singleton, exists_eq_left]; rfl
    · intro it it' s n h
      simp only [keygen.provers_of_loop0.body, n, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  unfold keygen.provers_of
  step with outer as ⟨seen, es⟩
  unfold keygen.provers_of_loop1
  refine index_loop _ (fun k (o : alloc.vec.Vec Usize) => o.val.length ≤ k ∧ nats o.val =
    (List.range k).filter fun h => ∃ w ∈ windows.val.map toWindow, h ∈ w.parties) _ _ _ _ (by simp) ⟨by simp, by simp [nats]⟩ ?_ ?_
  · rintro k it it' o hk e ⟨h1, h2⟩
    rw [p4] at hk
    simp only [keygen.provers_of_loop1.body, e, bind_tc_ok]
    step with read_array seen k hk as ⟨b, eb, _⟩
    refine Check.choose (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    · step as ⟨o', eo⟩
      refine ⟨_, rfl, by rw [eo]; simp; omega, ?_⟩
      rw [List.range_succ, List.filter_append, List.filter_singleton, eo, nats_append, h2,
        decide_eq_true ((es _ hk).1 (eb ▸ c))]; rfl
    · rw [List.range_succ, List.filter_append, List.filter_singleton, h2,
        decide_eq_false (mt (es _ hk).2 (eb ▸ c))]; simp
  · rintro it it' o e ⟨-, h2⟩
    simp only [keygen.provers_of_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, p4]; rfl⟩
theorem sound_iff {w : engine.Window} {a b c : Usize} (e : w.parties.val = [a, b, c]) : (toWindow w).Sound ↔
    w.lo.val < w.hi.val ∧ (a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val) ∧ a.val < 4 ∧ b.val < 4 ∧ c.val < 4 := by
  simp [Window.Sound, toWindow, e, nats, and_assoc]
@[step] theorem windows_fit_spec (windows : Slice engine.Window) (segment : Usize) :
    keygen.windows_fit windows segment ⦃ r => r = true ↔ Fit segment.val (windows.val.map toWindow) ⦄ := by
  unfold keygen.windows_fit keygen.windows_fit_loop
  refine spec_mono (all_loop _ (fun k => ∀ h : k < windows.val.length, let w := toWindow windows.val[k]
    (w.Sound ∧ w.round = segment.val ∧ w.hi ≤ 5635) ∧ (k ≠ 0 → (toWindow (windows.val[k - 1]'(by omega))).hi ≤ w.lo))
    _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro k it it' x _ hk e
    have hk : k.val < windows.val.length := by simpa using hk
    simp only [keygen.windows_fit_loop.body, e, bind_tc_ok]
    step as ⟨w, ew⟩
    obtain ⟨a, b, c, ep, e0, e1, e2⟩ := three_parties w
    simp only [e0, e1, e2, bind_tc_ok, hk, forall_true_left, ← ew, sound_iff ep, values_eq, parties_eq]
    simp only [toWindow, and_assoc]
    have tail (P : Prop) (hP : P) (h0 : x = true) (h1 : w.segment = segment) (h2 : w.lo < w.hi) (h3 : w.hi ≤ 5635#usize) :
        (if a < 4#usize then if b < 4#usize then if c < 4#usize then if (a != b) = true then if (a != c) = true then
          ok (cont (it', b != c)) else ok (cont (it', false)) else ok (cont (it', false)) else ok (cont (it', false))
          else ok (cont (it', false)) else ok (cont (it', false)) : Result (ControlFlow (Span × Bool) Bool)) ⦃ r =>
        ∃ x', r = cont (it', x') ∧ (x' = true ↔ x = true ∧ w.lo.val < w.hi.val ∧ a.val ≠ b.val ∧ a.val ≠ c.val ∧
          b.val ≠ c.val ∧ a.val < 4 ∧ b.val < 4 ∧ c.val < 4 ∧ w.segment.val = segment.val ∧ w.hi.val ≤ 5635 ∧ P) ⦄ := by
      split_ifs <;> refine (spec_ok _).2 ⟨_, rfl, ?_⟩ <;> simp only [hP, h0, h1, and_true, true_and, bne_iff_ne, ne_eq,
        Bool.false_eq_true, false_iff, UScalar.eq_equiv] at * <;> scalar_tac
    refine Check.choose (fun c0 => Check.choose (fun c1 => Check.choose (fun c2 => Check.choose (fun c3 => Check.choose (fun c4 =>
      tail _ (fun h => absurd (by rw [c4]; rfl) h) c0 c1 c2 c3) fun c4 => ?_) fun c3 => ?_) fun c2 => ?_) fun c1 => ?_) fun c0 => ?_
    · step as ⟨j, ej⟩
      step as ⟨v, ev⟩
      have : v = windows.val[k.val - 1] := by rw [ev]; congr 1
      refine Check.choose (fun c5 => tail _ (fun _ => this ▸ c5) c0 c1 c2 c3) fun c5 =>
        (spec_ok _).2 ⟨_, rfl, iff_of_false nofun fun h => c5 ?_⟩
      rw [this]; exact h.2.2.2.2.2.2.2.2.2.2 (by scalar_tac)
    all_goals exact (spec_ok _).2 ⟨_, rfl, iff_of_false nofun fun h => by scalar_tac⟩
  · intro it it' x e
    simp [keygen.windows_fit_loop.body, e]
  · rw [h, Fit, List.isChain_iff_getElem]
    simp only [true_and, Slice.len_val, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.length_map,
      List.getElem_map]
    refine ⟨fun all => ⟨fun w hw => ?_, fun i hi => ?_⟩, fun ⟨h1, h2⟩ j _ hj _ => ⟨h1 _ (List.getElem_mem _), fun ne => ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      exact (all j (by simp) hj hj).1
    · exact (all (i + 1) (by simp) hi hi).2 (by omega)
    · have := h2 (j - 1) (by simp at hj; omega)
      simpa only [show j - 1 + 1 = j by omega] using this
theorem window_points_spec (p : engine.Product) (R : Round) (me : Usize) (windows : Slice engine.Window) (segment : Usize)
    (hp : IsRound p R) (hme : me.val < 4) (hf : Fit segment.val (windows.val.map toWindow)) (hl : windows.val.length ≤ 64) :
    keygen.window_points p me windows segment ⦃ r => ∃ v, r = .Ok v ∧
      vectors v.val = R.points me.val (windows.val.map toWindow) ∧ GoodPoints v.val ⦄ := by
  have big := usize_big
  unfold keygen.window_points keygen.window_points_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U32)) => o.val.length ≤ k ∧
    vectors o.val = R.points me.val ((windows.val.take k).map toWindow) ∧ ∀ v ∈ o.val, GoodVector v) _ _ _ _ (by simp)
    ⟨by simp, by simp [vectors, Round.points], by simp⟩ ?_ ?_
  · rintro k it it' o hk e ⟨h1, h2, h3⟩
    have hk : k.val < windows.val.length := by simpa using hk
    simp only [keygen.window_points_loop.body, e, bind_tc_ok]
    step as ⟨w, ew⟩
    obtain ⟨a, b, c, ep, e0, e1, e2⟩ := three_parties w
    obtain ⟨s, r, h5⟩ := hf.1 _ (List.mem_map_of_mem (ew ▸ List.getElem_mem hk : w ∈ windows.val))
    obtain ⟨lt, ⟨ab, ac, bc⟩, a4, b4, c4⟩ := (sound_iff ep).1 s
    dsimp only [toWindow] at r h5
    have f1 : (a != b) = true := by simpa [UScalar.eq_equiv] using ab
    have f2 : (a != c) = true := by simpa [UScalar.eq_equiv] using ac
    have f3 : (b != c) = true := by simpa [UScalar.eq_equiv] using bc
    have f4 : w.segment = segment := UScalar.eq_of_val_eq r
    have f5 : w.lo < w.hi := lt
    have f6 : w.hi ≤ keygen.key.VALUES := by rw [values_eq]; exact h5
    have f7 : ¬ a ≥ params.PARTIES := by rw [parties_eq]; scalar_tac
    have f8 : ¬ b ≥ params.PARTIES := by rw [parties_eq]; scalar_tac
    have f9 : ¬ c ≥ params.PARTIES := by rw [parties_eq]; scalar_tac
    simp only [e0, e1, e2, bind_tc_ok, f1, f2, f3, f4, f5, f6, f7, f8, f9, if_true, if_false]
    have next : (windows.val.take (k.val + 1)).map toWindow = (windows.val.take k.val).map toWindow ++ [toWindow w] := by
      rw [take_next _ hk, List.map_append, ew]; rfl
    have put (m : me.val ∈ (toWindow w).parties) : (do
        let v ← engine.points p me w.lo w.hi
        let out1 ← alloc.vec.Vec.push o v
        ok (cont (it', out1)) : Result (ControlFlow (Span × alloc.vec.Vec (alloc.vec.Vec U32))
          (core.result.Result (alloc.vec.Vec (alloc.vec.Vec U32)) Abort))) ⦃ r => ∃ s', r = cont (it', s') ∧
          s'.val.length ≤ k.val + 1 ∧ vectors s'.val = R.points me.val ((windows.val.take (k.val + 1)).map toWindow) ∧
          ∀ v ∈ s'.val, GoodVector v ⦄ := by
      step with points_spec p R hp me w.lo w.hi hme h5 as ⟨v, lv, nv, ev⟩
      step as ⟨o', eo⟩
      refine ⟨_, rfl, by rw [eo]; simp; omega, ?_, fun x hx => ?_⟩
      · rw [next, eo, Round.points, List.filter_append, List.filter_singleton, decide_eq_true m, List.map_append,
          ← Round.points, ← h2]
        simp [vectors, ev, Window.places, toWindow]
      · rw [eo, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        exacts [h3 x hx, ⟨lv, by omega⟩]
    refine Check.choose (fun d => put (by simp [toWindow, ep, nats, d])) fun d1 => Check.choose (fun d => put (by simp [toWindow, ep, nats, d]))
      fun d2 => Check.choose (fun d => put (by simp [toWindow, ep, nats, d])) fun d3 => (spec_ok _).2 ⟨_, rfl, by omega, ?_, h3⟩
    have : me.val ∉ (toWindow w).parties := by simp [toWindow, ep, nats]; scalar_tac
    rw [next, h2, Round.points, Round.points, List.filter_append, List.filter_singleton, decide_eq_false this]; simp
  · rintro it it' o e ⟨h1, h2, h3⟩
    simp only [keygen.window_points_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, o, rfl, by simpa using h2, by simp at h1; omega, h3⟩

end Refine.StatelessKeygen
