import Rust.NunatakStatelessKeygen.Funs.Engine
import Refine.StatelessKeygen.Proof.EngineBaseShares
import Refine.StatelessKeygen.Proof.EngineBaseWindows
/-! # Weighted sums -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open Finset

namespace Check
theorem choose {α : Type} {c : Prop} [Decidable c] {x y : Result α} {P : α → Prop} (h : c → x ⦃ r => P r ⦄)
    (h' : ¬ c → y ⦃ r => P r ⦄) : (if c then x else y) ⦃ r => P r ⦄ := by
  split_ifs with w
  exacts [h w, h' w]
theorem read_slice {T : Type} [Inhabited T] (s : Slice T) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i ⦃ x => x = s.val[i.val]! ∧ x ∈ s.val ⦄ := by
  step as ⟨x, e⟩
  exact ⟨by rw [e, getElem!_pos s.val i.val h], e ▸ List.getElem_mem h⟩
end Check
open Check
theorem weighted_spec (γ before : extension.Fq16) (values : Slice U32) (lo count : Usize) (hγ : Low γ.val)
    (hb : Low before.val) (hv : Low values.val) (hs : lo.val + count.val ≤ Usize.max) :
    engine.weighted γ before values lo count ⦃ sum after => Low sum.val ∧ Low after.val ∧
      elem after = elem before * elem γ ^ count.val ∧
      elem sum = ∑ i ∈ range count.val, elem before * elem γ ^ (i + 1) * K.of (vals values.val)[lo.val + i]! ⦄ := by
  unfold engine.weighted engine.weighted_loop
  refine index_loop _ (fun k (s : extension.Fq16 × extension.Fq16) => Low s.2.val ∧ Low s.1.val ∧
    elem s.1 = elem before * elem γ ^ k ∧
    elem s.2 = ∑ i ∈ range k, elem before * elem γ ^ (i + 1) * K.of (vals values.val)[lo.val + i]!) _ _ _ _ (by simp)
    ⟨elem_zero.2, hb, by simp, by simp [elem_zero.1]⟩ ?_ ?_
  · rintro i it it' ⟨p, s⟩ hi e ⟨l1, l2, e1, e2⟩
    simp only [engine.weighted_loop.body, e, bind_tc_ok]
    dsimp only at l1 l2 e1 e2
    step as ⟨p', lp, ep⟩
    have ep' : elem p' = elem before * elem γ ^ (i.val + 1) := by rw [ep, e1, pow_succ, mul_assoc]
    step as ⟨j, ej⟩
    refine choose (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, l1, lp, ep', ?_⟩
    · step as ⟨j', ej'⟩
      step with read_slice values j' (by scalar_tac) as ⟨x, ex, mx⟩
      step with fq_scale_spec p' x lp (hv x mx) as ⟨f, lf, ef⟩
      step as ⟨s', ls, es⟩
      refine ⟨_, rfl, ls, lp, ep', ?_⟩
      rw [es, sum_range_succ, e2, ef, ep', vals_get, ex, ej']
    · have : (vals values.val)[lo.val + i.val]! = 0 := by
        rw [getElem!_neg _ _ (by simp; scalar_tac)]; rfl
      rw [sum_range_succ, this, ← e2]; simp
  · rintro it it' ⟨p, s⟩ e h
    simp only [engine.weighted_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

@[step] theorem nu_of_spec (prover : Usize) (gamma : extension.Fq16) (windows : Slice engine.Window)
    (sent : Slice (alloc.vec.Vec U32)) (hp : prover.val < 4) (hγ : Low gamma.val)
    (hw : ∀ w ∈ windows.val, ∀ i ∈ w.parties.val, i.val < 4) (hs : ∀ v ∈ sent.val, Low v.val) :
    engine.nu_of prover gamma windows sent ⦃ r => Low r.val ⦄ := by
  unfold engine.nu_of engine.nu_of_loop
  refine index_loop _ (fun _ (s : extension.Fq16 × extension.Fq16) => Low s.1.val ∧ Low s.2.val) _ _ _ _ (by simp)
    ⟨elem_zero.2, elem_one.2⟩ ?_ ?_
  · rintro k it it' ⟨nu, p⟩ hk e ⟨l1, l2⟩
    simp only [engine.nu_of_loop.body, e, bind_tc_ok]
    dsimp only at l1 l2
    have w : windows.val[k.val]'(by simpa using hk) ∈ windows.val := List.getElem_mem _
    step as ⟨x, ex⟩
    generalize core.num.Usize.saturating_sub x.hi x.lo = n
    rw [show lift n = ok n from rfl, bind_tc_ok]
    have skip : (do
        let s ← lift (Array.to_slice (Std.Array.empty U32))
        let (_, power1) ← engine.weighted gamma p s 0#usize n
        ok (cont (it', nu, power1)) : Result (ControlFlow (Span × extension.Fq16 × extension.Fq16) extension.Fq16)) ⦃ r =>
          ∃ s', r = cont (it', s') ∧ Low s'.1.val ∧ Low s'.2.val ⦄ := by
      step as ⟨s, es⟩
      step with weighted_spec gamma p s 0#usize n hγ l2 (by rw [es]; simp [Low, Std.Array.empty]) (by scalar_tac)
        as ⟨a, b, _, lb, _⟩
      exact ⟨_, rfl, l1, lb⟩
    step as ⟨b, _⟩
    refine choose (fun _ => choose (fun c => ?_) fun _ => skip) fun _ => skip
    step as ⟨v, ev⟩
    step with weighted_spec gamma p v.deref 0#usize n hγ l2 (by rw [deref_val, ev]; exact hs _ (List.getElem_mem _))
      (by scalar_tac) as ⟨a, b, la, lb, _⟩
    step as ⟨s, es⟩
    step with lagrange_spec s prover 0#u32 (by rw [es, ex]; simpa using hw _ w) hp (by simp [q]) as ⟨y, ly, _⟩
    step as ⟨f, lf, _⟩
    step as ⟨g, lg, _⟩
    exact ⟨_, rfl, lg, lb⟩
  · rintro it it' ⟨nu, p⟩ e h
    simp only [engine.nu_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1⟩

namespace Check
theorem products_last (ws : List Window) (w : Window) :
    products (ws ++ [w]) = products ws ++ (w.places.map (w, ·)).zipIdx (1 + (products ws).length) := by
  simp [products, List.zipIdx_append]
theorem sum_places (f : ℕ → ℕ → K) (w : Window) (lo n T : ℕ) :
    ((((List.range' lo n).map (w, ·)).zipIdx T).map fun p => f p.1.2 p.2).sum = ∑ i ∈ range n, f (lo + i) (T + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range'_concat, List.map_append, List.zipIdx_append, List.map_append, List.sum_append, ih,
      sum_range_succ]; simp
theorem take_next {α : Type} (l : List α) {k : ℕ} (h : k < l.length) : l.take (k + 1) = l.take k ++ [l[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
end Check
theorem sums_meet_spec (proofs : Slice engine.Proof) (γ : extension.Fq16) (windows : Slice engine.Window)
    (opened : Slice (alloc.vec.Vec U32)) (o : ℕ → List Fq) (hg : ∀ x ∈ proofs.val, GoodProof x) (hγ : Low γ.val)
    (hc : Cover (windows.val.map toWindow)) (ho : vectors opened.val = [o 0, o 1]) (hl : ∀ v ∈ opened.val, Low v.val) :
    engine.sums_meet proofs γ windows opened ⦃ r => r = true ↔ ((proofs.val.map toProof).map (·.nu)).sum =
      ((products (windows.val.map toWindow)).map fun p => elem γ ^ p.2 * K.of (o p.1.1.round)[p.1.2]!).sum ⦄ := by
  have big := usize_big
  have first : engine.sums_meet_loop0 ⟨0#usize, proofs.len⟩ proofs extension.Fq16.ZERO ⦃ r =>
      Low r.val ∧ elem r = ((proofs.val.map toProof).map (·.nu)).sum ⦄ := by
    unfold engine.sums_meet_loop0
    refine index_loop _ (fun k (s : extension.Fq16) => Low s.val ∧ elem s = (((proofs.val.take k).map toProof).map (·.nu)).sum)
      _ _ _ _ (by simp) ⟨elem_zero.2, by simp [elem_zero.1]⟩ ?_ ?_
    · rintro k it it' s hk e ⟨l, es⟩
      have hk : k.val < proofs.val.length := by simpa using hk
      simp only [engine.sums_meet_loop0.body, e, bind_tc_ok]
      step as ⟨p, ep⟩
      step with fq_add_spec s p.nu l (hg p (ep ▸ List.getElem_mem hk)).1 as ⟨t, lt, et⟩
      refine ⟨_, rfl, lt, ?_⟩
      rw [et, es, take_next _ hk, ep, List.map_append, List.map_append, List.sum_append]; simp [toProof]
    · rintro it it' s e h
      simp only [engine.sums_meet_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  have second : engine.sums_meet_loop1 ⟨0#usize, windows.len⟩ γ windows opened extension.Fq16.ONE extension.Fq16.ZERO ⦃ r =>
      Low r.val ∧ elem r =
        ((products (windows.val.map toWindow)).map fun p => elem γ ^ p.2 * K.of (o p.1.1.round)[p.1.2]!).sum ⦄ := by
    unfold engine.sums_meet_loop1
    refine index_loop _ (fun k (s : extension.Fq16 × extension.Fq16) => let ws := (windows.val.take k).map toWindow
      Low s.1.val ∧ Low s.2.val ∧ elem s.1 = elem γ ^ (products ws).length ∧
      elem s.2 = ((products ws).map fun p => elem γ ^ p.2 * K.of (o p.1.1.round)[p.1.2]!).sum)
      _ _ _ _ (by simp) ⟨elem_one.2, elem_zero.2, by simp [elem_one.1, products], by simp [elem_zero.1, products]⟩ ?_ ?_
    · rintro k it it' ⟨p, s⟩ hk e ⟨l1, l2, e1, e2⟩
      have hk : k.val < windows.val.length := by simpa using hk
      simp only [engine.sums_meet_loop1.body, e, bind_tc_ok]
      dsimp only at l1 l2 e1 e2
      step as ⟨w, ew⟩
      have mw : toWindow w ∈ windows.val.map toWindow := List.mem_map_of_mem (ew ▸ List.getElem_mem hk)
      obtain ⟨⟨lt, -⟩, r2, h5⟩ := hc.window mw
      have two : opened.val.length = 2 := by simpa [vectors] using congrArg List.length ho
      dsimp only [toWindow] at lt r2 h5
      step as ⟨v, ev⟩
      have vo : vals v.val = o w.segment.val := by
        have := congrArg (·[w.segment.val]?) ho
        simp only [vectors, List.getElem?_map, List.getElem?_eq_getElem (two ▸ r2 : w.segment.val < opened.val.length),
          Option.map_some, ← ev] at this
        rcases (by omega : w.segment.val = 0 ∨ w.segment.val = 1) with c | c <;> rw [c] at this ⊢ <;> simpa using this
      step as ⟨n, en⟩
      step with weighted_spec γ p v.deref w.lo n hγ l1 (by rw [deref_val, ev]; exact hl _ (List.getElem_mem _)) (by omega)
        as ⟨a, b, la, lb, eb, ea⟩
      step as ⟨t, lt', et⟩
      refine ⟨_, rfl, lb, lt', ?_, ?_⟩
      · rw [eb, e1, take_next _ hk, ← ew, List.map_append, List.map_singleton, products_last, List.length_append, pow_add, en]
        simp [Window.places, toWindow]
      · rw [et, e2, ea, e1, take_next _ hk, ← ew, List.map_append, List.map_singleton, products_last, List.map_append,
          List.sum_append, deref_val, vo, en]
        congr 1
        generalize (products _).length = T
        have := sum_places (fun s j => elem γ ^ j * K.of (o w.segment.val)[s]!) (toWindow w) w.lo.val (w.hi.val - w.lo.val) (1 + T)
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (this.symm.trans (congrArg _ (List.map_congr_left fun x hx => ?_)))
        · rw [← pow_add]; congr 2; omega
        · obtain ⟨a, -, ea⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hx)
          rw [← ea]; rfl
    · rintro it it' ⟨p, s⟩ e h
      simp only [engine.sums_meet_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have := h.2
      simp only [Slice.len_val, List.take_length] at this
      exact ⟨this.1, this.2.2⟩
  unfold engine.sums_meet
  step with first as ⟨a, la, ea⟩
  step with second as ⟨b, lb, eb⟩
  step as ⟨r, er⟩
  rw [er, ea, eb]

end Refine.StatelessKeygen
