import Refine.OutsideTables.Proof.Signer.Reads
/-! # Release, close, sweep, withdraw and Spend -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)
open ControlFlow

/-- After a call the signer holds the memory m. -/
def Next (G G' : Signer) (m : Memory) : Prop := G'.s = G.s ∧ IsMemory G' m
theorem remove_spec {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.remove Global v i ⦃ x r => x = v.val[i.val] ∧ r.val = v.val.eraseIdx i.val ⦄ := by
  simp [alloc.vec.Vec.remove, h]
theorem forall₂_erase {α β : Type} {R : α → β → Prop} {l m} (h : List.Forall₂ R l m) (i : ℕ) : List.Forall₂ R (l.eraseIdx i) (m.eraseIdx i) := by
  induction h generalizing i with
  | nil => simp
  | cons x t ih => cases i with
    | zero => exact t
    | succ i => exact .cons x (ih i)
theorem set_alter {α : Type} (v : alloc.vec.Vec α) (i : Usize) (a : α) : v.set i a = alter v i.val fun _ => a :=
  alloc.vec.Vec.ext _ _ (by simp [List.set_eq_modify])
/-- The first k entries are changed. -/
def first {α : Type} (f : α → α) (l : List α) (k : ℕ) : List α := (l.take k).map f ++ l.drop k
theorem first_at {α : Type} (f : α → α) {l : List α} {k : ℕ} (h : k < l.length) :
    (first f l k).length = l.length ∧ (first f l k)[k]? = some l[k] ∧ (first f l k).set k (f l[k]) = first f l (k + 1) := by
  have : ((l.take k).map f).length = k := by simp; omega
  refine ⟨by simp [first]; omega, by rw [first, List.getElem?_append_right this.le, this]; simp [h], ?_⟩
  rw [first, first, List.set_append_right _ _ this.le, this, Nat.sub_self, List.drop_eq_getElem_cons h, List.set_cons_zero, List.take_add_one,
    List.getElem?_eq_getElem h, List.map_append, List.append_assoc]
  rfl
/-- The index of the item lies inside each batch with its name. -/
def Within (m : Store) (x : Item) : Prop := ∀ h ∈ m, ridOf h = x.rid → x.index < count h.order x.kind
theorem Moved.within {p m m' F x} (a : Moved p m m' F) (h : Within m x) : Within m' x := by
  obtain ⟨f, hf, rfl⟩ := a
  exact List.forall_mem_map.2 fun y hy e => hf.order y ▸ h y hy (by rwa [ridOf, hf.rid] at e)
theorem within_of {m : Store} (n : (m.map ridOf).Nodup) {x} (h : Lent m x) : Within m x := fun _ hy e =>
  let ⟨_, hz, e', c, _⟩ := h; List.inj_on_of_nodup_map n hz hy (e'.trans e.symm) ▸ c
theorem same_rid (h : Held) (n : view.Name) : h.rid = n.rid ↔ ridOf h = (item n).rid := by simp [ridOf, item, Array.eq_iff]

theorem free_attempt_eq (h : Held) (n : view.Name) (o) (c : ridOf h = (item n).rid → n.index.val < h.attempts.val.length) :
    Held.free_attempt h n o ⦃ r => r = if ridOf h = (item n).rid then (none, { h with attempts := alter h.attempts n.index.val fun _ => o }) else (o, h) ⦄ := by
  simp only [Held.free_attempt, array_eq, bind_tc_ok, same_rid, decide_eq_true_eq]
  split
  · have := c ‹_›
    step as ⟨_, back, _, eb⟩
    rw [eb, set_alter]
  · exact (spec_ok _).2 rfl
theorem free_kit_eq (h : Held) (n : view.Name) (c : ridOf h = (item n).rid → n.index.val < h.kits.val.length) :
    Held.free_kit h n ⦃ r => r = if ridOf h = (item n).rid then { h with kits := alter h.kits n.index.val fun _ => true } else h ⦄ := by
  simp only [Held.free_kit, array_eq, bind_tc_ok, same_rid, decide_eq_true_eq]
  split
  · have := c ‹_›
    step as ⟨_, back, _, eb⟩
    rw [eb, set_alter]
  · exact (spec_ok _).2 rfl
theorem frees_eq (s : Lasting) (t : Step) : signer.frees_attempt s t = ok (if decide (t ≠ .Answered) = true then true else decide (¬ true = true)) := by
  cases t <;> simp [signer.frees_attempt, step_eq, final_eq, lasting_holds]
theorem release_spec {p} (G : Signer) {a x} (hp : IsPlace G.s a x) (n : (G.stock.val.map ridOf).Nodup) (fit : ∀ h ∈ G.stock.val, FitHeld p h)
    (k0 : x.attempt.kind = 0) (k1 : x.kit.kind = 1) (t : FitAttempt p x.took) (w0 : Within G.stock.val x.attempt) (w1 : Within G.stock.val x.kit) :
    Signer.release G a ⦃ r => r = { G with stock := r.stock } ∧ r.stock.val = release x G.stock.val ⦄ := by
  obtain ⟨n₀, n₁, -, -, a0, a1, -, -, e0, e1, -⟩ := place_at hp
  obtain ⟨s1, s2, -⟩ := hp.same
  simp only [Signer.release, frees_eq, signer.frees_kit, step_eq, step_ne, final_eq, kit_mark_eq, lasting_holds, bind_tc_ok, s1, s2,
    ← apply_ite ok]
  generalize hm : (if x.step ≠ .Answered then Store.at G.stock.val x.attempt fun h =>
    { h with attempts := alter h.attempts x.attempt.index fun _ => some x.took } else G.stock.val) = m₁
  have mv : Moved p G.stock.val m₁ (Frees x) := by
    have := moved_release (p := p) { x with step := if x.step = .Answered then .Answered else .Masked } t k0 k1 G.stock.val
    rw [← hm]
    split
    · rw [release] at this
      simp only [if_neg ‹x.step ≠ .Answered›, ne_eq, reduceCtorEq, not_false_eq_true, if_true, if_false] at this
      exact this.mono fun y c => c.elim (fun c => .inl ⟨c.1, ‹_›⟩) fun c => nomatch c.2
    · exact .refl ..
  refine spec_bind (Pₘ := fun v => v.val = m₁) ?_ fun v hv => spec_bind (Pₘ := fun v => v.val = release x G.stock.val) ?_ fun v' hv' =>
    (spec_ok _).2 ⟨rfl, hv'⟩
  · unfold Signer.release_loop0
    generalize hf : (fun h : Held => if ridOf h = x.attempt.rid then
      { h with attempts := alter h.attempts x.attempt.index fun _ => some x.took } else h) = f
    refine index_loop _ (fun k (y : alloc.vec.Vec Held × Option Attempt) => y.1.val = first f G.stock.val k ∧
      (x.attempt.rid ∉ (G.stock.val.take k).map ridOf → y.2 = some x.took)) _ _ _ _ (by simp) (by simp [first]) ?_ ?_
    · rintro k it it' ⟨v, o⟩ hk e ⟨h1, h2⟩
      have hk : k.val < G.stock.val.length := by split at hk <;> simp_all
      obtain ⟨f1, f2, f3⟩ := first_at f hk
      dsimp only at h1 h2
      rw [← h1] at f1 f2 f3
      simp only [Signer.release_loop0.body, e, bind_tc_ok, a0]
      step as ⟨h, back, eh, eb⟩
      obtain rfl : h = G.stock.val[k.val] := by rw [eh]; exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans f2)
      have mem := List.getElem_mem hk
      have ei : n₀.index.val = x.attempt.index := congrArg Item.index e0
      refine spec_bind (free_attempt_eq _ n₀ o fun c => by rw [(fit _ mem).counts.1, ei, ← k0]; exact w0 _ mem (e0 ▸ c)) fun r er => ?_
      rw [e0, ei] at er
      split at er <;> rename_i c <;> subst er <;> refine (spec_ok _).2 ⟨_, rfl, ?_, fun q => ?_⟩
      · rw [← f3, eb, ← hf, h2]; · simp [c]
        rw [← List.take_append_drop k.val G.stock.val, List.drop_eq_getElem_cons hk, List.map_append, List.map_cons] at n
        exact fun q => (List.nodup_append.1 n).2.2 _ q _ List.mem_cons_self c.symm
      · exact (q (by rw [List.take_add_one, List.getElem?_eq_getElem hk, List.map_append, ← c]; exact List.mem_append_right _ List.mem_cons_self)).elim
      · rw [← f3, eb, ← hf]; simp [c]
      · exact h2 fun r => q (by rw [List.take_add_one, List.map_append]; exact List.mem_append_left _ r)
    · rintro it it' ⟨v, o⟩ e ⟨h1, -⟩
      simp only [Signer.release_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, h1.trans ?_⟩
      rw [← hm, Store.at, hf]
      by_cases c : x.step = .Answered <;> simp [c, first]
  · unfold Signer.release_loop1
    generalize hf : (fun h : Held => if ridOf h = x.kit.rid then { h with kits := alter h.kits x.kit.index fun _ => true } else h) = f
    have len := mv.length
    refine index_loop _ (fun k (y : alloc.vec.Vec Held) => y.val = first f m₁ k) _ _ _ _ (by simp) (by simp [first, hv]) ?_ ?_
    · intro k it it' v hk e h1
      have hk : k.val < m₁.length := by split at hk <;> simp_all
      obtain ⟨f1, f2, f3⟩ := first_at f hk
      rw [← h1] at f1 f2 f3
      simp only [Signer.release_loop1.body, e, bind_tc_ok, a1]
      step as ⟨h, back, eh, eb⟩
      obtain rfl : h = m₁[k.val] := by rw [eh]; exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans f2)
      have mem := List.getElem_mem hk
      have ei : n₁.index.val = x.kit.index := congrArg Item.index e1
      refine spec_bind (free_kit_eq _ n₁ fun c => by rw [(mv.fit fit _ mem).counts.2.1, ei, ← k1]; exact mv.within w1 _ mem (e1 ▸ c)) fun r er => ?_
      exact (spec_ok _).2 ⟨_, rfl, by rw [← f3, eb, ← hf, er, e1, ei]; simp⟩
    · intro it it' v e h1
      simp only [Signer.release_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, h1.trans ?_⟩
      rw [release, hm, Store.at, hf]
      by_cases c : x.step = .Listed <;> simp [c, first, ← len]

variable {G : Signer} {m : Memory} (h : IsMemory G m) (f : FitMemory G.s.record.profile m)
include h f
theorem close_spec (l i : Usize) (hl : l.val < m.lists.length) : Signer.close G l i ⦃ r => Next G r (m.close l.val i.val) ⦄ := by
  have el := List.getElem?_eq_getElem hl
  generalize m.lists[l.val] = o at el
  obtain ⟨hl', q⟩ := forall₂_at h.lists el
  have ho := List.mem_of_getElem? el
  have g := f.lists o ho
  simp only [Signer.close, closing_eq, lasting_holds, bind_tc_ok, if_true]
  refine spec_bind (remove_spec _ l hl') fun ⟨a, v⟩ ⟨ea, ev⟩ => ?_
  simp only [uncurry_apply_pair, Signer.close_loop]
  refine loop.spec_decr_nat (fun x => x.2.positions.val.length) (fun x => ∃ j ≤ o.places.length, (i.val ≤ j ∨ j = o.places.length) ∧
    List.Forall₂ (IsPlace G.s) x.2.positions.val (o.places.take j) ∧ x.1 = { G with lists := v, stock := x.1.stock } ∧
    x.1.stock.val = (o.places.drop j).foldr release m.stock) _ _ _ ?_ ⟨_, le_rfl, .inr rfl, by simpa [ea] using q.places, rfl, by simp [h.stock]⟩
  rintro ⟨G', a⟩ ⟨j, j1, j2, h1, h2, h3⟩
  have len : a.positions.val.length = j := by simpa [j1] using h1.length_eq
  dsimp only at h1 h2 h3
  simp only [Signer.close_loop.body]
  split
  · rename_i c
    have c : i.val < j := by simpa [len] using c
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have mem := List.getElem_mem (show j < o.places.length by omega)
    have mv := moved_releases (p := G.s.record.profile) (o.places.drop (j + 1)) (fun x hx =>
      ⟨(g.1.places.2.2 x (List.mem_of_mem_drop hx)).took, g.2.2 x (List.mem_of_mem_drop hx)⟩) m.stock
    rw [← h3] at mv
    obtain ⟨_, hp⟩ := forall₂_at h1 (i := j) (y := o.places[j]) (by simp)
    step as ⟨x, w, hx, hw⟩
    rw [hx, List.getLast?_eq_getElem?, len, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)]
    refine spec_bind (release_spec G' (by rw [h2]; exact hp) (mv.rids ▸ f.stock.1) (mv.fit f.stock.2) (g.2.2 _ mem).1 (g.2.2 _ mem).2
      (g.1.places.2.2 _ mem).took (mv.within (within_of f.stock.1 (f.items.2 o ho _ (List.mem_flatMap.2 ⟨_, mem, by simp⟩))))
      (mv.within (within_of f.stock.1 (f.items.2 o ho _ (List.mem_flatMap.2 ⟨_, mem, by simp⟩))))) fun r ⟨r1, r2⟩ => (spec_ok _).2 ?_
    refine ⟨⟨j, by omega, .inl (by omega), ?_, by rw [r1, h2], by rw [r2, h3, List.drop_eq_getElem_cons (show j < _ by omega)]; rfl⟩, by simp [hw, len]⟩
    rw [hw, List.dropLast_eq_take, len, Nat.add_sub_cancel]
    simpa [List.take_take] using List.forall₂_take j h1
  · rename_i c
    have c : j ≤ i.val := by simpa [len] using c
    refine (spec_ok _).2 ⟨by rw [h2], by rw [h2]; exact h.salt, by rw [h2]; exact h.live, ?_, ?_⟩
    · simp only [h3, Memory.close, el, Option.elim_some]
      rcases j2 with d | d
      · rw [show j = i.val by omega]
      · rw [List.drop_of_length_le d.ge, List.drop_of_length_le (by omega)]
    · rw [h2]; exact ev ▸ forall₂_erase h.lists _
theorem drop_spec (l : Usize) (hl : l.val < m.lists.length) :
    Signer.close G l profile.LONGEST ⦃ r => Next G r { m with lists := m.lists.eraseIdx l.val } ⦄ := by
  have := close_spec h f l profile.LONGEST hl
  rwa [show profile.LONGEST.val = 16 by simp [profile.LONGEST], close_all f] at this

omit h f in
/-- The entries before j that are kept, and all others. -/
theorem sift {α : Type} (keep : α → Bool) (L : List α) (j : ℕ) : let a := (L.take j).filter keep; let M := a ++ L.drop j
    M.Sublist L ∧ (a.length < M.length ↔ j < L.length) ∧ (L.length ≤ j → M = L.filter keep) ∧ ∀ hj : j < L.length, M[a.length]? = some L[j] ∧
      let b := (L.take (j + 1)).filter keep
      if keep L[j] then M = b ++ L.drop (j + 1) ∧ b.length = a.length + 1 else M.eraseIdx a.length = b ++ L.drop (j + 1) ∧ b.length = a.length := by
  refine ⟨by simpa using List.filter_sublist.append_right (L.drop j) |>.trans (by simp), by simp, fun c => ?_, fun hj => ⟨by simp [hj], ?_⟩⟩
  · rw [List.take_of_length_le c, List.drop_of_length_le c, List.append_nil]
  · rw [List.take_add_one, List.getElem?_eq_getElem hj, List.filter_append, List.drop_eq_getElem_cons hj]
    split <;> simp [*, List.eraseIdx_append_of_length_le]
/-- A loop that closes each list that is not kept. -/
theorem sift_loop (keep : Opened → Bool) (test : list.List → Result Bool)
    (ht : ∀ l o, IsList G.s l o → FitList G.s.record.profile o → test l ⦃ r => r = !keep o ⦄) :
    loop (fun (x : Signer × Usize) => if x.2 < alloc.vec.Vec.len x.1.lists then (do
        let l1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.List) x.1.lists x.2
        let b ← test l1
        if b then (do let s ← Signer.close x.1 x.2 profile.LONGEST; ok (cont (s, x.2))) else (do let l2 ← x.2 + 1#usize; ok (cont (x.1, l2))))
      else ok (done (x.1.s, x.1.salt, x.1.drawn, x.1.live, x.1.stock, x.1.lists))) (G, 0#usize)
      ⦃ r => Next G ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2⟩ { m with lists := m.lists.filter keep } ⦄ := by
  refine loop.spec_decr_nat (fun x => x.1.lists.val.length - x.2.val) (fun x => ∃ j, x.2.val = ((m.lists.take j).filter keep).length ∧
    Next G x.1 { m with lists := (m.lists.take j).filter keep ++ m.lists.drop j }) _ _ _ ?_ ⟨0, rfl, rfl, h⟩
  rintro ⟨G', l⟩ ⟨j, e, q, h'⟩
  obtain ⟨s1, s2, s3, s4⟩ := sift keep m.lists j
  have len := h'.lists.length_eq
  have := f.caps.2.1
  have := s1.length_le
  dsimp only at e q len ⊢
  split
  · have hj := s2.1 (by scalar_tac)
    obtain ⟨s4, s5⟩ := s4 hj
    obtain ⟨_, r⟩ := forall₂_at h'.lists (e ▸ s4)
    step as ⟨a, ha⟩
    refine spec_bind (ht a _ (q ▸ ha ▸ r) (f.lists _ (List.getElem_mem hj)).1) fun b hb => ?_
    subst hb
    cases c : keep m.lists[j] <;> simp only [c, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at s5 ⊢
    · refine spec_bind (drop_spec h' (q ▸ fit_lists f s1) l (by scalar_tac)) fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨⟨j + 1, e.trans s5.2.symm, r1.trans q, ?_⟩, ?_⟩
      · rwa [← s5.1, ← e]
      · have := r2.lists.length_eq
        rw [List.length_eraseIdx_of_lt (by scalar_tac)] at this
        scalar_tac
    · step as ⟨l', hl'⟩
      exact ⟨⟨j + 1, by rw [s5.2]; omega, q, s5.1 ▸ h'⟩, by scalar_tac⟩
  · rw [s3 (by by_contra c; have := s2.2 (by omega); scalar_tac)] at h'
    exact (spec_ok _).2 ⟨q, h'⟩
theorem sweep_spec : Signer.sweep G ⦃ r => Next G r m.sweep ⦄ := by
  obtain ⟨keep, hk, e⟩ : ∃ keep : Held → Bool, (∀ y, keep y = true ↔ (∃ kind < 3, ∃ i < count y.order kind, Free y kind i) ∨
      ∃ o ∈ m.lists, ∃ x ∈ o.items, x.rid = ridOf y) ∧ m.sweep = { m with stock := m.stock.filter keep } := ⟨_, by simp, rfl⟩
  rw [e]
  unfold Signer.sweep Signer.sweep_loop
  refine spec_bind (Pₘ := fun r => Next G ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2⟩ { m with stock := m.stock.filter keep }) ?_ fun _ r => (spec_ok _).2 r
  refine loop.spec_decr_nat (fun x => x.1.stock.val.length - x.2.val) (fun x => ∃ j, x.2.val = ((m.stock.take j).filter keep).length ∧
    Next G x.1 { m with stock := (m.stock.take j).filter keep ++ m.stock.drop j }) _ _ _ ?_ ⟨0, rfl, rfl, h⟩
  rintro ⟨G', l⟩ ⟨j, e, q, h'⟩
  obtain ⟨s1, s2, s3, s4⟩ := sift keep m.stock j
  have st := h'.stock
  have len := congrArg List.length st
  have := f.caps.1
  have := s1.length_le
  dsimp only at e q len st
  simp only [Signer.sweep_loop.body]
  split
  · have hj := s2.1 (by scalar_tac)
    obtain ⟨s4, s5⟩ := s4 hj
    have f' : FitMemory G'.s.record.profile { m with stock := (m.stock.take j).filter keep ++ m.stock.drop j } := q ▸ fit_of f (.refl _) s1
      fun o ho x hx y u v => by
        rw [← List.take_append_drop j m.stock] at u
        refine (List.mem_append.1 u).elim (fun u => List.mem_append_left _ (List.mem_filter.2 ⟨u, ?_⟩)) (List.mem_append_right _)
        exact (hk _).2 (.inr ⟨o, ho, x, hx, v.symm⟩)
    refine spec_bind (used_spec h' f' l (by scalar_tac)) fun b hb => ?_
    obtain rfl : b = keep m.stock[j] := by
      rw [Bool.eq_iff_iff, hb, hk, (List.getElem?_eq_some_iff.1 (e ▸ s4)).2]
    split <;> rename_i c <;> simp only [c, if_true, Bool.false_eq_true, if_false] at s5
    · step as ⟨l', hl'⟩
      exact ⟨⟨j + 1, by rw [s5.2]; omega, q, s5.1 ▸ h'⟩, by scalar_tac⟩
    · refine spec_bind (remove_spec _ l (by scalar_tac)) fun ⟨_, v⟩ ⟨_, ev⟩ => (spec_ok _).2
        ⟨⟨j + 1, e.trans s5.2.symm, q, h'.salt, h'.live, by rw [← s5.1, ← e, ← st]; exact ev, h'.lists⟩, ?_⟩
      have : v.val.length = _ := ev ▸ List.length_eraseIdx_of_lt (by scalar_tac)
      scalar_tac
  · rw [s3 (by by_contra c; have := s2.2 (by omega); scalar_tac)] at h'
    exact (spec_ok _).2 ⟨q, h'⟩
theorem withdraw_spec : Signer.withdraw G ⦃ r => Next G r { m with lists := [] } ⦄ := by
  unfold Signer.withdraw Signer.withdraw_loop
  refine spec_bind (Pₘ := fun r => Next G ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2⟩ { m with lists := [] }) ?_ fun _ r => (spec_ok _).2 r
  refine loop.spec_decr_nat (fun x => x.lists.val.length) (fun x => ∃ L, L.Sublist m.lists ∧ Next G x { m with lists := L }) _ _ _ ?_ ⟨_, .refl _, rfl, h⟩
  rintro G' ⟨L, s, q, h'⟩
  have len := h'.lists.length_eq
  simp only [Signer.withdraw_loop.body]
  step as ⟨b, hb⟩
  split
  · obtain rfl : L = [] := List.length_eq_zero_iff.1 (by rw [← len]; simp_all)
    exact (spec_ok _).2 ⟨q, h'⟩
  · have pos : 0 < L.length := by rw [← len, List.length_pos_iff]; simp_all
    refine spec_bind (drop_spec h' (q ▸ fit_lists f s) _ pos) fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨⟨_, (List.eraseIdx_sublist ..).trans s, r1.trans q, r2⟩, ?_⟩
    have : r.lists.val.length = L.length - 1 := r2.lists.length_eq.trans (List.length_eraseIdx_of_lt pos)
    dsimp only at this len ⊢; omega

end Refine.OutsideTables.Proof.Sign
