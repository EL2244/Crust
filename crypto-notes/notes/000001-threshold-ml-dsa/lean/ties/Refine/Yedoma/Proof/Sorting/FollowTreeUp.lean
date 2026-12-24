import Refine.Yedoma.Proof.Sorting.FollowTree
/-! # The code follows the steps up the tree, and lists entries -/
namespace Refine.Yedoma.Proof.Sorting
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop}

abbrev AllSmall (T B : ℕ) (l : List (Counts W)) : Prop := ∀ x ∈ l, Small T B x
def cLists (l : List (alloc.vec.Vec (sort.Counts W))) : List (List (Counts W)) := l.map fun v => v.val.map cOf

@[simp] theorem into_vec_val {α : Type} (s : Slice α) : (alloc.slice.Slice.into_vec s).val = s.val := rfl
theorem as_range {α τ : Type} {f : α → ℕ → Does τ α} {m n : ℕ} {y : α} {t : τ} {r : α × τ} (a b : Usize) (ha : a.val = m)
    (hn : b.val - m = n) (run : (List.range' m n).foldlM f y t = some r) :
    (List.range' a.val (b.val - a.val)).foldlM f y t = some r := by subst ha hn; exact run

theorem prefixes_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (children : Slice (sort.Counts W)) (caps : Slice Usize)
    {T B : ℕ} {r : List (Counts W)} (h : AllSmall T B (children.val.map cOf)) (hT' : T ≤ 2 ^ 16)
    (hl : children.val.length ≤ caps.val.length) (hl' : children.val.length ≤ 64) (hc : ∀ i < caps.val.length, (nats caps.val)[i]! ≤ 63)
    (run : G.prefixes (children.val.map cOf) (nats caps.val) s = some (r, t)) :
    sort.prefixes I c children caps ⦃ x c' => x.val.map cOf = r ∧ r.length = children.val.length ∧ AllSmall T B r ∧ R c' t ⦄ := by
  simp only [Gates.prefixes, run_bind, run_entry] at run
  obtain ⟨a, t0, ⟨h0, e⟩, run⟩ := run
  cases e
  have h0' : 0 < children.val.length := by simpa using h0
  have := usize_big
  unfold sort.prefixes sort.prefixes_loop
  step as ⟨c1, hc1⟩
  step as ⟨y, hy⟩
  refine fold_follows _ _ (fun k x y t => x.2.val.map cOf = y ∧ y.length = k ∧ AllSmall T B y ∧ R x.1 t) _ 1#usize _ _
    (as_range _ _ rfl (by simp) run) ?_ ?_ ?_
  · refine ⟨by simp [hy, hc1], by simp, ?_, hR⟩
    intro x hx
    exact h x (List.mem_singleton.1 hx ▸ List.getElem_mem _)
  · rintro i it it' ⟨c, out⟩ y t z u h1 hi e ⟨rfl, hlen, hs, hR⟩ run
    simp only [run_bind, run_entry, run_pure] at run
    obtain ⟨_, _, ⟨ha, e1⟩, _, _, ⟨hb, e2⟩, v, u', run, e3⟩ := run
    cases e1; cases e2; cases e3
    have hi : i.val < children.val.length := by simpa using hi
    have h1 : 1 ≤ i.val := h1
    have hlen : out.val.length = i.val := by simpa using hlen
    simp only [sort.prefixes_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨a, ha'⟩
    step as ⟨b, hb'⟩
    step as ⟨cap, hcap⟩
    have ecap : (nats caps.val)[i.val]! = cap.val := by rw [hcap, nats_get]
    have ea : (out.val.map cOf)[i.val - 1] = cOf a := by simp [ha', hk]
    have eb : (children.val.map cOf)[i.val] = cOf b := by simp [hb']
    rw [ea, eb, ecap] at run
    step with convolve_spec hT hR a b cap (ea ▸ hs _ (List.getElem_mem _)) (eb ▸ h _ (List.getElem_mem _)) hT'
      (ecap ▸ hc _ (by omega)) run as ⟨n, c', hn, hsm, hR'⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, by simp [ho, hn], by simp [hlen], ?_, hR'⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    exacts [hs x hx, List.mem_singleton.1 hx ▸ hsm]
  · rintro it it' ⟨c, out⟩ e ⟨h1, h2, h3, h4⟩
    simp only [sort.prefixes_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, by rw [h2]; simp; omega, h3, h4⟩

theorem children_spec (i : core.marker.Copy W) (c : sort.Counts W) (m : Usize) {B : ℕ} (h : Small (2 ^ 16) B (cOf c)) (hm : m.val ≤ 6) :
    sort.children i c m ⦃ r => r.val.map cOf = (List.range m.val).map ((cOf c).child m.val) ⦄ := by
  have := usize_big
  unfold sort.children sort.children_loop
  refine index_loop _ (fun k x => x.val.map cOf = (List.range k).map ((cOf c).child m.val)) _ 0#usize m _ (by simp) (by simp) ?_ ?_
  · intro k it it' out hk e ho
    have hl : out.val.length = k.val := by simpa using congrArg List.length ho
    simp only [sort.children_loop.body, e, bind_tc_ok]
    step with child_spec i c m k h hm hk as ⟨a, ha⟩
    step as ⟨o, ho'⟩
    exact ⟨_, rfl, by simp [ho', ho, ha, List.range_succ]⟩
  · intro it it' out e ho
    simp only [sort.children_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, ho⟩

/-- The prefixes of each level: as many as the level has children. -/
def Levels (s : Shape) (B : ℕ) (l : List (List (Counts W))) : Prop :=
  l.length = s.levels ∧ ∀ i (h : i < l.length), l[i].length = s.fans[i]! ∧ AllSmall (2 ^ 16) B l[i]

theorem upward_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (sh : profile.Shape) (hs : Fine (.of sh)) (b : sort.Counts W)
    {B : ℕ} {r : List (List (Counts W)) × Counts W} (h : Small 6 B (cOf b)) (run : G.upward (.of sh) (cOf b) s = some (r, t)) :
    sort.upward I c sh b ⦃ x c' => cLists x.1.val = r.1 ∧ cOf x.2 = r.2 ∧ Levels (.of sh) B r.1 ∧ Small (2 ^ 16) B r.2 ∧ R c' t ⦄ := by
  have := usize_big
  have hlev : sh.levels.val ≤ 4 := hs.levels
  unfold sort.upward sort.upward_loop
  refine spec_bind (range_follows _ _ (fun k x y t => cLists x.2.2.val = y.1 ∧ cOf x.2.1 = y.2 ∧ y.1.length = k ∧
    (∀ i (h : i < y.1.length), y.1[i].length = (Shape.of sh).fans[i]! ∧ AllSmall (2 ^ 16) B y.1[i]) ∧ Small (6 ^ (k + 1)) B y.2 ∧ R x.1 t)
    (fun x => cLists x.2.2.val = r.1 ∧ cOf x.2.1 = r.2 ∧ Levels (.of sh) B r.1 ∧ Small (2 ^ 16) B r.2 ∧ R x.1 t)
    sh.levels _ rfl run ⟨rfl, rfl, rfl, nofun, h, hR⟩ ?_ ?_) ?_
  · rintro i it it' ⟨c, nodes, out⟩ ⟨y1, y2⟩ t z u hi e ⟨rfl, rfl, hlen, hall, hsm, hR⟩ run
    have hi : i.val < sh.levels.val := hi
    simp only [run_bind, run_entry, run_pure] at run
    obtain ⟨l, u', run, _, _, ⟨hm, e1⟩, e2⟩ := run
    cases e1; cases e2
    have hlen : out.val.length = i.val := by simpa [cLists] using hlen
    have hpow : 6 ^ (i.val + 1 + 1) ≤ 2 ^ 16 := (Nat.pow_le_pow_right (by omega) (show i.val + 1 + 1 ≤ 5 by omega)).trans (by norm_num)
    have hpow' : 6 ^ (i.val + 1) * 6 = 6 ^ (i.val + 1 + 1) := (pow_succ _ _).symm
    simp only [sort.upward_loop.body, e, bind_tc_ok]
    step as ⟨m, hm'⟩
    have em : (Shape.of sh).fans[i.val]! = m.val := by rw [hm']; exact nats_get (by simp; omega)
    have hf := hs.fans i.val (by show _ ≤ sh.levels.val; omega)
    rw [em] at run hf hm
    step with children_spec I.coremarkerCopyInst nodes m (hsm.mono (by omega) le_rfl) hf.2 as ⟨v, hv⟩
    step as ⟨i1, hi1⟩
    step as ⟨cap, hcap⟩
    have ecap : (Shape.of sh).caps[i.val + 1]! = cap.val := by rw [hcap, ← hi1]; exact nats_get (by simp; omega)
    have hc := hs.caps (i.val + 1) (by omega)
    rw [ecap] at run hc
    step as ⟨v1, hv1⟩
    have ev1 : nats (alloc.vec.Vec.deref v1).val = List.replicate m.val cap.val := by simp [nats, hv1]
    have lv : v.val.length = m.val := by simpa using congrArg List.length hv
    have hch : AllSmall (6 ^ (i.val + 1 + 1)) B ((alloc.vec.Vec.deref v).val.map cOf) := by
      intro x hx
      rw [deref_val, hv] at hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      exact (hsm.child (List.mem_range.1 hk)).mono (hpow' ▸ Nat.mul_le_mul_left _ hf.2) le_rfl
    step with prefixes_spec hT hR (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref v1) hch hpow (by simp [lv, hv1]) (by simp; omega)
      (by intro k hk; rw [ev1]; have hk : k < m.val := by simpa [hv1] using hk
          simpa [hk] using hc) (by rw [ev1, deref_val, hv]; exact run) as ⟨sums, c', hsums, hl, hsm', hR'⟩
    have hl : l.length = m.val := by simpa [lv] using hl
    have hl' : sums.val.length = m.val := by rw [← hl, ← hsums]; simp
    step as ⟨i3, hi3⟩
    step as ⟨n1, hn1⟩
    step as ⟨o, ho⟩
    subst hsums
    refine ⟨_, rfl, by simp [cLists, ho], by simp [hn1, hi3, em], by simp [cLists, hlen], ?_, hsm' _ (List.getElem_mem _), hR'⟩
    intro k hk
    by_cases hk' : k < (cLists out.val).length
    · simpa only [List.getElem_append_left hk'] using hall k hk'
    · have ek : k = i.val := by simp [cLists, hlen] at hk hk'; omega
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_singleton]
      exact ⟨by rw [ek, em]; exact hl, fun x hx => (hsm' x hx).mono hpow le_rfl⟩
  · rintro it it' ⟨c, nodes, out⟩ e ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [sort.upward_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, h2, ⟨h3, h4⟩, h5.mono ((Nat.pow_le_pow_right (by omega) (show sh.levels.val + 1 ≤ 5 by omega)).trans (by norm_num))
      le_rfl, h6⟩
  · rintro ⟨c1, nodes, out⟩ h
    simpa using h

theorem runs_append (a b : List (W × Usize × Usize)) : runs (a ++ b) = runs a ++ runs b := by simp [runs]
theorem runs_length (a : List (W × Usize × Usize)) : (runs a).length = a.length := by simp [runs]

theorem entry_of_each_spec (i : core.marker.Copy W) (out : alloc.vec.Vec (W × Usize × Usize)) (l : Slice (sort.Counts W)) (e : Usize)
    (zeros : W) (h : AllSmall (2 ^ 16) (2 ^ 25) (l.val.map cOf)) (hl : out.val.length + l.val.length < 2 ^ 32) :
    sort.entry_of_each i out l e zeros ⦃ r => runs r.val = runs out.val ++ (l.val.map cOf).map (·.entry e.val 0 zeros) ⦄ := by
  have := usize_big
  unfold sort.entry_of_each sort.entry_of_each_loop
  refine index_loop _ (fun k x => runs x.val = runs out.val ++ ((l.val.take k).map cOf).map (·.entry e.val 0 zeros)) _ 0#usize _ _
    (by simp) (by simp) ?_ ?_
  · intro k it it' x hk e' hx
    have hk : k.val < l.val.length := by simpa using hk
    have hl' : x.val.length = out.val.length + k.val := by
      have := congrArg List.length hx; simp [runs_length] at this; omega
    simp only [sort.entry_of_each_loop.body, e', bind_tc_ok]
    step as ⟨a, ha⟩
    step with entry_spec i a e 0#usize zeros (h _ (List.mem_map_of_mem (ha ▸ List.getElem_mem _))) (by simp) as ⟨y, hy⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [ho, runs_append, hx, hy, List.take_succ_eq_append_getElem hk, ← ha]; simp only [List.map_append, List.append_assoc]; rfl⟩
  · intro it it' x e' hx
    simp only [sort.entry_of_each_loop.body, e', bind_tc_ok]
    exact ⟨_, rfl, by simpa using hx⟩

theorem entries_spec (i : core.marker.Copy W) (l : Slice (sort.Counts W)) (len : Usize) (zeros : W)
    (h : AllSmall (2 ^ 16) (2 ^ 25) (l.val.map cOf)) (hl : l.val.length ≤ 64) (hlen : len.val ≤ 64) :
    sort.entries i l len zeros ⦃ r => runs r.val = Counts.entries (l.val.map cOf) len.val zeros ⦄ := by
  unfold sort.entries sort.entries_loop
  refine index_loop _ (fun k x => runs x.val = Counts.entries (l.val.map cOf) k zeros ∧ x.val.length ≤ 64 * k) _ 0#usize _ _
    (by simp) (by simp [Counts.entries, runs]) ?_ ?_
  · rintro k it it' x hk e ⟨hx, hx'⟩
    simp only [sort.entries_loop.body, e, bind_tc_ok]
    step with entry_of_each_spec i x l k zeros h (by omega) as ⟨o, ho⟩
    refine ⟨_, rfl, by rw [ho, hx]; simp [Counts.entries, List.range_succ], ?_⟩
    have := congrArg List.length ho
    simp [runs_length] at this; omega
  · rintro it it' x e ⟨hx, -⟩
    simp only [sort.entries_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hx⟩
end Refine.Yedoma.Proof.Sorting
