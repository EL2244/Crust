import Refine.SeedEngineFirm.Proof.Sweep.Pass
/-! # A pass gives the sums of all jobs -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.sweep (Sums Work Course Broad Derived)
open Common (Bytes)

instance : Inhabited Drawn := ⟨⟨default, Array.repeat _ ⟨default⟩, Array.repeat _ ⟨default⟩⟩⟩
theorem Cells.subset {ι : Type} {m p c len : ℕ} {a : List U64} {b : List U32} {I I' : Finset ι} {w : ι → Weights} {x : ι → ℕ → ℕ} (hI : I' ⊆ I)
    (h0 : ∀ r ∈ I, r ∉ I' → ∀ u, x r u = 0) (h : Cells m p c len a b I w x) : Cells m p c len a b I' w x := by
  have e {R : Type} [CommRing R] (f : ι → R) (j : ℕ) : ∑ r ∈ I', f r * x r j = ∑ r ∈ I, f r * x r j := sum_subset hI fun r h1 h2 => by simp [h0 r h1 h2]
  have e' (f : ι → K) (j : ℕ) : ∑ r ∈ I', f r * bitOf (x r) j = ∑ r ∈ I, f r * bitOf (x r) j := sum_subset hI fun r h1 h2 => by simp [bitOf, h0 r h1 h2]
  match c with
  | 0 | 1 | 2 | 3 | c + 4 => simpa only [Cells, e, e'] using h
theorem meets_lt {k : keys.Keys} (hk : Seeded k) (meets : U32) {i : ℕ} (hi : i < k.sets.val.length) :
    meetsAt k meets.val i < if meets = 0#u32 then 1 else k.terms.f.val + 1 := by
  unfold meetsAt
  split
  · subst meets; simp [members]
  · have : (nats k.sets.val)[i]! ∈ sets k.terms.n.val k.terms.f.val (2 ^ k.me.val) := hk.2 ▸ get_of_all (fun _ h => h) (by simpa using hi)
    rw [← (mem_sets.1 this).2.1]
    exact Nat.lt_succ_of_le (card_le_card fun u hu => by simp only [mem_members, Nat.testBit_and, Bool.and_eq_true] at hu ⊢; tauto)

theorem sweeps : Sweeps := by
  intro W X aes A k label start nm meets T jobs f s m hk hs hT h1 h2
  have := umax W
  have rv := run_val
  have hT' : ∀ a < T.val.length, IsTable m k.terms.n.val T.val[a]! (f a) := fun a ha => by rw [getElem!_pos T.val a ha]; exact h1 a ha
  have hJ : ∀ j < jobs.val.length, jobs.val[j]!.table.val < T.val.length ∧ JobOk k meets.val jobs.val[j]! (f jobs.val[j]!.table.val) (s j) := fun j hj => by
    rw [getElem!_pos jobs.val j hj]; exact h2 j hj
  have hn := hk.1.valid.2.2.1
  have hf := hk.1.valid.2.1
  let w (j i : ℕ) := prodOn (members (nats k.sets.val)[i]!) (f jobs.val[j]!.table.val)
  let x (j i : ℕ) := seedRow jobs.val[j]! (meetsAt k meets.val i) (unitAt aes k.terms.long (streamKey label k (bytes nm.val) i) jobs.val[j]!.class.val)
  unfold firm.sweep.sweep
  refine spec_bind (small_spec _ hk.1.valid) fun e he => spec_bind (small_spec _ hk.1.valid) fun e' he' => spec_bind (logs_spec he') fun L hL =>
    spec_bind (empty_spec (s := s) (w := w) (x := x) W he hL fun j hj => sized_of (hJ j hj).2) fun ⟨sums, most⟩ ⟨a0, hm⟩ =>
    spec_bind (Pₘ := fun c : Usize => c.val = if 0 < most.val then T.val.length else 0) (by split <;> simp_all) fun c ec =>
    spec_bind (broads_spec he T hT' (by omega) c (by split at ec <;> omega)) fun B ⟨lB, hB⟩ =>
    spec_bind (Pₘ := fun c : Usize => c.val = if meets = 0#u32 then 1 else k.terms.f.val + 1) (by split; simp; step*) fun wd ew =>
    spec_bind (layout_spec W (all_of_get fun j hj => sized_of (hJ j hj).2) wd (by split at ew <;> omega)) fun lay hl =>
    spec_bind (reader_new_spec _) fun rd hr => spec_bind (fromElem_spec _ _ (array_clone _) _) fun v hv => ?_
  have := hl.sizes
  simp only [z_new, bind_tc_ok]
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  refine spec_bind (fromElem_spec _ _ rfl _) fun v1 hv1 => spec_bind (fromElem_spec _ _ rfl _) fun v2 hv2 => spec_bind (fromElem_spec _ _ rfl _) fun v3 hv3 =>
    spec_bind (fromElem_spec _ _ rfl _) fun v4 hv4 => spec_bind states_new_spec fun st _ => spec_bind (once_spec _ meets) fun once ho => ?_
  generalize eC : (⟨e, L, k.terms.long, meets, once, B, lay⟩ : Course) = C
  have F : Fixed m C jobs.val T.val.length most.val wd.val s := eC ▸ ⟨⟨he, hL⟩, ho, hl, fun j hj => ⟨sized_of (hJ j hj).2, (hJ j hj).1, (hJ j hj).2.step,
    (hJ j hj).2.sizes.2.2.2.2.2, fun d => ⟨by have := hm j hj d; have := (sized_of (hJ j hj).2).len; rw [lB, ec, if_pos (by omega)], hm j hj d⟩⟩⟩
  have el : C.long = k.terms.long ∧ C.meets = meets ∧ C.e = e ∧ C.broad = B ∧ C.layout = lay := by simp [← eC]
  refine spec_bind (Pₘ := fun y : Work × Derived => ∃ c, Accs m jobs.val s w x
    (fun j => (range k.sets.val.length).filter fun i => InFamily jobs.val[j]!.family (nats k.sets.val)[i]!) c (2 ^ 22) y.1.sums.val) ?_ fun ⟨work, _⟩ ⟨c, h⟩ => ?_
  · unfold firm.sweep.pass
    refine spec_bind (used_spec fun j hj => (hJ j hj).2.sizes.2.2.2.2.2) fun used hu => ?_
    have lu : used.val.length ≤ 2 ^ 22 := by
      have := (congrArg List.length hu).trans_le (List.length_filter_le ..)
      have := hk.1.sets.1
      simp at *; omega
    have nd : (nats used.val).Nodup := hu ▸ List.nodup_range.filter _
    have lt : ∀ a ∈ used.val, a.val < k.sets.val.length := fun a ha => by
      have : a.val ∈ nats used.val := List.mem_map_of_mem ha
      exact List.mem_range.1 (List.mem_filter.1 (hu ▸ this)).1
    unfold firm.sweep.pass_loop
    refine index_loop _ (fun n (y : Work × Derived) => HasKeys label k (bytes nm.val) used.val y.2 n ∧ Room C jobs.val.length T.val.length most.val y.1 ∧
      Accs m jobs.val s w x (fun j => (range k.sets.val.length).filter fun i => i ∈ (nats used.val).take n ∧ InFamily jobs.val[j]!.family (nats k.sets.val)[i]!)
        (n % spanOf ·) n y.1.sums.val) _ _ _ _ (by simp) ⟨⟨hs, by simp⟩, ⟨el.1 ▸ hr, a0.1, by simp [hv, el], by simp [hv1, e4, e3, e2, rv, el], by simp [hv2],
          by simp [hv3], by simp [hv4, el]⟩, by simpa using a0⟩ ?_ ?_
    · rintro n it it' ⟨y, d⟩ hn' nx ⟨g1, g2, g3⟩
      have hn' : n.val < used.val.length := hn'
      simp only [firm.sweep.pass_loop.body, nx, bind_tc_ok, z_read]
      refine spec_bind (turn_keys W hk.1 nm used.deref (by simpa using lt) n (by simpa using hn') (by simpa using lu) d (by simpa using g1)) fun d' hd =>
        spec_bind (cell_spec used n hn') fun i ei => spec_bind (cell_spec k.sets i (ei ▸ get_of_all lt hn')) fun U eU => ?_
      have l4 := lanes_val
      step as ⟨p, ep⟩
      rw [l4] at ep
      refine spec_bind (Residue.at_spec _ p (by simp; omega)) fun key ek => ?_
      rw [deref_val] at hd
      have li : i.val < k.sets.val.length := ei ▸ get_of_all lt hn'
      have ek : bytes key.val = streamKey label k (bytes nm.val) i.val := by rw [ek, ep, hd.2 _ hn' (by omega) (by omega), ei]
      have eU : U.val = (nats k.sets.val)[i.val]! := by rw [eU, Gr.nats_at]
      have mem : U.val ∈ nats k.sets.val := eU ▸ get_of_all (fun _ h => h) (by simpa using li)
      have hn'' : n.val < (nats used.val).length := by simpa using hn'
      have tk : (nats used.val).take (n.val + 1) = (nats used.val).take n.val ++ [i.val] := by
        rw [List.take_succ_eq_append_getElem hn'', ← getElem!_pos _ n.val hn'', Gr.nats_at, ei]
      have new : i.val ∉ (nats used.val).take n.val := fun c => (List.nodup_append.1 (tk ▸ nd.sublist (List.take_sublist ..))).2.2 _ c _ (by simp) rfl
      refine spec_bind (seed_spec (i := i.val) W A T F hT' (by simpa only [el, lB] using hB) n U (hk.1.sets.2 _ mem) (t := meetsAt k meets.val i.val)
        (by rw [el.2.1, eU, meetsAt]) (ew ▸ meets_lt hk meets li) key ⟨fun j hj => ⟨by simp only [w, eU], by simp only [x, el, ek],
          fun c d => ((hJ j hj).2.units c).imp_right fun g => g _ mem d⟩⟩ (fun j => by simp [new]) (by omega) y g2 g3) fun y' ⟨p1, p2⟩ =>
        (spec_ok _).2 ⟨_, rfl, hd, p1, ?_⟩
      convert p2 using 2 with j
      ext a
      rw [tk, eU]
      split <;> simp only [mem_filter, mem_insert, mem_range, List.mem_append, List.mem_singleton] <;> grind
    · rintro it it' ⟨y, d⟩ nx ⟨_, _, g3⟩
      simp only [firm.sweep.pass_loop.body, nx, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, (used.len.val % spanOf ·), g3.1, fun j hj => ?_⟩
      convert (g3.2 j hj).mono (.inr (.inr le_rfl)) lu using 1
      ext a
      rw [List.take_of_length_le (by simp), hu]
      simp only [mem_filter, mem_range, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h => ⟨h.1, ⟨h.1, j, hj, h.2⟩, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have := jobs.property
  unfold firm.sweep.drawn firm.sweep.drawn_loop
  refine spec_mono (fill_list _ (fun j D => HoldsSums m jobs.val[j]!.class.val (len0 jobs.val[j]!) jobs.val[j]!.own D (rowsOf k meets.val jobs.val[j]!)
    (fun r => w j r.1 * s j ^ r.2) fun r => x j r.1 r.2) _ _ rfl ?_ ?_) fun r ⟨l, g⟩ => ⟨l, fun j hj hj' => ?_⟩
  · intro j it it' y hj nx l
    have hj : j.val < jobs.val.length := hj
    have S := sized_of (hJ _ hj).2
    simp only [firm.sweep.drawn_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice jobs j hj) fun J eJ => spec_bind (at_slice _ j (by rw [deref_val, h.1]; exact hj)) fun Z eZ => ?_
    subst eJ
    refine spec_bind (drawn_spec W he hL S (hJ _ hj).2.step (by rw [eZ, deref_val]; exact h.2 _ hj)) fun D hD => ?_
    step as ⟨y', hy⟩
    rw [holds_iff S.own] at hD
    have sub : rowsOf k meets.val jobs.val[j.val]! ⊆ (range k.sets.val.length).filter (fun i => InFamily jobs.val[j.val]!.family (nats k.sets.val)[i]!) ×ˢ
        range (rows jobs.val[j.val]!) := fun r hr => by simp only [rowsOf, mem_filter, mem_product, rows] at hr ⊢; tauto
    have out : ∀ r ∈ (range k.sets.val.length).filter (fun i => InFamily jobs.val[j.val]!.family (nats k.sets.val)[i]!) ×ˢ range (rows jobs.val[j.val]!),
        r ∉ rowsOf k meets.val jobs.val[j.val]! → ∀ u, x j.val r.1 r.2 u = 0 := fun r h1 h2 u => seedRow_past _ (by
      simp only [rowsOf, mem_filter, mem_product, rows] at h1 h2 ⊢
      exact le_of_not_gt fun c => h2 ⟨⟨h1.1.1, h1.2⟩, h1.1.2, c⟩) u
    exact ⟨_, _, rfl, hy, (holds_iff S.own).2 ⟨hD.1, hD.2.1.subset sub out, fun o => (hD.2.2 o).subset sub out⟩⟩
  · intro it it' y nx
    simp only [firm.sweep.drawn_loop.body, nx, bind_tc_ok]; rfl
  · have := g j hj
    simp only [w, x, getElem!_pos jobs.val j hj, getElem!_pos r.val j hj'] at this
    exact this

end Refine.SeedEngineFirm.Proof.Pass
