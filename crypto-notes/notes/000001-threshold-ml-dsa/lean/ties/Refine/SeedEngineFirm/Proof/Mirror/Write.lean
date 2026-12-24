import Refine.SeedEngineFirm.Proof.Mirror.Cover
/-! # Single lanes of drawn residues -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.mirror (Mirror)
namespace Mirror
variable {M : Mirror} {g : Glass}

theorem write_code (d : store.Data) (x : Slice U32) (a c : Usize) (all : List U32)
    (h : (∃ v, d = .Residues v ∧ v.val = all) ∨ d = .None ∧ x.val ≠ [] ∧ all = List.replicate c.val 0#u32) (ha : a.val + x.val.length ≤ all.length) :
    firm.mirror.write d x a c ⦃ r => ∃ v, r = .Residues v ∧ v.val = all.setSlice! a.val x.val ⦄ := by
  unfold firm.mirror.write
  refine spec_bind (is_some_spec d) fun b hb => spec_bind (Pₘ := fun e => ∃ v, e = .Residues v ∧ v.val = all) ?_ ?_
  · obtain ⟨v, rfl, e⟩ | ⟨rfl, ne, e⟩ := h
    · rw [if_pos (by simpa using hb)]; exact (spec_ok _).2 ⟨v, rfl, e⟩
    · rw [if_neg (by simpa using hb)]
      step as ⟨b1, h1⟩
      rw [if_neg (by simpa [h1] using ne)]
      exact spec_bind (fromElem_spec _ _ rfl _) fun v hv => (spec_ok _).2 ⟨v, rfl, e ▸ hv⟩
  · rintro _ ⟨v, rfl, rfl⟩
    have := v.property
    dsimp only
    step as ⟨i, hi⟩
    step as ⟨s, back, h1, h2, h3⟩
    have : s.length = x.length := by rw [h2, hi]; simp
    step as ⟨s1, h4⟩
    exact ⟨back s1, rfl, by rw [h3, vec_setSlice, h4]⟩
theorem laid {R : Type} [Zero R] (φ : U32 → R) {G : U32 → Prop} {all z : List U32} {l o : List R} {a n c : ℕ} (h1 : all.length = c)
    (h2 : ∀ x ∈ all, G x) (h3 : ∀ i (h : i < all.length), φ all[i] = o.getD i 0) (h4 : z.length = n) (h5 : ∀ x ∈ z, G x)
    (h6 : (l.drop a).take n = z.map φ) (h7 : a + n ≤ c) : (all.setSlice! a z).length = c ∧ (∀ x ∈ all.setSlice! a z, G x) ∧
      (all.setSlice! a z).map φ = (List.range c).map fun i => @ite _ (a ≤ i ∧ i < a + n) (propDecidable _) (l.getD i 0) (o.getD i 0) := by
  have e : all.setSlice! a z = all.take a ++ z ++ all.drop (a + n) := by
    simp only [List.setSlice!, h1, h4, min_eq_left (show n ≤ c - a by omega)]; rw [← h4, List.take_length]
  have len : (all.setSlice! a z).length = c := by simp [e]; omega
  refine ⟨len, fun x hx => ?_, List.ext_getElem (by rw [List.length_map, len]; simp) fun i k1 k2 => ?_⟩
  · simp only [e, List.mem_append] at hx
    exact hx.elim (·.elim (fun m => h2 x (List.mem_of_mem_take m)) (h5 x)) fun m => h2 x (List.mem_of_mem_drop m)
  · have : i < c := by simpa using k2
    have la : (all.take a).length = a := by simp; omega
    simp only [e, List.getElem_map, List.getElem_range, List.getElem_append, List.length_append, la, h4, List.getElem_take, List.getElem_drop]
    split_ifs <;> try omega
    · exact h3 ..
    · have := congrArg (·[i - a]?) h6
      simp only [List.getElem?_take, List.getElem?_drop, show i - a < n by omega, if_true, show a + (i - a) = i by omega, List.getElem?_map,
        List.getElem?_eq_getElem (show i - a < z.length by omega), Option.map_some] at this
      simp [List.getD_eq_getElem?_getD, this]
    · rw [h3]; congr 1; omega
theorem write_spec {m p ring old new d'} (d : store.Data) (x : Slice U32) (a c : Usize) {n : ℕ} (hr : ring = .Residue ∨ ring = .Short)
    (hd : IsVec m p ring c.val d old) (hx : IsVec m p ring n d' (lanesOf a.val n new)) (e : x.val = residuesIn d') (h0 : 0 < n) (ha : a.val + n ≤ c.val) :
    firm.mirror.write d x a c ⦃ r => IsVec m p ring c.val r (patched (fun i => a.val ≤ i ∧ i < a.val + n) c.val new old) ⦄ := by
  by_cases t : (lanesOf a.val n new).There
  swap
  · obtain ⟨rfl, -⟩ := Terms.none_of hx t
    have same : patched (fun i => a.val ≤ i ∧ i < a.val + n) c.val new old = old := by cases new <;> simp_all [patched, lanesOf, Vec.There]
    rw [same]
    by_cases u : old.There
    · obtain ⟨v, rfl, l⟩ : ∃ v, d = .Residues v ∧ v.val.length = c.val := by
        rcases hr with rfl | rfl
        · obtain ⟨v, e1, -, e2, -⟩ := hd.residue u; exact ⟨v, e1, e2⟩
        · obtain ⟨v, e1, -, e2, -⟩ := hd.ten u; exact ⟨v, e1, e2⟩
      refine spec_mono (write_code _ x a c v.val (.inl ⟨v, rfl, rfl⟩) (by simp [e, residuesIn]; omega)) ?_
      rintro _ ⟨v', rfl, e'⟩
      rwa [alloc.vec.Vec.ext v' v (by simp [e', e, residuesIn, List.setSlice!])]
    · obtain ⟨rfl, rfl⟩ := Terms.none_of hd u
      simp [firm.mirror.write, store.Data.is_some, core.slice.Slice.is_empty, e, residuesIn]
  have zero {R : Type} [Zero R] {φ : U32 → R} {z} (h : φ z = 0) (i) (hi : i < (List.replicate c.val z).length) :
      φ (List.replicate c.val z)[i] = ([] : List R).getD i 0 := by simp [h]
  have read {R : Type} [Zero R] (φ : U32 → R) (v : List U32) (i) (hi : i < v.length) : φ v[i] = (v.map φ).getD i 0 := by simp [hi]
  rcases hr with rfl | rfl
  · obtain ⟨z, rfl, z1, z2, z3⟩ := hx.residue t
    obtain ⟨l, rfl, z4⟩ : ∃ l, new = .q l ∧ (l.drop a.val).take n = z.val.map res := by cases new <;> simp_all [lanesOf]
    have ne : x.val ≠ [] := by rw [e, ← List.length_pos_iff]; exact z2 ▸ h0
    by_cases u : old.There
    · obtain ⟨v, rfl, rfl, v2, v3⟩ := hd.residue u
      refine spec_mono (write_code _ x a c v.val (.inl ⟨v, rfl, rfl⟩) (by rw [e, v2]; exact z2 ▸ ha)) ?_
      rintro _ ⟨r, rfl, er⟩
      exact ⟨rfl, er ▸ e ▸ laid res v2 v3 (read res _) z2 z3 z4 ha⟩
    · obtain ⟨rfl, rfl⟩ := Terms.none_of hd u
      refine spec_mono (write_code _ x a c _ (.inr ⟨rfl, ne, rfl⟩) (by rw [e, List.length_replicate]; exact z2 ▸ ha)) ?_
      rintro _ ⟨r, rfl, er⟩
      exact ⟨rfl, er ▸ e ▸ laid res (by simp) (fun x hx => by rw [List.eq_of_mem_replicate hx]; decide) (zero (by simp [res])) z2 z3 z4 ha⟩
  · obtain ⟨z, rfl, z1, z2, z3⟩ := hx.ten t
    obtain ⟨l, rfl, z4⟩ : ∃ l, new = .ten l ∧ (l.drop a.val).take n = z.val.map resS := by cases new <;> simp_all [lanesOf]
    have ne : x.val ≠ [] := by rw [e, ← List.length_pos_iff]; exact z2 ▸ h0
    by_cases u : old.There
    · obtain ⟨v, rfl, rfl, v2, v3⟩ := hd.ten u
      refine spec_mono (write_code _ x a c v.val (.inl ⟨v, rfl, rfl⟩) (by rw [e, v2]; exact z2 ▸ ha)) ?_
      rintro _ ⟨r, rfl, er⟩
      exact ⟨rfl, er ▸ e ▸ laid resS v2 v3 (read resS _) z2 z3 z4 ha⟩
    · obtain ⟨rfl, rfl⟩ := Terms.none_of hd u
      refine spec_mono (write_code _ x a c _ (.inr ⟨rfl, ne, rfl⟩) (by rw [e, List.length_replicate]; exact z2 ▸ ha)) ?_
      rintro _ ⟨r, rfl, er⟩
      exact ⟨rfl, er ▸ e ▸ laid resS (by simp) (fun x hx => by rw [List.eq_of_mem_replicate hx]; decide) (zero (by simp [resS])) z2 z3 z4 ha⟩

theorem patched_twice (C D : ℕ → Prop) (c new old) : patched D c new (patched C c new old) = patched (fun i => C i ∨ D i) c new old := by
  cases new <;> simp only [patched, Vec.qs, Vec.ss] <;> congr 1 <;> refine List.map_congr_left fun i hi => ?_ <;>
    by_cases a : C i <;> by_cases b : D i <;> simp [a, b, List.getD_eq_getElem?_getD, List.mem_range.1 hi]
/-- The vectors after the runs Z are written. -/
def written (P : Plan) (Z : List Piece) (new old : ℕ → Vec) (w : ℕ) : Vec :=
  if ∃ z ∈ Z, z.2.val = w then patched (Cov Z w) (node P w).count.val (new (maskOr P w)) (old w) else old w
theorem written_snoc (P Z z new old) : written P (Z ++ [z]) new old = Function.update (written P Z new old) z.2.val
    (patched z.Has (node P z.2.val).count.val (new (maskOr P z.2.val)) (written P Z new old z.2.val)) := by
  funext w
  by_cases c : w = z.2.val
  · subst c
    rw [Function.update_self, written, if_pos ⟨z, by simp, rfl⟩, written]
    split
    · rw [patched_twice]; congr 1; funext i; simp [cov_snoc]
    · rename_i no
      congr 1; funext i
      have : ¬ Cov Z z.2.val i := fun ⟨y, m, e, _⟩ => no ⟨y, m, e⟩
      simp [cov_snoc, this]
  · have : Cov (Z ++ [z]) w = Cov Z w := by funext i; simp [cov_snoc, Ne.symm c]
    simp [Function.update_of_ne c, written, this, or_and_right, exists_or, Ne.symm c]
def wrote (g : Glass) (Z : List Piece) (y : Mem) : Glass :=
  { g with mem.points := written g.plan Z y.points g.mem.points, mem.values := written g.plan Z y.values g.mem.values }
/-- The vectors for a run, which lies in a wire of residues. -/
def Brings (P : Plan) (y : Mem) (z : Piece) (d : store.Data × store.Data) : Prop := let n := node P z.2.val; let a := z.1.2.1.val; let c := z.1.2.2.val
  z.2.val < P.nodes.val.length ∧ (n.ring = .Residue ∨ n.ring = .Short) ∧ 0 < c ∧ a + c ≤ n.count.val ∧
    IsVec (deg P) (deg P) n.ring c d.1 (lanesOf a c (y.points (maskOr P z.2.val))) ∧ IsVec (deg P) 1 n.ring c d.2 (lanesOf a c (y.values (maskOr P z.2.val)))
theorem write_all_spec (h : IsMirror M g) (runs : Slice (Wire × Usize × Usize)) (to' : Slice Usize) (drawn : Slice (store.Data × store.Data))
    {Z : List Piece} {y : Mem} (h1 : runs.val = Z.map (·.1)) (h2 : to'.val = Z.map (·.2)) (h3 : List.Forall₂ (Brings g.plan y) Z drawn.val) :
    firm.mirror.Mirror.write_all M runs to' drawn ⦃ M' => IsMirror M' (wrote g Z y) ∧ M'.provers = M.provers ∧ M'.words = M.words ⦄ := by
  unfold firm.mirror.Mirror.write_all firm.mirror.Mirror.write_all_loop
  have len := h3.length_eq
  refine index_loop _ (fun k (M' : Mirror) => IsMirror M' (wrote g (Z.take k) y) ∧ M'.provers = M.provers ∧ M'.words = M.words) _ _ _ _ (by simp)
    ⟨by simpa [wrote, show ∀ a b, written g.plan [] a b = b from fun a b => funext fun w => if_neg (by simp)] using h, rfl, rfl⟩ ?_ ?_
  · rintro i it it' M1 hi e ⟨k1, k2, k3⟩
    have hi : i.val < Z.length := by simpa [len] using hi
    have : i.val < runs.val.length := by simpa [h1] using hi
    have : i.val < to'.val.length := by simpa [h2] using hi
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := (List.forall₂_iff_get.1 h3).2 i.val hi (len ▸ hi)
    simp only [firm.mirror.Mirror.write_all_loop.body, e, bind_tc_ok]
    step as ⟨w, ew⟩
    step as ⟨u, a, c, ea⟩
    step as ⟨d, ed⟩
    obtain ⟨d1, d2⟩ := d
    have ez : Z[i.val] = ((u, a, c), w) := by simp [ew, ea, h1, h2]
    simp only [List.get_eq_getElem, ez, ← ed] at b1 b2 b3 b4 b5 b6
    have p := point_of k1 b1
    have q := value_of k1 b1
    have lp : w.val < M1.store.points.val.length := points_len k1 ▸ b1
    have lv : w.val < M1.store.values.val.length := values_len k1 ▸ b1
    rw [getElem!_pos M1.store.points.val _ lp] at p
    rw [getElem!_pos M1.store.values.val _ lv] at q
    simp only [firm.mirror.Mirror.write, node_read k1 b1, bind_tc_ok, bind_assoc, bent_count]
    refine write_in _ w lp fun back hb => ?_
    simp only [uncurry_apply_pair, bind_assoc]
    refine spec_bind (Batch.Proof.residues_spec d1) fun s hs => spec_bind (write_spec _ s a _ b2 p b5 hs b3 b4) fun r1 e1 => write_in _ w lv fun back1 hb1 => ?_
    simp only [uncurry_apply_pair, bind_assoc]
    refine spec_bind (Batch.Proof.residues_spec d2) fun s hs => spec_bind (write_spec _ s a _ b2 q b6 hs b3 b4) fun r2 e2 => ?_
    simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, k2, k3⟩
    rw [List.take_succ_eq_append_getElem hi, ez, wrote, written_snoc, written_snoc]
    exact set_value (set_point k1 e1 (hb _) (width e1 (by rcases b2 with c | c <;> simp [show (node (wrote ..).plan _).ring = _ from c]))) e2 (hb1 _)
  · rintro it it' M1 e k
    simp only [firm.mirror.Mirror.write_all_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [← len] using k⟩
theorem wrote_eq {L L' Z} (h : Covers g.plan L' Z) (p : L'.Perm L) (y) : wrote g Z y = g.probed L y := by
  have c (w) : Cov Z w = Close L w := by funext i; simp only [h.lanes, Close, p.mem_iff]
  have e (w) : (∃ z ∈ Z, z.2.val = w) ↔ ∃ a, (w, a) ∈ L := ⟨fun ⟨z, m, e⟩ => by
    obtain ⟨a, -, k, -⟩ := (congrFun (c w) z.1.2.1.val).mp ⟨z, m, e, le_rfl, by have := (h.fits z m).2.1; omega⟩; exact ⟨a, k⟩,
    fun ⟨a, k⟩ => by obtain ⟨z, m, e, -⟩ := (congrFun (c w) a).mpr ⟨a, a, k, k, by omega⟩; exact ⟨z, m, e⟩⟩
  simp only [wrote, Glass.probed]
  congr 2 <;> funext w <;> simp only [written, c, e] <;> rfl

end Mirror
open Mirror

theorem laneCalls_holds : LaneCalls := by
  intro W X aes hA hX M g k names hP h hk
  refine ⟨fun wanted hl hw => ?_, runs_spec W hA hX hP h k names hk⟩
  obtain ⟨k1, k2⟩ := hk k rfl
  simp only [List.forall_mem_map] at hw ⊢
  unfold firm.mirror.Mirror.probe
  step with sort_spec wanted as ⟨s, s1, s2⟩
  step with cover_spec W hP h s s1 (fun a m => ⟨(hw a (s2.subset m)).1, (hw a (s2.subset m)).2.1⟩) as ⟨runs, to', good, Z, z1, z2, z3, z4, hg⟩
  simp only [s2.mem_iff, Mirror.Draws] at hg
  split
  · have yes := hg.1 ‹_›
    have from' (z) (m : z ∈ Z) : ∃ a ∈ wanted.val, a.1.val = z.2.val := by
      obtain ⟨a, -, k, -⟩ := (z4.lanes _ z.1.2.1.val).1 ⟨z, m, rfl, le_rfl, by have := (z4.fits z m).2.1; omega⟩
      obtain ⟨x, m, e⟩ := List.mem_map.1 k
      exact ⟨x, s2.subset m, (Prod.mk.inj e).1⟩
    have := s2.length_eq
    rw [plan_eq h]
    refine spec_bind ((probes_holds W X aes hA hX _ k names (bent_drawable hP.draws.1) k1 (by simpa using k2)).1 runs.deref (by simp [z1]; omega)
      fun r m => ?_) fun d hd => ?_
    · rw [deref_val, z1] at m
      obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
      obtain ⟨a, ma, ea⟩ := from' z mz
      obtain ⟨f1, f2, f3⟩ := z4.fits z mz
      have mk := mask_wire hP.framed (ea ▸ (hw a ma).1)
      rw [f1]
      exact run_ok hP mk.1 (ea ▸ (hw a ma).2.2) f2 (mk.2.2 ▸ f3)
    · rw [deref_val, z1, List.forall₂_map_right_iff] at hd
      refine spec_bind (write_all_spec h runs.deref to'.deref d.deref (Z := Z) (y := allDrawn aes g.plan k (names.val.map (bytes ·.val)))
        (by simpa using z1) (by simpa using z2) ?_) fun M' ⟨m1, m2⟩ => ?_
      · rw [deref_val]
        refine List.forall₂_iff_get.2 ⟨hd.length_eq.symm, fun i h1 h2 => ?_⟩
        have m := List.getElem_mem h1
        obtain ⟨a, ma, ea⟩ := from' _ m
        obtain ⟨f1, f2, f3⟩ := z4.fits _ m
        have mk := mask_wire hP.framed (ea ▸ (hw a ma).1)
        have run := (List.forall₂_iff_get.1 hd).2 i h2 h1
        simp only [IsRun, List.get_eq_getElem, bent_allDrawn, bent_deg, bent_ring, f1, mk.2.1] at run
        exact ⟨ea ▸ (hw a ma).1, by have := (yes.2 a ma).1; rwa [ea, mk.2.1] at this, f2, f3, run⟩
      · rw [wrote_eq z4 (s2.map _)] at m1
        exact (spec_ok _).2 ⟨iff_of_true rfl yes, by rwa [if_pos yes], m2.1, m2.2, s2, s1⟩
  · have no := mt hg.2 ‹_›
    exact (spec_ok _).2 ⟨iff_of_false (by simp) no, by rwa [if_neg no], rfl, rfl, s2, s1⟩

end Refine.SeedEngineFirm.Proof
