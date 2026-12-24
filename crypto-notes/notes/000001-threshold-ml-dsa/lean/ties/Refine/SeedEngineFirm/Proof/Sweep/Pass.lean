import Refine.SeedEngineFirm.Proof.Sweep.Turn
/-! # The pass over all seeds -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.firm.sweep (Sums Work Course Broad Derived)
open Common (Bytes)
variable {m tables most width n i : ℕ} {C : Course} {jobs : Slice Job} {s : ℕ → Weights} {w x wt nz} {I : ℕ → Finset ℕ}

instance : Inhabited Table := ⟨⟨default, default, default, alloc.vec.Vec.new _⟩⟩
instance : Inhabited Broad := ⟨⟨default, default, default⟩⟩
theorem weights_spec (T : Slice Table) {f : ℕ → ℕ → Weights} (h : ∀ a < T.val.length, IsTable m n T.val[a]! (f a)) (U : U32) (hU : U.val < 2 ^ n)
    (out : Slice (Usize × U32 × U32)) (ho : out.val.length = T.val.length) : firm.sweep.weights T U out ⦃ r => r.val.length = T.val.length ∧ ∀ a < T.val.length,
      ((∀ u ∈ members U.val, (f a u).k ≠ 0) → generator m ^ (r.val[a]!).1.val = (prodOn (members U.val) (f a)).k) ∧
        IsQ (r.val[a]!).2.1 (prodOn (members U.val) (f a)).q ∧ IsS (r.val[a]!).2.2 (prodOn (members U.val) (f a)).s ⦄ := by
  unfold firm.sweep.weights firm.sweep.weights_loop
  refine spec_mono (each_loop _ (fun a (v : Usize × U32 × U32) => ((∀ u ∈ members U.val, (f a u).k ≠ 0) → generator m ^ v.1.val = (prodOn (members U.val) (f a)).k) ∧
    IsQ v.2.1 (prodOn (members U.val) (f a)).q ∧ IsS v.2.2 (prodOn (members U.val) (f a)).s) _ out ho.ge ?_ ?_) fun r h => ⟨h.1.trans ho, h.2.1⟩
  · intro a it it' y ha nx l _
    have ha : a.val < T.val.length := ha
    simp only [firm.sweep.weights_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice T a ha) fun t ht => spec_bind ((ht ▸ h _ ha).products U hU) fun ⟨p, q, r⟩ g => ?_
    step as ⟨z, hz⟩
    exact ⟨_, by rw [hz], g.2⟩
  · intro it it' y nx
    simp only [firm.sweep.weights_loop.body, nx, bind_tc_ok]; rfl
theorem far_spec {e} (B : Slice Broad) {f : ℕ → ℕ → Weights} (h : ∀ a < B.val.length, IsBroad m n e B.val[a]! (f a)) (U : U32) (hU : U.val < 2 ^ n)
    (out : Slice (Array U64 8#usize × U64)) (ho : out.val.length = B.val.length) :
    firm.sweep.far e B U out ⦃ r => r.val.length = B.val.length ∧ ∀ a < B.val.length, Far m (prodOn (members U.val) (f a)) r.val[a]! ⦄ := by
  unfold firm.sweep.far firm.sweep.far_loop
  refine spec_mono (each_loop _ (fun a v => Far m (prodOn (members U.val) (f a)) v) _ out ho.ge ?_ ?_) fun r h => ⟨h.1.trans ho, h.2.1⟩
  · intro a it it' y ha nx l _
    have ha : a.val < B.val.length := ha
    simp only [firm.sweep.far_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice B a ha) fun t ht => spec_bind ((ht ▸ h _ ha) U hU) fun p g => ?_
    step as ⟨z, hz⟩
    exact ⟨_, by rw [hz], g⟩
  · intro it it' y nx
    simp only [firm.sweep.far_loop.body, nx, bind_tc_ok]; rfl
/-- The sums of all jobs, where c j seeds came since the last reduction of job j. -/
def Accs (m : ℕ) (jobs : List Job) (s : ℕ → Weights) (w : ℕ → ℕ → Weights) (x : ℕ → ℕ → ℕ → ℕ → ℕ) (I : ℕ → Finset ℕ) (c : Job → ℕ) (n : ℕ) (l : List Sums) : Prop :=
  l.length = jobs.length ∧ ∀ j < jobs.length, Acc m jobs[j]! (s j) (w j) (x j) (I j) (c jobs[j]!) n l[j]!
theorem reduce_all {c} (l : Slice Sums) (h : Accs m jobs.val s w x I c n l.val) (long : Bool) : firm.sweep.reduce jobs l long
    ⦃ r => Accs m jobs.val s w x I (fun J => if J.«class».val = 2 ∨ long ∧ J.«class».val = 1 then 0 else c J) n r.val ⦄ := by
  unfold firm.sweep.reduce firm.sweep.reduce_loop
  refine spec_mono (each_loop _ (fun j v => Acc m jobs.val[j]! (s j) (w j) (x j) (I j)
    (if jobs.val[j]!.class.val = 2 ∨ long ∧ jobs.val[j]!.class.val = 1 then 0 else c jobs.val[j]!) n v) _ l h.1.ge ?_ ?_) fun r g => ⟨g.1.trans h.1, g.2.1⟩
  · intro a it it' y ha nx ly g
    have ha : a.val < jobs.val.length := ha
    have := h.1
    simp only [firm.sweep.reduce_loop.body, nx, bind_tc_ok]
    step as ⟨S, back, hS, hb⟩
    rw [← getElem!_pos y.val a.val (by omega), g] at hS
    refine spec_bind (at_slice jobs a ha) ?_
    rintro _ rfl
    exact spec_bind (sums_reduce (hS ▸ h.2 _ ha) long) fun S' h' => (spec_ok _).2 ⟨_, by rw [hb], h'⟩
  · intro it it' y nx
    simp only [firm.sweep.reduce_loop.body, nx, bind_tc_ok]; rfl
theorem lower_all {c} (hJ : ∀ j < jobs.val.length, Sized jobs.val[j]!) (l : Slice Sums) (h : Accs m jobs.val s w x I c n l.val) (k : Usize)
    (hk : k.val = 0 ∨ k.val = jobs.val.length) : firm.sweep.reduce_large l k
      ⦃ r => Accs m jobs.val s w x I (fun J => if k.val = jobs.val.length ∧ J.«class».val = 4 then 0 else c J) n r.val ⦄ := by
  have := h.1
  unfold firm.sweep.reduce_large firm.sweep.reduce_large_loop
  refine spec_mono (each_loop _ (fun j v => Acc m jobs.val[j]! (s j) (w j) (x j) (I j) (if jobs.val[j]!.class.val = 4 then 0 else c jobs.val[j]!) n v) k l
    (by omega) ?_ ?_) fun r g => ⟨g.1.trans h.1, fun j hj => ?_⟩
  · intro a it it' y ha nx ly g
    simp only [firm.sweep.reduce_large_loop.body, nx, bind_tc_ok, z_lend]
    have : a.val < y.val.length := by omega
    step as ⟨S, back, hS, hb⟩
    rw [← getElem!_pos y.val a.val (by omega), g] at hS
    exact spec_bind (Polys.lend_vec _) fun ⟨u, bu⟩ ⟨gu, hu⟩ => spec_bind (reduce_big u) fun u' h' =>
      (spec_ok _).2 ⟨_, by rw [hb], (hS ▸ h.2 _ (by omega)).lowered (hJ _ (by omega)) (by rwa [hu, ← gu])⟩
  · intro it it' y nx
    simp only [firm.sweep.reduce_large_loop.body, nx, bind_tc_ok]; rfl
  · by_cases e : k.val = jobs.val.length
    · simpa only [e, true_and] using g.2.1 j (e ▸ hj)
    · simpa only [e, false_and, if_false, g.2.2 j (by omega)] using h.2 j hj
theorem spans_eq (W : Words64) : ∃ a, firm.sweep.SPANS = ok a ∧ nats a.val = [2 ^ 17, 4000] := by
  have bits : System.Platform.numBits = 64 := W
  refine spec_imp_exists (P := fun a : Array Usize 2#usize => nats a.val = [2 ^ 17, 4000]) ?_
  unfold firm.sweep.SPANS firm.sweep.WIDE
  step as ⟨a, ha⟩
  simp [nats, ha, Usize.size, Usize.numBits, bits]
theorem span_val (W : Words64) : firm.sweep.SPAN ⦃ r => r.val = 2 ^ 14 ⦄ := by
  have bits : System.Platform.numBits = 64 := W
  unfold firm.sweep.SPAN
  step as ⟨a, ha⟩
  simp [ha, Usize.size, Usize.numBits, bits]
theorem Accs.mono {c c' l} (h : Accs m jobs.val s w x I c n l) (hc : ∀ j < jobs.val.length,
    jobs.val[j]!.«class».val = 0 ∨ jobs.val[j]!.«class».val = 3 ∨ c jobs.val[j]! ≤ c' jobs.val[j]!) : Accs m jobs.val s w x I c' n l :=
  ⟨h.1, fun j hj => (h.2 j hj).mono (hc j hj) le_rfl⟩

variable [X : Ext] {aes : Cipher}
theorem seed_spec (W : Words64) (A : Aes X aes) (T : Slice Table) (F : Fixed m C jobs.val T.val.length most width s) {f : ℕ → ℕ → Weights} {g}
    (hT : ∀ a < T.val.length, IsTable m g T.val[a]! (f a)) (hB : ∀ a < C.broad.val.length, IsBroad m g C.e C.broad.val[a]! (f a)) (n : Usize) (set : U32)
    (hU : set.val < 2 ^ g) {t} (et : t = (members (set.val &&& C.meets.val)).card) (ht : t < width) (key : Array U8 64#usize)
    (S : Seed aes C jobs.val s w x (bytes key.val) set.val t i (fun a => prodOn (members set.val) (f a)) fun a => ∀ u ∈ members set.val, (f a u).k ≠ 0)
    (hi : ∀ j, i ∉ I j) (hn : n.val < 2 ^ 40) (k : Work) (hk : Room C jobs.val.length T.val.length most k)
    (h : Accs m jobs.val s w x I (n.val % spanOf ·) n.val k.sums.val) : Work.seed k C T jobs (n, set) key ⦃ k' => Room C jobs.val.length T.val.length most k' ∧
      Accs m jobs.val s w x (fun j => if InFamily jobs.val[j]!.family set.val then insert i (I j) else I j) ((n.val + 1) % spanOf ·) (n.val + 1) k'.sums.val ⦄ := by
  have := umax W
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hk.lengths
  obtain ⟨sp, es, gs⟩ := spans_eq W
  have e0 : Array.index_usize sp 0#usize ⦃ r => r.val = 2 ^ 17 ⦄ := spec_mono (Residue.at_spec _ _ (by simp)) fun r hr => by rw [hr, ← Gr.nats_at, gs]; rfl
  have e1 : Array.index_usize sp 1#usize ⦃ r => r.val = 4000 ⦄ := spec_mono (Residue.at_spec _ _ (by simp)) fun r hr => by rw [hr, ← Gr.nats_at, gs]; rfl
  unfold Work.seed
  simp only [uncurry_apply_pair, es, bind_tc_ok]
  refine spec_bind (cipher_spec A C.long key) fun cp hx => spec_bind (Polys.lend_vec _) fun ⟨u, bu⟩ ⟨gu, hu⟩ => spec_bind (weights_spec T hT set hU u (gu ▸ l5))
    fun u' ⟨lu, wu⟩ => spec_bind (Polys.lend_vec _) fun ⟨v, bv⟩ ⟨gv, hv⟩ => spec_bind (far_spec (m := m) (f := f) C.broad.deref (by simpa only [deref_val] using hB) set hU v
      (by rw [gv, l6, deref_val])) fun v' ⟨lv, wv⟩ => spec_bind (ranges_turn W A F set et ht cp key hx S hi hn _
        ⟨hk.reader, l1, l2, l3, l4, by simp [hu, lu], by simpa [hv] using lv⟩ (fun p => by simp at p) ⟨by simpa only [hu, lu] using wu, by simpa only [hv, lv] using wv⟩
        fun j hj => by simpa using h.2 j hj) fun k1 ⟨r1, a1⟩ => ?_
  replace a1 : Accs m jobs.val s w x (fun j => if InFamily jobs.val[j]!.family set.val then insert i (I j) else I j) (n.val % spanOf · + 1) (n.val + 1) k1.sums.val :=
    ⟨r1.lengths.1, a1⟩
  have kind (j) (hj : j < jobs.val.length) := (F.job j hj).1.kind
  step as ⟨i1, p1⟩
  refine spec_bind e1 fun a ea => ?_
  step as ⟨i2, p2⟩
  have red (long : Bool) (hl : long = true ↔ (n.val + 1) % 2 ^ 17 = 0) : (do
      let (s5, back) ← lift (alloc.vec.Vec.deref_mut k1.sums)
      let s6 ← firm.sweep.reduce jobs s5 long
      ok { k1 with sums := back s6 } : Result Work) ⦃ k2 => Room C jobs.val.length T.val.length most k2 ∧ Accs m jobs.val s w x
        (fun j => if InFamily jobs.val[j]!.family set.val then insert i (I j) else I j)
        (fun J => if J.class.val = 4 then n.val % 2 ^ 14 + 1 else (n.val + 1) % spanOf J) (n.val + 1) k2.sums.val ⦄ :=
    spec_bind (Polys.lend_vec _) fun ⟨y, back⟩ ⟨gy, hy⟩ => spec_bind (reduce_all y (gy ▸ a1) long) fun y' h' => (spec_ok _).2
      ⟨⟨r1.reader, by rw [hy]; exact h'.1, r1.lengths.2⟩, hy y' ▸ h'.mono fun j hj => by
        have := kind j hj
        simp only [spanOf, hl]; split_ifs <;> omega⟩
  refine spec_bind (Pₘ := fun k2 : Work => Room C jobs.val.length T.val.length most k2 ∧ Accs m jobs.val s w x
    (fun j => if InFamily jobs.val[j]!.family set.val then insert i (I j) else I j)
    (fun J => if J.class.val = 4 then n.val % 2 ^ 14 + 1 else (n.val + 1) % spanOf J) (n.val + 1) k2.sums.val) ?_ fun k2 ⟨r2, a2⟩ => ?_
  · obtain ⟨b, eb, gb⟩ := spec_imp_exists e0
    obtain ⟨i3, e3, g3⟩ := spec_imp_exists (Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac))
    obtain ⟨i5, e5, g5⟩ := spec_imp_exists (Usize.rem_spec i3 (y := b) (by omega))
    simp only [eb, e3, e5, bind_tc_ok]
    have iff : decide (i5 = 0#usize) = true ↔ (n.val + 1) % 2 ^ 17 = 0 := by rw [← gb]; scalar_tac
    split
    · exact red _ iff
    split
    · exact red _ iff
    · refine (spec_ok _).2 ⟨r1, a1.mono fun j hj => ?_⟩
      have := kind j hj
      have : (n.val + 1) % 4000 ≠ 0 := by rw [← ea]; scalar_tac
      have : (n.val + 1) % 2 ^ 17 ≠ 0 := mt iff.2 (by simpa using ‹¬ i5 = 0#usize›)
      simp only [spanOf]; split_ifs <;> omega
  refine spec_bind (Polys.lend_vec _) fun ⟨y, back⟩ ⟨gy, hy⟩ => ?_
  step as ⟨i3, p3⟩
  refine spec_bind (span_val W) fun i4 p4 => ?_
  step as ⟨i5, p5⟩
  rw [p3, p4] at p5
  split <;> rename_i c <;> refine spec_bind (lower_all (fun j hj => (F.job j hj).1) y (gy ▸ a2) _ (by simp)) fun y' h' => (spec_ok _).2
    ⟨⟨r2.reader, by rw [hy]; exact h'.1, r2.lengths.2⟩, hy y' ▸ h'.mono fun j hj => ?_⟩
  · simp only [spanOf, Slice.len_val, true_and]; split_ifs <;> omega
  · have : i5.val ≠ 0 := by scalar_tac
    simp only [spanOf]; split_ifs <;> omega

omit X
theorem used_spec {k : keys.Keys} (h : ∀ j < jobs.val.length, ∀ p V, jobs.val[j]!.family = .Known p V → p.val < 32) : firm.sweep.used k jobs
    ⦃ r => nats r.val = (List.range k.sets.val.length).filter fun i => ∃ j < jobs.val.length, InFamily jobs.val[j]!.family (nats k.sets.val)[i]! ⦄ := by
  have := k.sets.property
  have serves (U : U32) : firm.sweep.serves jobs U ⦃ b => b = true ↔ ∃ j < jobs.val.length, InFamily jobs.val[j]!.family U.val ⦄ := by
    unfold firm.sweep.serves firm.sweep.serves_loop
    refine index_loop _ (fun a (b : Bool) => b = true ↔ ∃ j < a, InFamily jobs.val[j]!.family U.val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro a it it' b ha nx g
      simp only [firm.sweep.serves_loop.body, nx, bind_tc_ok]
      refine spec_bind (at_slice jobs a ha) fun J eJ => spec_bind (holds_spec J.family U (eJ ▸ h _ ha)) fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [Bool.or_eq_true, g, hc, eJ, Nat.exists_lt_succ_right]
    · rintro it it' b nx g
      simp only [firm.sweep.serves_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  unfold firm.sweep.used firm.sweep.used_loop
  refine index_loop _ (fun a (r : alloc.vec.Vec Usize) => nats r.val = (List.range a).filter fun i => ∃ j < jobs.val.length,
    InFamily jobs.val[j]!.family (nats k.sets.val)[i]!) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro a it it' r ha nx g
    have ha : a.val < k.sets.val.length := ha
    have : r.val.length ≤ a.val := by simpa using (congrArg List.length g).trans_le (List.length_filter_le ..)
    simp only [firm.sweep.used_loop.body, nx, bind_tc_ok]
    refine spec_bind (cell_spec k.sets a ha) fun U eU => spec_bind (serves U) fun b hb => ?_
    rw [eU, ← Gr.nats_at] at hb
    split <;> rename_i c
    · step as ⟨r', hr⟩
      exact ⟨_, rfl, by rw [hr, nats_append, g, List.range_succ, List.filter_append, List.filter_cons_of_pos (by simpa using hb.1 c)]; rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [g, List.range_succ, List.filter_append, List.filter_cons_of_neg (by simpa using mt hb.2 c)]; simp⟩
  · rintro it it' r nx g
    simp only [firm.sweep.used_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem once_spec (form : keys.Long) (meets : U32) : firm.sweep.at_once form meets jobs ⦃ b => b = true → form = .Aes ⦄ := by
  unfold firm.sweep.at_once firm.sweep.at_once_loop
  refine spec_bind (Pₘ := fun b : Bool => b = true → form = .Aes) (by cases form <;> simp [Reader.aes_aes, Reader.keccak_aes]) fun o ho =>
    index_loop _ (fun _ (b : Bool) => b = true → form = .Aes) _ _ _ _ (by simp) ho ?_ ?_
  · rintro a it it' b ha nx g
    have ha : a.val < jobs.val.length := ha
    simp only [firm.sweep.at_once_loop.body, nx, bind_tc_ok]
    refine spec_bind (Pₘ := fun _ => True) ?_ fun c _ => (spec_ok _).2 ⟨_, rfl, fun e => g (by simp at e; exact e.1)⟩
    split
    · simp
    · refine spec_bind (at_slice jobs a ha) fun J _ => spec_bind (at_slice jobs _ (by simp; omega)) fun J' _ => ?_
      cases J.family <;> cases J'.family <;> simp [program.Family.Insts.CoreCmpPartialEqFamily.eq, read_discriminant, program.Family.read_discriminant, lift] <;>
        split <;> simp
  · rintro it it' b nx g
    simp only [firm.sweep.at_once_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem empty_spec (W : Words64) {e L} (he : IsSmall e m) (hL : IsLogs m L) (h : ∀ j < jobs.val.length, Sized jobs.val[j]!) : firm.sweep.empty e L jobs
    ⦃ l most => Accs m jobs.val s w x (fun _ => ∅) (fun _ => 0) 0 l.val ∧ ∀ j < jobs.val.length, 2 < jobs.val[j]!.«class».val → len0 jobs.val[j]! ≤ most.val ⦄ := by
  have := jobs.property
  unfold firm.sweep.empty firm.sweep.empty_loop
  refine index_loop _ (fun a (y : alloc.vec.Vec Sums × Usize) => y.1.val.length = a ∧ ∀ j < a, Acc m jobs.val[j]! (s j) (w j) (x j) ∅ 0 0 y.1.val[j]! ∧
    (2 < jobs.val[j]!.class.val → len0 jobs.val[j]! ≤ y.2.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' ⟨l, most⟩ ha nx ⟨ll, g⟩
    have ha : a.val < jobs.val.length := ha
    dsimp only at ll g
    simp only [firm.sweep.empty_loop.body, nx, bind_tc_ok, lift]
    refine spec_bind (at_slice jobs a ha) fun J eJ => spec_bind (sums_new (s := s a.val) (w := w a.val) (x := x a.val) W he hL (eJ ▸ h _ ha)) fun S hS =>
      spec_bind (at_slice jobs a ha) fun J' eJ' => ?_
    subst eJ eJ'
    have e1 := flag_val (decide (jobs.val[a.val]!.class > 2#usize))
    have : (decide (jobs.val[a.val]!.class > 2#usize)).toNat * S.len.val ≤ 1 * S.len.val := Nat.mul_le_mul_right _ (Bool.toNat_le _)
    step as ⟨i2, e2⟩
    refine spec_bind (max_val _ _) fun most' em => ?_
    step as ⟨l', hl⟩
    refine ⟨_, rfl, by simp [hl, ll], fun j hj => ?_⟩
    dsimp only
    rw [hl]
    by_cases c : j = a.val
    · rw [List.getElem!_append_right _ _ _ (by omega), c, ll, Nat.sub_self]
      refine ⟨hS, fun d => ?_⟩
      rw [e1, decide_eq_true (by scalar_tac), hS.len, sumLen_long (by omega)] at e2
      rw [Bool.toNat_true] at e2; omega
    · rw [List.getElem!_append_left _ _ _ (by omega)]
      exact (g j (by omega)).imp_right fun p d => (p d).trans (by omega)
  · rintro it it' ⟨l, most⟩ nx ⟨ll, g⟩
    simp only [firm.sweep.empty_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ⟨ll, fun j hj => (g j hj).1⟩, fun j hj => (g j hj).2⟩
/-- A loop that pushes items with P i on item i. -/
theorem fill_list {T : Type} [Inhabited T] (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T))) (P : ℕ → T → Prop)
    (b : Usize) (v : alloc.vec.Vec T) (h0 : v.val = []) (hs : ∀ (i : Usize) it it' y, i.val < b.val → nextOf it = ok (some i, it') → y.val.length = i.val →
      body (it, y) ⦃ r => ∃ y' a, r = cont (it', y') ∧ y'.val = y.val ++ [a] ∧ P i.val a ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (done y)) :
    loop body (⟨0#usize, b⟩, v) ⦃ r => r.val.length = b.val ∧ ∀ i < b.val, P i r.val[i]! ⦄ := by
  refine index_loop _ (fun a (y : alloc.vec.Vec T) => y.val.length = a ∧ ∀ i < a, P i y.val[i]!) _ _ _ _ (by simp) (by simp [h0]) ?_ ?_
  · rintro i it it' y hi nx ⟨l, g⟩
    refine spec_mono (hs i it it' y hi nx l) ?_
    rintro _ ⟨y', a, rfl, e, p⟩
    refine ⟨_, rfl, by simp [e, l], fun j hj => ?_⟩
    rw [e]
    by_cases c : j = i.val
    · rwa [List.getElem!_append_right _ _ _ (by omega), c, l, Nat.sub_self]
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact g j (by omega)
  · rintro it it' y nx g
    rw [hd it it' y nx]; exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem broads_spec {e} (he : IsSmall e m) (T : Slice Table) {f : ℕ → ℕ → Weights} (h : ∀ a < T.val.length, IsTable m n T.val[a]! (f a)) (hn : n ≤ 32)
    (c : Usize) (hc : c.val ≤ T.val.length) : firm.sweep.broads e T c ⦃ r => r.val.length = c.val ∧ ∀ a < c.val, IsBroad m n e r.val[a]! (f a) ⦄ := by
  have := T.property
  unfold firm.sweep.broads firm.sweep.broads_loop
  refine fill_list _ (fun a B => IsBroad m n e B (f a)) c _ rfl ?_ ?_
  · intro a it it' y ha nx l
    simp only [firm.sweep.broads_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice T a (by omega)) fun t ht => spec_bind (broad_spec he (ht ▸ h _ (by omega)) hn) fun B hB => ?_
    step as ⟨y', hy⟩
    exact ⟨_, _, rfl, hy, hB⟩
  · intro it it' y nx
    simp only [firm.sweep.broads_loop.body, nx, bind_tc_ok]; rfl

end Refine.SeedEngineFirm.Proof.Pass
