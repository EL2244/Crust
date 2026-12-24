import Refine.SeedEngineFirm.Proof.Dispute.RowBits
import Refine.SeedEngine.Proof.Dot.Forms
import Refine.SeedEngine.Proof.Dot.Residues
import Refine.SeedEngine.Proof.Terms.Values
import Refine.SeedEngine.Proof.Terms.Lanes
/-! # The points of the rows of a line on residues -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

variable {P : Plan} {s : store.Store} {x : Mem} {L : Line} {S : Type} [CommRing S] {G : U32 → Prop} {φ : U32 → S} {g : Vec → List S} {ring : Ring}
  {base : field.Base}
/-- Words that meet G are residues, read by φ, and vectors of the ring are read by g. -/
structure OnWords (G : U32 → Prop) (φ : U32 → S) (g : Vec → List S) (ring : Ring) (base : field.Base) : Prop where
  zero : G 0#u32 ∧ φ 0#u32 = 0
  sub : ∀ (a c : Array U64 8#usize) (y z : U32), G y → G z → (a.val[0]!).val = y.val → (c.val[0]!).val = z.val →
    field.Base.sub base a c ⦃ r => ∃ w, G w ∧ φ w = φ y - φ z ∧ (r.val[0]!).val = w.val ⦄
  read : ∀ m p c d v, IsVec m p ring c d v → (residuesIn d).map φ = g v ∧ (∀ a ∈ residuesIn d, G a) ∧ (v.There → (residuesIn d).length = c)
theorem pt_head (a : U32) : field.pt a ⦃ r => (r.val[0]!).val = a.val ⦄ := by
  simp [field.pt, lift, Array.make]
theorem head_cast {a : Array U64 8#usize} {y : U32} (h : (a.val[0]!).val = y.val) {β} {k : U32 → Result β} {post} (hk : k y ⦃ post ⦄) :
    (do let i ← Array.index_usize a 0#usize; let j ← lift (UScalar.cast .U32 i); k j) ⦃ post ⦄ := by
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  rw [getElem!_pos _ _ (by simp)] at h
  rwa [show UScalar.cast .U32 i = y from UScalar.eq_of_val_eq (by simp [UScalar.cast_val_eq, hi, h])]
theorem residuesQ (h : base.«class» = .Long) : OnWords (·.val < Refine.SeedEngine.q) res Vec.qs .Residue base where
  zero := ⟨by simp, by simp [res]⟩
  sub a c y z hy hz ea ec := by
    unfold field.Base.sub
    refine head_cast ea (head_cast ec ?_)
    rw [h]
    exact spec_bind (subQ_spec y z ⟨hy, rfl⟩ ⟨hz, rfl⟩) fun w hw => spec_mono (pt_head w) fun _ e => ⟨w, hw.1, hw.2, e⟩
  read _ _ _ _ _ h := h.residuesIn
theorem residuesS (h : base.«class» = .Short) : OnWords (·.val < 1021) resS Vec.ss .Short base where
  zero := ⟨by simp, by simp [resS]⟩
  sub a c y z hy hz ea ec := by
    unfold field.Base.sub
    refine head_cast ea (head_cast ec ?_)
    rw [h]
    exact spec_bind (fp.sub_spec y z ⟨hy, rfl⟩ ⟨hz, rfl⟩) fun w hw => spec_mono (pt_head w) fun _ e => ⟨w, hw.1, hw.2, e⟩
  read _ _ _ _ _ h := h.tenIn
theorem OnWords.add (h : OnWords G φ g ring base) (a c : Array U64 8#usize) (y z : U32) (hy : G y) (hz : G z) (ea : (a.val[0]!).val = y.val)
    (ec : (c.val[0]!).val = z.val) : field.Base.add base a c ⦃ r => ∃ w, G w ∧ φ w = φ y + φ z ∧ (r.val[0]!).val = w.val ⦄ := by
  unfold field.Base.add
  refine spec_bind (h.sub _ c _ z h.zero.1 hz (by simp) ec) fun r ⟨w, h1, h2, h3⟩ => spec_mono (h.sub a r y w hy h1 ea h3) fun _ ⟨w', g1, g2, g3⟩ =>
    ⟨w', g1, by rw [g2, h2, h.zero.2]; ring, g3⟩
/-- A loop that joins two lists of residues by op. -/
theorem move_loop (op : Array U64 8#usize → Array U64 8#usize → Result (Array U64 8#usize)) (f : S → S → S)
    (h : ∀ (a c : Array U64 8#usize) (y z : U32), G y → G z → (a.val[0]!).val = y.val → (c.val[0]!).val = z.val →
      op a c ⦃ r => ∃ w, G w ∧ φ w = f (φ y) (φ z) ∧ (r.val[0]!).val = w.val ⦄) {n u} (o y : Slice U32) (ho : Tally G φ o.val n u)
    (hy : ∀ a ∈ y.val, G a) (hl : y.val.length = n) : loop (fun (it, o) => do
      let (e, it') ← nextOf it
      match e with
      | none => ok (done o)
      | some i =>
        let i1 ← Slice.index_usize o i
        let a ← field.pt i1
        let i2 ← Slice.index_usize y i
        let a1 ← field.pt i2
        let a2 ← op a a1
        let i3 ← Array.index_usize a2 0#usize
        let i4 ← lift (UScalar.cast .U32 i3)
        let s ← Slice.update o i i4
        ok (cont (it', s))) (⟨0#usize, y.len⟩, o) ⦃ r => Tally G φ r.val n fun i => f (u i) ((y.val.map φ).getD i 0) ⦄ := by
  refine index_loop _ (fun k r => Tally G φ r.val n fun i => if i < k then f (u i) ((y.val.map φ).getD i 0) else u i) _ _ _ o (by simp)
    (by simpa using ho) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < n := by simpa [hl] using hk
    simp only [e, bind_tc_ok]
    refine spec_bind (hr.read k hk) fun a ha => spec_bind (pt_head a) fun a' ea => ?_
    refine spec_bind (slice_is (are_self (el := φ) hy) k (by omega)) fun c hc => spec_bind (pt_head c) fun c' ec => ?_
    refine spec_bind (h a' c' a c ha.1 hc.1 ea ec) fun w ⟨w', g1, g2, g3⟩ => head_cast g3 ?_
    rw [ha.2, hc.2, if_neg (lt_irrefl _)] at g2
    refine spec_bind (hr.write k hk (c := w') (z := φ w' - u k.val) ⟨g1, by simp⟩) fun r' h' => (spec_ok _).2 ⟨_, rfl, h'.congr fun i _ => ?_⟩
    by_cases c : k.val = i
    · subst c; simp [g2]
    · simp only [if_neg c, add_zero]; exact if_congr (by omega) rfl rfl
  · intro it it' r e hr
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr.congr fun i hi => if_pos (by simpa [hl] using hi)⟩
theorem sub_step (h : OnWords G φ g ring base) {m p c u y} (o : alloc.vec.Vec U32) (ho : Tally G φ o.val c u) {get : Result store.Data}
    (hg : get ⦃ d => IsVec m p ring c d y ⦄) (t : y.There) : (do
      let (s, back) ← lift (alloc.vec.Vec.deref_mut o)
      let d ← get
      let s1 ← store.Data.residues d
      let s2 ← rows.sub_residues base s s1
      ok (back s2)) ⦃ r => Tally G φ r.val c fun i => u i - (g y).getD i 0 ⦄ := by
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind hg fun d hd => spec_bind (residues_spec d) fun l hl => ?_
  obtain ⟨g1, g2, g3⟩ := h.read _ _ _ _ _ hd
  rw [← hl] at g1 g2 g3
  exact spec_bind (move_loop _ (· - ·) h.sub o.slice l ho g2 (g3 t)) fun _ e => (spec_ok _).2 (g1 ▸ e)

theorem residue_points_on (A : OnWords G φ g L.ring base) (hs : Stands P s x) (h : RowThere P x L)
    (ev : terms.evaluate s L.ring L.count L.form ⦃ d => Tally G φ (residuesIn d) L.count.val (formLane (fun w => g (x.points w)) L.form) ⦄)
    (dot : ∀ d ∈ L.dot, terms.dot.shorts s d none ⦃ v => (∀ a ∈ v.val, G a) ∧
      v.val.map φ = dotLanes d (g (x.points d.left.wire.val)) (g (x.points d.right.wire.val)) ⦄) :
    rows.residue_points s base L ⦃ o => Tally G φ o.val L.count.val (ownBy g x L) ⦄ := by
  obtain ⟨-, -, -, -, s5, s6, -⟩ := line_sizes h.plan h.ok
  unfold rows.residue_points
  refine spec_bind ev fun d hd => spec_bind (residues_spec d) fun l hl => spec_bind (toVec_spec _ (fun _ => rfl) l) fun o ho => ?_
  rw [← hl, ← ho] at hd
  refine spec_bind (Pₘ := fun o1 : alloc.vec.Vec U32 => Tally G φ o1.val L.count.val fun i => formLane (fun w => g (x.points w)) L.form i +
    L.dot.elim 0 fun d => (dotLanes d (g (x.points d.left.wire.val)) (g (x.points d.right.wire.val))).getD i 0) ?_ fun o1 g1 => ?_
  · cases e : L.dot with
    | none => exact (spec_ok _).2 (hd.congr (by simp))
    | some d =>
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
      refine spec_bind (dot d e) fun y ⟨y1, y2⟩ => ?_
      have : y.val.length = L.count.val := by simpa [dotLanes, ← (h.ok.2.1 d e).2.2.1] using congrArg List.length y2
      refine spec_bind (move_loop _ (· + ·) A.add o.slice y.deref hd (by simpa using y1) (by simpa)) fun _ k => (spec_ok _).2 ?_
      rwa [deref_val, y2] at k
  refine spec_bind (Pₘ := fun o2 : alloc.vec.Vec U32 => Tally G φ o2.val L.count.val fun i => formLane (fun w => g (x.points w)) L.form i +
    L.dot.elim 0 (fun d => (dotLanes d (g (x.points d.left.wire.val)) (g (x.points d.right.wire.val))).getD i 0) -
      L.wire.elim 0 fun a => (g (x.points a.val)).getD i 0) ?_ fun o2 g2 => ?_
  · cases e : L.wire with
    | none => exact (spec_ok _).2 (g1.congr (by simp))
    | some a => exact sub_step A o1 g1 (h.point hs (s5 a e)) (h.wire a e)
  refine spec_mono (P₀ := fun o3 : alloc.vec.Vec U32 => Tally G φ o3.val L.count.val fun i => formLane (fun w => g (x.points w)) L.form i +
    L.dot.elim 0 (fun d => (dotLanes d (g (x.points d.left.wire.val)) (g (x.points d.right.wire.val))).getD i 0) -
      L.wire.elim 0 (fun a => (g (x.points a.val)).getD i 0) - L.public.elim 0 fun a => (g (x.publics a.val)).getD i 0) ?_
    fun o3 g3 => g3.congr fun i _ => by simp only [formLane, ownBy]; ring
  cases e : L.public with
  | none => exact (spec_ok _).2 (g2.congr (by simp))
  | some a => exact sub_step A o2 g2 (h.public hs e) (h.shown a e)

theorem fold_q {c : ℕ} (y : ℕ → Vec) (i : ℕ) : ∀ (l : List (Wire × Wire)) (a : Vec), (∀ p ∈ l, (y p.1.val).Has .Residue c ∧ (y p.2.val).Has .Residue c) →
    a.Has .Residue c → (l.foldl (fun sum p => sum.add ((y p.1.val).mul (y p.2.val))) a).qs.getD i 0 =
      a.qs.getD i 0 + (l.map fun p => (y p.1.val).qs.getD i 0 * (y p.2.val).qs.getD i 0).sum
  | [], _, _, _ => by simp
  | p :: l, a, h, ha => by
    obtain ⟨h1, h2⟩ := h p List.mem_cons_self
    have zip (f : Fq → Fq → Fq) (h0 : f 0 0 = 0) {l l' : List Fq} (h : l.length = l'.length) :
        (List.zipWith f l l').getD i 0 = f (l.getD i 0) (l'.getD i 0) := by
      by_cases hi : i < l.length
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (h ▸ hi), List.getElem_zipWith]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega), h0]
    rw [List.foldl_cons, fold_q y i l _ (fun q m => h q (List.mem_cons_of_mem _ m)) (ha.add (h1.mul h2)), List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    have e : (a.add ((y p.1.val).mul (y p.2.val))).qs = List.zipWith (· + ·) a.qs (List.zipWith (· * ·) (y p.1.val).qs (y p.2.val).qs) := by
      rw [ha.1, h1.1, h2.1]; rfl
    rw [e, zip _ (by simp) (by simp [ha.2, h1.2, h2.2]), zip _ (by simp) (h1.2.trans h2.2.symm)]
theorem residue_points_q (hs : Stands P s x) (h : RowThere P x L) (r : L.ring = .Residue) (hb : base.«class» = .Long) :
    rows.residue_points s base L ⦃ o => Tally (·.val < Refine.SeedEngine.q) res o.val L.count.val (ownBy Vec.qs x L) ⦄ := by
  refine residue_points_on (r ▸ residuesQ hb) hs h ?_ fun d e => ?_
  · refine spec_mono (Terms.evaluate_spec hs _ (.inl r) h.formOk h.form) fun d ⟨g, t⟩ => ?_
    have has {w} (g : IsWire P w L.ring L.count.val) (t : (x.points w).There) : (x.points w).Has .Residue L.count.val := by
      have := hs.point g.1
      rw [g.2.1, g.2.2, r] at this
      exact (this.has t).2
    rw [r] at g t
    obtain ⟨g1, g2, g3⟩ := g.residuesIn
    refine ⟨g3 t, g2, fun i _ => ?_⟩
    rw [g1, Terms.evaluate_plain h.star, fold_q _ _ _ _ (fun p m => ⟨has (h.products p m).1.1 (h.products p m).1.2, has (h.products p m).2.1
      (h.products p m).2.2⟩), formLane]
    all_goals cases e : L.form.linear
    · simp [Vec.zero, Vec.qs]
    · rfl
    · exact Vec.has_zero ..
    · exact has (h.linear _ e).1 (h.linear _ e).2
  · rcases (h.ok.2.1 d e).1.1 with c | c <;> rw [r] at c <;> cases c
theorem residue_points_s (W : Words64) (hs : Stands P s x) (h : RowThere P x L) (r : L.ring = .Short) (hb : base.«class» = .Short) :
    rows.residue_points s base L ⦃ o => Tally (·.val < 1021) resS o.val L.count.val (ownBy Vec.ss x L) ⦄ := by
  have held (a : Wire) (h1 : a.val < P.nodes.val.length) (h2 : (node P a.val).ring = L.ring) (t : (x.points a.val).There) :=
    Terms.short_held hs a h1 (h2.trans r) t (h.plan.nodes _ h1).2.2.1
  refine residue_points_on (r ▸ residuesS hb) hs h ?_ fun d e => ?_
  · rw [r]
    refine spec_mono (Dots.evaluate_short (x := fun w => (x.points w).ss) L.count fun a m => ?_) ?_
    · have g := h.formOk.2.2 _ m
      have := hs.point g.1
      rw [g.2.1, g.2.2, r] at this
      exact ⟨held a g.1 g.2.1 (h.form _ m), (this.has (h.form _ m)).2.2⟩
    · rintro _ ⟨y, rfl, g⟩
      exact ⟨g.length, g.1, fun i hi => by rw [residuesIn, g.2, getD_range_map, if_pos hi]⟩
  · obtain ⟨⟨-, ok, -, -, l⟩, l', -⟩ := h.ok.2.1 d e
    exact (Dots.dotsShort_holds W s d _ ok (held _ l.1 l.2.1 (h.dot d e).1)).1 _ (held _ l'.1 l'.2.1 (h.dot d e).2)

end Refine.SeedEngineFirm.Dispute
