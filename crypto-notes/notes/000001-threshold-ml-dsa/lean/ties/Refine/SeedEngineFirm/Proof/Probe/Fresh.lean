import Refine.SeedEngineFirm.Proof.Words.Whole
import Refine.SeedEngineFirm.Statement.Probe
/-! # Jobs of one row, masks and veils -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open Common (Bytes)
variable {m : ℕ} {k : keys.Keys} {aes : Cipher}

/-- J has one row of len units of class c from unit a on, with the step 1. -/
structure OneRow (c len a : ℕ) (J : Job) : Prop where
  kind : J.«class».val = c ∧ J.«at».val = a
  lens : nats J.lens.val = [len]
  step : J.step = Units.ONE
theorem job_spec (c len t a : Usize) (F : program.Family) (own : Bool) :
    firm.probe.job c len (F, own) t a ⦃ J => OneRow c.val len.val a.val J ∧ J.family = F ∧ J.own = own ∧ J.table = t ⦄ := by
  simp only [firm.probe.job, lift, bind_tc_ok, uncurry_apply_pair, spec_ok, and_true]
  exact ⟨⟨rfl, rfl⟩, by simp [alloc.slice.Slice.into_vec, nats, Array.make], rfl⟩
theorem OneRow.ok (hk : Seeded k) {c len a s J} (h : OneRow c len a J) (hc : c < 5) (hl : 0 < len ∧ len < 2 ^ 43) (ha : a < 2 ^ 55) (hs : s < k.terms.slots.val)
    (hF : ∀ p V, J.family = .Known p V → p.val < 32) (ho : J.own = true → c < 3) : JobOk k 0 J (phiFactor k s) 1 := by
  have l : J.lens.val.length = 1 := by simpa using congrArg List.length h.lens
  obtain ⟨hm, hd⟩ := degree_of hk.1.valid
  refine ⟨⟨h.kind.1 ▸ hc, by rw [h.lens]; exact hl, by omega, by simp [h.lens], h.kind.2 ▸ ha, hF⟩, h.step ▸ one_spec hm, .inl ⟨l, rfl⟩, h.kind.1 ▸ ho,
    fun _ => ⟨one_ne_zero, fun U hU _ u hu => ?_⟩⟩
  obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hU
  obtain ⟨p1, p2⟩ := me_out hk (i := x) (by simpa using hx)
  rw [getElem!_pos _ x hx] at p1 p2
  have lu := mem_range.1 (members_subset p1 hu)
  refine ((Rings.isUnit_K (points_apart hk.1 hk.1.me lu fun e => by have := (mem_members.1 hu).2; rw [← e, p2] at this; cases this)).mul
    (Rings.isUnit_K (sub_ne_zero.2 fun e => ?_)).ringInverse).ne_zero
  simp only [slotAt, holderAt, slotE, pointE] at e
  split at e
  · exact absurd (inE_inj hm (Nat.two_pow_pos _) (holder_lt hk.1 lu) ((digits_zero _).trans e)) (by omega)
  · exact absurd (inE_inj hm (by omega) (holder_lt hk.1 lu) e) (by omega)
theorem same_phis {c s U : ℕ} (h : c = 4 → s = 0) :
    Same c (1 * (prodOn (members U) (phiFactor k s) * 1 ^ 0)) (phis k.terms s k.me.val U) :=
  ⟨fun _ => (one_mul _).trans ((congrArg _ (pow_zero _)).trans (mul_one _)), fun _ => (one_mul _).trans ((congrArg _ (pow_zero _)).trans (mul_one _)),
    fun _ => (one_mul _).trans ((congrArg _ (pow_zero _)).trans (mul_one _)), fun _ => (one_mul _).trans ((congrArg _ (pow_zero _)).trans (mul_one _)),
    fun e => (one_mul _).trans ((congrArg _ (pow_zero _)).trans ((mul_one _).trans (by
      simp only [h e, phis, phi, prodOn, phiFactor, slotAt, holderAt, Nat.cast_zero, neg_zero]; rfl)))⟩
theorem one_sum (hm : Degree m) {ring count wide c len a b J label nm} (hs : Served ring) (h : OneRow c len a J) (hb : b + rowUnits m ring count wide ≤ len)
    {F : ℕ → Prop} (hF : ∀ s < k.sets.val.length, InFamily J.family (nats k.sets.val)[s]! ↔ F (nats k.sets.val)[s]!) {W : ℕ × ℕ → Weights} {w : ℕ → Weights}
    (hw : ∀ s, Same (unitClass ring) (W (s, 0)) (w s)) :
    combine (widened ring) count (rowsOf k 0 J) W (fun r => rowOf m ring count wide fun u => rowUnit aes label k nm 0 J r (b + u)) =
      combine (widened ring) count ((range k.sets.val.length).filter fun s => F (nats k.sets.val)[s]!) w fun s =>
        rowOf m ring count wide fun u => unitAt aes k.terms.long (streamKey label k nm s) c (a + b + u) := by
  have l : J.lens.val.length = 1 := by simpa using congrArg List.length h.lens
  have t (i) : meetsAt k 0 i = 0 := by simp [meetsAt, members]
  have e : rowsOf k 0 J = ((range k.sets.val.length).filter fun s => F (nats k.sets.val)[s]!).map ⟨(·, 0), fun _ _ e => congrArg Prod.fst e⟩ := by
    ext ⟨s, d⟩
    simp only [rowsOf, l, t, mem_filter, mem_product, mem_range, mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun h => ⟨s, ⟨h.1.1, (hF s h.1.1).1 h.2.1⟩, Prod.ext rfl (show 0 = d by omega)⟩, ?_⟩
    rintro ⟨_, h, ⟨⟩⟩
    exact ⟨⟨h.1, by omega⟩, (hF _ h.1).2 h.2, by omega⟩
  rw [e, combine_map]
  refine combine_two (x := fun s u => rowUnit aes label k nm 0 J (s, 0) (b + u)) (w := fun s => W (s, 0)) hm hs (fun s _ _ => ⟨hw s, fun u hu => ?_⟩) (fun _ p q => absurd p q) fun _ p q => absurd p q
  simp only [rowUnit, t, h.lens, h.kind, List.drop_zero, List.take_zero, List.sum_nil, add_zero, add_assoc]
  exact if_pos (by simp; omega)

/-- The units of the rows of class c among the first i. -/
def freshUnits (m : ℕ) (l : List (Ring × ℕ)) (c i : ℕ) : ℕ := ∑ e ∈ range i with unitClass l[e]!.1 = c, rowUnits m l[e]!.1 l[e]!.2 (decide (c < 3))
theorem freshUnits_succ (l : List (Ring × ℕ)) (c i : ℕ) :
    freshUnits m l c (i + 1) = freshUnits m l c i + if unitClass l[i]!.1 = c then rowUnits m l[i]!.1 l[i]!.2 (decide (c < 3)) else 0 := by
  simp only [freshUnits, sum_filter, sum_range_succ]
theorem rowUnits_bounds (hm : Degree m) (ring count wide) : rowUnits m ring count wide ≤ 256 * (count + 1) ∧ (0 < count → 0 < rowUnits m ring count wide) ∧
    unitClass ring < 5 := by
  obtain ⟨m2, m8, -⟩ := hm.bounds
  have := Nat.mul_le_mul_right ((count + 7) / 8) m8
  have := Nat.mul_le_mul_right ((count + 7) / 8) m2
  have := Nat.mul_le_mul_right count m8
  have := Nat.mul_le_mul_right count m2
  cases ring <;> cases wide <;> simp only [rowUnits, unitClass, if_true, Bool.false_eq_true, if_false] <;> omega
theorem freshUnits_lt (hm : Degree m) {l : List (Ring × ℕ)} (h : (l.map (·.2 + 1)).sum < 2 ^ 33) (c : ℕ) {i : ℕ} (hi : i ≤ l.length) : freshUnits m l c i < 2 ^ 41 := by
  have : freshUnits m l c i ≤ ∑ a ∈ range l.length, 256 * (l[a]!.2 + 1) :=
    (sum_le_sum_of_subset ((filter_subset ..).trans (range_subset_range.2 hi))).trans (sum_le_sum fun a _ => (rowUnits_bounds hm ..).1)
  rw [← mul_sum, ← Draw.sum_map_range l fun a => a.2 + 1] at this
  omega
theorem ask_get (l : List (Ring × Usize)) {i : ℕ} (h : i < l.length) : (l.map fun x => (x.1, x.2.val))[i]! = (l[i].1, l[i].2.val) := by
  rw [getElem!_pos _ i (by simpa using h), List.getElem_map]
theorem placed_spec (W : Words64) {e} (he : IsSmall e m) (asks : Slice (Ring × Usize)) {l} (el : l = asks.val.map fun x => (x.1, x.2.val))
    (h : (l.map (·.2 + 1)).sum < 2 ^ 33) : firm.probe.placed e asks ⦃ p next => (p.val.length = l.length ∧ ∀ i < l.length,
      (p.val[i]!).val = freshUnits m l (unitClass l[i]!.1) i) ∧ ∀ c < 5, (next.val[c]!).val = freshUnits m l c l.length ⦄ := by
  have := umax W
  have := asks.property
  have ll : l.length = asks.val.length := by simp [el]
  unfold firm.probe.placed firm.probe.placed_loop
  refine index_loop _ (fun i (y : Array Usize 5#usize × alloc.vec.Vec Usize) => (y.2.val.length = i ∧ ∀ j < i, (y.2.val[j]!).val = freshUnits m l (unitClass l[j]!.1) j) ∧
    ∀ c < 5, (y.1.val[c]!).val = freshUnits m l c i) _ _ _ _ (by simp) ⟨by simp, fun c hc => by rw [Gr.repeat_at _ _ hc]; rfl⟩ ?_ ?_
  · rintro i it it' ⟨next, p⟩ hi nx ⟨⟨g0, g1⟩, g2⟩
    have hi : i.val < asks.val.length := hi
    dsimp only at *
    simp only [firm.probe.placed_loop.body, nx, bind_tc_ok]
    step as ⟨ring, count, e1⟩
    have e1 : l[i.val]! = (ring, count.val) := by rw [el, ask_get _ hi, ← e1]
    have lt := (rowUnits_bounds he.1 ring 0 false).2.2
    have cnt : count.val < 2 ^ 33 := by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : Ring × ℕ => a.2 + 1) (get_of_all (l := l) (fun _ h => h) (ll ▸ hi)))
      rw [e1] at this; omega
    refine spec_bind (class_spec ring) fun ⟨c, _⟩ ⟨ec, _⟩ => spec_bind (Residue.at_spec _ c (by simp; omega)) fun a ea => ?_
    step as ⟨p', hp⟩
    refine spec_bind (row_spec W he ring count _ (by omega)) fun n en => spec_bind (Residue.at_spec _ c (by simp; omega)) fun b eb => ?_
    have nx := freshUnits_succ (m := m) l c.val i.val
    rw [e1, if_pos ec.symm, ← g2 _ (by omega), ← eb, show decide (c.val < 3) = decide (c < 3#usize) from rfl, ← en] at nx
    have := freshUnits_lt he.1 h c.val (show i.val + 1 ≤ l.length by omega)
    step as ⟨s, es⟩
    step as ⟨next', hn⟩
    refine ⟨_, rfl, by simp [hp, g0], fun j hj => ?_, fun d hd => ?_⟩ <;> dsimp only
    · rw [hp]
      by_cases f : j = i.val
      · rw [List.getElem!_append_right _ _ _ (by omega), f, g0, Nat.sub_self, e1, ← ec, ← g2 _ (by omega), ← ea]; rfl
      · rw [List.getElem!_append_left _ _ _ (by omega), g1 j (by omega)]
    · rw [hn, set_get _ _ _ _ (by simp; omega)]
      split
      · subst d; rw [es, nx]
      · rw [freshUnits_succ, e1, if_neg (by dsimp only; omega), add_zero, g2 d hd]
  · rintro it it' ⟨next, p⟩ nx g
    simp only [firm.probe.placed_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ll ▸ g⟩
theorem classes_spec (W : Words64) (next : Array Usize 5#usize) (F : program.Family) : firm.probe.classes next F ⦃ jobs no =>
    (∀ J ∈ jobs.val, ∃ c < 5, 0 < (next.val[c]!).val ∧ OneRow c (next.val[c]!).val (perBlock c * c * classRange) J ∧ J.family = F ∧ J.own = false ∧ J.table = 0#usize) ∧
      ∀ c < 5, 0 < (next.val[c]!).val → (no.val[c]!).val < jobs.val.length ∧ jobs.val[(no.val[c]!).val]!.«class».val = c ⦄ := by
  have := umax W
  unfold firm.probe.classes firm.probe.classes_loop
  refine index_loop _ (fun i (y : alloc.vec.Vec Job × Array Usize 5#usize) => y.1.val.length ≤ i ∧ (∀ J ∈ y.1.val, ∃ c < 5, 0 < (next.val[c]!).val ∧
    OneRow c (next.val[c]!).val (perBlock c * c * classRange) J ∧ J.family = F ∧ J.own = false ∧ J.table = 0#usize) ∧
      ∀ c < i, 0 < (next.val[c]!).val → (y.2.val[c]!).val < y.1.val.length ∧ y.1.val[(y.2.val[c]!).val]!.class.val = c) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro c it it' ⟨jobs, no⟩ hc nx ⟨g0, g1, g2⟩
    have hc : c.val < 5 := hc
    dsimp only at *
    simp only [firm.probe.classes_loop.body, nx, bind_tc_ok]
    step as ⟨_, back, _, hb⟩
    have fst (d) : (back jobs.len).val[d]! = if d = c.val then jobs.len else no.val[d]! := by rw [hb, set_get _ _ _ _ hc]
    refine spec_bind (Residue.at_spec _ c hc) fun a ea => ?_
    split <;> rename_i p
    · refine spec_bind (Residue.at_spec _ c hc) fun b eb => spec_bind (each_at c hc) fun n en => ?_
      have := Nat.mul_le_mul (perBlock_bounds hc).2 hc.le
      rw [← en] at this
      step as ⟨i4, e4⟩
      refine spec_bind (range_spec W) fun i5 e5 => ?_
      have : i4.val * i5.val ≤ 60 * (68 * 2 ^ 34) := Nat.mul_le_mul (by omega) (by rw [e5, classRange])
      step as ⟨i6, e6⟩
      refine spec_bind (job_spec ..) fun J ⟨j1, j2⟩ => ?_
      step as ⟨jobs', hj⟩
      refine ⟨_, rfl, by simp [hj]; omega, fun J' h => (List.mem_append.1 (hj ▸ h)).elim (g1 J') fun h => ?_, fun d hd pos => ?_⟩
      · exact List.mem_singleton.1 h ▸ ⟨_, hc, by rw [← ea]; scalar_tac, by rwa [e6, e4, e5, en, eb] at j1, j2⟩
      · dsimp only
        rw [fst, hj, List.length_append]
        split
        · subst d; rw [vec_len_val, List.getElem!_append_right _ _ _ le_rfl, Nat.sub_self]; exact ⟨by simp, j1.kind.1⟩
        · have := g2 d (by omega) pos
          rw [List.getElem!_append_left _ _ _ this.1]; exact ⟨by omega, this.2⟩
    · refine (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, g1, fun d hd pos => ?_⟩
      have : d ≠ c.val := fun f => p (by rw [ea, ← f]; scalar_tac)
      dsimp only
      rw [fst, if_neg this]; exact g2 d (by omega) pos
  · rintro it it' ⟨jobs, no⟩ nx ⟨_, g⟩
    simp only [firm.probe.classes_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem fresh_spec (W : Words64) [X : Ext] (A : Aes X aes) (hk : Seeded k) (label : String) (hl : (text label).length < 32) (nm : Array U8 64#usize)
    (G : program.Family) (hG : ∀ p V, G = .Known p V → p.val < 32) {F : ℕ → Prop} (hF : ∀ s < k.sets.val.length, InFamily G (nats k.sets.val)[s]! ↔ F (nats k.sets.val)[s]!)
    (asks : Slice (Ring × Usize)) {l} (el : l = asks.val.map fun x => (x.1, x.2.val)) (h1 : ∀ x ∈ l, Served x.1) (h2 : (l.map (·.2 + 1)).sum < 2 ^ 33) :
    firm.probe.fresh k (Rust.toStr label) nm G asks ⦃ r => AreFresh (degreeOf k.terms) l r.val (freshOf aes k label (bytes nm.val) F l) ⦄ := by
  have := asks.property
  have hv := hk.1.valid
  have ll : l.length = asks.val.length := by simp [el]
  unfold firm.probe.fresh
  refine spec_bind (small_spec _ hv) fun e he => spec_bind (placed_spec W he asks el h2) fun ⟨p, next⟩ ⟨⟨lp, gp⟩, gn⟩ => spec_bind (classes_spec W next G)
    fun ⟨jobs, no⟩ ⟨gj, go⟩ => spec_bind (logs_spec he) fun L hL => spec_bind (phi_spec hk.1 hL 0#usize hv.2.2.2.2.1) fun T hT =>
    spec_bind (prefix_of label hl) fun st hst => ?_
  simp only [lift, bind_tc_ok]
  have big (c : ℕ) (hc : c < 5) : (next.val[c]!).val < 2 ^ 41 := gn c hc ▸ freshUnits_lt he.1 h2 c le_rfl
  refine spec_bind (sweeps W X aes A k label st nm 0#u32 _ jobs.deref (fun _ => phiFactor k 0) (fun _ => 1) hk hst (by simp [cap])
    (fun i h => by obtain rfl : i = 0 := by simpa using h
                   exact hT) fun i h => ?_) fun D ⟨lD, hD⟩ => ?_
  · simp only [deref_val] at h ⊢
    obtain ⟨c, hc, p1, p2, p3, p4, p5⟩ := gj _ (List.getElem_mem h)
    exact ⟨by simp [p5], p2.ok hk hc ⟨p1, (big c hc).trans (by omega)⟩ (by rw [classRange]; interval_cases c <;> decide) hv.2.2.2.2.1 (p3 ▸ hG) (by simp [p4])⟩
  simp only [deref_val] at lD hD
  unfold firm.probe.fresh_loop
  refine spec_mono (fill_list _ (fun i d => IsVec (degreeOf k.terms) (degreeOf k.terms) (widened l[i]!.1) l[i]!.2 d (freshOf aes k label (bytes nm.val) F l i)) _ _ rfl ?_ ?_)
    fun r ⟨lr, g⟩ => ⟨lr.trans ll.symm, fun i hi => getElem!_pos r.val i hi ▸ g i (lr ▸ hi)⟩
  · intro i it it' y hi nx ly
    have hi : i.val < asks.val.length := hi
    simp only [firm.probe.fresh_loop.body, nx, bind_tc_ok]
    step as ⟨x, ex⟩
    obtain ⟨ring, count⟩ := x
    have e1 : l[i.val]! = (ring, count.val) := by rw [el, ask_get _ hi, ← ex]
    refine spec_bind (cell_spec p i (by omega)) fun a ea => spec_bind (Pₘ := fun d => IsVec (degreeOf k.terms) (degreeOf k.terms) (widened l[i.val]!.1) l[i.val]!.2 d
      (freshOf aes k label (bytes nm.val) F l i.val)) ?_ fun d hd => ?_
    · simp only [firm.probe.vector, uncurry_apply_pair, freshOf, e1]
      split <;> rename_i z
      · rw [if_pos (by rw [z]; rfl)]; exact (spec_ok _).2 trivial
      have pos : 0 < count.val := by scalar_tac
      obtain ⟨-, u2, u3⟩ := rowUnits_bounds he.1 ring count.val (decide (unitClass ring < 3))
      have le : freshUnits (degreeOf k.terms) l (unitClass ring) (i.val + 1) ≤ (next.val[unitClass ring]!).val :=
        gn _ u3 ▸ sum_le_sum_of_subset (filter_subset_filter _ (range_subset_range.2 (by omega)))
      replace ea : a.val = freshUnits (degreeOf k.terms) l (unitClass ring) i.val := by rw [ea, gp _ (by omega), e1]
      rw [freshUnits_succ, e1, if_pos rfl, ← ea] at le
      dsimp only at le
      obtain ⟨q1, q2⟩ := go _ u3 (by have := u2 pos; omega)
      refine spec_bind (class_spec ring) fun ⟨c, _⟩ ⟨ec, _⟩ => spec_bind (Residue.at_spec _ c (by simp; omega)) fun j ej => ?_
      rw [ec] at ej
      rw [← ej] at q1 q2
      refine spec_bind (at_slice _ j (by rw [deref_val]; omega)) fun S eS => ?_
      obtain ⟨c', -, -, p2, p3, p4, p5⟩ := gj _ (List.getElem_mem q1)
      have := hD _ q1 (lD ▸ q1)
      rw [getElem!_pos jobs.val _ q1, p2.kind.1] at q2
      subst q2
      rw [← getElem!_pos D.val _ (lD ▸ q1), ← deref_val D, ← eS, p2.kind.1, p2.lens, List.getElem!_cons_zero] at this
      have sv := get_of_all h1 (ll ▸ hi)
      rw [e1] at sv
      rw [if_neg (by omega), show decide (c < 3#usize) = decide (unitClass ring < 3) by rw [← ec]; rfl]
      refine spec_mono ((takesRows W e _ he _ _ _ _ _ _ S ring count a _ sv this ((big _ u3).trans (by omega)) pos le fun n h => by simp [h, unitClass]).1 _ 1
        (one_spec he.1) fun _ _ => rfl) fun d h => ?_
      rw [ea] at h le
      exact (congrArg (IsVec _ _ _ _ d) (one_sum he.1 sv p2 le (p3 ▸ hF) (w := fun s => phis k.terms 0 k.me.val (nats k.sets.val)[s]!)
        (W := fun r => 1 * (prodOn (members (nats k.sets.val)[r.1]!) (phiFactor k 0) * 1 ^ r.2)) fun s => same_phis fun _ => rfl)).mp h
    step as ⟨y', hy⟩
    exact ⟨_, _, rfl, hy, hd⟩
  · intro it it' y nx
    simp only [firm.probe.fresh_loop.body, nx, bind_tc_ok]; rfl
theorem masks : Masks := by
  intro W X aes A k j g hk m
  have named (s : String) (h : Label s) : (do
      let i ← lift (UScalar.cast .U8 j)
      let s1 ← lift (Array.to_slice (Array.make 1#usize [i]))
      let s2 ← lift (Array.to_slice g)
      let s3 ← lift (Array.to_slice (Array.make 2#usize [s1, s2]))
      hash.digest (Rust.toStr s) s3) ⦃ r => bytes r.val = digest s (le 1 j.val ++ bytes g.val) ⦄ := by
    simp only [lift, bind_tc_ok]
    exact spec_mono (digest_spec _ _ h) fun x hx => by
      have : le 1 j.val = bytes [UScalar.cast .U8 j] := by simp [le, bytes, byte, UScalar.cast_val_eq, Fin.ext_iff]
      simpa [joined, Rust.parts, Array.make, this] using hx
  refine ⟨fun asks h1 h2 => ?_, fun rings hj h1 h2 => ?_⟩
  · unfold firm.probe.masks
    have := named "seed-engine/firm-acct-name" ⟨by decide, by decide +kernel⟩
    simp only [lift, bind_tc_ok] at this ⊢
    refine spec_bind this fun nm hn => ?_
    rw [maskOf, ← hn]
    exact fresh_spec W A hk _ (by decide) nm .All (by simp) (by simp [InFamily]) asks rfl h1 (h2.trans (by decide))
  unfold firm.probe.veil
  have := named "seed-engine/firm-veil-name" ⟨by decide, by decide +kernel⟩
  simp only [lift, bind_tc_ok] at this ⊢
  refine spec_bind this fun nm hn => ?_
  step as ⟨Q, hQ⟩
  have eQ : Q.val = 2 ^ j.val := by
    rw [hQ, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
    simpa [U32.size, U32.numBits] using Nat.pow_lt_pow_right (show 1 < 2 by omega) hj
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec (Ring × Usize) => rings.val.map (·, 1) = v.val.map fun x => (x.1, x.2.val)) ?_ fun v hv => ?_
  · unfold firm.probe.ones firm.probe.ones_loop
    have := rings.property
    refine spec_mono (list_loop _ (fun x : Ring × Usize => (x.1, x.2.val)) (fun i => (rings.val[i]!, 1)) (fun _ => True) _ _ rfl ?_ ?_) fun r h =>
      (map_of_get rfl fun _ _ => rfl).trans h.1.symm
    · intro i it it' y hi nx l
      have hi : i.val < rings.val.length := hi
      simp only [firm.probe.ones_loop.body, nx, bind_tc_ok]
      refine spec_bind (at_slice rings i hi) fun r er => ?_
      step as ⟨y', hy⟩
      exact ⟨_, (r, 1#usize), rfl, hy, by simp [er]⟩
    · intro it it' y nx
      simp only [firm.probe.ones_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 rfl
  rw [veilOf, ← hn]
  refine fresh_spec W A hk _ (by decide) nm _ (fun p V e => by cases e; have := hk.1.me; have := hk.1.valid.2.2.1; omega) (fun s hs => ?_) v.deref
    (by rwa [deref_val]) (by simpa using h1) (by simp [Function.comp_def, cap] at h2 ⊢; omega)
  simp only [InFamily, (me_out hk hs).2, eQ, Nat.and_two_pow]
  cases (nats k.sets.val)[s]!.testBit j.val <;> simp

end Refine.SeedEngineFirm.Proof.Pass
