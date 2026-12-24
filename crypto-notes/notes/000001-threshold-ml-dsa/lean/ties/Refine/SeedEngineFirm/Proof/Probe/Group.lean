import Refine.SeedEngineFirm.Proof.Probe.Lanes
import Refine.SeedEngine.Proof.After.Equal
/-! # Runs that one pass draws -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)
open seed_engine.firm.probe (Group Found)
variable {k : keys.Keys} {aes : Cipher} {P : Plan} {nm : List Bytes} {names : ℕ} {L : Logs} {wanted : Slice (Wire × Usize × Usize)}

/-- The tables of a group hold φ for its slots. -/
def Tabled (k : keys.Keys) (g : Group) : Prop := g.tables.val.length = g.slots.val.length ∧ g.slots.val.length ≤ g.jobs.val.length ∧
  ∀ a < g.slots.val.length, (g.slots.val[a]!).val < k.terms.slots.val ∧ IsTable (degreeOf k.terms) k.terms.n.val g.tables.val[a]! (phiFactor k (g.slots.val[a]!).val)
/-- J draws the run t from the stream u under the name number id. -/
def Draws (k : keys.Keys) (P : Plan) (u : Use) (id : Usize) (slots : List Usize) (t : Wire × Usize × Usize) (J : Job) : Prop :=
  ∃ r a, (node P t.1.val).op = .Drawn r a ∧ let G := region P r.val; let ring := (node P t.1.val).ring; let skip := skipped ring t.2.1.val
    G.stream = u ∧ G.«name».1 = id ∧ (∀ b, G.unit ≠ .Number b) ∧ OneRow (unitClass ring) (rowUnits (degreeOf k.terms) ring (skip + t.2.2.val) false)
      (perBlock (unitClass ring) * G.start.val + a.val + rowUnits (degreeOf k.terms) ring (t.2.1.val - skip) false) J ∧ J.family = G.family ∧
    (J.own = true ↔ Owns G.family k.me.val) ∧ J.table.val < slots.length ∧ slots[J.table.val]! = G.slot
theorem place_spec (l : Slice Usize) (s : Usize) (h : s ∈ l.val) : firm.probe.place l s ⦃ a => a.val < l.val.length ∧ l.val[a.val]! = s ⦄ := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  have := l.property
  unfold firm.probe.place firm.probe.place_loop
  refine loop.spec_decr_nat (fun a => i - a.val) (fun a => a.val ≤ i) _ _ _ ?_ (by simp)
  intro a ha
  unfold firm.probe.place_loop.body
  refine spec_bind (at_slice l a (by omega)) fun b eb => ?_
  split <;> rename_i c
  · have : a.val ≠ i := fun d => by simp [eb, d, getElem!_pos l.val i hi, e] at c
    step as ⟨a', ea⟩
    omega
  · exact (spec_ok _).2 ⟨by omega, UScalar.eq_of_val_eq (by simpa [eb] using c)⟩
theorem contains_spec (l : Slice Usize) (s : Usize) : core.slice.Slice.contains core.cmp.PartialEqUsize l s ⦃ b => b = true ↔ s ∈ l.val ⦄ := by
  unfold core.slice.Slice.contains
  induction l.val with
  | nil => simp [List.anyM, pure]
  | cons a t ih =>
    by_cases c : s = a
    · simp [List.anyM, c, pure]
    · simpa [List.anyM, c] using ih
theorem table_of (hk : Keyed k) (hL : IsLogs (degreeOf k.terms) L) (g : Group) (h : Tabled k g) (hj : g.jobs.val.length < 2 ^ 32) (W : Words64) (s : Usize)
    (hs : s.val < k.terms.slots.val) : Group.table g k L s ⦃ a g' => g'.jobs = g.jobs ∧ g'.«from» = g.«from» ∧ (∃ t, g'.slots.val = g.slots.val ++ t ∧ t.length ≤ 1) ∧
      g'.tables.val.length = g'.slots.val.length ∧ (∀ a < g'.slots.val.length, (g'.slots.val[a]!).val < k.terms.slots.val ∧
        IsTable (degreeOf k.terms) k.terms.n.val g'.tables.val[a]! (phiFactor k (g'.slots.val[a]!).val)) ∧ a.val < g'.slots.val.length ∧ g'.slots.val[a.val]! = s ⦄ := by
  have := umax W
  obtain ⟨h1, h2, h3⟩ := h
  unfold Group.table
  refine spec_bind (contains_spec _ s) fun b hb => spec_bind (Pₘ := fun z : alloc.vec.Vec Usize × alloc.vec.Vec Table => s ∈ z.1.val ∧
    (∃ t, z.1.val = g.slots.val ++ t ∧ t.length ≤ 1) ∧ z.2.val.length = z.1.val.length ∧ ∀ a < z.1.val.length, (z.1.val[a]!).val < k.terms.slots.val ∧
      IsTable (degreeOf k.terms) k.terms.n.val z.2.val[a]! (phiFactor k (z.1.val[a]!).val)) ?_ fun ⟨v, T⟩ ⟨p1, p2, p3, p4⟩ =>
    spec_bind (place_spec v.deref s (by simpa using p1)) fun a ha => (spec_ok _).2 ⟨rfl, rfl, p2, p3, p4, by simpa only [deref_val] using ha⟩
  split <;> rename_i c
  · exact (spec_ok _).2 ⟨by simpa using hb.1 c, ⟨[], by simp⟩, h1, h3⟩
  step as ⟨v, hv⟩
  refine spec_bind (phi_spec hk hL s hs) fun T hT => ?_
  step as ⟨v', hv'⟩
  refine ⟨by simp [hv], ⟨_, hv, by simp⟩, by simp [hv, hv', h1], fun a ha => ?_⟩
  rw [hv, hv']
  by_cases d : a < g.slots.val.length
  · rw [List.getElem!_append_left _ _ _ d, List.getElem!_append_left _ _ _ (h1 ▸ d)]; exact h3 a d
  · rw [List.getElem!_append_right _ _ _ (by omega), List.getElem!_append_right _ _ _ (by omega), h1, show a - g.slots.val.length = 0 by simp [hv] at ha; omega]
    exact ⟨hs, hT⟩
theorem owner_spec (F : Family) (me : Usize) (h : me.val < 32) : firm.probe.owns F me ⦃ b => b = true ↔ Owns F me.val ⦄ := by
  cases F <;> simp only [firm.probe.owns, Owns]
  · simp
  · simp; scalar_tac
  · step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    have := bit_one ea eb
    rename_i u _ _
    cases d : u.val.testBit me.val <;> simp [d] at this ⊢ <;> scalar_tac
/-- The jobs of g draw the runs that g names. -/
def Grouped (k : keys.Keys) (P : Plan) (u : Use) (id : Usize) (wanted : List (Wire × Usize × Usize)) (g : Group) : Prop :=
  Tabled k g ∧ g.«from».val.length = g.jobs.val.length ∧ ∀ j < g.jobs.val.length, (g.«from».val[j]!).val < wanted.length ∧
    Draws k P u id g.slots.val wanted[(g.«from».val[j]!).val]! g.jobs.val[j]!
theorem add_spec (W : Words64) (hk : Keyed k) (ek : k.terms = P.terms) (hP : Drawable P) (hL : IsLogs (degreeOf k.terms) L) {l u id} (g : Group)
    (h : Grouped k P u id l g) (hj : g.jobs.val.length < 2 ^ 32) (i : Usize) (hi : i.val < l.length) {w lane count} (et : l[i.val]! = (w, lane, count))
    (hr : RunOk P names w.val lane.val count.val) {r a} (ho : (node P w.val).op = .Drawn r a) (h1 : (region P r.val).stream = u ∧ (region P r.val).«name».1 = id)
    (h2 : ∀ b, (region P r.val).unit ≠ .Number b) : Group.add g k L (region P r.val, a) (node P w.val).ring i (w, lane, count)
      ⦃ g' => Grouped k P u id l g' ∧ g'.«from».val = g.«from».val ++ [i] ⦄ := by
  have := umax W
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩, -⟩ := run_facts hP hr ho
  have := hk.me
  have := hk.valid.2.2.1
  obtain ⟨t, lf, g1⟩ := h
  unfold Group.add
  refine spec_bind (small_spec _ hk.valid) fun e he => spec_bind (table_of hk hL g t hj W _ (ek ▸ f7)) fun ⟨tb, g'⟩ ⟨p1, p2, ⟨x, p3, p4⟩, p5, p6, p7⟩ =>
    spec_bind (before_spec _ lane) fun skip es => spec_bind (class_spec _) fun ⟨_, n⟩ ⟨_, en⟩ => ?_
  have u3 := (rowUnits_bounds he.1 (node P w.val).ring 0 false).2.2
  have := Nat.mul_le_mul_right (region P r.val).start.val (en ▸ (perBlock_bounds u3).2 : n.val ≤ 12)
  have : skip.val ≤ lane.val ∧ skip.val < 64 := by rw [es, skipped]; split <;> omega
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  refine spec_bind (row_spec W he _ i6 false (by omega)) fun i7 e7 => ?_
  have := (rowUnits_bounds he.1 (node P w.val).ring i6.val false).1
  step as ⟨p, ep⟩
  step as ⟨i8, e8⟩
  refine spec_bind (row_spec W he _ i8 false (by omega)) fun len el => spec_bind (owner_spec _ k.me (by omega)) fun own eo => spec_bind (class_spec _) fun ⟨c, _⟩ ⟨ec, _⟩ =>
    spec_bind (job_spec ..) fun J ⟨j1, j2, j3, j4⟩ => ?_
  rw [p1, p2]
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  refine ⟨⟨⟨p5, by have := t.2.1; simp [p3, hv]; omega, p6⟩, by simp [hv, hv1, lf], fun j hj' => ?_⟩, hv1⟩
  dsimp only at hj' ⊢
  rw [hv, hv1]
  by_cases d : j < g.jobs.val.length
  · rw [List.getElem!_append_left _ _ _ d, List.getElem!_append_left _ _ _ (lf ▸ d), p3]
    obtain ⟨q1, r', a', q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := g1 j d
    exact ⟨q1, r', a', q2, q3, q4, q5, q6, q7, q8, by rw [List.length_append]; omega, by rwa [List.getElem!_append_left _ _ _ q9]⟩
  · rw [List.getElem!_append_right _ _ _ (by omega), List.getElem!_append_right _ _ _ (by omega), lf, show j - g.jobs.val.length = 0 by simp [hv] at hj'; omega]
    refine ⟨hi, r, a, ?_⟩
    simp only [List.getElem!_cons_zero, et]
    exact ⟨ho, h1.1, h1.2, h2, by rwa [ec, el, e8, ep, e5, e4, e7, e6, en, es] at j1, j2, j3 ▸ eo, j4 ▸ p7⟩
/-- The wire of run i is drawn from a region of numbers. -/
def Numbered' (P : Plan) (t : Wire × Usize × Usize) : Prop := ∃ r a b, (node P t.1.val).op = .Drawn r a ∧ (region P r.val).unit = .Number b
theorem group_of (W : Words64) (hk : Keyed k) (ek : k.terms = P.terms) (hP : Drawable P) (hL : IsLogs (degreeOf k.terms) L) (u : Use) (id first : Usize)
    (hl : wanted.val.length < cap) (hw : ∀ t ∈ wanted.val, RunOk P names t.1.val t.2.1.val t.2.2.val) (hf : first.val ≤ wanted.val.length) (done : Slice Bool)
    (hd : done.val.length = wanted.val.length) (hn : ∀ i < wanted.val.length, Numbered' P wanted.val[i]! → done.val[i]! = true) :
    Group.of (k, L) P (u, id) wanted first done ⦃ g done' => Grouped k P u id wanted.val g ∧ done'.val.length = wanted.val.length ∧
      (∀ i < wanted.val.length, done'.val[i]! = true ↔ done.val[i]! = true ∨ i ∈ nats g.«from».val) ∧ (∀ i ∈ nats g.«from».val, done.val[i]! = false) ∧
      (∀ i < wanted.val.length, first.val ≤ i → ∀ r a, (node P wanted.val[i]!.1.val).op = .Drawn r a → (region P r.val).stream = u → (region P r.val).«name».1 = id →
        done'.val[i]! = true) ∧ g.jobs.val.length ≤ wanted.val.length ⦄ := by
  unfold cap at hl
  unfold Group.of Group.of_loop
  refine index_loop _ (fun n (y : Slice Bool × Group) => Grouped k P u id wanted.val y.2 ∧ y.1.val.length = wanted.val.length ∧
    (∀ i < wanted.val.length, y.1.val[i]! = true ↔ done.val[i]! = true ∨ i ∈ nats y.2.from.val) ∧ (∀ i ∈ nats y.2.from.val, done.val[i]! = false) ∧
    (∀ i < n, first.val ≤ i → ∀ r a, (node P wanted.val[i]!.1.val).op = .Drawn r a → (region P r.val).stream = u → (region P r.val).name.1 = id → y.1.val[i]! = true) ∧
      y.2.jobs.val.length ≤ n) _ _ _ _ hf ⟨⟨by simp [Tabled], by simp, by simp⟩, hd, by simp [nats], by simp [nats], by omega, by simp⟩ ?_ ?_
  · rintro i it it' ⟨d, g⟩ hi nx ⟨g1, g2, g3, g4, g5, g6⟩
    have hi : i.val < wanted.val.length := hi
    dsimp only at *
    simp only [Group.of_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice wanted i hi) fun ⟨w, lane, count⟩ e => spec_bind (at_slice d i (by omega)) fun b eb => ?_
    have hr := get_of_all hw hi
    rw [← e] at hr
    refine spec_bind (Pₘ := fun z : Bool × Group => Grouped k P u id wanted.val z.2 ∧ (z = (b, g) ∧ (∀ r a, (node P w.val).op = .Drawn r a →
      (region P r.val).stream = u → (region P r.val).name.1 = id → b = true) ∨ b = false ∧ z.1 = true ∧ z.2.from.val = g.from.val ++ [i])) ?_ ?_
    · simp only [Group.offer, uncurry_apply_pair]
      refine spec_bind (drawn_at P w hr.1) fun o ho => ?_
      rcases o with _ | ⟨r, a⟩
      · exact (spec_ok _).2 ⟨g1, .inl ⟨rfl, fun r a c => absurd c (ho r a)⟩⟩
      have one (r' a') (c : (node P w.val).op = .Drawn r' a') : r' = r := by rw [show (node P w.val).op = .Drawn r a from ho] at c; cases c; rfl
      refine spec_bind (cell_spec P.regions r (run_facts hP hr ho).1.2.2.2.1) ?_
      rintro _ rfl
      cases b
      · simp only [Bool.false_eq_true, if_false, After.use_eq, bind_tc_ok, After.is, decide_eq_true_eq]
        split <;> rename_i c
        · rw [show (P.regions.val[r.val]!).name = ((P.regions.val[r.val]!).name.1, (P.regions.val[r.val]!).name.2) from rfl, uncurry_apply_pair]
          split <;> rename_i c'
          · refine spec_bind (cell_spec P.nodes w hr.1) ?_
            rintro _ rfl
            exact spec_bind (add_spec W hk ek hP hL g g1 (by omega) i hi e.symm hr ho ⟨c, c'⟩ fun b d => by
              have := (g3 _ hi).2 (.inl (hn _ hi (e ▸ ⟨r, a, b, ho, d⟩))); simp [← eb] at this) fun g' h => (spec_ok _).2 ⟨h.1, .inr ⟨trivial, rfl, h.2⟩⟩
          · exact (spec_ok _).2 ⟨g1, .inl ⟨rfl, fun r' a' p _ q => absurd (one _ _ p ▸ q) c'⟩⟩
        · exact (spec_ok _).2 ⟨g1, .inl ⟨rfl, fun r' a' p q => absurd (one _ _ p ▸ q) c⟩⟩
      · exact (spec_ok _).2 ⟨g1, .inl ⟨rfl, fun _ _ _ _ _ => rfl⟩⟩
    rintro ⟨b', g'⟩ ⟨p1, p2⟩
    step as ⟨d', hd'⟩
    have get (j : ℕ) : d'.val[j]! = if j = i.val then b' else d.val[j]! := by rw [hd', Slice.set_val_eq, get_set _ (by omega)]
    rcases p2 with ⟨p2, p3⟩ | ⟨p2, p3, p4⟩
    · cases p2
      have same (j : ℕ) : d'.val[j]! = d.val[j]! := by rw [get]; split; exacts [by subst j; exact eb, rfl]
      refine ⟨_, rfl, p1, by simp [hd', g2], by simpa only [same] using g3, g4, fun j hj h1 r a => ?_, by dsimp only; omega⟩
      by_cases c : j = i.val
      · rw [same, c, ← e, ← eb]; exact p3 r a
      · rw [same]; exact g5 j (by omega) h1 r a
    · dsimp only at p3 p4
      have := p1.2.1
      have := g1.2.1
      refine ⟨_, rfl, p1, by simp [hd', g2], fun j hj => ?_, fun j hj => ?_, fun j hj h1 r a q1 q2 q3 => ?_, by simp [p4] at *; omega⟩ <;> dsimp only at *
      · rw [get, p4, nats_append, List.mem_append, ← or_assoc, ← g3 j hj]
        by_cases c : j = i.val <;> simp [c, p3, nats]
      · rcases List.mem_append.1 (by rwa [p4, nats_append] at hj) with c | c
        · exact g4 j c
        · obtain rfl : j = i.val := by simpa [nats] using c
          exact Bool.eq_false_iff.2 fun c => by have := (g3 _ hi).2 (.inl c); simp [← eb, p2] at this
      · rw [get]; split; exacts [p3, g5 j (by omega) h1 r a q1 q2 q3]
  · rintro it it' ⟨d, g⟩ nx g
    simp only [Group.of_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem put_spec (W : Words64) (hk : Seeded k) (ek : k.terms = P.terms) (hP : Drawable P) {e} (he : IsSmall e (degreeOf k.terms)) {u id l J} {w : Wire} {lane count : Usize}
    (h : Draws k P u id l (w, lane, count) J) (hr : RunOk P names w.val lane.val count.val) (D : Drawn) (hD : HoldsSums (degreeOf k.terms) J.«class».val
      (nats J.lens.val)[0]! J.own D (rowsOf k 0 J) (fun x => prodOn (members (nats k.sets.val)[x.1]!) (phiFactor k (l[J.table.val]!).val) * 1 ^ x.2)
        (rowUnit aes (useLabel u) k nm[id.val]! 0 J)) (old : store.Data × store.Data) (ho : old.2 = .None ∨ IsRun aes P k nm w.val lane.val count.val old) :
    firm.probe.put e D ((node P w.val).ring, lane, count) J.own old ⦃ IsRun aes P k nm w.val lane.val count.val ⦄ := by
  have := umax W
  obtain ⟨r, a, o, rfl, rfl, h2, h3, h4, h5, -, h6⟩ := h
  obtain ⟨⟨f1, f2, f3, -⟩, -, -, f4, f5, f6⟩ := run_facts hP hr o
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := swept_of f4 f6 h2
  have m8 := he.1.bounds
  have em := he.2.1
  have dm : deg P = degreeOf k.terms := by rw [deg, ek]
  dsimp only at *
  rw [h3.kind.1, h3.lens, h6] at hD
  unfold firm.probe.put
  refine spec_bind (before_spec _ lane) fun skip es => ?_
  have : skip.val < 64 := by rw [es, skipped]; split <;> omega
  have sk : skip.val ≠ 0 → (node P w.val).ring = .Bit := fun c => by_contra fun d => c (by rw [es, skipped, if_neg d])
  have len := (rowUnits_bounds he.1 (node P w.val).ring (skip.val + count.val) false).1
  have there {I : Finset (ℕ × ℕ)} {a b c} : (combine (node P w.val).ring a I b c).There := by cases (node P w.val).ring <;> simp [combine, Vec.There]
  step as ⟨i, ei⟩
  rw [← es, ← ei] at hD h3
  have T := takesRows W e _ he _ _ _ _ _ _ D _ i 0#usize false s5 hD (by rw [List.getElem!_cons_zero, ei]; omega) (by omega) (by simp) fun _ _ => rfl
  refine spec_bind (T.1 _ 1 (one_spec he.1) fun _ _ => rfl) fun d hd => ?_
  rw [s4] at hd
  refine spec_bind (cut_spec W d e.m skip count (by omega) (by omega) sk there (by rwa [em, ← ei])) fun d1 h1 => ?_
  have one {W' : ℕ × ℕ → Weights} {v : ℕ → Weights} (hw : ∀ s, Same (unitClass (node P w.val).ring) (W' (s, 0)) (v (nats k.sets.val)[s]!)) := s4 ▸ one_sum (k := k) (F := InFamily (region P r.val).family) (aes := aes) (label := useLabel (region P r.val).stream)
    (nm := nm[(region P r.val).name.1.val]!) (count := i.val) (wide := false) (b := (0#usize).val) he.1 s5 h3 (by simp) (fun _ _ => by rw [h4]) hw
  rw [one (v := phis k.terms (region P r.val).slot.val k.me.val) fun s => same_phis s2, em, ei, es, show (0#usize).val = 0 from rfl, run_eq s1 f2, ek, ← drawn_points o, ← ek, ← dm] at h1
  obtain ⟨old1, old2⟩ := old
  rw [uncurry_apply_pair]
  split <;> rename_i c
  · step as ⟨i1, e1⟩
    obtain rfl : i1 = i := by scalar_tac
    have c3 : unitClass (node P w.val).ring < 3 := by
      by_contra d
      have := h5.1 c
      rw [f5 (by simp [s3 (by omega)]) (by simp [s3 (by omega)]) (by simp [s3 (by omega)])] at this
      exact this
    refine spec_bind (T.2 c c3 rfl) fun d3 hd => spec_bind (cut_spec W d3 1#usize skip count (by simp) (by omega) sk there (by rwa [← ei])) fun d4 h4' =>
      (spec_ok _).2 ⟨h1, ?_⟩
    rw [one (v := 1) fun s => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ei, es, show (0#usize).val = 0 from rfl, run_eq s1 f2] at h4'
    rw [drawn_values o, if_pos (h5.1 c), dm]
    exact h4'
  · refine (spec_ok _).2 ⟨h1, ho.elim (fun e => ?_) (·.2)⟩
    rw [drawn_values o, if_neg (mt h5.2 c), show old2 = .None from e]
    trivial

end Refine.SeedEngineFirm.Proof.Pass
