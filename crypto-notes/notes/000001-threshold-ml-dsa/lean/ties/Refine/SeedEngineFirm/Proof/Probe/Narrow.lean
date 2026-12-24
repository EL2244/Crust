import Refine.SeedEngineFirm.Proof.Probe.Group
import Refine.SeedEngineFirm.Proof.Mirror.Clone
/-! # Runs of numbers, which a small plan draws -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)
open seed_engine.firm.probe (Found)
variable {k : keys.Keys} {aes : Cipher} {P : Plan} {nm : List Bytes} {names : ℕ} {wanted : Slice (Wire × Usize × Usize)}

/-- Node n on region G, both with number j in the small plan, draw the run t of P. -/
def Narrows (P : Plan) (t : Wire × Usize × Usize) (j : ℕ) (G : Region) (n : Node) : Prop :=
  ∃ r a b block each j' a', (node P t.1.val).op = .Drawn r a ∧ (region P r.val).unit = .Number b ∧ b.val * block = 16 ∧ block ≤ 8 ∧
    ((∃ h, (node P t.1.val).ring = .Z h) ∧ each = 1 ∨ (∃ h, (node P t.1.val).ring = .L h) ∧ each = 256) ∧
    n = { node P t.1.val with count := t.2.2, op := .Drawn j' a' } ∧ j'.val = j ∧ a'.val = (a.val + each * t.2.1.val) % block ∧
    G = { region P r.val with also := 0#u32, copy := none, len := G.len, start := G.start } ∧ G.len.val = a'.val + each * t.2.2.val ∧
    G.start.val = (region P r.val).start.val + (a.val + each * t.2.1.val) / block
theorem number_at (hP : Drawable P) {w : Wire} {lane count} (h : RunOk P names w.val lane count) : firm.probe.number_at P w ⦃ o => o.elim
    (∀ x y, ¬ Numbered' P (w, x, y)) fun p => ∃ r b, (node P w.val).op = .Drawn r p.2 ∧ p.1 = region P r.val ∧ p.1.unit = .Number b ⦄ := by
  unfold firm.probe.number_at
  refine spec_bind (drawn_at P w h.1) fun o ho => ?_
  rcases o with _ | ⟨r, a⟩ <;> simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  · exact (spec_ok _).2 fun _ _ ⟨r, a, _, e, _⟩ => ho r a e
  refine spec_bind (cell_spec P.regions r (run_facts hP h ho).1.2.2.2.1) fun G eG => ?_
  have one (x y) (c : Numbered' P (w, x, y)) : ∃ b, G.unit = .Number b := by
    obtain ⟨r', a', b, e, u⟩ := c
    rw [show (node P w.val).op = .Drawn r a from ho] at e; cases e
    exact ⟨b, eG ▸ u⟩
  cases u : G.unit <;> simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, if_true, spec_ok, Option.elim]
  case Number b => exact ⟨r, b, ho, by rw [← u]; exact eG, rfl⟩
  all_goals exact fun x y c => by simpa [u] using one x y c
theorem narrow_add (W : Words64) (hP : Drawable P) (g : firm.probe.Narrow) (hg : g.regions.val.length < 2 ^ 32 ∧ g.nodes.val.length < 2 ^ 32 ∧ g.«from».val.length < 2 ^ 32)
    (i : Usize) {w : Wire} {lane count : Usize} (h : RunOk P names w.val lane.val count.val) {r a b} (ho : (node P w.val).op = .Drawn r a)
    (hu : (region P r.val).unit = .Number b) : firm.probe.Narrow.add g (node P w.val) (region P r.val, a) i (w, lane, count) ⦃ g' => ∃ G n,
      g'.regions.val = g.regions.val ++ [G] ∧ g'.nodes.val = g.nodes.val ++ [n] ∧ g'.«from».val = g.«from».val ++ [i] ∧
        Narrows P (w, lane, count) g.regions.val.length G n ⦄ := by
  have := umax W
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩, -, -, fu, -⟩ := run_facts hP h ho
  have hb : (b.val = 2 ∨ b.val = 4 ∨ b.val = 8) ∧ ((∃ h, (node P w.val).ring = .Z h) ∨ ∃ h, (node P w.val).ring = .L h) := by
    rw [hu] at fu
    cases e : (node P w.val).ring <;> simp [e, FitsUnit, Numbered] at fu ⊢ <;> rw [fu] <;> split_ifs <;> simp
  simp only [firm.probe.Narrow.add, uncurry_apply_pair, Clone.node, bind_tc_ok, hu, program.Unit.bytes]
  refine spec_bind (Pₘ := fun c : Bool => if c then ∃ h, (node P w.val).ring = .L h else ∃ h, (node P w.val).ring = .Z h)
    (by rcases hb.2 with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [e, program.Ring.whole]) fun c hc => spec_bind (Pₘ := fun each : Usize =>
      (∃ h, (node P w.val).ring = .Z h) ∧ each.val = 1 ∨ (∃ h, (node P w.val).ring = .L h) ∧ each.val = 256) (by cases c <;> simpa using hc) fun each he => ?_
  have : each.val * lane.val ≤ 256 * lane.val ∧ each.val * count.val ≤ 256 * count.val := by rcases he with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> omega
  step as ⟨i1, e1⟩
  step as ⟨first, ef⟩
  step as ⟨i2, e2⟩
  have e2 : i2.val = b.val := by simpa using e2
  have : i2.val ≠ 0 := by omega
  step as ⟨block, eb⟩
  have eb : b.val * block.val = 16 ∧ 0 < block.val ∧ block.val ≤ 8 := by rw [eb, e2]; rcases hb.1 with e | e | e <;> rw [e] <;> decide
  step as ⟨i3, e3⟩
  have := Nat.div_le_self first.val block.val
  have := Nat.mod_lt first.val eb.2.1
  step as ⟨start, es⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨len, el⟩
  step as ⟨i7, e7⟩
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  step as ⟨v2, hv2⟩
  exact ⟨_, _, hv1, hv, hv2, r, a, b, _, _, _, i7, ho, hu, eb.1, eb.2.2, he, rfl, rfl, by rw [e7, ef, e1], by simp only [hu], by dsimp only; omega,
    by rw [es, e3, ef, e1]⟩
/-- The small plan of g draws the runs that g names. -/
structure Narrowed (P : Plan) (l : List (Wire × Usize × Usize)) (n : ℕ) (g : firm.probe.Narrow) : Prop where
  lengths : g.regions.val.length = g.«from».val.length ∧ g.nodes.val.length = g.«from».val.length ∧ g.«from».val.length ≤ n
  order : (nats g.«from».val).Pairwise (· < ·) ∧ ∀ i ∈ nats g.«from».val, i < n
  runs : ∀ j < g.«from».val.length, Narrows P l[(g.«from».val[j]!).val]! j g.regions.val[j]! g.nodes.val[j]!
theorem narrow_of (W : Words64) (hP : Drawable P) (hl : wanted.val.length < cap) (hw : ∀ t ∈ wanted.val, RunOk P names t.1.val t.2.1.val t.2.2.val)
    (done : Slice Bool) (hd : done.val = List.replicate wanted.val.length false) : firm.probe.Narrow.of P wanted done ⦃ g d => Narrowed P wanted.val wanted.val.length g ∧
      d.val.length = wanted.val.length ∧ ∀ i < wanted.val.length, (d.val[i]! = true ↔ i ∈ nats g.«from».val) ∧ (Numbered' P wanted.val[i]! → d.val[i]! = true) ⦄ := by
  unfold cap at hl
  unfold firm.probe.Narrow.of firm.probe.Narrow.of_loop
  refine index_loop _ (fun n (y : Slice Bool × firm.probe.Narrow) => Narrowed P wanted.val n y.2 ∧ y.1.val.length = wanted.val.length ∧ ∀ i < wanted.val.length,
    (y.1.val[i]! = true ↔ i ∈ nats y.2.from.val) ∧ (i < n → Numbered' P wanted.val[i]! → y.1.val[i]! = true)) _ _ _ _ (by simp)
    ⟨⟨by simp, by simp [nats], by simp⟩, by simp [hd], fun i hi => by simp [hd, hi, nats]⟩ ?_ ?_
  · rintro i it it' ⟨d, g⟩ hi nx ⟨⟨⟨l1, l2, l3⟩, ⟨o1, o2⟩, g1⟩, g2, g3⟩
    have hi : i.val < wanted.val.length := hi
    dsimp only at *
    simp only [firm.probe.Narrow.of_loop.body, nx, bind_tc_ok]
    refine spec_bind (at_slice wanted i hi) fun ⟨w, lane, count⟩ e => ?_
    have hr := get_of_all hw hi
    rw [← e] at hr
    refine spec_bind (number_at hP hr) fun o ho => ?_
    rcases o with _ | ⟨G, a⟩
    · refine (spec_ok _).2 ⟨_, rfl, ⟨⟨l1, l2, by dsimp only; omega⟩, ⟨o1, fun x h => (o2 x h).trans (by omega)⟩, g1⟩, g2, fun j hj => ⟨(g3 j hj).1, fun c p => ?_⟩⟩
      by_cases f : j = i.val
      · exact absurd (e ▸ f ▸ p) (ho lane count)
      · exact (g3 j hj).2 (by omega) p
    obtain ⟨r, b, h1, rfl, h2⟩ := ho
    refine spec_bind (cell_spec P.nodes w hr.1) ?_
    rintro _ rfl
    refine spec_bind (narrow_add W hP g (by omega) i hr h1 h2) fun g' ⟨G, n, p1, p2, p3, p4⟩ => ?_
    step as ⟨d', hd'⟩
    refine ⟨_, rfl, ⟨by simp [p1, p2, p3]; omega, ?_, fun j hj => ?_⟩, by simp [hd', g2], fun j hj => ?_⟩ <;> dsimp only at *
    · rw [p3, nats_append, List.pairwise_append]
      exact ⟨⟨o1, by simp [nats], by simpa [nats] using fun x h => o2 _ (List.mem_map_of_mem h)⟩, fun x h =>
        (List.mem_append.1 h).elim (fun h => (o2 x h).trans (by omega)) fun h => by simp [nats] at h; omega⟩
    · rw [p1, p2, p3]
      by_cases c : j < g.from.val.length
      · rw [List.getElem!_append_left _ _ _ c, List.getElem!_append_left _ _ _ (l1 ▸ c), List.getElem!_append_left _ _ _ (l2 ▸ c)]; exact g1 j c
      · have : j = g.from.val.length := by simp [p3] at hj; omega
        rw [List.getElem!_append_right _ _ _ (by omega), List.getElem!_append_right _ _ _ (by omega), List.getElem!_append_right _ _ _ (by omega), l1, l2, this,
          Nat.sub_self]
        simpa only [List.getElem!_cons_zero, ← e, l1] using p4
    · rw [hd', Slice.set_val_eq, get_set _ (by omega), p3, nats_append, List.mem_append, ← (g3 j hj).1]
      by_cases c : j = i.val
      · simp [c, nats]
      · simpa [c, nats] using fun d => (g3 j hj).2 (by omega)
  · rintro it it' ⟨d, g⟩ nx ⟨g1, g2, g3⟩
    simp only [firm.probe.Narrow.of_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, g2, fun i hi => (g3 i hi).imp_right (· hi)⟩
/-- The small plan. -/
def smallOf (P : Plan) (g : firm.probe.Narrow) : Plan :=
  { P with nodes := g.nodes, steps := alloc.vec.Vec.new _, publics := alloc.vec.Vec.new _, regions := g.regions }
theorem small_drawable {l g} (hP : Drawable P) (hl : l.length < cap) (hw : ∀ t ∈ l, RunOk P names t.1.val t.2.1.val t.2.2.val) (h : Narrowed P l l.length g) :
    Drawable (smallOf P g) := by
  obtain ⟨l1, l2, l3⟩ := h.lengths
  have run (j) (hj : j < g.from.val.length) := get_of_all hw (h.order.2 _ (Gr.nats_at g.from.val j ▸ get_of_all (l := nats g.from.val) (fun _ h => h) (by simpa using hj)))
  have op (j) (hj : j < g.from.val.length) : ∃ r a, (node (smallOf P g) j).op = .Drawn r a ∧ r.val = j := by
    obtain ⟨_, _, _, _, _, r, a, -, -, -, -, -, e, e', -⟩ := h.runs j hj
    exact ⟨r, a, by rw [node, smallOf, e], e'⟩
  have unit (j) (hj : j < g.from.val.length) : WideRegion (smallOf P g) j ∧ (∃ b, g.regions.val[j]!.unit = .Number b) ∧ g.regions.val[j]!.copy = none := by
    obtain ⟨r, a, b, _, _, _, _, p1, p2, -, -, p3, -, -, -, p4, -⟩ := h.runs j hj
    obtain ⟨-, -, -, f1, f2, -⟩ := run_facts hP (run j hj) p1
    have u : g.regions.val[j]!.unit = .Number b := by rw [p4, ← p2]
    have c : g.regions.val[j]!.copy = none := by rw [p4]
    refine ⟨⟨.inl ?_, fun _ => ?_, fun x hx => absurd (c.symm.trans hx) nofun, fun d => absurd (u.symm.trans d) nofun⟩, ⟨b, u⟩, c⟩ <;> simp only [region, smallOf]
    · rw [u, ← p2]; rcases p3 with ⟨⟨n, e⟩, -⟩ | ⟨⟨n, e⟩, -⟩ <;> simp only [e, FitsUnit, p2, reduceCtorEq, or_self, and_false, or_false] at f1 ⊢ <;> exact ⟨_, f1⟩
    · rw [p4]; exact f2 (by simp [p2]) (by simp [p2]) (by simp [p2])
  refine ⟨hP.terms, ⟨by show g.nodes.val.length < _; omega, by show g.regions.val.length < _; omega, hP.lengths.2.2⟩, fun j hj => ?_, hP.bits,
    fun j hj => .inr (.inr (.inr (.inl (unit j (l1 ▸ hj)).1))), all_of_get fun j hj => ?_, all_of_get fun j hj x hx => absurd ((unit j (l1 ▸ hj)).2.2.symm.trans hx) nofun,
    fun j hj j' _ _ c => ?_, fun w w' r a a' h1 h2 p q => ?_, fun w w' r a a' _ h2 _ q => ?_⟩
  · have hj : j < g.from.val.length := l2 ▸ hj
    obtain ⟨r, a, b, _, each, j', a', p1, p2, -, -, p3, p4, p5, -, p6, p7, -⟩ := h.runs j hj
    obtain ⟨⟨f1, f2, f3, -⟩, -, f4, f5, -⟩ := run_facts hP (run j hj) p1
    simp only [PieceOk, node, region, smallOf, p4, p5, cap]
    refine ⟨⟨f1, by unfold node at *; omega, l1 ▸ hj, ?_⟩, f4, by rw [p6]; exact f5⟩
    rcases p3 with ⟨⟨n, e⟩, rfl⟩ | ⟨⟨n, e⟩, rfl⟩ <;> simp only [node] at e <;> simp only [Batch.pieces, e] <;> omega
  · have hj : j < g.from.val.length := l1 ▸ hj
    obtain ⟨r, a, b, block, each, j', a', p1, p2, p8, p9, p3, -, -, p5, p6, p7, p10⟩ := h.runs j hj
    obtain ⟨⟨f1, f2, f3, -, f4, -, f5, -, f6⟩, f7, -, -, -, f8⟩ := run_facts hP (run j hj) p1
    have f8 : (region P r.val).start.val + (b.val * (region P r.val).len.val + 15) / 16 ≤ 2 ^ 50 := by simpa [Probed, p2, blocksOf, unitBytes] using f8
    have le : a.val + each * l[(g.from.val[j]!).val]!.2.1.val + each * l[(g.from.val[j]!).val]!.2.2.val ≤ (region P r.val).len.val ∧ 0 < each := by
      rcases p3 with ⟨⟨n, e⟩, rfl⟩ | ⟨⟨n, e⟩, rfl⟩ <;> simp only [Batch.pieces, e] at f4 <;> omega
    have := Nat.mul_le_mul_left each f1
    generalize a.val + each * l[(g.from.val[j]!).val]!.2.1.val = first at *
    have := Nat.mod_le first block
    have := Nat.mul_le_mul_left b.val (Nat.mul_div_le first block)
    have := Nat.mul_le_mul_left b.val (show first + 1 ≤ (region P r.val).len.val by omega)
    have : 0 < b.val := Nat.pos_of_mul_pos_right (p8 ▸ (by omega : 0 < 16) : 0 < b.val * block)
    rw [← mul_assoc, p8, Nat.mul_succ] at *
    simp only [smallOf, cap]
    exact ⟨by rw [p6]; exact f5, by omega, by rw [p6]; exact f7⟩
  · obtain ⟨b, e⟩ := (unit j (l1 ▸ hj)).2.1
    cases e.symm.trans c
  · obtain ⟨_, _, p', e⟩ := op w (l2 ▸ h1.trans h2)
    obtain ⟨_, _, q', e'⟩ := op w' (l2 ▸ h2)
    rw [p] at p'; rw [q] at q'; cases p'; cases q'; omega
  · obtain ⟨_, _, q', _⟩ := op w' (l2 ▸ h2)
    rw [q] at q'; cases q'
theorem small_points {l g} (ek : k.terms = P.terms) (hP : Drawable P) (hw : ∀ t ∈ l, RunOk P names t.1.val t.2.1.val t.2.2.val) (h : Narrowed P l l.length g) {j}
    (hj : j < g.«from».val.length) {d : store.Data} (hd : IsVec (deg P) (deg P) (node (smallOf P g) j).ring (node (smallOf P g) j).count.val d
      ((allDrawn aes (smallOf P g) k nm).points j)) : let t := l[(g.«from».val[j]!).val]!; IsRun aes P k nm t.1.val t.2.1.val t.2.2.val (d, .None) := by
  have run := get_of_all hw (h.order.2 _ (Gr.nats_at g.from.val j ▸ get_of_all (l := nats g.from.val) (fun _ h => h) (by simpa using hj)))
  obtain ⟨r, a, b, block, each, j', a', p1, p2, p8, -, p3, p4, p5, p6, p7, -, p10⟩ := h.runs j hj
  obtain ⟨⟨-, f2, -⟩, -, -, -, f3, -⟩ := run_facts hP run p1
  have en : node (smallOf P g) j = _ := p4
  have eG : region (smallOf P g) j'.val = _ := p5 ▸ p7
  have held : heldBits (smallOf P g) j = heldBits P l[(g.from.val[j]!).val]!.1.val := by
    have n1 : ¬ FromSmall (smallOf P g) j := fun ⟨_, _, e, u⟩ => by rw [en] at e; cases e; rw [eG, p2] at u; cases u
    have n2 : ¬ FromSmall P l[(g.from.val[j]!).val]!.1.val := fun ⟨_, _, e, u⟩ => by rw [p1] at e; cases e; rw [p2] at u; cases u
    simp only [heldBits, en, n1, n2, if_false]; rfl
  rw [drawn_points (r := j') (a := a') (by rw [en]), held, p6, narrow_eq (G := region P r.val) (n := node P l[(g.from.val[j]!).val]!.1.val) p2 p8 p3
    (by rw [eG]; exact ⟨rfl, rfl, rfl⟩) (by rw [← p10, ← p5]; rfl) (by rw [en]) (by rw [en]; exact f2), eG, en] at hd
  refine ⟨by rw [drawn_points p1]; exact hd, ?_⟩
  rw [drawn_values p1, f3 (by simp [p2]) (by simp [p2]) (by simp [p2]), if_neg (by simp [Owns])]
  trivial

end Refine.SeedEngineFirm.Proof.Pass
