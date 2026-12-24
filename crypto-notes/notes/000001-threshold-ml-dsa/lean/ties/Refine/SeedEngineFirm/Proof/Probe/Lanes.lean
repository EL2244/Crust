import Refine.SeedEngineFirm.Proof.Probe.Fresh
import Refine.SeedEngine.Proof.Draw
import Refine.SeedEngine.Proof.Wire.Copy
/-! # Runs of lanes of drawn wires -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)
variable {m w : ℕ} {k : keys.Keys} {aes : Cipher} {P : Plan} {nm : List Bytes} {r a : Usize}

theorem lanes_map {α : Type} {N a c : ℕ} (h : a + c ≤ N) (f : ℕ → α) : (((List.range N).map f).drop a).take c = (List.range c).map fun i => f (a + i) :=
  List.ext_getElem (by simp; omega) fun i _ _ => by simp
theorem drawn_points (h : (node P w).op = .Drawn r a) : (allDrawn aes P k nm).points w = total aes k nm[(region P r.val).«name».1.val]! (region P r.val) (node P w)
    a.val (heldBits P w) id (phis P.terms (region P r.val).slot.val k.me.val) := by simp only [allDrawn, drawnOn, h, if_true]
theorem drawn_values (h : (node P w).op = .Drawn r a) : (allDrawn aes P k nm).values w = if Owns (region P r.val).family k.me.val then
    total aes k nm[(region P r.val).«name».1.val]! (region P r.val) (node P w) a.val 0 id 1 else .none := by simp only [allDrawn, drawnOn, h, true_and]
theorem not_drawn (h : ∀ r a, (node P w).op ≠ .Drawn r a) : (allDrawn aes P k nm).points w = .none ∧ (allDrawn aes P k nm).values w = .none := by
  cases e : (node P w).op
  case Drawn => exact absurd e (h _ _)
  all_goals simp [allDrawn, e]
/-- The lanes before lane a in its first unit. -/
def skipped (ring : Ring) (a : ℕ) : ℕ := if ring = .Bit then a % 64 else 0
/-- The rings of the wires that a pass draws, with the unit of their region. -/
def Swept (ring : Ring) (u : program.Unit) : Prop := (ring = .Bit ∨ ring = .K) ∧ u = .Word ∨ (ring = .Residue ∨ ring = .F) ∧ u = .String ∨
  (ring = .Short ∨ ring = .P26) ∧ u = .Short ∨ (ring = .Large ∨ ring = .Large6) ∧ u = .Large
theorem run_eq {G : Region} {n : Node} (h : Swept n.ring G.unit) {a lane count b : ℕ} (hc : lane + count ≤ n.count.val) (rid : Bytes) (v : ℕ → Weights) :
    let skip := skipped n.ring lane
    let x := combine n.ring (skip + count) ((range k.sets.val.length).filter fun s => InFamily G.family (nats k.sets.val)[s]!) (fun s => v (nats k.sets.val)[s]!)
      fun s => rowOf m n.ring (skip + count) false fun u => unitAt aes k.terms.long (streamKey (useLabel G.stream) k rid s) (unitClass n.ring)
        (perBlock (unitClass n.ring) * G.start.val + a + rowUnits m n.ring (lane - skip) false + 0 + u)
    (if skip = 0 then x else lanesOf skip count x) = lanesOf lane count (total aes k rid G n a b id v) := by
  intro skip x
  have key (s : ℕ) : kappa (keyList k.seeds)[s]! G.stream (bytes k.name.val) (nats k.sets.val)[s]! rid = streamKey (useLabel G.stream) k rid s := rfl
  have pb : perBlock 0 = 2 ∧ perBlock 1 = 4 ∧ perBlock 2 = 12 ∧ perBlock 4 = 2 := by decide
  rcases h with ⟨e | e, u⟩ | ⟨e | e, u⟩ | ⟨e | e, u⟩ | ⟨e | e, u⟩ <;>
    simp only [x, skip, total, e, comb_bit, comb_k, comb_q, comb_f, comb_s, comb_p, comb_g, comb_six, lanesOf, lanes_map hc, lanes_map le_rfl, skipped, unitClass,
      rowUnits, reduceCtorEq, if_false, if_true, Bool.false_eq_true, zero_add, add_zero, Nat.sub_zero, overSets, cellAt, u, id, pieceK, pieceF, unitAt, pb, key]
  · have : ∀ l, ∑ s ∈ (range k.sets.val.length).filter fun s => InFamily G.family (nats k.sets.val)[s]!, (v (nats k.sets.val)[s]!).k *
        bitOf (fun u => number (read (longTape aes k.terms.long (streamKey (useLabel G.stream) k rid s)) (8 * (2 * G.start.val + a +
          (lane - lane % 64 + 63) / 64 + u)) 8)) (lane % 64 + l) = _ := fun l => sum_congr rfl fun s _ => by
      rw [bitOf, show 2 * G.start.val + a + (lane - lane % 64 + 63) / 64 + (lane % 64 + l) / 64 = 2 * G.start.val + a + (lane + l) / 64 by
        omega, show (lane % 64 + l) % 64 = (lane + l) % 64 by omega]
    split <;> rename_i z
    · rw [z] at this ⊢; simp only [zero_add] at this ⊢; exact congrArg _ (map_range_congr fun l _ => this l)
    · exact congrArg _ (map_range_congr fun l _ => this l)
  · refine congrArg _ (map_range_congr fun l _ => sum_congr rfl fun s _ => congrArg _ ?_)
    rw [Draw.kOf_words]
    refine sum_congr rfl fun c _ => ?_
    rw [bitOf, Draw.wordAt, show 2 * G.start.val + a + 4 * lane + (256 * l + c) / 64 = 2 * G.start.val + a + (256 * (lane + l) + c) / 64 by
      omega, show (256 * (lane + l) + c) % 64 = (256 * l + c) % 64 by omega]
  all_goals simp only [Nat.mul_add, add_assoc]
theorem lanes_all {G : Region} {n : Node} (h : Served n.ring) (rid a b f v) : lanesOf 0 n.count.val (total aes k rid G n a b f v) = total aes k rid G n a b f v := by
  unfold Served at h
  cases e : n.ring <;> simp_all [total, lanesOf, List.take_of_length_le]
theorem narrow_eq {G G' : Region} {n n' : Node} {b : Usize} {block each a lane : ℕ} (hu : G.unit = .Number b) (hb : b.val * block = 16)
    (hr : (∃ h, n.ring = .Z h) ∧ each = 1 ∨ (∃ h, n.ring = .L h) ∧ each = 256) (h1 : G'.unit = G.unit ∧ G'.family = G.family ∧ G'.stream = G.stream)
    (h2 : G'.start.val = G.start.val + (a + each * lane) / block) (h3 : n'.ring = n.ring) (hc : lane + n'.count.val ≤ n.count.val) (rid h v) :
    total aes k rid G' n' ((a + each * lane) % block) h id v = lanesOf lane n'.count.val (total aes k rid G n a h id v) := by
  have cell (κ x) : cellAt aes k.terms.long κ G' ((a + each * lane) % block + x) = cellAt aes k.terms.long κ G (a + each * lane + x) := by
    simp only [cellAt, h1.1, hu, unitBytes, h2]
    congr 2
    rw [← hb, ← Nat.div_add_mod (a + each * lane) block, Nat.mul_add_div (by by_contra c; simp_all), Nat.mul_add_mod, Nat.mod_mod,
      Nat.div_eq_of_lt (Nat.mod_lt _ (by by_contra c; simp_all))]
    ring
  rcases hr with ⟨⟨_, e⟩, rfl⟩ | ⟨⟨_, e⟩, rfl⟩ <;> simp only [total, h3, e, lanesOf, lanes_map hc, overSets, h1, id, add_assoc, cell] <;>
    simp only [one_mul, Nat.mul_add, add_assoc]

theorem moved_spec (W : Words64) (x : Slice U64) (p skip count : Usize) (hp : 0 < p.val ∧ p.val ≤ 8) (hc : skip.val + count.val < 2 ^ 40) {v}
    (h : Planes m p.val (skip.val + count.val) x.val v) :
    firm.probe.moved x p skip count ⦃ r => Planes m p.val count.val r.val ((v.drop skip.val).take count.val) ⦄ := by
  have := umax W
  obtain ⟨h1, -, rfl⟩ := h
  generalize eN : (skip.val + count.val + 63) / 64 = N at *
  have : p.val * N ≤ 8 * N := Nat.mul_le_mul_right _ hp.2
  unfold firm.probe.moved
  step as ⟨each, ee⟩
  have ee : each.val = N := by rw [ee, Slice.len_val, Slice.length, h1, Nat.mul_div_cancel_left _ hp.1]
  step as ⟨n, en⟩
  have en : n.val = (count.val + 63) / 64 := en
  have : p.val * n.val ≤ 8 * n.val := Nat.mul_le_mul_right _ hp.2
  step as ⟨i1, e1⟩
  refine spec_bind (fromElem_spec _ _ rfl i1) fun out ho => ?_
  unfold firm.probe.moved_loop
  refine index_loop _ (fun c (y : alloc.vec.Vec U64) => y.val.length = p.val * n.val ∧ ∀ d < p.val, ∀ i < 64 * n.val, bit y.val (64 * (d * n.val) + i) =
    (decide (d < c ∧ i < count.val) && bit x.val (64 * (d * N) + (skip.val + i)))) _ _ _ _ (by simp) ⟨by simp [ho, e1], by simp [ho, bit_zeros]⟩ ?_ ?_
  · rintro c it it' y hc' nx ⟨l, g⟩
    have := row_le (n := n.val) hc'
    have := row_le (n := N) hc'
    simp only [firm.probe.moved_loop.body, nx, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨c1, ec1⟩
    have s1 : c1.val * n.val = c.val * n.val + n.val := by rw [ec1, Nat.succ_mul]
    step as ⟨i2, e2⟩
    have : i.val ≤ i2.val ∧ i2.val ≤ y.val.length := by omega
    step as ⟨s, back, gs, ls, hb⟩
    have ls : s.val.length = n.val := by have : s.val.length = i2.val - i.val := ls; omega
    subst ee
    step as ⟨i3, e3⟩
    step as ⟨c2, ec2⟩
    have s2 : c2.val * each.val = c.val * each.val + each.val := by rw [ec2, Nat.succ_mul]
    step as ⟨i5, e5⟩
    refine spec_bind (range_slice x i3 i5 (by omega) (by omega)) fun u ⟨gu, lu⟩ => ?_
    have bs (j) (hj : j < 64 * n.val) : bit s.val j = bit y.val (64 * (c.val * n.val) + j) := by
      rw [bit_at, bit_eq, gs, List.slice, get_part _ _ (by omega), ei]
    refine spec_bind (copy_bits_spec W s u 0#usize skip count (by omega) (by omega) (by simp; omega) (by omega) fun j hj => by
      rw [bs _ (by simp; omega), g _ hc' _ (by simp; omega)]; simp) fun s' ⟨l', g'⟩ => (spec_ok _).2 ⟨_, rfl, by simp [hb, l], fun d hd j hj => ?_⟩
    have := Gr.in_plane (c := c.val) (c' := d) (a := 0) (len := n.val) (show j / 64 < n.val by omega) (by omega)
    simp only [add_zero, zero_add, zero_le, true_and] at this
    rw [bit_at, hb, vec_setSlice, get_put _ _ (by omega), l', ls, ei]
    by_cases f : d = c.val
    · subst f
      rw [if_pos (by omega), Nat.add_sub_cancel_left, ← bit_eq, g']
      simp only [show (0#usize).val = 0 from rfl, zero_le, zero_add, true_and, Nat.sub_zero, Nat.lt_succ_self]
      split <;> rename_i q
      · rw [bit_eq, gu, get_part _ _ (by omega), e3, ← bit_at, decide_eq_true q, Bool.true_and]
      · rw [bs j hj, g _ hd j hj]; simp [q]
    · rw [if_neg fun q => f (this.1 q).1, ← bit_at, g d hd j hj]
      congr 2; simp; omega
  · rintro it it' y nx ⟨l, g⟩
    simp only [firm.probe.moved_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, en ▸ l, fun d hd i h1 h2 => by rw [← en] at h2 ⊢; rw [g d hd i h2]; simp; omega, ?_⟩
    rw [lanes_map le_rfl, ← en]
    exact map_range_congr fun i hi => sum_congr rfl fun d hd => by rw [g d (mem_range.1 hd) i (by omega), decide_eq_true ⟨mem_range.1 hd, hi⟩, Bool.true_and]
theorem cut_spec (W : Words64) (d : store.Data) (p skip count : Usize) (hp : 0 < p.val ∧ p.val ≤ 8) (hc : skip.val + count.val < 2 ^ 40) {ring v}
    (hs : skip.val ≠ 0 → ring = .Bit) (hv : v.There) (h : IsVec m p.val ring (skip.val + count.val) d v) :
    firm.probe.cut d p skip count ⦃ r => IsVec m p.val ring count.val r (if skip.val = 0 then v else lanesOf skip.val count.val v) ⦄ := by
  unfold firm.probe.cut
  split <;> rename_i c
  · have c : skip.val ≠ 0 := by scalar_tac
    obtain rfl := hs c
    rw [if_neg c]
    cases d <;> cases v <;> simp only [IsVec, reduceCtorEq, false_and, exists_false, Vec.There, ne_eq, not_true_eq_false, true_and] at h hv
    simp only [bind_tc_ok, if_true, store.Data.words]
    exact spec_bind (moved_spec W _ p skip count hp hc (by rwa [deref_val])) fun r hr => (spec_ok _).2 ⟨rfl, hr⟩
  · have c : skip.val = 0 := by scalar_tac
    rw [if_pos c]
    exact (spec_ok _).2 (by simpa [c] using h)
theorem before_spec (ring : Ring) (a : Usize) : firm.probe.before ring a ⦃ r => r.val = skipped ring a.val ⦄ := by
  unfold firm.probe.before skipped
  rw [ringEq_eq, bind_tc_ok]
  by_cases c : ring = .Bit <;> simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
  · step*
  · simp
theorem drawn_at (P : Plan) (w : Wire) (h : w.val < P.nodes.val.length) : firm.probe.drawn_at P w
    ⦃ o => o.elim (∀ r a, (node P w.val).op ≠ .Drawn r a) fun p => (node P w.val).op = .Drawn p.1 p.2 ⦄ := by
  unfold firm.probe.drawn_at
  refine spec_bind (cell_spec P.nodes w h) fun n hn => ?_
  rw [node, ← hn]
  cases n.op <;> simp
/-- What Drawable and RunOk say of a run in a drawn wire. -/
theorem run_facts (hP : Drawable P) {names lane count} (h : RunOk P names w lane count) (e : (node P w).op = .Drawn r a) : let G := region P r.val
    (0 < count ∧ lane + count ≤ (node P w).count.val ∧ (node P w).count.val < 2 ^ 32 ∧ r.val < P.regions.val.length ∧ a.val + pieces (node P w) ≤ G.len.val ∧
      G.«name».1.val < names ∧ G.slot.val < P.terms.slots.val ∧ G.start.val < 2 ^ 50 ∧ G.len.val < 2 ^ 32) ∧ (∀ p V, G.family = .Known p V → p.val < 32) ∧
    RingOk (node P w).ring ∧ FitsUnit (node P w).ring G.unit ∧ (G.unit ≠ .Word → G.unit ≠ .String → G.unit ≠ .Short → G.family = .All) ∧ Probed G := by
  obtain ⟨h1, h2, h3, h4⟩ := h.2 r a e
  have := hP.nodes w h.1
  simp only [PieceOk, e] at this
  obtain ⟨⟨_, p2, p3, p4⟩, p5, p6⟩ := this
  obtain ⟨q1, ⟨q2, q3⟩, q4⟩ := get_of_all hP.regions p3
  refine ⟨⟨h1, h2, p2, p3, p4, h3, q1, q2, q3⟩, q4, p5, p6, fun u1 u2 u3 => ?_, h4⟩
  rcases hP.units _ p3 with c | c | c | c | c
  · exact absurd c u1
  · exact absurd c u2
  · exact absurd c u3
  · exact c.2.1 fun d => by simp [Probed, d] at h4
  · exact c.2.1
theorem swept_of {ring : Ring} {G : Region} (h : FitsUnit ring G.unit) (hG : Probed G) (hn : ∀ b, G.unit ≠ .Number b) :
    Swept ring G.unit ∧ (unitClass ring = 4 → G.slot.val = 0) ∧ (3 ≤ unitClass ring → G.unit = .Large) ∧ widened ring = ring ∧ Served ring ∧ ∀ n, ring ≠ .L n := by
  rcases hG with c | c | c | ⟨⟨b, c⟩, _⟩ | c
  case inr.inr.inr.inl => exact absurd c (hn b)
  all_goals cases ring <;> simp_all [FitsUnit, Swept, unitClass, widened, Served, Numbered]

end Refine.SeedEngineFirm.Proof.Pass
