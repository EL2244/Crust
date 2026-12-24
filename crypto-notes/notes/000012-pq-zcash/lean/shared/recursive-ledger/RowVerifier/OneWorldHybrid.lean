import RowVerifier.RecordAttach
import RowVerifier.RowRecords
/-! Frame, glue and rows of re on one world (slice on the log, all else real). No premise on real BLAKE3 inside the slice. -/
namespace CompiledCircuits.BlakeRowVerifier
open LedgerRules LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness Leaf CompiledCircuits.FrameRows List Classical
noncomputable def cf (f : TowerProofs.SqueezeOracle.In → TowerProofs.SqueezeOracle.Out) : Cf := fun t lf k p q => if Sl t lf then f (t, k, p, q) else realC t lf k p q
theorem cf0 (f lf) : cf f 0 lf = realC 0 lf := by funext k p q; exact if_neg fun h => absurd h.2 (by decide)
theorem cf_on (f) (I : Inst) : RealOn I.o (cf f) I.cv decW encW := by
  have e : cmpC (cf f) = cmpC realC := by funext n fl k p q; simp only [cmpC, cf0]
  exact ⟨I.real.1, I.real.2, e ▸ I.real.3, e ▸ I.real.4, I.real.5, I.real.6⟩
theorem fv0 (f) : fV (cf f) 0 = fV realC 0 := by funext l fl k p q; exact congrArg (fun c => (c k p q).1) (cf0 f _)
theorem fvl (f t) {l fl} (a : l ≤ 64) (b : fl < 27) : fV (cf f) t l fl = fV realC t l fl := by
  funext k p q; unfold fV cf; rw [if_neg fun h => ?_]
  have := congrArg BitVec.toNat h.1; simp only [LF, BitVec.toNat_ofNat] at this; omega
theorem go_cf (f z n m) : ∀ c i s, go (fV (cf f)) z n m i c s = go (fV realC) z n m i c s
  | 0, _, _ => rfl
  | c + 1, i, s => by rw [go, go, go_cf f z n m c, fvl f _ (by omega) (by have := Bool.toNat_le (i % 16 == 0); have := Bool.toNat_le (c == 0); omega)]
theorem kx_cf (f) : kx (fV (cf f)) = kx (fV realC) := by funext z k m y; simp only [kx, FrameRows.kh, fv0, go_cf]
variable {f} {D : Finset (TowerProofs.SqueezeOracle.In × TowerProofs.SqueezeOracle.Cell)} (gr : ∀ e ∈ D, TowerProofs.SqueezeOracle.SQ.cell f e.1 = e.2)
include gr
theorem hy_cf : ∀ t lf k p q lo hi, Hy D t lf k p q lo hi → cf f t lf k p q = (lo, hi) := fun t lf k p q lo hi e => by
  unfold Hy at e; split at e; swap; exact (if_neg ‹_›).trans e
  obtain ⟨y, a, e⟩ := e; exact (if_pos ‹_›).trans ((congrArg (·.1) (gr _ a)).trans e)
variable {x : Ob} (s : x.Sat (Hy D))
include s
theorem frm_hy {n} (k : checkK x.1.g n x.1.b x.1.cap x.1.p x.1.L = true) (l : 16 < x.1.g.n) : Frm x n := by
  have ⟨a, _, _, _, _, b, _, c⟩ := frame_rowsK (hy_cf gr) s.1 s.2.1 s.2.2 k
  rw [cf0] at b; rw [kx_cf] at c; simp only [FrameRows.kh, fv0, go_cf] at a
  rw [FrameRows.Frm, kx, ite_eq_right (by omega), Ob.Hit, show x.σ 0 = fun i => ev x.2 (x.1.L.var i) from funext fun i => by rw [Ob.σ, Nat.zero_add]]; exact ⟨a, b, c⟩
omit gr s in
/-- the record: the LOG holds an accepted line that starts with (l, u) and whose table opens u -/
def RecD (c : Par) (net : UInt64) (chw : W4) (m : Nat) (D : Finset (TowerProofs.SqueezeOracle.In × TowerProofs.SqueezeOracle.Cell)) (l u : W4) : Prop := ∃ g < c.G, ∃ x, l = decW (dg x 0) ∧ u = decW (dg x 4) ∧ Dec c net chw m D g x
theorem re_hy {c q ch vx p L net chw n} (k : BlakeRowVerifier.check c x.1.b x.1.cap q ch vx p L = true) (dn : Down c net chw n x.1.b x.1.cap q D) {I : Inst} {P Hs sg lk rr d alg m ns} (fr : Frm x ns) {p' L' E}
    (e : (reR m).checkC I.cv x.1.b x.1.cap (x.1.F.take 4 ++ q) p' L' = true) : let v := wit L' decW x.2
    (∀ i ∈ osE m, ∀ n ∈ [1, 2], (1070, [v.w i, ccA (val I.o) v i, v.w (i + 1), (val I.o).n n]) ∈ E) →
    (∀ i ∈ osE m, (∀ u ∈ [v.w (i + 2), v.w (i + 3)], RecOf I.o E (RecD c net chw n D) (v.w i) u) → rr (v.w i) (I.o.H 1071 [v.w (i + 2), v.w (i + 3)])) → App2 I P Hs sg lk rr d alg x [.a (raW I.o v (osE m))] := by
  intro v a z
  have hL := hy_cf gr
  obtain ⟨h, -, e⟩ := relC_sound hL (cf_on f I) s.1 s.2.1 s.2.2 (re_nat m) e
  rw [List.map_append, List.map_take, fr.2.2] at e
  have ⟨e1, e⟩ := List.cons.inj e
  replace e : (CompiledCircuits.grp (q.map x.2)).map decW = (osE m).flatMap (fun i => [v.w (i + 4), v.w (i + 2), v.w (i + 5), v.w (i + 3)]) := e.symm
  have r := rows_text s k hL
  refine one (e1.symm.trans (by rw [RecursiveSoundness.ch_val]; rfl)) fun _ _ => all_eq_true.2 (forall_mem_map.2 fun i o => z i o ?_)
  obtain ⟨⟨g, y, w⟩, g', y', w'⟩ := two4 (n := range c.G) (p := fun n => decW (hw (vars vx) (L.env x.2 (cf f) fun _ _ => []) n 0)) (q := fun n => decW (hw (vars vx) (L.env x.2 (cf f) fun _ _ => []) n 4)) (e.symm.trans (by rw [r.2, map_flatMap]; rfl)) i o
  simp only [BlakeRowVerifier.check, Bool.and_eq_true, beq_iff_eq] at k
  have t := (k.1 ▸ check_sat hL (fun _ _ => []) s.1 s.2.1 k.2 (tableC_holds s.2.2)).2.2
  have u : ∀ g < c.G, ((q.map x.2).drop (8 * g)).take 8 = (R 8 (vars vx g 0)).map (·.v (L.env x.2 (cf f) fun _ _ => [])) := fun g y => by
    rw [← t, stm, map_flatMap]; exact blk8 _ (fun _ => rfl) _ g g (getElem?_range y)
  have A : ∀ {l u}, At c.G x.1.b x.1.cap q [x] l u → RecD c net chw n D l u := at_dec dn fun _ m _ => mem_singleton.1 m ▸ s
  have g1 : RecD c net chw n D (v.w (i + 4)) (v.w (i + 2)) := A ⟨x, .head _, rfl, rfl, g, mem_range.1 y, by rw [u _ (mem_range.1 y)]; exact w⟩
  have g2 : RecD c net chw n D (v.w (i + 5)) (v.w (i + 3)) := A ⟨x, .head _, rfl, rfl, g', mem_range.1 y', by rw [u _ (mem_range.1 y')]; exact w'⟩
  have a1 := eq_of_beq (h _ (mem_flatMap.2 ⟨i, o, .head _⟩)); have b1 := eq_of_beq (h _ (mem_flatMap.2 ⟨i, o, .tail _ (.head _)⟩))
  exact forall_mem_cons.2 ⟨⟨_, _, 1, a i o _ (.head _), by rwa [a1] at g1⟩, forall_mem_singleton.2 ⟨_, _, 2, a i o _ (.tail _ (.head _)), by rwa [b1] at g2⟩⟩
omit gr s
/-- the record is not free: no record on the empty log; its first call names (label, u) under DK -/
theorem recD_empty {c net chw m l u} : ¬ RecD c net chw m ∅ l u := fun ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ => Finset.notMem_empty _ h
theorem tx_first {N : TowerProofs.SqueezeOracle.Ln} {C L u y} (t : N.Tx C L u) (m : C (u, y)) : ∃ z y, C (z, y) ∧ TowerProofs.SqueezeOracle.Is z (N.sc 0) ∧ z.2.1 = N.fd ∧ (u :: L.map (·.1)).reverse.head? = some z := by
  induction t generalizing y with
  | start a b => exact ⟨_, _, m, a, b, rfl⟩
  | more _ k _ _ ih => obtain ⟨z, y, a, b, c, d⟩ := ih k; exact ⟨z, y, a, b, c, by rw [reverse_cons, map_cons, head?_append, d]; rfl⟩
theorem dec_label {c : Par} {net chw m g x} (h : Dec c net chw m D g x) : ∃ z y, (z, y) ∈ D ∧ TowerProofs.SqueezeOracle.Is z ((c.ln g).sc 0) ∧ z.2.1 = dg c.DK 0 ∧ TowerProofs.SqueezeOracle.w8 z = x := by
  obtain ⟨L, u, y, _, t, a, e, -⟩ := h
  obtain ⟨z, y, p, q, r, s⟩ := tx_first t a
  refine ⟨z, y, p, q, r, e ▸ ?_⟩
  rw [TowerProofs.SqueezeOracle.Ln.stm, TowerProofs.SqueezeOracle.Ln.rs, headD_eq_head?_getD, head?_take, if_neg (by omega), s]; rfl
#print axioms dec_label
/-- both worlds at once: a block on the slice pins the ideal value to real BLAKE3 -/
theorem both {Lg : Calls} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) (gr : ∀ e ∈ D, TowerProofs.SqueezeOracle.SQ.cell f e.1 = e.2) {z} (a : BK Lg z) (b : BK (Hy D) z) (on : (z 167).getLsbD 56 = true)
    (sl : Sl (z 166) (z 167 &&& 0xff000000ff)) : ∃ e ∈ D, (f e.1).1 = (realC e.1.1 LF e.1.2.1 e.1.2.2.1 e.1.2.2.2).1 := by
  obtain ⟨h, a, -⟩ := a.1 on; obtain ⟨h', b, -⟩ := b.1 on
  obtain ⟨y, m, e⟩ := (if_pos sl).mp b
  refine ⟨_, m, ?_⟩
  have := hL _ _ _ _ _ _ _ a; rw [sl.1] at this; dsimp only; rw [this]
  exact congrArg (·.1) ((congrArg (·.1) (gr _ m)).trans e)
#print axioms frm_hy
#print axioms re_hy
#print axioms both
end CompiledCircuits.BlakeRowVerifier
