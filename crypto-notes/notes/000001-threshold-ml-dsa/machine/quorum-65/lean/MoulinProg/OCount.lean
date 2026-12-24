import MoulinProg.OTests3
import MoulinProg.OForm7
/-! The counted opening. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle) {o : Ops} {U : Setup} {P : SP} {pub hd sx ks : Vec} {V : List Nat} {t : Nat} {φ : RPhase}

/-- The places of G below j with c. -/
def below (G : List Place) (c : Place → Bool) (j : Nat) : Nat := (G.filter fun q => decide (q.val < j) && c q).length
theorem below_succ (c : Place → Bool) (q : Place) : ∀ G : List Place, G.Nodup →
    below G c (q.val + 1) = below G c q.val + if q ∈ G ∧ c q = true then 1 else 0
  | [], _ => by simp [below]
  | a :: G, h => by
    have n := List.nodup_cons.1 h
    have ih := below_succ c q G n.2
    unfold below at ih ⊢
    by_cases e : a = q
    · subst e
      rw [if_neg fun z => n.1 z.1] at ih
      rw [List.filter_cons, List.filter_cons, decide_eq_true (Nat.lt_succ_self a.val), decide_eq_false (Nat.lt_irrefl a.val), Bool.true_and,
        Bool.false_and, if_neg Bool.false_ne_true]
      by_cases g : c a = true
      · rw [if_pos g, if_pos ⟨List.mem_cons_self, g⟩, List.length_cons, ih]
      · rw [if_neg g, if_neg fun z => g z.2, ih]
    · have v : a.val ≠ q.val := fun z => e (Fin.ext z)
      have d : decide (a.val < q.val + 1) = decide (a.val < q.val) := decide_eq_decide.2 (by omega)
      have m : (q ∈ a :: G) = (q ∈ G) := propext ⟨fun z => (List.mem_cons.1 z).resolve_left fun z => e z.symm, List.mem_cons_of_mem _⟩
      rw [List.filter_cons, List.filter_cons, d]
      simp only [m]
      split
      · rw [List.length_cons, List.length_cons, ih]; omega
      · exact ih
theorem tally_spec (T : Tied O o) {y : Got} {th : Y} {name : Tn} {tt nm inp ix pl : Vec} {m key : Nat}
    (hk : ks.size = 75048 ∧ Bnd ks 256) (ht : tt.toList = bytesOf th) (hn : nm.toList = encTn name ∧ TnOk name)
    (hp : IsPlan (echoPlan U P (m, 0) key 0) pl) (hl : Located (echoPlan U P (m, 0) key 0) y inp ix) (hm : m ≤ 10)
    (hG : (P.at U).G.Nodup ∧ ∀ j ∈ (P.at U).G, j.val < 128) (pk : ∀ j ∈ (P.at U).G, j ≠ P.i → pkAt ks j = P.pk j) :
    j_tally.Does O [P.i.val, m] [ks, tt, nm, inp, ix, pl] fun r _ =>
      r = ((P.at U).G.filter (checks o P th name (P.at U).G y.1.x.com.ents y.1.tags)).length ∧ r ≤ 128 := by
  have sp := hp.1.1
  have bp := hp.2.2.1
  have si := hl.size
  have bi := hl.bnd
  have sm := hl.small
  have sk := hk.1
  have bk := hk.2
  have bme := P.i.isLt
  have st : tt.size = 64 := by rw [size_of_toList ht, E2E.PF.bytesOf_length]
  obtain ⟨c, hB⟩ : ∃ c, c = checks o P th name (P.at U).G y.1.x.com.ents y.1.tags := ⟨_, rfl⟩
  vc_start
  vc
  vc_for r = below (P.at U).G c j ∧ r ≤ j
  · exact ⟨(congrArg List.length (List.filter_eq_nil_iff.2 fun q _ => by simp)).symm, Nat.le_refl _⟩
  · obtain ⟨q, hq⟩ : ∃ q : Place, q.val = j := ⟨⟨j, by omega⟩, rfl⟩
    obtain ⟨-, -, p3⟩ := hp.2.1.2.2.2 q
    obtain ⟨f1, -, -, -, -, f3⟩ := hl.fits.2.2.2.2.1 q
    obtain ⟨l1, -, -, -, l3⟩ := hl.parts q
    have nx := below_succ c q _ hG.1
    have cq : c q = true ↔ q ∈ (P.at U).G ∧ q ≠ P.i ∧ y.1.tags q = tag o P th name q P.i q (y.1.x.com.ents q) := by
      rw [hB, Spec.checks, decide_eq_true_iff]
    rw [hq] at p3 l1 l3 nx
    obtain ⟨i1, i2⟩ := inv
    have hb := l1.body
    have hb1 := hb.1
    have lb := length_body (y.1.x.com.ents q)
    have ll : lenP m ≤ 60 := by unfold lenP; omega
    vc_split
    · have tg : (echoPlan U P (m, 0) key 0).tag q := Classical.byContradiction fun z => hc (by rw [p3, bit_neg z])
      rw [if_pos tg] at f3
      have tg' : q ∈ (P.at U).G ∧ q ≠ P.i := tg
      simp only [echoPlan, on, if_pos tg'.1] at f1
      have k1 : (y.1.x.com.ents q).p.length = m := f1.1
      have k2 : (y.1.x.com.ents q).q.length = 0 := f1.2
      rw [k1, k2] at lb
      have t1 := l3.1
      have t2 := f3.1
      have ex : (slice inp (rd ix (8 + j)) (lenP m)).toList = body (y.1.x.com.ents q) := by
        rw [show lenP m = (body (y.1.x.com.ents q)).length by omega]; exact hb.slice
      vc_call (j_lenp.spec O m (by omega))
      rw [← h_j_lenp] at ex
      vc_call (j_tag_at O T th name q P.i (y.1.x.com.ents q) (a' := j) ⟨hq.symm, rfl, k1.symm, k2.symm⟩ sz_t
        ⟨size_slice (a := ks) (o := 1320 + 64 * j) (by omega), bk.slice⟩ ht hn ⟨ex, by omega, by omega⟩)
      have bt : Bnd t 256 := Pf.bnd_of_bytes h_j_tag (take_bytes _ _)
      have b1 : bit (t = slice inp (rd ix (1032 + j)) 32) ≤ 1 := bit_le
      vc
      have eq : t = slice inp (rd ix (1032 + j)) 32 ↔ y.1.tags q = tag o P th name q P.i q (y.1.x.com.ents q) := by
        have s := l3.slice
        rw [t2] at s
        rw [← Array.toList_inj, s, h_j_tag, tag, ← pk _ tg'.1 tg'.2, pkAt, cut, toList_slice, hq]
        exact eq_comm
      refine ⟨?_, by omega⟩
      rw [nx, hr, h_same, i1]
      by_cases c1 : t = slice inp (rd ix (1032 + j)) 32
      · rw [bit_pos c1, if_pos ⟨tg'.1, cq.2 ⟨tg'.1, tg'.2, eq.1 c1⟩⟩]
      · rw [bit_neg c1, if_neg fun z => c1 (eq.2 (cq.1 z.2).2.2)]
    · vc
      refine ⟨?_, by omega⟩
      rw [nx, if_neg fun z => hc ?_]
      · exact i1
      · rw [p3, bit_pos (show (echoPlan U P (m, 0) key 0).tag q from ⟨z.1, (cq.1 z.2).2.1⟩)]; decide
  · vc
    refine ⟨?_, inv.2⟩
    rw [inv.1, below, ← hB]
    exact congrArg List.length (List.filter_congr fun q hq => by rw [decide_eq_true (hG.2 q hq), Bool.true_and])
theorem plan_len (pa : PhaseAt V t φ pub) (hφ : φ.over = false ∧ 1 ≤ φ.r) :
    phasePlan U P φ = echoPlan U P (phLen φ, 0) (if φ.r = 1 then 64 else 0) 0 := by
  unfold phasePlan phLen
  split
  · rfl
  · rw [((pa.live hφ.1).2.2.2.1 (by omega)).1]
/-- z is the place of the sums in sx. -/
theorem counted_spec (T : Tied O o) {a x ix pl : Vec} {y : Got} {z : Nat} (c : HCtx U P hd sx) (hk : ks.size = 75048 ∧ Bnd ks 256)
    (pk : ∀ j ∈ (U.par P.hd).S, j ≠ P.i → pkAt ks j = P.pk j) (en : Ent U P V φ.I pub (entry t)) (pa : PhaseAt V t φ pub)
    (hφ : φ.over = false ∧ 1 ≤ φ.r ∧ φ.r < 3 ∧ t < 24) (hs : pub.size < 2 ^ 41) (ha : a.size = 10) (hp : IsPlan (phasePlan U P φ) pl)
    (hl : Located (phasePlan U P φ) y x ix) (hold : j_hold.Does O [] [hd] fun r _ => r = z) (hz : z + 1536 ≤ sx.size)
    (hm : φ.r = 1 → Ext U P (phNo φ.I) sx 0 ∧ (P.psk.getD t []).length = 64 ∧ Has sx (z + 64 * t) (P.psk.getD t [])) :
    j_counted.Does O [t, φ.r, phLen φ] [a, pub, sx, hd, ks, x, ix, pl] fun r out => r = bit (PhGood o U P t φ y) ∧ (out 0).size = 10 ∧
      (r = 1 → ∀ n, n < phLen φ → rd (out 0) n = ((phOpen U P φ y.1).getD n 0).val) := by
  obtain ⟨ov, r1, r3, t24⟩ := id hφ
  obtain ⟨a1, a2, a3, bp⟩ := en.at'
  obtain ⟨-, -, l136, h2, -⟩ := pa.live ov
  have n4 := en.shape.2.2.1
  have l8 : phLen φ ≤ 10 ∧ (φ.r = 2 → phLen φ = φ.picks.length ∧ phLen φ ≤ 6) := by
    unfold phLen; split
    · omega
    · have := (h2 (by omega)).1; omega
  obtain ⟨eG, ef⟩ := side_batch (U := U) c.batch.1
  have sh := c.par.size
  have bh := c.par.bnd
  have si := hl.size
  have sp := hp.1.1
  have sk := hk.1
  have ss := c.room.2.1
  have n2 := c.nums.1
  have n3 := c.nums.2.1
  have mi := mine_spec O (al := True) (y := z + 64 * t) c en pa hφ hl (by omega) fun _ => hm
  have na := name_spec O (nm := zeros 1538) (r := φ.r) (m := phLen φ) (d := data t) (L := φ.picks) size_zeros bp hs
    fun g => ⟨(l8.2 g).1, (l8.2 g).2, (h2 (by omega)).2.1, (h2 (by omega)).2.2⟩
  rw [show (if φ.r = 2 then Tn.gv φ.picks else .wListed) = phName φ by
    unfold phName; by_cases g : φ.r = 1
    · rw [if_neg (by omega), if_pos g]
    · rw [if_pos (by omega), if_neg g]] at na
  have t136 : (slice pub (entry t + 136) 64).toList = bytesOf φ.th := by
    have := l136.slice
    rwa [show (bytesOf φ.th).length = 64 by simp [bytesOf]] at this
  rw [plan_len pa ⟨ov, r1⟩] at hl hp
  have rw' := fun v => rows_p (v := v) hl
  rw [eG] at rw'
  have co := fun nm g => tally_spec O T (nm := nm) (name := phName φ) hk t136 g hp hl l8.1
    ⟨eG ▸ c.ok.S_sorted.imp fun h => Fin.ne_of_lt h, eG ▸ c.ok.S_old⟩ (eG ▸ pk)
  have eo : phOpen U P φ y.1 = tab (phLen φ) (valAt (ptZ Fields.P) (U.par P.hd).S fun j => (y.1.x.com.ents j).p) := by rw [phOpen, eG]; rfl
  have l10 := l8.1
  have ft := fun z v h1 => fits_S O Md.P (r := z) (v := v) c.par c.ok c.sorted (by omega) si hl.bnd hl.small (rw' v) h1 (by omega)
  unfold PhGood
  rw [← n2] at co
  clear l8 h2 hm
  unfold entry data at *
  generalize phLen φ = m at *
  vc_start
  vc_step 2
  subst he hd
  vc_call na
  obtain ⟨m1, m2, m3⟩ := h_j_name
  vc_call co _ m3
  obtain ⟨c1, c2⟩ := h_j_tally
  vc_call hold
  rw [← h_j_hold] at mi
  vc_call mi
  obtain ⟨o1, o2⟩ := h_j_mine
  vc_call ft
  obtain ⟨f1, f2, f3⟩ := h_j_fits
  vc
  have e : own &&& fit &&& bit (2 * (P.at U).f ≤ n) = bit (Mine P t φ y ∧ FitV (P.at U).f (P.at U).G y.1.x.com.ents (m, 0) ∧
      2 * (P.at U).f ≤ ((P.at U).G.filter (checks o P φ.th (phName φ) (P.at U).G y.1.x.com.ents y.1.tags)).length) := by
    rw [o2 trivial, f1, mine_and, mine_and, ← c1]
    exact bit_congr (by rw [and_assoc, fitV_p, eG, ef])
  try simp only [n3]
  refine ⟨e.trans (congrArg (@bit _) (Subsingleton.elim _ _)), size_splice.trans ha, fun g k hk' => ?_⟩
  have g1 : fit = 1 := by
    rw [e, bit_eq_one, fitV_p, eG, ef] at g
    rw [f1, bit_pos g.2.1]
  rw [rd_splice_in (by omega) (by omega) (by omega), Nat.sub_zero, (f3 g1).get hk', eo, tab_get hk']
end Threshold.JPf
