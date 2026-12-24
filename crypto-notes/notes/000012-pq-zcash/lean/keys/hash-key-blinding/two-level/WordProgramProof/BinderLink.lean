import WordProgramProof.BinderCheck
import WordProgramProof.ChainLink
import WordProgramProof.WitnessLedger
/-! ROWS OF L'S TABLE IN THE FORM THAT checkBind READS <=> fact L and BK with item c_r, and c_0 of ITS cell words on 176..179. -/
theorem LedgerRules.ChainCircuits.OIn.bk_hom {W N B W' N' B'} {f : Fn W N B W' N' B'} {A A'} (h : Hom f A A') : ∀ i : OIn W N B, OIn.bk A' (Tr.oin.map f i) = mapC f (i.bk A)
  | (_, _, []) | (_, _, [_]) => rfl
  | (x, w, a :: r :: l) => by
    have n : (rowMap f a).ns.headD (A'.cN 0) = f.n (a.ns.headD (A.cN 0)) := by cases a with | mk _ ns => cases ns <;> simp [rowMap, h.cN]
    show OIn.bk A' (x.map f, w.map f, rowMap f a :: rowMap f r :: l.map (rowMap f)) = _
    simp only [OIn.bk, n, List.getLastD_map, mapC, List.map_cons, List.map_nil, Chk.map, h.H, q_key h, e_tk h, h.not, List.map_eq_nil_iff, List.length_map, LW.map]
    split <;> simp only [h.and, h.lt, h.cN]
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits LedgerRules.Safe TowerField RowChecker Leaf
theorem b_nat (P r d) : (eB P r d).Natural := relOf_nat P fun h i => ⟨by rw [mapC_app, OIn.cksE_hom h, OIn.bk_hom h], h.z, OIn.blocks_hom h i⟩
variable {I : Inst} {c : Cfg} (F : c.Fit I) {c0 ex : ByteArray} {p : Prog} {L : Lay} {a : Adv}
theorem partsBind (k : c.checkBind c0 ex p L a = true) : c.ok = true ∧ (0 < c.r ∧ c.r ≤ 12) ∧ exact ex = true ∧ ∀ w, (glueC c0).Sat w ↔ ∀ r ∈ table (parse ex) 8192, r.Holds w := by
  simp only [checkBind, sndQ, Bool.and_eq_true, decide_eq_true_eq] at k; exact ⟨k.1.1.1.1, k.1.1.1.2, k.1.2.1.1, loads_iff k.1.1.2.2⟩
theorem port_q {P r d σ k i} (h : Tr.oin.ofVars (OIn.blank P r d) (after (evF ⟨σ, realC, extH I.o decW encW⟩ decW) vars) = i) :
    ((eB P r d).chainQ I.cv (encW k)).port.map (·.v ⟨σ, realC, extH I.o decW encW⟩) = (encW (chn TowerProofs.SlotPrograms.step k (pairs (i.1.head (val I.o) i.1.m)))).l := by
  subst h
  have e := v_chn (σ := σ) (X := extH I.o decW encW) (((eB P r d).port (tmAlg I.cv) vars).take 4) (mapD cs (encW k))
  rw [List.map_take] at e
  exact congrArg (fun x => (encW x).l) (e.trans (congrArg (fun l => chn TowerProofs.SlotPrograms.step k (List.take 4 l)) (b_nat P r d (hom (ρ := ⟨σ, realC, extH I.o decW encW⟩) I.real rfl) vars).2.2.symm))
include F
/-- SOUND -/
theorem link_sound_bind (k : c.checkBind c0 ex p L a = true) {id y w} (t : OnTab (table (parse ex) 8192) (parse ex).NB id y w) : let i := c.inL L w
    (c.LTrue I (decW y) i ∧ c.P.ok (i.bk (val I.o)) = true) ∧ d4 w 176 = encW (cvOf c.nt c.chid (i.1.head (val I.o) i.1.m)) := by
  intro i
  simp only [checkBind, sndQ, LQ, Bool.and_eq_true, decide_eq_true_eq, cv202] at k; rw [← F.cv] at k
  have s := check_sat (c := realC) (fun _ _ _ _ _ _ _ e => Prod.ext e.1.symm e.2.symm) (extH I.o decW encW) t.one t.bk k.1.2.2 t.rows
  have u := (chain_top (b_nat _ _ _)).1 ⟨s.1, s.2.1⟩; have v := (port_q (i := i) (congrArg _ (wit_eq L w _ _))).symm.trans (k.1.2.1.2 ▸ s.2.2)
  rw [show after (evF ⟨fun i => ev w (L.var i), realC, extH I.o decW encW⟩ decW) vars = _ from wit_eq L w _ _, t.pub] at u
  have z := Bool.and_eq_true_iff.1 (List.all_append.symm.trans ((live_ok _).1 u.1))
  refine ⟨⟨⟨Tr.oin.unit_ofVars _ _, z.1, u.2⟩, z.2⟩, ?_⟩
  unfold cvOf; generalize chn _ _ _ = q at v ⊢
  simp only [Leaf.D.l, List.map, List.cons.injEq, and_true] at v
  exact Leaf.D.ext v.1.symm v.2.1.symm v.2.2.1.symm v.2.2.2.symm
/-- COMPLETE -/
theorem link_fills_bind (k : c.checkBind c0 ex p L a = true) {y i} (t : c.LTrue I y i) (b : c.P.ok (i.bk (val I.o)) = true) (id X) : ∃ w, Fills ex 8192 id (encW y) X w ∧ d4 w 176 = encW (cvOf c.nt c.chid (i.1.head (val I.o) i.1.m)) := by
  simp only [checkBind, fulQ, LQ, Bool.and_eq_true, cv202] at k; rw [← F.cv] at k
  have e := Tr.oin.ofVars_flat i t.1 (decW Leaf.Z) 0 false
  generalize (Tr.oin.flat i).fn (decW Leaf.Z) 0 false = v at e
  generalize hq : cvOf c.nt c.chid (i.1.head (val I.o) i.1.m) = q
  let px := fun j => if j = 168 then 1#64 else if j < 173 then (encW y).l.getD (j - 169) 0 else if j = 173 then .ofNat 64 id else X j
  have z : after (evF ⟨limbsOf encW v, realC, extH I.o decW encW⟩ decW) vars = v := by
    have m : ∀ i, ∀ j < 6, limbsOf encW v (6 * i + j) = if j = 4 then (v.n i).toBitVec else if j = 5 then bitK (v.b i) else (encW (v.w i)).l.getD j 0 := fun i j l => by
      rw [limbsOf, show (6 * i + j) % 6 = j by omega, show (6 * i + j) / 6 = i by omega]
    obtain ⟨a, b, d⟩ := v; unfold after; congr 1 <;> funext i
    · exact congrArg decW (D.ext (m i 0 (by omega)) (m i 1 (by omega)) (m i 2 (by omega)) (m i 3 (by omega)) : _ = encW (a i))
    · exact congrArg UInt64.ofBitVec (m i 4 (by omega))
    · show decide (bitK (limbsOf encW _ (6 * i + 5) = 1) = 1) = d i
      rw [m i 5 (by omega)]; show decide (bitK (bitK (d i) = 1) = 1) = d i; cases d i <;> rfl
  have h0 : a.q1.oh 0 = none := by have := k.2; simp only [full, fullP, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2
  obtain ⟨u, b, d⟩ := full_complete (c := realC) (off := off0) (E := fun n => ⟨if n = 0 then limbsOf encW v else ((encW q).l.getD · 0), realC, extH I.o decW encW⟩) (px := px) k.2 (fun _ => rfl) rfl
    (List.forall_mem_cons.2 ⟨(chain_top (σ := limbsOf encW v) (b_nat _ _ _)).2 (by rw [z]; exact ⟨(live_ok _).2 (by rw [e]; exact List.all_append.trans (Bool.and_eq_true_iff.2 ⟨t.2.1, b⟩)), t.2.2.trans (by rw [← e]; rfl)⟩), List.forall_mem_singleton.2 ⟨nofun, nofun⟩⟩) (by
      have := (port_q (k := tagCv c.nt c.chid 202) (z.symm ▸ e)).trans (congrArg (fun x => (encW x).l) hq)
      simp only [links, List.zipIdx_cons, List.zipIdx_nil, List.take, List.drop, List.flatMap_cons, List.flatMap_nil, ite_true, this]
      rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩) <;> rfl)
  generalize hw : wOf _ _ _ _ _ _ = w at u b d
  have j : Io (fun x => BlockPlanes.zK (RowChecker.blk w (x / 256)) (x % 256)) w := fun x l => (BlockPlanes.zK_hi l).trans (congrArg w (Nat.div_add_mod ..))
  have g : ∀ n < 4, w (176 + n) = (encW q).l.getD n 0 := fun n c => by
    rw [← hw, w_u h0 (by simp only [Adv.der, decide_eq_false_iff_not]; omega), uOf, Adv.dl, if_neg (by omega), if_pos (by omega), show (176 + n) / 256 = 0 by omega, h0]
    dsimp only; rw [if_neg (by omega), show a.q1.fr (176 + n) = vr (256 * (176 + n - 176) + (200 + 1)) from if_pos (by omega), ev_vr, w0_v (by omega), Nat.add_sub_cancel_left]; rfl
  replace u := fun x h h' => (j x (by omega)).trans (u x h h')
  replace g := fun n h => (j _ (by omega)).trans (g n h)
  exact ⟨fun x => BlockPlanes.zK (RowChecker.blk w (x / 256)) (x % 256), ⟨⟨u 168 (by omega) (by omega), fun n _ => graph_real ▸ (good_congr (fun j' _ _ => j _ (by omega)) (b n)).1, d _ j,
    D.ext (u 169 (by omega) (by omega)) (u 170 (by omega) (by omega)) (u 171 (by omega) (by omega)) (u 172 (by omega) (by omega)), u 173 (by omega) (by omega)⟩, u 174 (by omega) (by omega), u 175 (by omega) (by omega),
    fun n => ⟨_, _, fun j l => by dsimp only; rw [show (256 * n + j) / 256 = n by omega, show (256 * n + j) % 256 = j by omega], (b n).rows⟩⟩, D.ext (g 0 (by omega)) (g 1 (by omega)) (g 2 (by omega)) (g 3 (by omega))⟩
#print axioms link_sound_bind
#print axioms link_fills_bind
end CompiledCircuits.Cfg
