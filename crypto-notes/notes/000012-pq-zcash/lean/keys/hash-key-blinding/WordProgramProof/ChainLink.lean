import WordProgramProof.LinkCheck
import WordProgramProof.AccountFactSoundness
import WordProgramProof.LedgerInterfaceWords
import LedgerRules.ClosedEndStatements
/-! ROWS OF L <=> LTrue with the chain as its public word. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits TowerField RowChecker Leaf
theorem e_nat (P r d) : (eR P r d).Natural := relOf_nat P fun h i => ⟨OIn.cksE_hom h P d i, h.z, OIn.blocks_hom h i⟩
theorem v_chn {σ X} : ∀ (l : List (D Tm)) k, decW (V4 ⟨σ, realC, X⟩ (chn (callT 64 0) k l)) = chn TowerProofs.SlotPrograms.step (decW (V4 ⟨σ, realC, X⟩ k)) (l.map fun x => decW (V4 ⟨σ, realC, X⟩ x))
  | [], _ | [_], _ => rfl
  | a :: b :: l, k => (v_chn l _).trans (congrArg (chn TowerProofs.SlotPrograms.step · _) (by rw [v4_call]; exact (congrArg decW (LedgerRules.ChainCircuits.ByteBridge.cmp_eq 0 (LedgerRules.ChainCircuits.ByteBridge.lf 64 0) (decW (V4 ⟨σ, realC, X⟩ k)) (decW (V4 ⟨σ, realC, X⟩ a)) (decW (V4 ⟨σ, realC, X⟩ b)))).symm))
variable {ν : Type} {R : Rel ν} (hN : R.Natural) {I : Inst} {k : W4}
include hN
theorem chain_top {σ px} : let ρ : Env := ⟨σ, realC, extH I.o decW encW⟩; let v := after (evF ρ decW) vars
    (R.chain I.cv (encW k)).Top ρ px ↔ (∀ c ∈ R.cks (val I.o) v, c.2.ok = true) ∧ decW (d4 px 169) = chn TowerProofs.SlotPrograms.step k (R.port (val I.o) v) := by
  intro ρ v
  obtain ⟨a, -, c⟩ := hN (hom (ρ := ρ) I.real rfl) vars
  unfold Stm.Top; rw [a, c]
  refine and_congr (by simp only [Rel.chain, Rel.stm, List.forall_mem_flatMap, List.forall_mem_map, zeros_iff (ρ := ρ) I.real]) ?_
  rw [show chn TowerProofs.SlotPrograms.step k (List.map (evF ρ decW).w _) = decW (V4 ρ _) from (v_chn (R.port (tmAlg I.cv) vars) (mapD cs (encW k))).symm]
  simp only [Rel.chain]; generalize chn _ _ _ = t
  refine ⟨fun k => congrArg decW (D.ext (k 0 _ rfl) (k 1 _ rfl) (k 2 _ rfl) (k 3 _ rfl)), fun k i x u => ?_⟩
  replace k : d4 px 169 = V4 ρ t := congrArg encW k
  match i, u with
  | 0, rfl => exact congrArg D.a k
  | 1, rfl => exact congrArg D.b k
  | 2, rfl => exact congrArg D.c k
  | 3, rfl => exact congrArg D.d k
omit hN
namespace Cfg
variable {c : Cfg} (F : c.Fit I) {c0 ex : ByteArray} {p : Prog} {L : Lay} {a : Adv}
theorem cv202 : c.cv 202 = encW (tagCv c.nt c.chid 202) := (if_neg (by omega)).trans (if_neg (by decide))
variable (c L) in
/-- L's input, read off an assignment -/
def inL (w : Asg) : OIn W4 UInt64 Bool := Tr.oin.ofVars (OIn.blank c.P c.r c.d) (wit L decW w)
variable (c I) in
/-- L's statement with item y -/
def LTrue (y : W4) (i : OIn W4 UInt64 Bool) : Prop := Tr.oin.map unit i = OIn.blank c.P c.r c.d ∧ c.P.ok (i.cksE (val I.o) c.P c.d) = true ∧ y = chn TowerProofs.SlotPrograms.step (tagCv c.nt c.chid 202) (pairs (i.blocks (val I.o)))
theorem partsE (k : c.checkE c0 ex p L a = true) : c.ok = true ∧ (0 < c.r ∧ c.r ≤ 12) ∧ exact ex = true ∧ ∀ w, (glueC c0).Sat w ↔ ∀ r ∈ table (parse ex) 8192, r.Holds w := by
  simp only [checkE, sndL, Bool.and_eq_true, decide_eq_true_eq] at k; exact ⟨k.1.1.1.1, k.1.1.1.2, k.1.2.1, loads_iff k.1.1.2.2⟩
include F
/-- SOUND -/
theorem link_sound (k : c.checkE c0 ex p L a = true) {id y w} (t : OnTab (table (parse ex) 8192) (parse ex).NB id y w) : c.LTrue I (decW y) (c.inL L w) := by
  simp only [checkE, sndL, LP, Bool.and_eq_true, cv202] at k; rw [← F.cv] at k
  have s := check_sat (c := realC) (fun _ _ _ _ _ _ _ e => Prod.ext e.1.symm e.2.symm) (extH I.o decW encW) t.one t.bk k.1.2.2 t.rows
  have := (chain_top (e_nat _ _ _)).1 ⟨s.1, s.2.1⟩
  rw [show after (evF ⟨fun i => ev w (L.var i), realC, extH I.o decW encW⟩ decW) vars = _ from wit_eq L w _ _, t.pub] at this
  exact ⟨Tr.oin.unit_ofVars _ _, (live_ok _).1 this.1, this.2⟩
/-- COMPLETE -/
theorem link_fills (k : c.checkE c0 ex p L a = true) {y i} (t : c.LTrue I y i) (id X) : ∃ w, Fills ex 8192 id (encW y) X w := by
  simp only [checkE, fulL, LP, Bool.and_eq_true, cv202] at k; rw [← F.cv] at k
  have e := Tr.oin.ofVars_flat i t.1 (decW Leaf.Z) 0 false
  generalize (Tr.oin.flat i).fn (decW Leaf.Z) 0 false = v at e
  let px := fun j => if j = 168 then 1#64 else if j < 173 then (encW y).l.getD (j - 169) 0 else if j = 173 then .ofNat 64 id else X j
  have z : after (evF ⟨limbsOf encW v, realC, extH I.o decW encW⟩ decW) vars = v := by
    have m : ∀ i, ∀ j < 6, limbsOf encW v (6 * i + j) = if j = 4 then (v.n i).toBitVec else if j = 5 then bitK (v.b i) else (encW (v.w i)).l.getD j 0 := fun i j l => by
      rw [limbsOf, show (6 * i + j) % 6 = j by omega, show (6 * i + j) / 6 = i by omega]
    obtain ⟨a, b, d⟩ := v; unfold after; congr 1 <;> funext i
    · exact congrArg decW (D.ext (m i 0 (by omega)) (m i 1 (by omega)) (m i 2 (by omega)) (m i 3 (by omega)) : _ = encW (a i))
    · exact congrArg UInt64.ofBitVec (m i 4 (by omega))
    · show decide (bitK (limbsOf encW _ (6 * i + 5) = 1) = 1) = d i
      rw [m i 5 (by omega)]; show decide (bitK (bitK (d i) = 1) = 1) = d i; cases d i <;> rfl
  obtain ⟨u, b, d⟩ := full_complete (c := realC) (off := off0) (E := fun _ => ⟨limbsOf encW v, realC, extH I.o decW encW⟩) (px := px) k.2 (fun _ => rfl) rfl
    (List.forall_mem_singleton.2 ((chain_top (e_nat _ _ _)).2 (by rw [z]; exact ⟨(live_ok _).2 (by rw [e]; exact t.2.1), t.2.2.trans (by rw [← e]; rfl)⟩))) nofun
  generalize wOf _ _ _ _ _ _ = w at u b d
  have j : Io (fun x => BlockPlanes.zK (RowChecker.blk w (x / 256)) (x % 256)) w := fun x l => (BlockPlanes.zK_hi l).trans (congrArg w (Nat.div_add_mod ..))
  replace u := fun x h h' => (j x (by omega)).trans (u x h h')
  exact ⟨fun x => BlockPlanes.zK (RowChecker.blk w (x / 256)) (x % 256), ⟨u 168 (by omega) (by omega), fun n _ => graph_real ▸ (good_congr (fun j' _ _ => j _ (by omega)) (b n)).1, d _ j,
    D.ext (u 169 (by omega) (by omega)) (u 170 (by omega) (by omega)) (u 171 (by omega) (by omega)) (u 172 (by omega) (by omega)), u 173 (by omega) (by omega)⟩, u 174 (by omega) (by omega), u 175 (by omega) (by omega),
    fun n => ⟨_, _, fun j l => by dsimp only; rw [show (256 * n + j) / 256 = n by omega, show (256 * n + j) % 256 = j by omega], (b n).rows⟩⟩
#print axioms link_sound
#print axioms link_fills
end Cfg
end CompiledCircuits
