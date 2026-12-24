import Model.Lighter.StKeep4
/-! The calls of Phase, Sample, Key and H. -/
namespace Lighter.StK
open Skel Sig E2E Classical Skel.Dist Skel.Prog Layer
variable (K : Layer) (sb : Ball) (A : Mat) (k : Key)
attribute [local irreducible] ysLaw gotOf trialOf unifNat Row.blockLaw prodF Row.rounded pl each step Layer.play chooseP
def phOf : Option Tl → Ph
  | some t => .fixed t.1 t.2.1 t.2.2
  | none => .done
theorem ph_seen (F : List Y → Table Bytes Y → Ph → Rat) (r : Played) :
    F r.ds r.tbl (if r.ok then .fixed r.v r.o r.back else .done) = seen (fun ds τ t => F ds τ (phOf t)) r := by
  unfold seen
  cases r.ok <;> rfl
theorem ph_after (l : List Pos) (ns : List Nonce) (F : List Y → Table Bytes Y → Ph → Rat) (r : List (Y × Option Two) × Table Bytes Y) :
    (cph K sb A k (match r.1.mapM (·.2) with
      | some cs => .fixed ((l.map fun p => (p.1, p.2.1)).zip (ns.zip cs)) | none => .done)).E (F (r.1.map (·.1)) r.2)
      = after K sb A k true 0 l ns (fun ds τ t => F ds τ (phOf t)) r := by
  unfold after
  cases r.1.mapM (·.2) with
  | none => exact E_pure _ _
  | some cs =>
    simp only [cph, E_bind, E_map, tail_true, phOf, Nat.zero_add]
    refine E_congr _ fun t => E_congr _ fun b => ?_
    cases K.resOf k _ _ <;> rfl
theorem g_phase (σ μ l G) : Goal K sb A k σ (.phase μ l) G := by
  simp only [Goal, stepP, stepK, inner, if_true]
  rw [E_cmp K sb A k σ, E_comm (pl (K.gotOf sb A k) σ.pool)]
  by_cases c : 1 ≤ l.length ∧ l.length ≤ 20
  · simp only [if_pos c]
    cases e : takeAll (l.map fun p => (p.1, p.2.1)) σ.pool with
    | none =>
      simp only [E_pure]
      rw [E_cmp, E_comm (pl (K.gotOf sb A k) σ.pool)]
      refine E_congr _ fun ph => E_congr_supp fun pool hp => ?_
      have : takeAll (l.map fun p => (p.1, p.2.1)) pool = none := take_none K sb A k e hp
      simp only [this, E_pure]
    | some x =>
      obtain ⟨ns, rest⟩ := x
      have h1 := fun ph => pl_takeAll (got_mass K sb A k) (l.map fun p => (p.1, p.2.1)) σ.pool fun o => match o with
        | some (gs, pool) => (K.play sb A μ true 0 (l.zip gs) σ.low.tbl).E fun r => G (.offsets r.ds,
            ⟨{ σ.low with tbl := r.tbl, used := μ :: σ.low.used }, σ.blocks, pool, ph ++ [if r.ok then .fixed r.v r.o r.back else .done]⟩)
        | none => 0
      simp only [e] at h1
      rw [E_congr (g := fun ph => (each (K.gotOf sb A k) ns).E fun gs => (pl (K.gotOf sb A k) rest).E fun pool =>
          (K.play sb A μ true 0 (l.zip gs) σ.low.tbl).E fun r => G (.offsets r.ds,
            ⟨{ σ.low with tbl := r.tbl, used := μ :: σ.low.used }, σ.blocks, pool, ph ++ [if r.ok then .fixed r.v r.o r.back else .done]⟩)) _
        fun ph => Eq.trans (E_congr_supp fun pool hp => by
          obtain ⟨x, hx⟩ := take_some K sb A k e hp
          obtain ⟨gs, p2⟩ := x
          simp only [hx, E_map]) (h1 ph)]
      simp only [E_map, E_cmp, each_append, E_cons, E_nil]
      rw [E_comm (K.chooseP sb A μ _ _), E_congr _ fun ph => E_comm (each (K.gotOf sb A k) ns) _ _,
        E_comm (each (cph K sb A k) σ.phases)]
      refine E_congr _ fun pool => ?_
      rw [E_comm (K.chooseP sb A μ _ _)]
      refine E_congr _ fun ph => ?_
      have h2 := play_eq K sb A k μ l ns true 0 σ.low.tbl fun ds τ t => G (.offsets ds,
        ⟨{ σ.low with tbl := τ, used := μ :: σ.low.used }, σ.blocks, pool, ph ++ [phOf t]⟩)
      refine Eq.trans (E_congr _ fun r => ph_after K sb A k l ns (fun ds τ φ => G (.offsets ds,
        ⟨{ σ.low with tbl := τ, used := μ :: σ.low.used }, σ.blocks, pool, ph ++ [φ]⟩)) r) (h2.symm.trans ?_)
      exact E_congr _ fun gs => E_congr _ fun r => (ph_seen (fun ds τ φ => G (.offsets ds,
        ⟨{ σ.low with tbl := τ, used := μ :: σ.low.used }, σ.blocks, pool, ph ++ [φ]⟩)) r).symm
  · simp only [if_neg c]
    refine Eq.trans (b := (cmp K sb A k σ).E fun s' => G (.base .no, s')) (by split <;> exact E_pure _ _) ?_
    rw [E_cmp, E_comm (pl (K.gotOf sb A k) σ.pool)]
    refine E_congr _ fun ph => E_congr _ fun pool => ?_
    split <;> exact (E_pure (AnsS.base .no, (⟨σ.low, σ.blocks, pool, ph⟩ : PS Got Ph)) G).symm
theorem g_other (σ) (c : Call) (G) (h1 : K.stepP sb A k true σ (.base c) = (K.step sb A k σ.low c).map fun r => (.base r.1, { σ with low := r.2 }))
    (h2 : ∀ s : PS Got Ph, K.stepK sb A k none s (.base c) = (K.step sb A k s.low c).map fun r => (.base r.1, { s with low := r.2 })) :
    Goal K sb A k σ (.base c) G := by
  simp only [Goal, h1, h2, E_map, E_cmp]
  rw [E_comm (K.step sb A k σ.low c)]
  exact E_congr _ fun p => E_comm _ _ _
theorem g_smp (σ row f xa void G) : Goal K sb A k σ (.base (.sample row f xa void)) G := by
  simp only [Goal, stepP, stepK, true_and]
  cases K.rows[row]? with
  | none => simp only [E_pure]
  | some R =>
    by_cases c : 1 ≤ f ∧ f ≤ 63
    · simp only [if_pos c, E_cmp]
      by_cases c' : 2 ^ 61 ≤ σ.blocks
      · simp only [if_pos c', E_zero_dist, E_zero']
      · simp only [if_neg c', E_bind, E_map, smpS, pl_append]
        rw [E_congr _ fun p => E_comm (each (cph K sb A k) σ.phases) _ _, E_comm (pl (K.gotOf sb A k) σ.pool)]
        refine E_congr _ fun x => ?_
        rw [E_congr _ fun p => E_comm (each (cph K sb A k) σ.phases) _ _, E_comm (pl (K.gotOf sb A k) σ.pool),
          ← prod_each (fun a => R.rounded f (R.nonce x a) (xa a)) (fun _ _ => 0) (fun a y => K.gotOf sb A k ⟨R, R.nonce x a, y, true⟩) _ List.nodup_range]
        refine E_congr _ fun y => ?_
        rw [List.range_eq_range', pl_range]
        refine E_congr_supp fun gs hg => ?_
        obtain ⟨h1, h2⟩ := each_supp hg
        have : (fun a => if a < 32 then K.abar A (y a) else fun _ => 0) = fun a => (gs[a]?.map (·.w)).getD fun _ => 0 := by
          funext a
          split
          · rename_i ha
            obtain ⟨b, e, hb⟩ := h2 a a (by rw [List.getElem?_range' ha]; simp)
            rw [e]; exact (got_w K sb A k hb).symm
          · rw [List.getElem?_eq_none_iff.2 (by rw [h1, List.length_range']; omega)]; rfl
        rw [this]
        rfl
    · simp only [if_neg c, E_pure]
theorem g_all (σ q G) : Goal K sb A k σ q G := by
  cases q with
  | phase μ l => exact g_phase K sb A k σ μ l G
  | test p => exact g_test K sb A k σ p G
  | release p => exact g_rel K sb A k σ p G
  | base c =>
    cases c with
    | sample row f xa void => exact g_smp K sb A k σ row f xa void G
    | _ => exact g_other K sb A k σ _ G rfl fun s => if_neg fun ⟨_, _, h, _⟩ => by cases h
theorem keep (ζ : Int) (T : Prog CallS AnsS Sol) : K.winP sb A k true ζ T = K.winK sb A k none ζ T := by
  have h := GaRec.ksim_run (cmp K sb A k) (g_all K sb A k) T .init fun r => K.finS sb A k ζ r.1 r.2.low
  unfold winP winK
  simp only [reduceCtorEq, false_and, exists_false, if_false]
  refine Eq.trans (E_congr _ fun r => ?_) (h.trans ?_)
  · rw [E_cmp]
    exact ((E_congr _ fun p => PF.E_one (each_mass (cph_mass K sb A k) _) _).trans (PF.E_one (pl_mass (got_mass K sb A k) _) _)).symm
  · rw [E_cmp]
    simp only [PS.init, pl_nil, E_nil]
end Lighter.StK
