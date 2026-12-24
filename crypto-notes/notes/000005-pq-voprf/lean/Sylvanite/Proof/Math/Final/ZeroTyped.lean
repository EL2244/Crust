import Sylvanite.Proof.Math.Protocol.Bytes.KidClient
import Sylvanite.Proof.Math.Protocol.Client.GameBad
import Sylvanite.Proof.Math.Protocol.Client.GameCost
/-! It is hard to name a key, a tag and an input whose point is zero or cancels the key. -/
open PMF ENNReal
namespace Sylvanite
open _root_.Sylvanite.Comp Privacy

namespace Suite
variable (S : Suite) (Good : S.P.PkWit → Prop)

abbrev ZeroClaim := (PubKey S.H × S.pk.Proof) × S.H.Tag × S.H.Input

/-- The tag hash succeeds, and `x = 0` or `k_tag + x = 0`. -/
def IsZero (k : S.P.Blk → S.P.F) (rt : S.H.RT) (r : S.H.R1) : Prop :=
  ∃ h, S.H.toH rt = some h ∧ (S.H.toX r = 0 ∨ S.P.tagKey k h + S.H.toX r = 0)

open Classical in
noncomputable def zeroJudge (c : S.ZeroClaim) : S.M Bool := do
  let a ← hash (.expA c.1.1.seed)
  let kid ← hash (.kid c.1.1 c.1.2)
  let rt ← hash (.ht kid c.2.1)
  let r ← hash (.h1 kid c.2.1 c.2.2)
  .pure (decide (S.IsZero (S.keyOf Good ⟨c.1.1.mat, (S.H.toA a).getD 0⟩) rt r))

variable {S Good} {ε₁ εT : ℝ≥0∞}

theorem mem_run_hash {q : S.HQ} {L : S.Logs} {o} (h : o ∈ ((hash q).run S.rom L).support) :
    L.1 <:+ o.2.1 ∧ (⟨q, o.1⟩ : Σ q, S.HR q) ∈ o.2.1 := by
  rw [Client.run_hash] at h
  obtain ⟨a, ha, rfl⟩ := (mem_support_map_iff _ _ _).1 h
  exact ⟨ro_suffix _ ha, Log.mem_of_get (ro_get _ ha)⟩

theorem zeroJudge_le (hs : S.H.Spread ε₁ εT) {τ} (f : τ → Option S.ZeroClaim) {B : S.M τ} {T : ℕ}
    (hB : B.QBound T) :
    Pr ((B >>= fun o => (f o).elim (.pure false) (S.zeroJudge Good)).run S.rom S.noLogs)
      (fun o => o.1 = true)
      ≤ (T + 3 : ℕ) * ((T + 3 : ℕ) / Fintype.card S.H.Kid + 3 * ε₁ + (T + 3 : ℕ) * εT) := by
  classical
  refine (Pr_map _ Prod.fst fun o : Bool => o = true).symm.trans_le ?_
  rw [eager_expA]
  refine Pr_bind_le _ _ _ fun g _ => ?_
  set p := (B >>= fun o => (f o).elim (.pure false) (S.zeroJudge Good)).subst (fixA g) with hp
  have e : p = B.subst (fixA g) >>= fun o => (f o).elim (.pure false) fun c => (do
      let kid ← hash (.kid c.1.1 c.1.2)
      let rt ← hash (.ht kid c.2.1)
      let r ← hash (.h1 kid c.2.1 c.2.2)
      .pure (decide (S.IsZero (S.keyOf Good ⟨c.1.1.mat, (S.H.toA (g c.1.1.seed)).getD 0⟩) rt r))
        : S.M Bool) := by
    rw [hp, subst_bind]; congr 1; funext o
    cases f o <;> rfl
  have hc : p.Cost (Client.wP S) (T + 3) := by
    rw [e]
    refine (Cost.subst (w := fun _ => 1) (fun q => by
      unfold fixA; split
      exacts [.pure _ _, (Cost.ask _).mono (Client.w_le_one.1 _)]) hB).bind fun o => ?_
    cases f o
    · exact .pure _ _
    · exact (Cost.ask _).bind (m := 2) fun _ => (Cost.ask _).bind (m := 1) fun _ =>
        (Cost.ask _).bind (m := 0) fun _ => .pure _ _
  have h := badH_le (kf := fun pk => S.keyOf Good ⟨pk.mat, (S.H.toA (g pk.seed)).getD 0⟩) hs _
    (Client.toH_bound hc S.noLogs.2)
  have r := Client.run_toH p S.noLogs
  erw [r, Pr_map] at h
  rw [Pr_map]
  refine le_trans (Pr_mono _ ?_) h
  intro o ho w
  rw [e] at ho
  simp only [run_bind, mem_support_bind_iff] at ho
  obtain ⟨k, -, ho⟩ := ho
  cases hf : f k.1 with
  | none => simp [hf] at ho; simp [ho] at w
  | some c =>
    simp only [hf, Option.elim, run_bind, mem_support_bind_iff, run_pure,
      mem_support_pure_iff] at ho
    obtain ⟨a, ha, b, hb, d, hd, rfl⟩ := ho
    obtain ⟨h, e1, e2⟩ := of_decide_eq_true w
    exact ⟨_, _, _, _, _, _, h, _, ((mem_run_hash hb).1.trans (mem_run_hash hd).1).subset (mem_run_hash ha).2,
      (mem_run_hash hd).1.subset (mem_run_hash hb).2, e1, (mem_run_hash hd).2, e2⟩

end Suite

namespace Seeding
open Suite
variable {S : Suite} {Z : Seeding S} {Good : S.P.PkWit → Prop} {ε₁ εT : ℝ≥0∞}

/-- The error after `T` queries. -/
noncomputable def zeroErr (Z : Seeding S) (ε₁ εT : ℝ≥0∞) (T : ℕ) : ℝ≥0∞ :=
  2 * Z.kidErr T + T * (T / Fintype.card S.H.Kid + 3 * ε₁ + T * εT)

theorem run_judge_hon (c : S.ZeroClaim) (t : Z.Tab) (L : S.Logs) :
    (((S.zeroJudge Good c).sim hon t).run S.rom L).map (·.1.1) =
      ((S.zeroJudge Good c).run S.rom L).map Prod.fst := by
  have h0 : ∀ q : S.HQ, (∀ pk π, q ≠ .kid pk π) → ∀ t : Z.Tab,
      (hash q).sim hon t = (·, t) <$> hash q := fun q hq t => by
    rw [Suite.hash, sim_ask, hon_of (by rintro pk π e; exact hq pk π (Sum.inl.inj e))]
  have h1 : ∀ pk π (t : Z.Tab), (hash (.kid pk π)).sim hon t =
      reg pk π t >>= fun t => (·, t) <$> hash (.kid pk π) := fun _ _ _ => by
    rw [Suite.hash, sim_ask]; rfl
  simp only [zeroJudge, sim_bind, h1, h0 (.expA _) (by simp), h0 (.ht ..) (by simp),
    h0 (.h1 ..) (by simp), run_bind, run_map, run_reg, PMF.map_bind, PMF.bind_map, PMF.bind_bind,
    Function.comp_def, sim_pure, run_pure, PMF.pure_map]
  congr 1; funext a
  refine Eq.trans ?_ (PMF.bind_const (regP c.1.1 c.1.2 t) _); rfl

/-- The same with the two-level key id. -/
theorem zeroJudge_lift_le (hs : S.H.Spread ε₁ εT) {τ} (f : τ → Option S.ZeroClaim) {B : Z.M τ}
    {T : ℕ} (hB : B.QBound T) :
    Pr ((B >>= fun o => (f o).elim (.pure false) fun c => Z.lift (S.zeroJudge Good c)).run
      Z.rom Z.noLogs) (fun o => o.1 = true) ≤ Z.zeroErr ε₁ εT (T + 3) := by
  let c : Comp (S.Q ⊕ Z.Q) (SumR S.R Z.R) Bool :=
    liftR B >>= fun o => (f o).elim (.pure false) fun c => liftL (S.zeroJudge Good c)
  have hR : ∀ {α} (B : Z.M α), (liftR B).subst Z.lowerK = B := fun B => by
    rw [liftR, subst_subst]; exact subst_ask_id B
  have hS : ∀ {α} (B : Z.M α) t, (liftR B).sim Z.both t = B.sim Z.raise t := fun B t => by
    rw [liftR, sim_subst]; exact congrArg (B.sim · t) (funext fun q => funext fun t => sim_ask _ _ _)
  have e1 : c.subst Z.lowerK =
      B >>= fun o => (f o).elim (.pure false) fun c => Z.lift (S.zeroJudge Good c) := by
    simp only [c, subst_bind, hR]; congr 1; funext o
    cases f o
    · rfl
    · exact subst_liftL _
  have hK : (c.subst Z.lowerK).Cost Z.wK (T + 3) := by
    rw [e1]
    refine (hB.mono_weight (by rintro (q | q); exacts [Nat.zero_le _, by cases q <;> simp [wK, wX]])).bind
      fun o => ?_
    cases f o
    · exact .pure _ _
    · exact cost_lift (n := 1) ((Cost.ask _).bind' (m := 1) (fun _ => (Cost.ask _).bind (m := 0) fun _ =>
        (Cost.ask _).bind (m := 0) fun _ => (Cost.ask _).bind (m := 0) fun _ => .pure _ _) le_rfl)
  have h := (both_close c hK fun b => b = true).1
  rw [e1, Pr_map] at h
  refine h.trans ?_
  rw [zeroErr, add_comm]
  gcongr
  have hB' : (B.sim Z.raise ([], [])).QBound T := Cost.sim (w := fun _ => 1) (by
    rintro (q | q) t
    exacts [qb_raiseB q t, qb_raiseX q t]) hB _
  refine le_trans (le_of_eq ?_) (zeroJudge_le (Good := Good) hs (fun o : τ × Z.Tab => f o.1) hB')
  rw [← Pr_map _ Prod.fst fun b : Bool => b = true]
  congr 1
  simp only [c, sim_bind, hS, run_bind, PMF.map_bind]
  congr 1; funext o
  cases f o.1.1
  · simp [PMF.pure_map]
  · simp only [Option.elim, sim_liftL]; exact run_judge_hon ..

end Seeding
end Sylvanite
