import Sylvanite.Spec.Games
import Sylvanite.Proof.Math.Oracle.Basic
import Sylvanite.Proof.Math.Protocol.Honest
/-!
Lemmas for bounding the chance that an ideal client with check slots accepts a wrong reply: a hazard bound for
persistent events, check-digest collisions, costs in check-hash queries, and `simAccept_wrong`.
-/
open ENNReal
namespace Sylvanite
open Privacy Sylvanite.Comp

section generic
variable {Q σ α : Type} {R : Q → Type}

/-- If each query causes `P` with probability at most `w q * ε`, a run of cost `n` ends in `P` with probability at
most `n * ε`. -/
theorem Comp.hazard_state (h : ∀ q, σ → PMF (R q × σ)) {w : Q → ℕ} (P : σ → Prop) (μ : σ → ℕ)
    (ε : ℝ≥0∞) (B : ℕ) (hμ : ∀ q s, ∀ o ∈ (h q s).support, μ o.2 ≤ μ s + w q)
    (hP : ∀ q s, μ s + w q ≤ B → ¬ P s → Pr (h q s) (fun o => P o.2) ≤ w q * ε)
    {c : Comp Q R α} {n : ℕ} (hc : c.Cost w n) (s : σ) (hs : ¬ P s) (hB : μ s + n ≤ B) :
    Pr (c.run h s) (fun o => P o.2) ≤ n * ε := by
  classical
  induction hc generalizing s with
  | pure a n => simp [hs]
  | sample p k n _ ih => exact Pr_bind_le _ _ _ fun b _ => ih b s hs hB
  | query q k n _ ih =>
    rw [run_query, pr_bind_ex]
    calc _ ≤ Ex (h q s) fun o => (if P o.2 then 1 else 0) + n * ε := ex_mono _ fun o ho => by
          split_ifs with hb
          · exact (Pr_le_one _ _).trans le_self_add
          · exact (ih o.1 o.2 hb (by have := hμ q s o ho; omega)).trans le_add_self
      _ ≤ w q * ε + n * ε := by
          rw [ex_add, ex_const, ← pr_eq_ex]; gcongr; exact hP q s (by omega) hs
      _ = _ := by push_cast; ring

theorem eq_of_nodup_filterMap {β γ : Type} {f : β → Option γ} {l : List β}
    (h : (l.filterMap f).Nodup) {a b : β} {d : γ} (ha : a ∈ l) (hb : b ∈ l) (ea : f a = some d)
    (eb : f b = some d) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    have key : ∀ c ∈ l, f x = some d → f c = some d → False := fun c hc ex ec => by
      rw [List.filterMap_cons_some ex, List.nodup_cons] at h
      exact h.1 (List.mem_filterMap.2 ⟨c, hc, ec⟩)
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact (key _ hb' ea eb).elim
    · exact (key _ ha' eb ea).elim
    · exact ih (h.sublist ((List.sublist_cons_self _ _).filterMap _)) ha' hb'

theorem pr_uniform_mem {β : Type} [Fintype β] [Nonempty β] (l : List β) :
    Pr (PMF.uniformOfFintype β) (· ∈ l) ≤ l.length * (Fintype.card β : ℝ≥0∞)⁻¹ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons]
    refine (Pr_or _ _ _).trans ?_
    have : Pr (PMF.uniformOfFintype β) (· = a) = (Fintype.card β : ℝ≥0∞)⁻¹ := by
      rw [Pr_eq_tsum, tsum_eq_single a] <;> simp +contextual
    rw [this, List.length_cons]; push_cast; rw [add_mul, one_mul, add_comm]; gcongr
end generic

namespace Suite
variable {S : Suite}

/-- The digest of a check-hash entry. -/
def digOf : (Σ q, S.HR q) → Option S.H.Dig
  | ⟨.hc .., r⟩ => some r
  | _ => none

/-- The check digests in the tables. -/
def digs (L : S.Logs) : List S.H.Dig := L.1.filterMap digOf

/-- Weight 1 on check-hash queries. -/
def wHc : S.Q → ℕ
  | .inl (.hc ..) => 1
  | _ => 0

theorem wHc_le (q : S.Q) : wHc q ≤ 1 := by unfold wHc; split <;> simp

theorem rom_digs (q : S.Q) (L : S.Logs) : ∀ o ∈ (S.rom q L).support,
    digs L <:+ digs o.2 ∧ (digs o.2).length ≤ (digs L).length + wHc q := by
  intro o ho
  rcases q with q | q
  · simp only [rom, sumH, PMF.mem_support_map_iff] at ho
    obtain ⟨a, ha, rfl⟩ := ho
    rcases mem_support_ro _ ha with ⟨-, e⟩ | ⟨-, -, e⟩
    · simp [digs, e]
    · simp only [digs, e]
      cases q <;> simp [List.filterMap_cons, digOf, wHc]
  · simp only [rom, sumH, PMF.mem_support_map_iff] at ho
    obtain ⟨a, ha, rfl⟩ := ho
    simp [digs]

theorem rom_coll (B : ℕ) (q : S.Q) (L : S.Logs) (hB : (digs L).length + wHc q ≤ B)
    (hL : ¬ ¬ (digs L).Nodup) : Pr (S.rom q L) (fun o => ¬ (digs o.2).Nodup)
      ≤ wHc q * (B * (Fintype.card S.H.Dig : ℝ≥0∞)⁻¹) := by
  by_cases h0 : wHc q = 0
  · refine (pr_eq_zero fun o ho => ?_).le.trans zero_le
    have := rom_digs q L o ho
    rw [← this.1.eq_of_length_le (by omega)]; exact hL
  obtain ⟨kid, tag, ct, y, c, rfl⟩ : ∃ kid tag ct y c, q = .inl (.hc kid tag ct y c) := by
    unfold wHc at h0; split at h0
    · exact ⟨_, _, _, _, _, rfl⟩
    · simp at h0
  simp only [rom, sumH, Pr_map]
  cases e : Log.get L.1 (.hc kid tag ct y c) with
  | some r => rw [ro_of_some _ e, Pr_pure, if_neg hL]; exact zero_le
  | none =>
    rw [ro_of_none _ e, Pr_map]
    refine (Pr_mono (F := (· ∈ digs L)) _ fun r _ h => ?_).trans ((pr_uniform_mem _).trans ?_)
    · by_contra hr
      exact h (List.nodup_cons.2 ⟨hr, not_not.1 hL⟩)
    · simp only [wHc, Nat.cast_one, one_mul]; gcongr; omega

theorem cost_hash_wHc (q : S.HQ) : (hash q).Cost wHc (wHc (.inl q)) := Cost.ask _

theorem cost_liftPk {α} (c : Comp S.pk.Q S.pk.R α) : (liftPk c).Cost wHc 0 :=
  Cost.subst (w := fun _ => 0) (fun q => Cost.ask (w := wHc) (.inr (.inr q))) (Cost.zero c)

theorem cost_checkKeyG (G pk π) : (S.checkKeyG G pk π).Cost wHc 0 := by
  unfold checkKeyG
  cases G pk.seed with
  | none => exact Cost.pure _ _
  | some A =>
    refine (cost_liftPk _).bind (m := 0) fun b => ?_
    split_ifs
    · exact (cost_hash_wHc _).bind (m := 0) fun _ => Cost.pure _ _
    · exact Cost.pure _ _

theorem cost_simAccept (kid tag ct z resp) : (S.simAccept kid tag ct z resp).Cost wHc 1 := by
  unfold simAccept
  split_ifs
  · exact Cost.pure _ _
  · exact Cost.pure _ _
  · exact (Cost.coin _ 0).bind' (m := 1)
      (fun _ => (cost_hash_wHc _).bind' (m := 0) (fun _ => Cost.pure _ _) le_rfl) le_rfl

/-- A wrong reply is accepted only by guessing the selectors or a fresh digest. -/
theorem simAccept_wrong {ε} (hS : S.SelSound ε) (hn : S.P.nChk ≠ 0) {kid tag ct z resp}
    (hz : ∀ j, z j ≠ 0) (hδ : S.delta z resp ≠ 1) {L : S.Logs} (hL : (digs L).Nodup) :
    Pr ((S.simAccept kid tag ct z resp).run S.rom L) (fun o => o.1 = true)
      ≤ ε + (Fintype.card S.H.Dig : ℝ≥0∞)⁻¹ := by
  classical
  unfold simAccept
  split_ifs with hy
  · simp
  push Not at hy
  cases hd : resp.hc with
  | none => exact (pr_eq_zero fun o ho => by
      simp only [run_bind, PMF.mem_support_bind_iff] at ho
      obtain ⟨_, -, _, -, ho⟩ := ho
      simp at ho; simp [ho]).le.trans zero_le
  | some d =>
  set v : (Fin S.P.nChk → Option (Fin S.P.nMain)) → Fin S.P.nGrp → S.P.F := fun sel =>
    S.P.fold fun j => S.P.chi (z (S.P.chk j)) * ((sel j).map (S.delta z resp)).getD 1 with hv
  let hit := fun sel => Log.get L.1 (.hc kid tag ct resp.y (v sel)) = some d
  have h1 : Pr S.Dsel hit ≤ ε := by
    by_cases hex : ∃ s₀, hit s₀
    · obtain ⟨s₀, h₀⟩ := hex
      refine (Pr_mono _ fun s _ hs => ?_).trans (hS (S.delta z resp) (fun i => ?_) hδ
        (S.P.fold fun j => ((s₀ j).map (S.delta z resp)).getD 1))
      · have := eq_of_nodup_filterMap hL (Log.mem_of_get hs) (Log.mem_of_get h₀) rfl rfl
        have e : v s = v s₀ := by
          have := congrArg Sigma.fst this
          simpa using this
        funext γ
        have := congrFun e γ
        simp only [hv, Params.fold_mul] at this
        refine mul_left_cancel₀ ?_ this
        rw [← Params.chi_fold, Ne, Params.chi_eq_zero_iff]
        exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hz _)
      · rw [delta, div_pow, hy, S.P.chi_pow_l (hz _), div_one]
    · exact (pr_eq_zero fun s _ hs => hex ⟨s, hs⟩).le.trans zero_le
  simp only [run_bind, run_coin, PMF.bind_map, pr_bind_ex, Function.comp_def, pure_def, run_pure,
    Pr_pure, hash, run_ask]
  calc _ ≤ Ex S.Dsel fun s => (if hit s then 1 else 0) + (Fintype.card S.H.Dig : ℝ≥0∞)⁻¹ := by
        refine ex_mono _ fun s _ => ?_
        simp only [rom, sumH, ex_map]
        change Ex (ro _ (HQ.hc kid tag ct resp.y (v s)) L.1) _ ≤ _
        rcases Option.eq_none_or_eq_some (Log.get L.1 (.hc kid tag ct resp.y (v s))) with e | ⟨r, e⟩
        swap
        · rw [ro_of_some _ e, ex_pure]
          refine le_add_right (le_of_eq ?_)
          simp [hit, e, eq_comm]
        · rw [ro_of_none _ e, ex_map]
          refine le_add_left ?_
          have := pr_uniform_mem [d]
          rw [pr_eq_ex] at this
          simpa [eq_comm] using this
    _ ≤ _ := by
        rw [ex_add, ex_const]; gcongr
        rw [pr_eq_ex] at h1
        exact (ex_congr _ fun _ _ => by congr).le.trans h1

end Suite
end Sylvanite
