import GyreHelped.Engine.Proof.Check.FoldComplete
/-! # The check is complete: `Check.Complete`

With true answers and coins off the nodes, the folds keep the true claim, the last opening's test holds, and the batch passes
with the circuit's result. -/
noncomputable section
namespace GyreHelped.Engine
open Common Classical Finset Polynomial Function
set_option linter.constructorNameAsVariable false

variable {α : Type}

theorem live_folds (g : Geometry) (τ' : ℕ → Fin g.κ → Fq)
    (last : ℕ → Ext (Fin g.κ → Fq) → Ext (Fin g.κ → Fq) → Ext (Fin g.κ → Fq) → Plan g.κ (Fin g.κ → Fq) α) (P : α → Prop)
    (hlast : ∀ i F G H, (∀ s, (F.lane s).ev * (G.lane s).ev = (H.lane s).ev) → Live P (last i F G H)) :
    ∀ fuel f i len u v z, 1 ≤ fuel → len ≤ 16 ^ fuel → (∀ s, LaneClaim s len u v z) →
      Live P (foldsTo g LinearMap.id τ' last fuel f i len u v z) := by
  intro fuel
  induction fuel with
  | zero => intro f i len u v z h; omega
  | succ fuel ih =>
    intro f i len u v z _ hlen hcl
    unfold foldsTo
    split_ifs with h16
    · have hX : len ≤ 16 * 16 ^ fuel := by rw [pow_succ] at hlen; linarith
      have hfuel : 1 ≤ fuel := by
        by_contra h0; push_neg at h0; interval_cases fuel; simp at hX; omega
      refine live_fold g τ' f 16 1 0 0 i len u v z _ P (by norm_num) le_rfl le_rfl (by simp; omega) hcl
        fun i' r u' v' z' hc => ih (f + 1) i' ((len + 15) / 16) u' v' z' hfuel ?_ ?_
      · exact (Nat.div_le_iff_le_mul_add_pred (by norm_num)).2 (by omega)
      · intro s; have := hc s; simpa [show len + 16 - 1 = len + 15 by omega] using this
    · refine live_fold g τ' f (max len 1) 0 _ _ (i + 32) len u v z _ P (le_max_right _ _) (by omega) (by norm_num)
        (by simp) hcl fun i' r u' v' z' hc => hlast _ _ _ _ fun s => ?_
      simpa [LaneClaim] using hc s

theorem lastOpen_lane {g : Geometry} {n : ℕ} {τ τ' : ℕ → Fin g.κ → Fq} {i : ℕ} {F G H : Ext (Fin g.κ → Fq)} {δ : Ext Fq}
    {ps : List Fq[X]}
    (hps : LanesOf ((List.ofFn F ++ List.ofFn G ++ List.ofFn H ++ List.ofFn (combine (Ext.read τ' i) τ n δ)).map (·, g.D₀)) ps)
    (s : Fin g.κ) : laneExt ps 0 s = F.lane s ∧ laneExt ps 16 s = G.lane s ∧ laneExt ps 32 s = H.lane s := by
  have hl : ∀ (o : ℕ) (X : Ext (Fin g.κ → Fq)), o + 16 ≤ 64 → (∀ c : Fin 16, (List.ofFn F ++ List.ofFn G ++ List.ofFn H ++
      List.ofFn (combine (Ext.read τ' i) τ n δ)).getD (o + c) 0 = X c) → laneExt ps o s = X.lane s := fun o X ho hX => by
    funext c
    rw [laneExt, hps.2 (o + c) (by simp; omega) s, getD_map_pair, hX c]; rfl
  exact ⟨hl 0 F (by norm_num) fun c => (getD_blocks F G H _ c).1, hl 16 G (by norm_num) fun c => (getD_blocks F G H _ c).2.1,
    hl 32 H (by norm_num) fun c => (getD_blocks F G H _ c).2.2⟩

theorem live_lastOpen (g : Geometry) (n : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) (i : ℕ) (F G H : Ext (Fin g.κ → Fq))
    (k : Plan g.κ (Fin g.κ → Fq) α) (P : α → Prop) (hk : Live P k)
    (hc : ∀ s, (F.lane s).ev * (G.lane s).ev = (H.lane s).ev) : Live P (lastOpen g n τ τ' i F G H k) := by
  unfold lastOpen
  refine live_echo (live_coin fun δ _ => live_list fun ps hps => ?_)
  rw [if_pos fun s => ?_]
  · exact live_echo hk
  obtain ⟨h1, h2, h3⟩ := lastOpen_lane hps s
  rw [h1, h2, h3]
  exact Ext.ev_injective (by rw [Ext.ev_mul]; exact hc s)

theorem joined_true {g : Geometry} (log : List (Show (Fin g.κ → Fq) × (Fin g.κ → Fq))) (hlog : ∀ x ∈ log, x.2 = x.1.value)
    (γ : Ext Fq) (s : Fin g.κ) : (combPoly LinearMap.id 0 (joinErr log s) log.length).eval γ.ev = 0 := by
  rw [combPoly_eval]
  have e : (fun k => (LinearMap.id : Fq →ₗ[Fq] Fq) (combine 0 (joinErr log s) log.length γ k)) = 0 := by
    funext k
    simp only [LinearMap.id_apply, combine, zero_add, Finset.sum_apply, Pi.zero_apply]
    refine sum_eq_zero fun u hu => ?_
    have hu := mem_range.1 hu
    have h0 : joinErr log s u = 0 := by
      rw [joinErr, List.getD_eq_getElem _ _ hu, hlog _ (List.getElem_mem hu), sub_self]
    simp [Ext.scale, h0]
  rw [e, Ext.ev_zero]

theorem live_check (g : Geometry) (n : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) (log : List (Show (Fin g.κ → Fq) × (Fin g.κ → Fq)))
    (k : Plan g.κ (Fin g.κ → Fq) α) (P : α → Prop) (hk : Live P k) (hlog : ∀ x ∈ log, x.2 = x.1.value)
    (hcap1 : n + log.length ≤ 2 ^ 24) (hcap2 : (log.map (·.1.pairs.length)).sum ≤ 16 ^ 8) :
    Live P (check g LinearMap.id n τ τ' log k) := by
  simp only [check_to]
  unfold checkTo
  dsimp only
  rw [if_neg (by omega)]
  refine live_deal (live_echo (live_take (live_echo ?_)))
  unfold coinPlan
  refine live_list fun _ _ => live_coin fun γ _ => ?_
  exact live_folds g τ' _ P (fun i F G H hc => live_lastOpen g n τ τ' i F G H k P hk hc) 8 0 _ _ _ _ _ (by norm_num) hcap2
    fun s => (join_claim_iff log γ s).2 (joined_true log hlog γ s)

theorem zip_values {κ' : ℕ} (v : List (Show (Fin κ' → Fq))) : ∀ p ∈ v.zip (v.map Show.value), p.2 = p.1.value := by
  induction v with
  | nil => simp
  | cons x v ih =>
    intro p hp
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact ih p hp

theorem live_plan (g : Geometry) (n : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) :
    ∀ (c : Circ g.κ (Fin g.κ → Fq) α) (log : List (Show (Fin g.κ → Fq) × (Fin g.κ → Fq))), (∀ x ∈ log, x.2 = x.1.value) →
      n + log.length + c.log.length ≤ 2 ^ 24 →
      (log.map (·.1.pairs.length)).sum + (c.log.map (·.pairs.length)).sum ≤ 16 ^ 8 →
      Live (· = c.run.2) (c.plan (fun a L => check g LinearMap.id n τ τ' L (.pass a)) log)
  | .ret a, log, hlog, h1, h2 => by
    simp only [Circ.log, Circ.run, List.flatten_nil, List.length_nil, add_zero, List.map_nil, List.sum_nil] at h1 h2
    exact live_check g n τ τ' log _ _ (live_pass rfl) hlog h1 h2
  | .ask v c, log, hlog, h1, h2 => by
    refine live_show ?_
    have hlogv : (Circ.ask v c).log = v ++ (c (v.map Show.value)).log := by
      simp only [Circ.log, Circ.run, List.flatten_cons]
    have hfst : (v.zip (v.map Show.value)).map Prod.fst = v := List.map_fst_zip (by simp)
    have hpairs : ((v.zip (v.map Show.value)).map fun x => x.1.pairs.length) = v.map fun x => x.pairs.length := by
      calc ((v.zip (v.map Show.value)).map fun x => x.1.pairs.length)
          = ((v.zip (v.map Show.value)).map Prod.fst).map (fun x => x.pairs.length) := by rw [List.map_map]; rfl
        _ = v.map fun x => x.pairs.length := by rw [hfst]
    rw [hlogv, List.length_append] at h1
    rw [hlogv, List.map_append, List.sum_append] at h2
    refine live_plan g n τ τ' (c (v.map Show.value)) (log ++ v.zip (v.map Show.value)) ?_ ?_ ?_
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hlog x hx
      · exact zip_values v x hx
    · simp only [List.length_append, List.length_zip, List.length_map, min_self]; omega
    · rw [List.map_append, List.sum_append, hpairs]; omega

theorem Check.complete : Check.Complete := by
  intro g n nC τ τ' α c h0 h1 h2
  have hL : Live (· = c.run.2) (batch g LinearMap.id n nC τ τ' c) := by
    unfold batch
    rw [if_neg (by omega)]
    exact live_deal (live_take (live_plan g n τ τ' c [] (by simp) (by simpa using h1) (by simpa using h2)))
  refine ⟨fun V hV hg => hL.1 V hV hg, fun hq => ?_⟩
  obtain ⟨V, hV, a, hr, rfl⟩ := hL.2 hq
  exact ⟨V, hV, hr⟩
end GyreHelped.Engine
