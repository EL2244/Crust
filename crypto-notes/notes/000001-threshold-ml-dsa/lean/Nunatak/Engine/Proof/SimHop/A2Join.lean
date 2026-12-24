import Nunatak.Engine.Proof.SimHop.A2Fill
import Nunatak.Engine.Proof.Hosts.Inv
/-! # Hop A2: how the draws of `fill` pass through a joining

When a batch joins signing, its records are appended to the state of signing and its fresh nonces to the index. For a batch
that is not planted, this passes through `fill` (`fill_join_free`). For a planted batch, `fill` drew its waiting values, and
later entries read their nonces; after the joining they read the same pieces in the records (`fill_join_planted`). -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

variable {F : Field₂} {M : EtaMac}

/-- The compact simulator's state after the batch of `rq` with name `sd` joins signing with the records and indices `ρ`. -/
def joinP (rq : Request) (sd : Sid) (ρ : Protocol.State M × List ℕ) (ps : PState F M) : PState F M :=
  { ps with
    proto := ρ.1
    waiting := update ps.waiting sd none
    index := ps.index ++ (List.range rq.plan.fresh).zipWith (fun k i => ((sd, k), i)) ρ.2 }

section Held
variable {rq : Request} {sd : Sid} {ρ : Protocol.State M × List ℕ} {ps : PState F M}

theorem joinP_indexOf (x : Sid × ℕ) : (joinP rq sd ρ ps).indexOf x = (ps.indexOf x).or
    ((((List.range rq.plan.fresh).zipWith (fun k i => ((sd, k), i)) ρ.2).find? (·.1 = x)).map (·.2)) := by
  simp only [PState.indexOf, joinP, List.find?_append]
  cases ps.index.find? (·.1 = x) <;> rfl

theorem indexOf_lt (h : ∀ e ∈ ps.index, e.2 < ps.proto.nonces.length) {x : Sid × ℕ} {k : ℕ} (e : ps.indexOf x = some k) :
    k < ps.proto.nonces.length := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  exact h y (List.mem_of_find?_eq_some hy)

/-- A nonce that had an index keeps its record. -/
theorem heldX_join_some (h : ∀ e ∈ ps.index, e.2 < ps.proto.nonces.length) {more : List Protocol.NonceRec}
    (hρ : ρ.1.nonces = ps.proto.nonces ++ more) (J : Piece) {s' : Sid} {n : Fin cap} {k : ℕ}
    (e : ps.indexOf (s', n.val) = some k) : (joinP rq sd ρ ps).heldX J s' n = ps.heldX J s' n := by
  unfold PState.heldX
  rw [joinP_indexOf, e]
  simp only [Option.some_or, joinP]
  rw [hρ, List.getD_append _ _ _ _ (indexOf_lt h e)]

/-- The nonces of other names keep their pieces. -/
theorem heldX_join_other (h : ∀ e ∈ ps.index, e.2 < ps.proto.nonces.length) {more : List Protocol.NonceRec}
    (hρ : ρ.1.nonces = ps.proto.nonces ++ more) (J : Piece) {s' : Sid} (hs : s' ≠ sd) (n : Fin cap) :
    (joinP rq sd ρ ps).heldX J s' n = ps.heldX J s' n := by
  cases e : ps.indexOf (s', n.val) with
  | some k => exact heldX_join_some h hρ J e
  | none =>
    have e' : ((List.range rq.plan.fresh).zipWith (fun k i => ((sd, k), i)) ρ.2).find? (·.1 = (s', n.val)) = none := by
      rw [List.find?_eq_none]
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
      simp only [List.getElem_zipWith, decide_eq_true_eq, Prod.mk.injEq, not_and]
      exact fun e => absurd e.symm hs
    unfold PState.heldX
    rw [joinP_indexOf, e, e']
    simp only [Option.or_none, Option.map_none, joinP, update_of_ne hs]

/-- The fresh nonces of the batch have in their records the pieces of its waiting values. -/
theorem heldX_join_self (h : ∀ e ∈ ps.index, e.2 < ps.proto.nonces.length) (J : Piece) {ω : Laws.Fields M}
    {rc : ℕ → Protocol.NonceRec} (hρ : ρ.1.nonces = ps.proto.nonces ++ (List.range rq.plan.fresh).map rc)
    (hi : ρ.2 = (List.range rq.plan.fresh).map (ps.proto.nonces.length + ·)) (hX : ∀ k, (rc k).X J = ω.nonce (toCap k))
    (hw : ps.waiting sd = some ω) {n : Fin cap} (hn : n.val < rq.plan.fresh) :
    (joinP rq sd ρ ps).heldX J sd n = ps.heldX J sd n := by
  cases e : ps.indexOf (sd, n.val) with
  | some k => exact heldX_join_some h hρ J e
  | none =>
    have e' : ((List.range rq.plan.fresh).zipWith (fun k i => ((sd, k), i)) ρ.2).find? (·.1 = (sd, n.val)) =
        some ((sd, n.val), ps.proto.nonces.length + n.val) := by
      rw [hi, List.zipWith_map_right, List.zipWith_self, List.find?_map]
      have : (List.range rq.plan.fresh).find? ((fun y : (Sid × ℕ) × ℕ => decide (y.1 = (sd, n.val))) ∘
          fun k => ((sd, k), ps.proto.nonces.length + k)) = some n.val := by
        rw [List.find?_range_eq_some]
        refine ⟨by simp, List.mem_range.2 hn, fun j hj => by simp; omega⟩
      rw [this]; rfl
    unfold PState.heldX
    rw [joinP_indexOf, e, e']
    simp only [Option.none_or, Option.map_some, joinP, hw, Option.getD_some]
    rw [hρ, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map, List.getElem_range, hX]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt n.2)
end Held

section Join
variable {A : Mat} {piece : Party → ModPair} {Fpr : PairKey → Sid → Seed F M} {c : Corruption} {keys : Party → PairKey}

theorem fillBase_join (z : RState F M) (rs : RandState F M) (rq : Request) (sd : Sid) (ρ : Protocol.State M × List ℕ) :
    fillBase (z.join rq sd ρ.2) { rs with proto := ρ.1 } = joinP rq sd ρ (fillBase z rs) := by
  have e : update (fun _ : Sid => (none : Option (Laws.Fields M))) sd none = fun _ => none := update_eq_self sd _
  simp only [fillBase, joinP, RState.join, e]

theorem step_proto_index {z : RState F M} {rs : RandState F M} {ps ps' : PState F M} {x : Request × Sid}
    (h' : ps' ∈ (fillName A piece Fpr c keys z rs ps x).support) : ps'.proto = ps.proto ∧ ps'.index = ps.index := by
  rcases mem_fillName h' with ⟨-, rfl⟩ | ⟨-, θ, -, ⟨-, rfl⟩ | ⟨-, ω, rfl⟩⟩
  · exact ⟨rfl, rfl⟩
  · simp only [plantAt, and_self]
  · simp only [waitAt, plantAt, and_self]

/-- A joining passes through an entry of another name, if it keeps the pieces that the entry reads. -/
theorem fillName_join {z : RState F M} {rs : RandState F M} {rq : Request} {sd : Sid} {ρ : Protocol.State M × List ℕ}
    {ps : PState F M} {y : Request × Sid} (hy : Plants c y.1 → ps.planted y.2 = none → y.2 ≠ sd)
    (ho : ∀ s' rq' (n : Fin cap), ps.planted s' = some rq' → n.val < rq'.plan.fresh → rq'.plan.roles = y.1.plan.roles →
      (joinP rq sd ρ ps).heldX (hiddenPiece c y.1.plan.roles) s' n = ps.heldX (hiddenPiece c y.1.plan.roles) s' n) :
    fillName A piece Fpr c keys (z.join rq sd ρ.2) { rs with proto := ρ.1 } (joinP rq sd ρ ps) y =
      (fillName A piece Fpr c keys z rs ps y).map (joinP rq sd ρ) := by
  refine fillName_map (joinP rq sd ρ) rfl (fun hP hn => ⟨rfl, ?_⟩) (fun _ _ _ => rfl) ho
    (fun _ _ _ => by simp only [joinP, plantAt]) fun hP hn θ ω => ?_
  · simp [RState.join, hy hP hn]
  · simp only [joinP, waitAt, plantAt, update_comm (hy hP hn)]

/-- Entries that do not plant the name let a joining pass. -/
theorem fold_join_free {z : RState F M} {rs : RandState F M} {rq : Request} {sd : Sid} {ρ : Protocol.State M × List ℕ}
    (l : List (Request × Sid)) (hl : ∀ y ∈ l, y.2 = sd → ¬ Plants c y.1) (hidx : ∀ e ∈ z.index, e.2 < rs.proto.nonces.length)
    {more : List Protocol.NonceRec} (hρ : ρ.1.nonces = rs.proto.nonces ++ more) :
    l.foldlM (fillName A piece Fpr c keys (z.join rq sd ρ.2) { rs with proto := ρ.1 })
        (fillBase (z.join rq sd ρ.2) { rs with proto := ρ.1 }) =
      (l.foldlM (fillName A piece Fpr c keys z rs) (fillBase z rs)).map (joinP rq sd ρ) := by
  rw [fillBase_join]
  refine foldlM_map _ _ (joinP rq sd ρ) (fun ps => ps.proto = rs.proto ∧ ps.index = z.index ∧ ps.planted sd = none) l
    (fun ps y hy hI => fillName_join (fun hP _ e => hl y hy e hP) fun s' rq' n hp _ _ => ?_)
    (fun ps y hy hI ps' h' => ?_) (fillBase z rs) ⟨rfl, rfl, rfl⟩
  · refine heldX_join_other (by rw [hI.1, hI.2.1]; exact hidx) (by rw [hI.1]; exact hρ) _ ?_ n
    rintro rfl
    rw [hI.2.2] at hp; cases hp
  · obtain ⟨e1, e2⟩ := step_proto_index h'
    exact ⟨e1.trans hI.1, e2.trans hI.2.1, planted_none_step (hl y hy) hI.2.2 h'⟩

/-- **The joining of a batch that is not planted** passes through `fill`. -/
theorem fill_join_free {z : RState F M} {rs : RandState F M} (rq : Request) {sd : Sid} {ρ : Protocol.State M × List ℕ}
    (hp : ¬ Planted c z sd) (hidx : ∀ e ∈ z.index, e.2 < rs.proto.nonces.length) {more : List Protocol.NonceRec}
    (hρ : ρ.1.nonces = rs.proto.nonces ++ more) :
    fill A piece Fpr c keys (z.join rq sd ρ.2) { rs with proto := ρ.1 } = (fill A piece Fpr c keys z rs).map (joinP rq sd ρ) :=
  fold_join_free z.names (fun y hy e hP => hp ⟨y, hy, e, hP⟩) hidx hρ

/-- At the first entry of a planted name whose old nonces are fresh nonces of well-formed batches with its roles, each attempt
of its plan has a record. -/
theorem hasRecord_first {z : RState F M} {rs : RandState F M} (hN : z.Names) {pre post : List (Request × Sid)}
    {rq : Request} {sd : Sid} (e : z.names = pre ++ (rq, sd) :: post) (hpre : ∀ y ∈ pre, y.2 ≠ sd) (hP : Plants c rq)
    (hold : ∀ o ∈ rq.plan.old, ∃ rq', (rq', o.1) ∈ z.names ∧ rq'.plan.Ok ∧ rq'.plan.roles = rq.plan.roles ∧
      o.2.val < rq'.plan.fresh) {ps : PState F M} (h : Over c z rs pre ps) :
    ∀ t < rq.plan.attempts.length, HasRecord ps.planted rq (rq.plan.placeOf t) := by
  intro t ht
  by_cases hj : rq.plan.placeOf t < rq.plan.fresh
  · exact .inl hj
  have hlt : rq.plan.placeOf t < rq.plan.nonces := by
    refine hP.2.2.2.2.2.2.1 _ ?_
    unfold Plan.placeOf
    rw [List.getD_eq_getElem _ _ ht]
    exact List.getElem_mem _
  have hk : rq.plan.placeOf t - rq.plan.fresh < rq.plan.old.length := by unfold Plan.nonces at hlt; omega
  refine .inr ⟨rq.plan.old[rq.plan.placeOf t - rq.plan.fresh], by simp [Plan.oldAt, hj], ?_⟩
  have ho := List.getElem_mem hk
  generalize rq.plan.old[rq.plan.placeOf t - rq.plan.fresh] = o at ho ⊢
  obtain ⟨rq', hm, hok, hr, hf⟩ := hold o ho
  have hmem : (rq, sd) ∈ z.names := by rw [e]; simp
  have hlt' := (hN.old _ hmem hP.2.2 o ho).2 (List.mem_map.2 ⟨_, hm, rfl⟩)
  have hsd : sd ∉ pre.map (·.2) := fun m => by
    obtain ⟨y, hy, ey⟩ := List.mem_map.1 m
    exact hpre y hy ey
  have hin : o.1 ∈ pre.map (·.2) := by
    by_contra m
    simp only [RState.firstAt, e, List.map_append, List.map_cons] at hlt'
    rw [List.idxOf_append_of_notMem m, List.idxOf_append_of_notMem hsd, List.idxOf_cons_self] at hlt'
    omega
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 hin
  have hy' : y ∈ z.names := by rw [e]; exact List.mem_append_left _ hy
  have e1 : y.1 = rq' := hN.one y hy' _ hm ey
  have hP' : Plants c y.1 := by
    rw [e1]
    exact ⟨hP.1, by rw [hr]; exact hP.2.1, hok⟩
  obtain ⟨rq'', h''⟩ := Option.ne_none_iff_exists'.1 (h.all y hy hP')
  rw [ey] at h''
  have e2 : rq'' = rq' := hN.one (rq'', o.1) (by rw [e]; exact List.mem_append_left _ (h.seed _ _ h'').2.2) _ hm rfl
  exact ⟨rq', e2 ▸ h'', hf, hr⟩

/-- **The joining of a planted batch.** Let `R` give the records and indices of the batch from hidden values, and let `κ` be a
law of hidden values whose records have the law of the records of the waiting values that `fill` draws at the name. Then
`fill` followed by the joining with the waiting values has the law of a draw from `κ`, the joining with it, and `fill`. -/
theorem fill_join_planted {z : RState F M} {rs : RandState F M} (hN : z.Names) {rq : Request} {sd : Sid}
    (hm : (rq, sd) ∈ z.names) (hP : Plants c rq) (hns : sd ∉ z.settled) (hidx : ∀ e ∈ z.index, e.2 < rs.proto.nonces.length)
    (hold : ∀ o ∈ rq.plan.old, ∃ rq', (rq', o.1) ∈ z.names ∧ rq'.plan.Ok ∧ rq'.plan.roles = rq.plan.roles ∧
      o.2.val < rq'.plan.fresh) {θ : Seed F M} (hθ : rs.seeds (c.party, sd) = some θ)
    (R : Laws.Fields M → Protocol.State M × List ℕ) (rc : Laws.Fields M → ℕ → Protocol.NonceRec)
    (hR1 : ∀ ω, (R ω).1.nonces = rs.proto.nonces ++ (List.range rq.plan.fresh).map (rc ω))
    (hR2 : ∀ ω, (R ω).2 = (List.range rq.plan.fresh).map (rs.proto.nonces.length + ·))
    (hR3 : ∀ ω k, (rc ω k).X (hiddenPiece c rq.plan.roles) = ω.nonce (toCap k)) (κ : PMF (Laws.Fields M))
    (hκ : ∀ l ps, Over c z rs l ps → (∀ t < rq.plan.attempts.length, HasRecord ps.planted rq (rq.plan.placeOf t)) →
      (waitLaw A piece Fpr c keys ps (rq, sd) θ).map R = κ.map R) (d : Laws.Fields M) :
    (∀ ps ∈ (fill A piece Fpr c keys z rs).support, (ps.waiting sd).isSome) ∧
    (fill A piece Fpr c keys z rs).map (fun ps => ((R ((ps.waiting sd).getD d)).2, joinP rq sd (R ((ps.waiting sd).getD d)) ps)) =
      κ.bind fun ω => (fill A piece Fpr c keys (z.join rq sd (R ω).2) { rs with proto := (R ω).1 }).map ((R ω).2, ·) := by
  obtain ⟨pre, x, post, e, ex, hpre⟩ := split_first (P := fun x : Request × Sid => x.2 = sd) ⟨_, hm, rfl⟩
  obtain rfl : x = (rq, sd) := Prod.ext (hN.one x (by rw [e]; simp) _ hm ex) ex
  have hov : ∀ ps ∈ (pre.foldlM (fillName A piece Fpr c keys z rs) (fillBase z rs)).support, Over c z rs pre ps :=
    fun ps h => by simpa using Over.fold pre (over_base z rs) ps h
  have hnone : ∀ ps, Over c z rs pre ps → ps.planted sd = none := fun ps h => by
    by_contra hp
    obtain ⟨rq', h'⟩ := Option.ne_none_iff_exists'.1 hp
    exact hpre _ (h.seed _ _ h').2.2 rfl
  have eL : seedLaw c rs sd = PMF.pure θ := by unfold seedLaw; rw [hθ]
  -- The entry of the name draws the waiting values.
  have e1 : ∀ ps, Over c z rs pre ps → fillName A piece Fpr c keys z rs ps (rq, sd) =
      (waitLaw A piece Fpr c keys ps (rq, sd) θ).map fun ω => waitAt (plantAt c ps (rq, sd) θ) sd ω := fun ps h => by
    rw [fillName_eq, if_pos ⟨hP, hnone ps h⟩, eL, PMF.pure_bind, if_neg hns]
  -- After it, the name keeps its request and its waiting values.
  have hI : ∀ ω, ∀ ps : PState F M, ∀ y ∈ post, (ps.proto = rs.proto ∧ ps.index = z.index ∧ ps.planted sd = some rq ∧
      ps.waiting sd = some ω) → ∀ ps' ∈ (fillName A piece Fpr c keys z rs ps y).support,
      ps'.proto = rs.proto ∧ ps'.index = z.index ∧ ps'.planted sd = some rq ∧ ps'.waiting sd = some ω := by
    intro ω ps y _ h ps' h'
    obtain ⟨a1, a2⟩ := step_proto_index h'
    obtain ⟨a3, a4⟩ := planted_some_step (sd := sd) (by rw [h.2.2.1]; simp) h'
    exact ⟨a1.trans h.1, a2.trans h.2.1, a3.trans h.2.2.1, a4.trans h.2.2.2⟩
  have hI₀ : ∀ ω ps, Over c z rs pre ps → (waitAt (plantAt c ps (rq, sd) θ) sd ω).proto = rs.proto ∧
      (waitAt (plantAt c ps (rq, sd) θ) sd ω).index = z.index ∧ (waitAt (plantAt c ps (rq, sd) θ) sd ω).planted sd = some rq ∧
      (waitAt (plantAt c ps (rq, sd) θ) sd ω).waiting sd = some ω := fun ω ps h => by
    simp only [waitAt, plantAt, update_self, and_true]
    exact ⟨h.proto, h.index⟩
  constructor
  · intro ps hps
    unfold fill at hps
    rw [e, foldlM_append', PMF.mem_support_bind_iff] at hps
    obtain ⟨ps₁, h₁, hps⟩ := hps
    rw [foldlM_cons', PMF.mem_support_bind_iff] at hps
    obtain ⟨ps₂, h₂, hps⟩ := hps
    rw [e1 ps₁ (hov ps₁ h₁), PMF.mem_support_map_iff] at h₂
    obtain ⟨ω, -, rfl⟩ := h₂
    rw [(foldlM_inv _ _ post (hI ω) _ (hI₀ ω ps₁ (hov ps₁ h₁)) ps hps).2.2.2]
    rfl
  -- The entries after the name let the joining pass.
  have e2 : ∀ ω ps, Over c z rs pre ps →
      (post.foldlM (fillName A piece Fpr c keys z rs) (waitAt (plantAt c ps (rq, sd) θ) sd ω)).map
        (fun ps => ((R ((ps.waiting sd).getD d)).2, joinP rq sd (R ((ps.waiting sd).getD d)) ps)) =
      (post.foldlM (fillName A piece Fpr c keys (z.join rq sd (R ω).2) { rs with proto := (R ω).1 })
        (plantAt c (joinP rq sd (R ω) ps) (rq, sd) θ)).map ((R ω).2, ·) := by
    intro ω ps h
    have ej : joinP rq sd (R ω) (waitAt (plantAt c ps (rq, sd) θ) sd ω) = plantAt c (joinP rq sd (R ω) ps) (rq, sd) θ := by
      simp only [joinP, waitAt, plantAt, update_idem]
    rw [← ej, foldlM_map _ _ (joinP rq sd (R ω)) _ post (fun ps' y _ hI' => fillName_join (z := z) (rs := rs)
      (fun _ hn ey => by rw [ey, hI'.2.2.1] at hn; cases hn) fun s' rq' n hp hn hr => ?_) (hI ω) _ (hI₀ ω ps h),
      PMF.map_comp]
    · refine bind_congr_support _ fun ps' h' => ?_
      simp only [Function.comp, (foldlM_inv _ _ post (hI ω) _ (hI₀ ω ps h) ps' h').2.2.2, Option.getD_some]
    · have hidx' : ∀ e ∈ ps'.index, e.2 < ps'.proto.nonces.length := by rw [hI'.1, hI'.2.1]; exact hidx
      by_cases es : s' = sd
      · subst es
        rw [hI'.2.2.1] at hp
        cases hp
        rw [← hr]
        exact heldX_join_self hidx' _ (by rw [hI'.1]; exact hR1 ω) (by rw [hI'.1]; exact hR2 ω) (hR3 ω) hI'.2.2.2 hn
      · exact heldX_join_other hidx' (by rw [hI'.1]; exact hR1 ω) _ es n
  -- The two sides.
  let G (ρ : Protocol.State M × List ℕ) (ps : PState F M) : PMF (List ℕ × PState F M) :=
    (post.foldlM (fillName A piece Fpr c keys (z.join rq sd ρ.2) { rs with proto := ρ.1 })
      (plantAt c (joinP rq sd ρ ps) (rq, sd) θ)).map (ρ.2, ·)
  have hL : (fill A piece Fpr c keys z rs).map
      (fun ps => ((R ((ps.waiting sd).getD d)).2, joinP rq sd (R ((ps.waiting sd).getD d)) ps)) =
      (pre.foldlM (fillName A piece Fpr c keys z rs) (fillBase z rs)).bind fun ps => κ.bind fun ω => G (R ω) ps := by
    unfold fill
    rw [e, foldlM_append', PMF.map_bind]
    refine bind_congr_support _ fun ps hps => ?_
    have h := hov ps hps
    rw [foldlM_cons', e1 ps h, PMF.bind_map, PMF.map_bind]
    have : ((waitLaw A piece Fpr c keys ps (rq, sd) θ).map R).bind (fun ρ => G ρ ps) = (κ.map R).bind fun ρ => G ρ ps := by
      rw [hκ pre ps h (hasRecord_first hN e hpre hP hold h)]
    rw [PMF.bind_map, PMF.bind_map] at this
    refine Eq.trans ?_ this
    congr 1
    funext ω
    exact e2 ω ps h
  rw [hL, PMF.bind_comm]
  congr 1
  funext ω
  unfold fill
  have en : (z.join rq sd (R ω).2).names = pre ++ (rq, sd) :: post := e
  rw [en, foldlM_append', fold_join_free pre (fun y hy ey => absurd ey (hpre y hy)) hidx (hR1 ω), PMF.bind_map,
    PMF.map_bind]
  refine bind_congr_support _ fun ps hps => ?_
  have hp : (joinP rq sd (R ω) ps).planted sd = none := hnone ps (hov ps hps)
  have eL' : seedLaw c { rs with proto := (R ω).1 } sd = PMF.pure θ := eL
  simp only [Function.comp]
  rw [foldlM_cons', fillName_eq, if_pos ⟨hP, hp⟩, eL', PMF.pure_bind, if_pos (by simp [RState.join]), PMF.pure_bind]
end Join
end Nunatak.Engine.SimHop
