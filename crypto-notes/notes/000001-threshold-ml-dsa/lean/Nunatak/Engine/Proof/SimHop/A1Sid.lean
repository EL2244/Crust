import Nunatak.Engine.Proof.SimHop.A1Rel
/-! # The tie through the naming of a request

When the oracle names a request, the simulator and the compact simulator plant its batch at the same calls. On a live state the
name is new, so no earlier plan reads it, and the ideal state holds the records of the old nonces that planting reads
(`TieG.oldRecords`). By `PlantLaw` both plant with one law, and the new states are tied (`TieG.plant`, `tie_sid`). -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Links

variable {F : Field₂} {M : EtaMac}

theorem named_names_eq (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).names = z.names ++ [(rq, sd)] := by
  unfold RState.named; split_ifs <;> simp [RState.reads]
theorem named_settled (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).settled = z.settled := by
  unfold RState.named; split_ifs <;> simp [RState.reads]
theorem named_index (z : RState F M) (rq : Request) (sd : Sid) : (z.named rq sd).index = z.index := by
  unfold RState.named; split_ifs <;> simp [RState.reads]
theorem named_read_mono (z : RState F M) (rq : Request) (sd : Sid) : ∀ x ∈ z.read, x ∈ (z.named rq sd).read := by
  unfold RState.named; split_ifs <;> simp [RState.reads]
  exact fun x hx => Or.inl hx
/-- A name that the oracle gives on a live state has no other request, and if a plan read it, a request had it before. -/
theorem named_live {z : RState F M} {rq : Request} {sd : Sid} (h : (z.named rq sd).Live) :
    (∀ x ∈ z.names, x.2 = sd → x.1 = rq) ∧ (sd ∈ (z.named rq sd).read → ∃ x ∈ z.names, x.2 = sd) := by
  have key : ∀ y : RState F M, (y.slip .clash (y.clash rq sd)).Live →
      (∀ x ∈ y.names, x.2 = sd → x.1 = rq) ∧ (sd ∈ y.read → ∃ x ∈ y.names, x.2 = sd) := fun y hy => by
    have := (RState.live_of_slip hy).1
    simp only [RState.clash, not_or, not_exists, not_and, not_not, not_forall] at this
    exact ⟨fun x hx e => this.1 x hx e, fun hr => by obtain ⟨x, hx, e⟩ := this.2 hr; exact ⟨x, hx, e⟩⟩
  unfold RState.named at h ⊢
  split_ifs at h ⊢
  · simpa [RState.reads] using key (z.reads rq.plan) h
  · simpa using key z h

theorem toCap_val (n : Fin cap) : toCap n.val = n := Fin.ext (Nat.mod_eq_of_lt n.2)
theorem oldAt_mem {p : Plan} {j : ℕ} {x : Sid × Fin cap} (h : p.oldAt j = some x) : ¬ j < p.fresh ∧ x ∈ p.old := by
  unfold Plan.oldAt at h
  split_ifs at h with hj
  exact ⟨hj, List.mem_of_getElem? h⟩
theorem oldAt_fresh {p : Plan} {j : ℕ} (h : j < p.fresh) : p.oldAt j = none := if_pos h

theorem hasRecord_update {planted : Sid → Option Request} {rq : Request} {sd : Sid} (h : ∀ o ∈ rq.plan.old, o.1 ≠ sd)
    (v : Option Request) (j : ℕ) : HasRecord (update planted sd v) rq j ↔ HasRecord planted rq j := by
  refine or_congr_right (exists_congr fun x => and_congr_right fun hx => ?_)
  rw [update_of_ne (h x (oldAt_mem hx).2)]

theorem nonceNo_update {n0 : Sid → ℕ} {p : Plan} {sd sd' : Sid} (h : ∀ o ∈ p.old, o.1 ≠ sd) (h' : sd' ≠ sd) (v j : ℕ) :
    nonceNo (update n0 sd v) p sd' j = nonceNo n0 p sd' j := by
  unfold nonceNo
  cases hx : p.oldAt j with
  | none => simp only [update_of_ne h']
  | some x => simp only [update_of_ne (h x (oldAt_mem hx).2)]

theorem recorded_get (planted : Sid → Option Request) (rq : Request) {t n : ℕ} (ht : t < n)
    (hr : HasRecord planted rq (rq.plan.placeOf t)) : (recorded planted rq n)[(recorded planted rq t).length]? = some t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt ht
  have : recorded planted rq (t + m + 1) = recorded planted rq t ++ t :: ((List.range m).map (t + 1 + ·)).filter
      fun t => HasRecord planted rq (rq.plan.placeOf t) := by
    rw [recorded, show t + m + 1 = (t + 1) + m by omega, List.range_add, List.range_succ, List.filter_append,
      List.filter_append, List.filter_cons_of_pos (by simpa using hr)]
    simp [recorded]
  rw [this]; simp

theorem plantOf_append (zs : SimState F M) (x : Sid × ℕ × List ℕ × List ℕ) (sd : Sid) (zs' : SimState F M)
    (h : zs'.planted = zs.planted ++ [x]) :
    zs'.plantOf sd = (zs.plantOf sd).or (if x.1 = sd then some x.2 else none) := by
  simp only [SimState.plantOf, h, List.find?_append]
  cases zs.planted.find? (·.1 = sd) with
  | some y => rfl
  | none => by_cases e : x.1 = sd <;> simp [e]

section Tie
variable {c : Corruption} {A : Mat} {piece : Party → ModPair} {Fpr : PairKey → Sid → Seed F M} {keys : Party → PairKey}
  {G : Ghost} {names : List (Request × Sid)} {read settled : List Sid} {zx lx : Index}
  {zs : SimState F M} {st : Protocol.State M} {ps : PState F M} {T : Table F M}

theorem TieG.plantNo_old (h : TieG c A piece Fpr keys G names read settled zx lx zs st ps T) {p : Plan} {j : ℕ}
    {x : Sid × Fin cap} (hx : p.oldAt j = some x) {rq' : Request} (hp : ps.planted x.1 = some rq') :
    plantNo zs p j = if x.2.val < rq'.plan.fresh then some (G.n0 x.1 + x.2.val) else none := by
  obtain ⟨nb, e⟩ := (h.planted _ _ hp).plantOf
  rw [plantNo, if_neg (oldAt_mem hx).1, hx, Option.bind_some, e, Option.bind_some]
  split_ifs with hl <;> simp [hl]

/-- The ideal state holds the records of the old nonces that planting reads. -/
theorem TieG.oldRecords (h : TieG c A piece Fpr keys G names read settled zx lx zs st ps T) (rq : Request) :
    OldRecords c ps.planted rq (knownOf Fpr keys rq) (ps.heldX (hiddenPiece c rq.plan.roles)) zs st := by
  intro j x hx
  refine ⟨fun hr => ?_, fun hr idx hi => ?_⟩
  · rcases hr with hr | ⟨x', hx', rq', hp, hl, hro⟩
    · exact absurd hr (oldAt_mem hx).1
    rw [hx] at hx'; cases hx'
    have P := h.planted _ _ hp
    obtain ⟨-, n, a2, a3, a4⟩ := P.nonce _ hl
    refine ⟨_, n, by rw [h.plantNo_old hx hp, if_pos hl], a2, a3.trans hro, fun L => ?_⟩
    split_ifs with hL
    · subst hL
      unfold PState.heldX
      rw [pindexOf_eq, h.pindex, h.index, look_places h.fits.nonces_nodup]
      by_cases hs : x.1 ∈ settled
      · have hl' := (P.joined hs).2 _ hl
        have hm : G.n0 x.1 + x.2.val ∈ lx.map (·.2) := List.mem_map.2 ⟨_, look_mem hl', rfl⟩
        have e : ps.proto.nonces = (rename (lx.map (·.2)) zs.attempts st).nonces := by rw [← h.proto]; rfl
        rw [hl', Option.map_some]
        dsimp only
        rw [List.getD_eq_getElem?_getD, e, rename_nonces h.fits, getElem?_idxOf hm, Option.bind_some, a2]
        rfl
      · cases hl' : look lx (x.1, x.2.val) with
        | some m => exact absurd (h.entry _ (look_mem hl')).1 hs
        | none =>
          obtain ⟨ω, b1, W⟩ := P.waiting hs
          have := W.nonce _ hl
          rw [a2] at this; cases this
          simp [b1, nonceRec, fieldsAt, hro, toCap_val]
    · rw [a4 L (by rw [hro]; exact hL), toCap_val]
      simp only [knownOf, hro]
  · cases hp : ps.planted x.1 with
    | none =>
      rw [plantNo, if_neg (oldAt_mem hx).1, hx, Option.bind_some, (h.unplanted _ hp).1] at hi
      cases hi
    | some rq' =>
      rw [h.plantNo_old hx hp] at hi
      split_ifs at hi with hl
      cases hi
      obtain ⟨-, n, a2, a3, -⟩ := (h.planted _ _ hp).nonce _ hl
      exact ⟨n, a2, fun e => hr (Or.inr ⟨x, hx, rq', hp, hl, a3.symm.trans e⟩)⟩

/-- A name given again, or one that the simulator does not plant, keeps the tie. -/
theorem TieG.name (h : TieG c A piece Fpr keys G names read settled zx lx zs st ps T) {rq : Request} {sd : Sid}
    (hp : Plants c rq → (rq, sd) ∈ names) : TieG c A piece Fpr keys G (names ++ [(rq, sd)]) read settled zx lx zs st ps T := by
  have m : ∀ x ∈ names.map (·.2), x ∈ (names ++ [(rq, sd)]).map (·.2) := fun x hx => by
    rw [List.map_append]; exact List.mem_append_left _ hx
  refine ⟨h.table, h.seeds, h.readSeeds, h.hiddenKeys, h.counts, h.fits, h.proto, h.pindex, h.index,
    fun s hs => m _ (h.named s hs), fun e he => ?_, h.owner, fun s hs => (h.held s hs).imp_left (m s), fun x hx hP => ?_,
    fun s r hs => ?_, h.unplanted⟩
  · obtain ⟨a1, a2, r, n, a3, a4⟩ := h.entry e he
    exact ⟨a1, a2, r, n, List.mem_append_left _ a3, a4⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.plants x hx hP
    · rw [List.mem_singleton] at hx; subst hx
      exact h.plants _ (hp hP) hP
  · have P := h.planted s r hs
    exact ⟨List.mem_append_left _ P.mem, P.plants, P.seed, P.plantOf, P.nonce, P.joined, P.waiting⟩

/-- **Planting keeps the tie**, at a name that no request had and no plan read. -/
theorem TieG.plant (h : TieG c A piece Fpr keys G names read settled zx lx zs st ps T) {rq : Request} {sd : Sid}
    (hP : Plants c rq) (hnew : sd ∉ names.map (·.2)) (hold : ∀ o ∈ rq.plan.old, o.1 ≠ sd)
    (hpre : ∀ x ∈ names, x.1.plan.Ok → ∀ o ∈ x.1.plan.old, o.1 ≠ sd) (θ : Seed F M) (ω : Laws.Fields M) :
    TieG c A piece Fpr keys
      ⟨fun m => if m < st.nonces.length then G.oN m else sd, fun j => if j < st.attempts.length then G.oA j else sd,
        update G.n0 sd st.nonces.length, update G.as sd (plantAttempts ps.planted rq st.attempts.length)⟩
      (names ++ [(rq, sd)]) read settled zx lx (plantedSim c ps.planted rq sd zs θ)
      (plantedIdeal c A piece ps.planted rq zs st (fieldsAt c rq.plan.roles (fun K => knownOf Fpr keys rq K sd) ω))
      { ps with
        seeds := update ps.seeds (c.party, sd) (some θ)
        planted := update ps.planted sd (some rq)
        waiting := update ps.waiting sd (some ω) } T := by
  have hun : ps.planted sd = none := by
    cases e : ps.planted sd with
    | none => rfl
    | some r => exact absurd (List.mem_map.2 ⟨_, (h.planted _ _ e).mem, rfl⟩) hnew
  have hns : sd ∉ settled := fun hs => hnew (h.named sd hs)
  have m : ∀ x ∈ names.map (·.2), x ∈ (names ++ [(rq, sd)]).map (·.2) := fun x hx => by
    rw [List.map_append]; exact List.mem_append_left _ hx
  have lt : ∀ {α : Type} {l : List α} {k : ℕ} {v : α}, l[k]? = some v → k < l.length := fun e => (List.getElem?_eq_some_iff.1 e).1
  have ext := rename_extend h.fits (st.batches ++ [batchRec c piece rq.plan.roles
    (fieldsAt c rq.plan.roles (fun K => knownOf Fpr keys rq K sd) ω) 0])
  set f := fieldsAt c rq.plan.roles (fun K => knownOf Fpr keys rq K sd) ω with hf
  have hN : ∀ {k n}, st.nonces[k]? = some n → (plantedIdeal c A piece ps.planted rq zs st f).nonces[k]? = some n :=
    fun e => (List.getElem?_append_left (lt e)).trans e
  have hA : ∀ {k n}, st.attempts[k]? = some n → (plantedIdeal c A piece ps.planted rq zs st f).attempts[k]? = some n :=
    fun e => (List.getElem?_append_left (lt e)).trans e
  have hfresh : ∀ k < rq.plan.fresh, (plantedIdeal c A piece ps.planted rq zs st f).nonces[st.nonces.length + k]? =
      some (nonceRec rq.plan.roles f k) := fun k hk => by
    simp [plantedIdeal, List.getElem?_append_right, hk]
  refine ⟨h.table, by rw [h.seeds]; rfl, h.readSeeds, h.hiddenKeys, ?_, (ext _ _).1, h.proto.trans (ext _ _).2.symm,
    h.pindex, h.index, fun s hs => m _ (h.named s hs), fun e he => ?_, fun j hj => ?_, fun s hs => ?_, fun x hx hx' => ?_,
    fun s r hs => ?_, fun s hs => ?_⟩
  · simp [plantedSim, plantedIdeal, h.counts]
  · obtain ⟨a1, a2, r, n, a3, a4, a5⟩ := h.entry e he
    exact ⟨a1, (if_pos (lt a4)).trans a2, r, n, List.mem_append_left _ a3, hN a4, a5⟩
  · show (if j < st.attempts.length then G.oA j else sd) ∈ settled
    rw [if_pos (h.fits.attempts_lt j hj)]; exact h.owner j hj
  · by_cases e : s = sd
    · subst e; exact Or.inl (by simp)
    · have : (c.party, s) ≠ (c.party, sd) := fun x => e (Prod.mk.inj x).2
      simp only [plantedSim, update_of_ne this] at hs
      exact (h.held s hs).imp_left (m s)
  · rcases List.mem_append.1 hx with hx | hx
    · have : x.2 ≠ sd := fun e => hnew (List.mem_map.2 ⟨x, hx, e⟩)
      simp only [update_of_ne this]; exact h.plants x hx hx'
    · rw [List.mem_singleton] at hx; subst hx; simp
  · by_cases e : s = sd
    · subst e
      simp only [update_self, Option.some.injEq] at hs
      subst hs
      refine ⟨by simp, hP, by simp [plantedSim], ⟨zs.counts.1, ?_⟩, fun k hk => ⟨?_, nonceRec rq.plan.roles f k, ?_, rfl, fun L hL => ?_⟩,
        fun hs => absurd hs hns, fun _ => ⟨ω, by simp, fun k hk => ?_, ?_, ?_, ?_⟩⟩
      · rw [plantOf_append zs _ s _ rfl, (h.unplanted s hun).1]
        simp [h.counts]
      · simp
      · simp only [update_self]; exact hfresh k hk
      · simp only [nonceRec, hf, fieldsAt, if_neg hL]; rfl
      · simp only [update_self]; exact hfresh k hk
      · simp [plantAttempts]
      · intro t ht t' ht' r1 r2 e
        dsimp only at r1 r2
        rw [hasRecord_update hold] at r1 r2
        simp only [update_self, plantAttempts, List.getElem?_map, List.getElem?_range ht, List.getElem?_range ht',
          Option.map_some, if_pos r1, if_pos r2, Option.some.injEq, add_right_inj] at e
        have e1 := recorded_get ps.planted rq ht r1
        rw [e, recorded_get ps.planted rq ht' r2] at e1
        exact (Option.some.inj e1).symm
      · intro t ht r1
        dsimp only at r1
        rw [hasRecord_update hold] at r1
        obtain ⟨n, hno, hn⟩ : ∃ n, plantNo zs rq.plan (rq.plan.placeOf t) =
            some (nonceNo (update G.n0 s st.nonces.length) rq.plan s (rq.plan.placeOf t)) ∧
            (plantedIdeal c A piece ps.planted rq zs st f).nonces[nonceNo (update G.n0 s st.nonces.length) rq.plan s
              (rq.plan.placeOf t)]? = some n := by
          rcases r1 with hj | ⟨x, hx, rq', hp, hl, -⟩
          · refine ⟨nonceRec rq.plan.roles f (rq.plan.placeOf t), ?_, ?_⟩
            · simp [plantNo, nonceNo, oldAt_fresh hj, hj, h.counts]
            · simp only [nonceNo, oldAt_fresh hj, update_self]; exact hfresh _ hj
          · obtain ⟨-, n, a2, -⟩ := (h.planted _ _ hp).nonce _ hl
            have hne := hold x (oldAt_mem hx).2
            refine ⟨n, ?_, ?_⟩
            · rw [h.plantNo_old hx hp, if_pos hl]; simp only [nonceNo, hx, update_of_ne hne]
            · simp only [nonceNo, hx, update_of_ne hne]; exact hN a2
        refine ⟨st.attempts.length + (recorded ps.planted rq t).length, n, ?_, if_neg (by omega), by rw [hn]; rfl, ?_⟩
        · simp [plantAttempts, ht, r1]
        · have hn' := hn
          simp only [plantedIdeal] at hn' ⊢
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map,
            recorded_get ps.planted rq ht r1, Option.map_some, hno, Option.getD_some, List.getD_eq_getElem?_getD, hn',
            Option.getD_some]
    · simp only [update_of_ne e] at hs
      have P := h.planted s r hs
      have hro : ∀ o ∈ r.plan.old, o.1 ≠ sd := hpre _ P.mem P.plants.2.2
      have hne : (c.party, s) ≠ (c.party, sd) := fun x => e (Prod.mk.inj x).2
      refine ⟨List.mem_append_left _ P.mem, P.plants, by simp only [plantedSim, update_of_ne hne]; exact P.seed, ?_,
        fun k hk => ?_, fun hs => ?_, fun hs => ?_⟩
      · obtain ⟨nb, e1⟩ := P.plantOf
        exact ⟨nb, by rw [plantOf_append zs _ s _ rfl, e1]; simp only [update_of_ne e]; rfl⟩
      · obtain ⟨a1, n, a2, a3⟩ := P.nonce k hk
        simp only [update_of_ne e]
        exact ⟨(if_pos (lt a2)).trans a1, n, hN a2, a3⟩
      · simp only [update_of_ne e]; exact P.joined hs
      · obtain ⟨ω', a1, W⟩ := P.waiting hs
        refine ⟨ω', by simp only [update_of_ne e]; exact a1, fun k hk => ?_, ?_, fun t ht t' ht' r1 r2 => ?_,
          fun t ht r1 => ?_⟩
        · simp only [update_of_ne e]; exact hN (W.nonce k hk)
        · simp only [update_of_ne e]; exact W.len
        · dsimp only at r1 r2
          rw [hasRecord_update hro] at r1 r2
          simp only [update_of_ne e]; exact W.inj t ht t' ht' r1 r2
        · dsimp only at r1
          rw [hasRecord_update hro] at r1
          obtain ⟨j, n, b1, b2, b3, b4⟩ := W.attempt t ht r1
          obtain ⟨n₀, b5, b6⟩ := Option.map_eq_some_iff.1 b3
          simp only [update_of_ne e, nonceNo_update hro e]
          exact ⟨j, n, b1, (if_pos (lt b4)).trans b2, by rw [hN b5, Option.map_some, b6], hA b4⟩
  · have e : s ≠ sd := fun e => by subst e; simp at hs
    simp only [update_of_ne e] at hs ⊢
    refine ⟨?_, (h.unplanted s hs).2⟩
    rw [plantOf_append zs _ s _ rfl, (h.unplanted s hs).1]
    simp [e.symm]
end Tie

section Steps
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem lawWith_plantP {Q τ : Type} {R : Q → Type} (g : (y : Q) → τ → PMF (R y × τ)) (t : τ) (c : Corruption) (A : Mat)
    (piece : Party → ModPair) (rq : Request) (sd : Sid) (known : Piece → Sid → Seed F M) (hidden : Sid → Seed F M)
    (planted : Sid → Option Request) (oldX : Sid → Fin cap → NoncePiece) :
    lawWith g (plantP c A piece rq sd known hidden planted oldX) t =
      (plantLaw c A piece rq sd known hidden planted oldX).map (·, t) := by
  simp only [plantP, plantLaw, lawWith_sample_seq, lawWith_pure, PMF.map_bind, PMF.map_comp]
  rfl

variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) {Fpr : PairKey → Sid → Seed F M} {c : Corruption} {a : Rho × Mat}
  {s : Pair} {named : Party → ModPair} {keys : Party → PairKey}

/-- **The tie through the naming of a request.** -/
theorem tie_sid (hL : PlantLaw) {z : RState F M} {lx zs st ps T}
    (e : TieA c a.2 (truePiece c s named) Fpr keys z lx zs st ps T) (hz : z.Names) (rq : Request) :
    Match (fun r r' => r.1.1 = r'.1.1 ∧ ((z.named rq r'.1.1).Live →
        TieA c a.2 (truePiece c s named) Fpr keys (z.named rq r'.1.1) lx r.1.2 r.2 r'.1.2 r'.2))
      (lawWith (idealParties H E c a s named) ((Hook.planted (EW H E) c a Fpr keys named).ora (.inr (.sid rq)) zs) st)
      (lawWith (oracles H E) ((hookCompact H E Fpr c a s named keys).ora (.inr (.sid rq)) ps) T) := by
  obtain ⟨G, h₀⟩ := e
  obtain rfl := h₀.table
  refine match_seq (match_table H E zs.ro (.sid rq) st) fun r _ r' _ e => ?_
  subst e
  obtain ⟨sd, T'⟩ := r'
  have h := h₀.retable T'
  dsimp only
  rw [h₀.seeds]
  by_cases hc : c.active = true ∧ (signerOf c rq.plan.roles).isSome ∧ rq.plan.Ok ∧ zs.seeds (c.party, sd) = none
  swap
  · rw [if_neg hc, if_neg hc]
    refine match_ret ⟨rfl, fun hl => ⟨G, ?_⟩⟩
    obtain ⟨l1, l2⟩ := named_live hl
    rw [named_names_eq, named_settled, named_index]
    refine (h.read_mono (named_read_mono z rq sd)).name fun hP => ?_
    have hs : (zs.seeds (c.party, sd)).isSome := by
      rw [← Option.ne_none_iff_isSome]; exact fun e => hc ⟨hP.1, hP.2.1, hP.2.2, e⟩
    obtain ⟨x, hx, e⟩ : ∃ x ∈ z.names, x.2 = sd := by
      rcases h₀.held sd hs with a1 | a1
      · exact List.mem_map.1 a1
      · exact l2 (named_read_mono z rq sd _ a1)
    rw [← l1 x hx e, ← e]; exact hx
  rw [if_pos hc, if_pos hc]
  by_cases hl : (z.named rq sd).Live
  swap
  · exact match_seq (Match.of_forall (Rel := fun _ _ => True) fun _ _ _ _ => trivial) fun _ _ _ _ _ =>
      match_ret ⟨rfl, fun l => absurd l hl⟩
  obtain ⟨l1, l2⟩ := named_live hl
  have hP : Plants c rq := ⟨hc.1, hc.2.1, hc.2.2.1⟩
  have hnew : sd ∉ z.names.map (·.2) := fun hm => by
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    have := (h₀.planted _ _ (h₀.plants x hx (l1 x hx e ▸ hP))).seed
    rw [e, hc.2.2.2] at this; cases this
  have hrd : sd ∉ (z.named rq sd).read := fun hr => by
    obtain ⟨x, hx, e⟩ := l2 hr
    exact hnew (List.mem_map.2 ⟨x, hx, e⟩)
  have hold : ∀ o ∈ rq.plan.old, o.1 ≠ sd := fun o ho e => hrd (e ▸ named_read z rq sd hP.2.2 o ho)
  have hpre : ∀ x ∈ z.names, x.1.plan.Ok → ∀ o ∈ x.1.plan.old, o.1 ≠ sd := fun x hx ok o ho e =>
    hrd (e ▸ named_read_mono z rq sd _ (hz.old x hx ok o ho).1)
  have law := hL H E F M c a s named rq sd (knownOf Fpr keys rq) (fun s' => (zs.seeds (c.party, s')).getD (Classical.arbitrary _))
    ps.planted (ps.heldX (hiddenPiece c rq.plan.roles)) { zs with ro := T' } st hP hold h.counts (h.oldRecords rq)
  rw [lawWith_seq, lawWith_seq, lawWith_plantP, PMF.bind_map]
  erw [law]
  rw [PMF.bind_map]
  refine Match.draw _ fun x _ => Match.pure ⟨rfl, fun _ => ?_⟩
  have := (h.read_mono (named_read_mono z rq sd)).plant hP hnew hold hpre x.1 x.2
  rw [h₀.seeds, ← named_names_eq, ← named_settled z rq sd, ← named_index z rq sd] at this
  exact ⟨_, this⟩
end Steps
end Nunatak.Engine.SimHop
