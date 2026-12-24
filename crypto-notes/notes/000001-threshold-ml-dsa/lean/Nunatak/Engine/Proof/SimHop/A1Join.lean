import Nunatak.Engine.Proof.SimHop.A1Laws
/-! # A batch joins the compact numbering

New records at the ends of the ideal state's lists change no renaming (`rename_extend`). When a batch whose records the ideal
state holds joins signing, the renaming grows by the numbers of its fresh nonces and attempts, and the renamed state grows by
the records that `ideal` appends to the compact state (`join_rename`). -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Protocol

variable {F : Field₂} {M : EtaMac} {nn na : List ℕ} {st : Protocol.State M}

theorem rename_extend (hf : Fits nn na st) (bs : List Protocol.BatchRec) (N : List Protocol.NonceRec)
    (As : List (Protocol.AttemptRec M)) :
    Fits nn na ⟨bs, st.nonces ++ N, st.attempts ++ As, st.log⟩ ∧
      rename nn na ⟨bs, st.nonces ++ N, st.attempts ++ As, st.log⟩ = rename nn na st := by
  refine ⟨⟨hf.nonces_nodup, hf.attempts_nodup, fun j hj => ?_, fun k hk => ?_⟩, ?_⟩
  · obtain ⟨t, ht, h⟩ := hf.attempt j hj
    exact ⟨t, by simp only [Option.mem_def, List.getElem?_append_left (hf.attempts_lt j hj)]; exact ht, h⟩
  · obtain ⟨n, hn, h⟩ := hf.nonce k hk
    exact ⟨n, by simp only [Option.mem_def, List.getElem?_append_left (hf.nonces_lt k hk)]; exact hn, h⟩
  · simp only [rename, Protocol.State.mk.injEq, true_and, and_true]
    exact ⟨List.filterMap_congr fun k hk => by rw [List.getElem?_append_left (hf.nonces_lt k hk)],
      List.filterMap_congr fun j hj => by rw [List.getElem?_append_left (hf.attempts_lt j hj)]⟩

theorem length_rename_nonces (hf : Fits nn na st) : (rename nn na st).nonces.length = nn.length := by
  have h : ∀ i : ℕ, ((rename nn na st).nonces[i]?).isSome = (nn[i]?).isSome := fun i => by
    rw [rename_nonces hf]
    cases e : nn[i]? with
    | none => rfl
    | some k =>
      obtain ⟨n, hn, -⟩ := hf.nonce k (List.mem_of_getElem? e)
      simp [Option.mem_def.1 hn]
  refine le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
  · have := h nn.length; simp [l] at this
  · have := h (rename nn na st).nonces.length; simp [l] at this

theorem renameNonce_append {n : Protocol.NonceRec} (h : ∀ i j, n.live i = some j → j ∈ na) (as : List ℕ) :
    renameNonce (na ++ as) n = renameNonce na n := by
  simp only [renameNonce]
  congr 1
  funext i
  cases e : n.live i with
  | none => rfl
  | some j =>
    have hj := h i j e
    simp only [Option.bind_some, List.idxOf?, List.findIdx?_append]
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (List.findIdx?_isSome.trans
      (show na.any (· == j) = true by simpa using hj))
    rw [hm]; rfl

/-- **A batch joins the compact numbering.** -/
theorem join_rename (c : Corruption) (A : Mat) {lx : Index} (hf : Fits (lx.map (·.2)) na st) (plan : Plan)
    (f : Piece → Laws.Fields M) (b : Protocol.BatchRec) (tags : ℕ → Signer → AttemptTags M) {ns as : List ℕ}
    (nsl : ns.length = plan.fresh) (nsd : ns.Nodup) (nsn : ∀ k ∈ ns, k ∉ lx.map (·.2))
    (nsr : ∀ k m, ns[k]? = some m → st.nonces[m]? = some (nonceRec plan.roles f k))
    (asl : as.length = plan.attempts.length) (asd : as.Nodup) (asn : ∀ j ∈ as, j ∉ na)
    (asr : ∀ t j, as[t]? = some j → ∃ idx n, st.attempts[j]? = some (attemptRec c A b idx n f t (tags t)) ∧
      st.nonces[idx]?.map fixedOf = some (fixedOf n) ∧ (plan.placeOf t < plan.fresh → ns[plan.placeOf t]? = some idx) ∧
      (¬ plan.placeOf t < plan.fresh → ∃ x, plan.oldAt (plan.placeOf t) = some x ∧ look lx (x.1, x.2.val) = some idx)) :
    Fits (lx.map (·.2) ++ ns) (na ++ as) st ∧ rename (lx.map (·.2) ++ ns) (na ++ as) st =
      let p := rename (lx.map (·.2)) na st
      let nonces := p.nonces ++ (List.range plan.fresh).map (nonceRec plan.roles f)
      ⟨[], nonces, p.attempts ++ (List.range plan.attempts.length).map fun t =>
        attemptRec c A b (placeNo (places lx) p.nonces.length plan (plan.placeOf t))
          (nonces.getD (placeNo (places lx) p.nonces.length plan (plan.placeOf t)) (noNonce plan.roles)) f t (tags t), p.log⟩ := by
  set nn := lx.map (·.2) with hnn
  have hin : ∀ t idx, (plan.placeOf t < plan.fresh → ns[plan.placeOf t]? = some idx) →
      (¬ plan.placeOf t < plan.fresh → ∃ x, plan.oldAt (plan.placeOf t) = some x ∧ look lx (x.1, x.2.val) = some idx) →
      idx ∈ nn ++ ns ∧ (nn ++ ns).idxOf idx = placeNo (places lx) nn.length plan (plan.placeOf t) := by
    intro t idx h1 h2
    by_cases hp : plan.placeOf t < plan.fresh
    · have e := h1 hp
      have hm := List.mem_of_getElem? e
      refine ⟨List.mem_append_right _ hm, ?_⟩
      rw [placeNo, if_pos hp, List.idxOf_append_of_notMem (nsn _ hm), (idxOf_eq_iff_of_nodup nsd e hm).2 rfl]
    · obtain ⟨x, hx, hl⟩ := h2 hp
      have hm : idx ∈ nn := List.mem_map.2 ⟨_, look_mem hl, rfl⟩
      refine ⟨List.mem_append_left _ hm, ?_⟩
      rw [placeNo, if_neg hp, hx, Option.bind_some, look_places hf.nonces_nodup, hl, List.idxOf_append_of_mem hm]
      rfl
  have hF : Fits (nn ++ ns) (na ++ as) st := by
    refine ⟨List.nodup_append.2 ⟨hf.nonces_nodup, nsd, fun a ha b hb e => nsn b hb (e ▸ ha)⟩,
      List.nodup_append.2 ⟨hf.attempts_nodup, asd, fun a ha b hb e => asn b hb (e ▸ ha)⟩, fun j hj => ?_, fun k hk => ?_⟩
    · rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨t, ht, h⟩ := hf.attempt j hj
        exact ⟨t, ht, List.mem_append_left _ h⟩
      · obtain ⟨t, e⟩ := List.getElem?_of_mem hj
        obtain ⟨idx, n, h1, -, h3, h4⟩ := asr t j e
        exact ⟨_, h1, (hin t idx h3 h4).1⟩
    · rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨n, hn, h⟩ := hf.nonce k hk
        exact ⟨n, hn, fun i j e => List.mem_append_left _ (h i j e)⟩
      · obtain ⟨i, e⟩ := List.getElem?_of_mem hk
        exact ⟨_, nsr i k e, fun _ _ h => nomatch h⟩
  refine ⟨hF, ?_⟩
  have hN : (rename (nn ++ ns) (na ++ as) st).nonces =
      (rename nn na st).nonces ++ (List.range plan.fresh).map (nonceRec plan.roles f) := by
    simp only [rename, List.filterMap_append]
    congr 1
    · refine List.filterMap_congr fun k hk => ?_
      obtain ⟨n, hn, h⟩ := hf.nonce k hk
      rw [Option.mem_def.1 hn, Option.map_some, Option.map_some, renameNonce_append h]
    · apply List.ext_getElem?
      intro k
      rw [getElem?_filterMap_of_isSome fun m hm => by
        obtain ⟨i, e⟩ := List.getElem?_of_mem hm
        simp [nsr i m e]]
      by_cases hk : k < plan.fresh
      · have e : ns[k]? = some ns[k] := List.getElem?_eq_getElem (nsl ▸ hk)
        simp [e, nsr k _ e, hk, renameNonce_nonceRec]
      · simp [List.getElem?_eq_none_iff.2 (show ns.length ≤ k by omega), hk]
  have hA : (rename (nn ++ ns) (na ++ as) st).attempts = (rename nn na st).attempts ++
      (List.range plan.attempts.length).map fun t =>
        attemptRec c A b (placeNo (places lx) (rename nn na st).nonces.length plan (plan.placeOf t))
          (((rename nn na st).nonces ++ (List.range plan.fresh).map (nonceRec plan.roles f)).getD
            (placeNo (places lx) (rename nn na st).nonces.length plan (plan.placeOf t)) (noNonce plan.roles)) f t (tags t) := by
    rw [← hN, length_rename_nonces hf]
    conv_lhs => simp only [rename, List.filterMap_append]
    congr 1
    · refine List.filterMap_congr fun j hj => ?_
      obtain ⟨t, ht, h⟩ := hf.attempt j hj
      rw [Option.mem_def.1 ht, Option.map_some, Option.map_some, renameAttempt, renameAttempt, List.idxOf_append_of_mem h]
    · apply List.ext_getElem?
      intro t
      rw [getElem?_filterMap_of_isSome fun m hm => by
        obtain ⟨i, e⟩ := List.getElem?_of_mem hm
        obtain ⟨idx, n, h1, -⟩ := asr i m e
        simp [h1]]
      by_cases ht : t < plan.attempts.length
      · have e : as[t]? = some as[t] := List.getElem?_eq_getElem (asl ▸ ht)
        obtain ⟨idx, n, h1, h2, h3, h4⟩ := asr t _ e
        obtain ⟨hm, hi⟩ := hin t idx h3 h4
        obtain ⟨n₀, hn₀, hfx⟩ := Option.map_eq_some_iff.1 h2
        have hg : (rename (nn ++ ns) (na ++ as) st).nonces[placeNo (places lx) nn.length plan (plan.placeOf t)]? =
            some (renameNonce (na ++ as) n₀) := by
          rw [rename_nonces hF, ← hi, getElem?_idxOf hm, Option.bind_some, hn₀]; rfl
        rw [e, Option.bind_some, h1, Option.map_some, rename_attemptRec, hi, List.getElem?_map,
          List.getElem?_range ht, Option.map_some, List.getD_eq_getElem?_getD, hg, Option.getD_some]
        exact congrArg some (attemptRec_congr c A b _ (hfx.symm.trans (fixedOf_renameNonce _ _).symm) f t _)
      · simp [List.getElem?_eq_none_iff.2 (show as.length ≤ t by omega), ht]
  show (⟨[], (rename (nn ++ ns) (na ++ as) st).nonces, (rename (nn ++ ns) (na ++ as) st).attempts, st.log⟩ :
    Protocol.State M) = _
  rw [hN, hA]
  rfl
end Nunatak.Engine.SimHop
