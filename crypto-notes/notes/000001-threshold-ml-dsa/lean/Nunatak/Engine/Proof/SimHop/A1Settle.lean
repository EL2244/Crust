import Nunatak.Engine.Proof.SimHop.A1Sid
/-! # The tie through the joining of a batch

When a planted batch joins signing, the simulator gives the engine the numbers that it noted, and the compact simulator appends
the records from the waiting values, which the ideal state holds. When another batch joins, the simulator's late asks append,
by `LateLaw`, the records from uniform hidden values, as the compact simulator does. Either way the new states are tied
(`TieG.join`, `tie_settle`). -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Links

variable {F : Field₂} {M : EtaMac}

section Tie
variable {c : Corruption} {A : Mat} {piece : Party → ModPair} {Fpr : PairKey → Sid → Seed F M} {keys : Party → PairKey}
  {G : Ghost} {names : List (Request × Sid)} {read settled : List Sid} {zx lx : Index}
  {zs : SimState F M} {st : Protocol.State M} {ps : PState F M} {T : Table F M}

/-- New records at the ends of the ideal state's lists keep the tie, with the batch `sd` as their owner. -/
theorem TieG.extend (h : TieG c A piece Fpr keys G names read settled zx lx zs st ps T) (sd : Sid)
    (bs : List Protocol.BatchRec) (N : List Protocol.NonceRec) (As : List (Protocol.AttemptRec M)) {cn : ℕ × ℕ × ℕ}
    (hc : cn = (bs.length, (st.nonces ++ N).length, (st.attempts ++ As).length)) :
    TieG c A piece Fpr keys
      ⟨fun m => if m < st.nonces.length then G.oN m else sd, fun j => if j < st.attempts.length then G.oA j else sd, G.n0, G.as⟩
      names read settled zx lx { zs with counts := cn } ⟨bs, st.nonces ++ N, st.attempts ++ As, st.log⟩ ps T := by
  have lt : ∀ {α : Type} {l : List α} {k : ℕ} {v : α}, l[k]? = some v → k < l.length := fun e => (List.getElem?_eq_some_iff.1 e).1
  have hN : ∀ {k n}, st.nonces[k]? = some n → (st.nonces ++ N)[k]? = some n := fun e => (List.getElem?_append_left (lt e)).trans e
  have hA : ∀ {k n}, st.attempts[k]? = some n → (st.attempts ++ As)[k]? = some n :=
    fun e => (List.getElem?_append_left (lt e)).trans e
  have ext := rename_extend h.fits bs N As
  refine ⟨h.table, h.seeds, h.readSeeds, h.hiddenKeys, hc, ext.1, h.proto.trans ext.2.symm, h.pindex, h.index, h.named,
    fun e he => ?_, fun j hj => ?_, h.held, h.plants, fun s r hs => ?_, h.unplanted⟩
  · obtain ⟨a1, a2, r, n, a3, a4, a5⟩ := h.entry e he
    exact ⟨a1, (if_pos (lt a4)).trans a2, r, n, a3, hN a4, a5⟩
  · show (if j < st.attempts.length then G.oA j else sd) ∈ settled
    rw [if_pos (h.fits.attempts_lt j hj)]; exact h.owner j hj
  · have P := h.planted s r hs
    refine ⟨P.mem, P.plants, P.seed, P.plantOf, fun k hk => ?_, P.joined, fun hs => ?_⟩
    · obtain ⟨a1, n, a2, a3⟩ := P.nonce k hk
      exact ⟨(if_pos (lt a2)).trans a1, n, hN a2, a3⟩
    · obtain ⟨ω, a1, W⟩ := P.waiting hs
      refine ⟨ω, a1, fun k hk => hN (W.nonce k hk), W.len, W.inj, fun t ht r1 => ?_⟩
      obtain ⟨j, n, b1, b2, b3, b4⟩ := W.attempt t ht r1
      obtain ⟨n₀, b5, b6⟩ := Option.map_eq_some_iff.1 b3
      exact ⟨j, n, b1, (if_pos (lt b4)).trans b2, by rw [hN b5, Option.map_some, b6], hA b4⟩

/-- **A batch whose records the ideal state holds joins signing.** -/
theorem TieG.join (h : TieG c A piece Fpr keys G names read settled zx lx zs st ps T) {rq : Request} {sd : Sid}
    (hn : (rq, sd) ∈ names) (hnew : sd ∉ settled) (f : Piece → Laws.Fields M) (b : Protocol.BatchRec)
    (tags : ℕ → Signer → AttemptTags M) {ns as : List ℕ} (nsl : ns.length = rq.plan.fresh) (nsd : ns.Nodup)
    (nso : ∀ k ∈ ns, G.oN k = sd) (nsr : ∀ k m, ns[k]? = some m → st.nonces[m]? = some (nonceRec rq.plan.roles f k))
    (asl : as.length = rq.plan.attempts.length) (asd : as.Nodup) (aso : ∀ j ∈ as, G.oA j = sd)
    (asr : ∀ t j, as[t]? = some j → ∃ idx n, st.attempts[j]? = some (attemptRec c A b idx n f t (tags t)) ∧
      st.nonces[idx]?.map fixedOf = some (fixedOf n) ∧
      (rq.plan.placeOf t < rq.plan.fresh → ns[rq.plan.placeOf t]? = some idx) ∧
      (¬ rq.plan.placeOf t < rq.plan.fresh → ∃ x, rq.plan.oldAt (rq.plan.placeOf t) = some x ∧ look lx (x.1, x.2.val) = some idx))
    (hp : ∀ r, ps.planted sd = some r → ∀ k < r.plan.fresh, k < rq.plan.fresh ∧ ns[k]? = some (G.n0 sd + k))
    (bs : List Protocol.BatchRec) :
    TieG c A piece Fpr keys G names read (settled ++ [sd])
      (zx ++ entries sd rq.plan.fresh ((List.range rq.plan.fresh).map (ps.proto.nonces.length + ·)))
      (lx ++ entries sd rq.plan.fresh ns) { zs with attempts := zs.attempts ++ as } st
      { ps with
        proto :=
          let nonces := ps.proto.nonces ++ (List.range rq.plan.fresh).map (nonceRec rq.plan.roles f)
          ⟨bs, nonces, ps.proto.attempts ++ (List.range rq.plan.attempts.length).map fun t =>
            attemptRec c A b (placeNo zx ps.proto.nonces.length rq.plan (rq.plan.placeOf t))
              (nonces.getD (placeNo zx ps.proto.nonces.length rq.plan (rq.plan.placeOf t)) (noNonce rq.plan.roles)) f t (tags t),
            ps.proto.log⟩
        waiting := update ps.waiting sd none
        index := ps.index ++ entries sd rq.plan.fresh ((List.range rq.plan.fresh).map (ps.proto.nonces.length + ·)) } T := by
  have nsn : ∀ k ∈ ns, k ∉ lx.map (·.2) := fun k hk hm => by
    obtain ⟨e, he, e2⟩ := List.mem_map.1 hm
    obtain ⟨b1, b2, -⟩ := h.entry e he
    exact hnew (by rw [← nso k hk, ← e2, b2]; exact b1)
  have asn : ∀ j ∈ as, j ∉ zs.attempts := fun j hj hm => hnew (aso j hj ▸ h.owner j hm)
  obtain ⟨hF, hR⟩ := join_rename c A h.fits rq.plan f b tags nsl nsd nsn nsr asl asd asn asr
  have eN : ps.proto.nonces = (rename (lx.map (·.2)) zs.attempts st).nonces := by rw [← h.proto]; rfl
  have eA : ps.proto.attempts = (rename (lx.map (·.2)) zs.attempts st).attempts := by rw [← h.proto]; rfl
  have eL : ps.proto.log = (rename (lx.map (·.2)) zs.attempts st).log := by rw [← h.proto]; rfl
  have eM : (lx ++ entries sd rq.plan.fresh ns).map (·.2) = lx.map (·.2) ++ ns := by rw [List.map_append, entries_snd sd nsl]
  have hk : ∀ e ∈ lx, e.1.1 ≠ sd := fun e he x => hnew (x ▸ (h.entry e he).1)
  have ms : ∀ {s}, s ∈ settled → s ∈ settled ++ [sd] := fun x => List.mem_append_left _ x
  refine ⟨h.table, h.seeds, h.readSeeds, h.hiddenKeys, h.counts, eM ▸ hF, ?_, by rw [← h.pindex], ?_, fun s hs => ?_,
    fun e he => ?_, fun j hj => ?_, h.held, h.plants, fun s r hs => ?_, fun s hs => ⟨(h.unplanted s hs).1, ?_⟩⟩
  · rw [eM]
    refine Eq.trans ?_ hR.symm
    simp only [setB, eN, eA, eL, h.index]
  · rw [places_append lx sd nsl, h.index, eN, length_rename_nonces h.fits, List.length_map]
  · rcases List.mem_append.1 hs with hs | hs
    · exact h.named s hs
    · rw [List.mem_singleton.1 hs]; exact List.mem_map.2 ⟨_, hn, rfl⟩
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨a1, a2⟩ := h.entry e he
      exact ⟨ms a1, a2⟩
    · obtain ⟨a1, -, a3⟩ := mem_entries he
      rw [a1]
      exact ⟨by simp, nso _ (List.mem_of_getElem? a3), rq, _, hn, nsr _ _ a3, rfl⟩
  · rcases List.mem_append.1 hj with hj | hj
    · exact ms (h.owner j hj)
    · rw [aso j hj]; simp
  · have P := h.planted s r hs
    refine ⟨P.mem, P.plants, P.seed, P.plantOf, P.nonce, fun hs' => ?_, fun hs' => ?_⟩
    · by_cases e : s = sd
      · subst e
        refine ⟨by simp, fun k hk' => ?_⟩
        obtain ⟨a1, a2⟩ := hp r hs k hk'
        rw [look_entries hk nsl a1, a2]
      · have : s ∈ settled := by simpa [e] using hs'
        obtain ⟨a1, a2⟩ := P.joined this
        exact ⟨by simp only [update_of_ne e]; exact a1, fun k hk' => look_append_of_some (a2 k hk') _⟩
    · have e : s ≠ sd := fun e => hs' (by simp [e])
      obtain ⟨ω, a1, W⟩ := P.waiting fun x => hs' (ms x)
      exact ⟨ω, by simp only [update_of_ne e]; exact a1, W⟩
  · by_cases e : s = sd
    · subst e; simp
    · simp only [update_of_ne e]; exact (h.unplanted s hs).2
end Tie

theorem place_old {p : Plan} (hok : p.Ok) {t : ℕ} (ht : t < p.attempts.length) (hj : ¬ p.placeOf t < p.fresh) :
    ∃ x, p.oldAt (p.placeOf t) = some x := by
  have : p.placeOf t < p.nonces := hok.2.2.2.2.1 _ (by
    rw [Plan.placeOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; exact List.getElem_mem ht)
  have hl : p.placeOf t - p.fresh < p.old.length := by unfold Plan.nonces at this; omega
  exact ⟨_, by rw [Plan.oldAt, if_neg hj, List.getElem?_eq_getElem hl]⟩

theorem fields_seedsWith (c : Corruption) (roles : Roles) (sd : Sid) (seed : Piece → Sid → Seed F M) (ω : Laws.Fields M) :
    (fun K => (seedsWith c roles sd seed ω K sd).fields) = fieldsAt c roles (fun K => seed K sd) ω := by
  funext K
  by_cases h : K = hiddenPiece c roles
  · simp only [seedsWith, fieldsAt, h, and_self, if_true]; rfl
  · simp only [seedsWith, fieldsAt, h, false_and, if_false]

theorem Plants.not_dealer {c : Corruption} {rq : Request} (h : Plants c rq) : ¬ c.At rq.plan.roles 0 := fun hc => by
  have := h.2.1
  simp [signerOf, hc.2] at this

theorem Plants.not_hidden {c : Corruption} {rq : Request} (h : Plants c rq) {K : Piece} (hK : K ≠ hiddenPiece c rq.plan.roles) :
    ¬ hiddenKey c (rq.plan.roles (lacking K)) := fun hk => hK (by
  rw [hiddenPiece, Corruption.role, ← hk h.1, Equiv.symm_apply_apply]; exact (Fin.rev_rev K).symm)

theorem range_map_get {n k m b : ℕ} (e : ((List.range n).map (b + ·))[k]? = some m) : k < n ∧ b + k = m := by
  have hk : k < n := by simpa using (List.getElem?_eq_some_iff.1 e).1
  exact ⟨hk, by simpa [hk] using e⟩

section Steps
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) {Fpr : PairKey → Sid → Seed F M} {c : Corruption} {a : Rho × Mat}
  {s : Pair} {named : Party → ModPair} {keys : Party → PairKey}

/-- **The tie through the joining of a batch.** -/
theorem tie_settle (hL : LateLaw) {z : RState F M} {lx zs st ps T}
    (e : TieA c a.2 (truePiece c s named) Fpr keys z lx zs st ps T) (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid)
    (hK : KnownAt c Fpr keys rq sd seed) (hJ : JoinOk z rq sd) :
    Match (fun r r' => TieA c a.2 (truePiece c s named) Fpr keys (z.join rq sd r'.1.2) (lx ++ entries sd rq.plan.fresh r.1.2)
        r.1.1 r.2 r'.1.1 r'.2)
      (lawWith (idealParties H E c a s named) ((Hook.planted (EW H E) c a Fpr keys named).settle seed rq sd (wi z lx) zs) st)
      (lawWith (oracles H E) ((hookCompact H E Fpr c a s named keys).settle seed rq sd z ps) T) := by
  obtain ⟨G, h⟩ := e
  have hold : ∀ j x, rq.plan.oldAt j = some x → ∃ idx n, look lx (x.1, x.2.val) = some idx ∧ st.nonces[idx]? = some n ∧
      n.roles = rq.plan.roles := fun j x hx => by
    obtain ⟨-, ⟨i, hi⟩, rq', n', -, hro, -⟩ := hJ.old x (oldAt_mem hx).2
    rw [h.index] at hi
    obtain ⟨m, hm⟩ := mem_places hi
    obtain ⟨idx, hl⟩ := look_of_mem hm
    obtain ⟨-, -, r, n, a3, a4, a5⟩ := h.entry _ (look_mem hl)
    obtain rfl : r = rq' := hJ.names.one _ a3 _ n' rfl
    exact ⟨idx, n, hl, a4, a5.trans hro⟩
  simp only [Hook.planted, hookCompact]
  cases hp : ps.planted sd with
  | none =>
    obtain ⟨h1, h2⟩ := h.unplanted sd hp
    rw [h1, h2]
    dsimp only
    rw [lawWith_seq, lawWith_sample_seq, hL H E F M c a s named seed rq sd (wi z lx) zs st hJ.ok h.counts hold, PMF.bind_map]
    refine Match.draw _ fun ω _ => Match.pure ?_
    simp only [ideal_eq, wi_runs, wi_index]
    generalize (fun K => (seedsWith c rq.plan.roles sd seed ω K sd).fields) = f
    obtain ⟨tg, htg⟩ : ∃ tg : Signer → _, ∀ i, (if c.At rq.plan.roles 0 then partTags z.runs rq.plan.roles sd i else none) = tg i :=
      ⟨_, fun _ => rfl⟩
    simp only [htg]
    generalize batchRec c (truePiece c s named) rq.plan.roles f (fun i => ((tg i).map (·.1)).getD 0) = b
    have hfresh : ∀ k < rq.plan.fresh, (st.nonces ++ (List.range rq.plan.fresh).map (nonceRec rq.plan.roles f))[st.nonces.length + k]? =
        some (nonceRec rq.plan.roles f k) := fun k hk => by simp [List.getElem?_append_right, hk]
    have X := h.extend sd (st.batches ++ [b]) ((List.range rq.plan.fresh).map (nonceRec rq.plan.roles f))
      ((List.range rq.plan.attempts.length).map fun t => attemptRec c a.2 b
        (placeNo lx st.nonces.length rq.plan (rq.plan.placeOf t))
        ((st.nonces ++ (List.range rq.plan.fresh).map (nonceRec rq.plan.roles f)).getD
          (placeNo lx st.nonces.length rq.plan (rq.plan.placeOf t)) (noNonce rq.plan.roles)) f t
        fun i => ((tg i).map fun x => x.2 (toCap t)).getD 0)
      (cn := (zs.counts.1 + 1, zs.counts.2.1 + rq.plan.fresh, zs.counts.2.2 + rq.plan.attempts.length)) (by simp [h.counts])
    refine ⟨_, X.join hJ.mem hJ.new f b (fun t i => ((tg i).map fun x => x.2 (toCap t)).getD 0)
      (ns := (List.range rq.plan.fresh).map (st.nonces.length + ·))
      (as := (List.range rq.plan.attempts.length).map (zs.counts.2.2 + ·)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun r hr => by rw [hp] at hr; cases hr) (ps.proto.batches ++ [b])⟩
    · simp
    · exact List.nodup_range.map (add_right_injective _)
    · intro k hk
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hk
      exact if_neg (by omega)
    · intro k m e
      obtain ⟨hk, rfl⟩ := range_map_get e
      exact hfresh k hk
    · simp
    · exact List.nodup_range.map (add_right_injective _)
    · intro j hj
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
      exact if_neg (by rw [h.counts]; dsimp only; omega)
    · intro t j e
      obtain ⟨ht, rfl⟩ := range_map_get e
      refine ⟨placeNo lx st.nonces.length rq.plan (rq.plan.placeOf t),
        (st.nonces ++ (List.range rq.plan.fresh).map (nonceRec rq.plan.roles f)).getD
          (placeNo lx st.nonces.length rq.plan (rq.plan.placeOf t)) (noNonce rq.plan.roles), ?_, ?_, fun hj => ?_, fun hj => ?_⟩
      · rw [h.counts]
        dsimp only
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range ht]
        rfl
      · obtain ⟨n, hn⟩ : ∃ n, (st.nonces ++ (List.range rq.plan.fresh).map (nonceRec rq.plan.roles f))[placeNo lx
            st.nonces.length rq.plan (rq.plan.placeOf t)]? = some n := by
          by_cases hj : rq.plan.placeOf t < rq.plan.fresh
          · exact ⟨_, by rw [placeNo, if_pos hj]; exact hfresh _ hj⟩
          · obtain ⟨x, hx⟩ := place_old hJ.ok ht hj
            obtain ⟨idx, n, a1, a2, -⟩ := hold _ x hx
            refine ⟨n, ?_⟩
            rw [placeNo, if_neg hj, hx, Option.bind_some, a1, Option.getD_some,
              List.getElem?_append_left (List.getElem?_eq_some_iff.1 a2).1, a2]
        dsimp only
        rw [List.getD_eq_getElem?_getD, hn]; rfl
      · simp [placeNo, hj]
      · obtain ⟨x, hx⟩ := place_old hJ.ok ht hj
        obtain ⟨idx, n, a1, -⟩ := hold _ x hx
        exact ⟨x, hx, by rw [placeNo, if_neg hj, hx, Option.bind_some, a1, Option.getD_some]⟩
  | some r =>
    have P := h.planted sd r hp
    obtain rfl : r = rq := hJ.names.one _ P.mem _ hJ.mem rfl
    obtain ⟨nb, h1⟩ := P.plantOf
    obtain ⟨ω, h2, W⟩ := P.waiting hJ.new
    rw [h1, h2]
    refine Match.pure ?_
    have ef : (fun K => (seedsWith c r.plan.roles sd seed ω K sd).fields) =
        fieldsAt c r.plan.roles (fun K => knownOf Fpr keys r K sd) ω := by
      rw [fields_seedsWith]
      funext K
      unfold fieldsAt
      split_ifs with hk
      · rfl
      · exact congrArg Seed.fields (hK K (P.plants.not_hidden hk))
    simp only [ideal_eq, ef, if_neg P.plants.not_dealer, Option.map_none, Option.getD_none]
    have hrec : ∀ t < r.plan.attempts.length, HasRecord ps.planted r (r.plan.placeOf t) := fun t ht => by
      by_cases hj : r.plan.placeOf t < r.plan.fresh
      · exact Or.inl hj
      · obtain ⟨x, hx⟩ := place_old hJ.ok ht hj
        obtain ⟨-, -, rq', n', ok, hro, hlt⟩ := hJ.old x (oldAt_mem hx).2
        exact Or.inr ⟨x, hx, rq', h.plants _ n' ⟨P.plants.1, hro ▸ P.plants.2.1, ok⟩, hlt, hro⟩
    refine ⟨G, h.join hJ.mem hJ.new _ _ (fun _ => 0) (by simp) ?_ ?_ ?_ W.len ?_ ?_ ?_ ?_ _⟩
    · exact List.nodup_range.map (add_right_injective _)
    · intro k hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk
      exact (P.nonce i (List.mem_range.1 hi)).1
    · intro k m e
      obtain ⟨hk, rfl⟩ := range_map_get e
      exact W.nonce k hk
    · rw [List.nodup_iff_getElem?_ne_getElem?]
      intro i j hij hj e
      rw [W.len] at hj
      exact absurd (W.inj i (by omega) j hj (hrec i (by omega)) (hrec j hj) e) (by omega)
    · intro j hj
      obtain ⟨t, e⟩ := List.getElem?_of_mem hj
      have ht : t < r.plan.attempts.length := W.len ▸ (List.getElem?_eq_some_iff.1 e).1
      obtain ⟨j', n, b1, b2, -⟩ := W.attempt t ht (hrec t ht)
      rw [e] at b1; cases b1; exact b2
    · intro t j e
      have ht : t < r.plan.attempts.length := W.len ▸ (List.getElem?_eq_some_iff.1 e).1
      obtain ⟨j', n, b1, -, b3, b4⟩ := W.attempt t ht (hrec t ht)
      rw [e] at b1; cases b1
      refine ⟨_, n, b4, b3, fun hj => ?_, fun hj => ?_⟩
      · simp [nonceNo, oldAt_fresh hj, hj]
      · rcases hrec t ht with hj' | ⟨x, hx, rq', hp', hl, -⟩
        · exact absurd hj' hj
        · refine ⟨x, hx, ?_⟩
          simp only [nonceNo, hx]
          exact ((h.planted _ _ hp').joined (hJ.old x (oldAt_mem hx).2).1).2 _ hl
    · intro r' hr' k hk
      rw [hp] at hr'; cases hr'
      exact ⟨hk, by simp [hk]⟩
end Steps
end Nunatak.Engine.SimHop
