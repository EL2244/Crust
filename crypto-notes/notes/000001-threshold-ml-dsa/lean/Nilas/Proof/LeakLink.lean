import Nilas.Proof.LeakFamily
/-! # `gather` plays the game with Leak inside the game with no Leak, party by party -/
noncomputable section
namespace Nilas.Leak
open Common ShortLived Classical Function Nilas.Plan Nilas.Split
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} (γ : (x : Point I.PK P.b) → x.Ans) (a : Rho × Mat)

/-- The state of the game with Leak, what `gather` keeps, and the state below. -/
structure Link (K : List (I.PK × I.SK)) (g : Seen P I) (s : Taken P I) (t : State P I) : Prop where
  (keys : g.1.keys = K) (below : t.keys = K) (corrupt : s.g.corrupt = g.1.corrupt) (next : s.g.next = g.1.next)
  (count : t.next = s.made.length)
  (known : ∀ p k, s.known p = some k → K[p]? = some k ∧ (p ∈ g.1.corrupt ∨ ∃ ℓ ∈ g.2, ∃ r, g.1.runs ℓ = some r ∧ r.p = p))
  (free : ∀ p, s.known p = none → p ∉ t.corrupt ∧ p ∉ g.1.corrupt)
  (numbered : ∀ ℓ r, g.1.runs ℓ = some r → ℓ < g.1.next)
  (here : ∀ ℓ r, g.1.runs ℓ = some r → s.known r.p ≠ none → s.g.runs ℓ = some r)
  (there : ∀ ℓ r, g.1.runs ℓ = some r → s.known r.p = none → s.g.runs ℓ = none ∧ ∃ b, s.made[b]? = some (ℓ, r.p) ∧ t.runs b = some r)
  (absent : ∀ ℓ, g.1.runs ℓ = none → s.g.runs ℓ = none)
  (made : ∀ (b : ℕ) ℓ p, s.made[b]? = some (ℓ, p) → (∃ r, t.runs b = some r ∧ r.p = p) ∧ ∃ r, g.1.runs ℓ = some r ∧ r.p = p)
  (once : (s.made.map (·.1)).Nodup) (beyond : ∀ b, s.made.length ≤ b → t.runs b = none)
  (log : ∀ e, t.log.count e ≤ g.1.log.count e) («exists» : ∀ ℓ r, g.1.runs ℓ = some r → K[r.p]? ≠ none)

variable {K : List (I.PK × I.SK)} {g : Seen P I} {s : Taken P I} {t : State P I}
theorem Link.index (h : Link K g s t) {b ℓ p} (e : s.made[b]? = some (ℓ, p)) : (s.made.map (·.1)).idxOf ℓ = b := by
  obtain ⟨lt, e'⟩ := List.getElem?_eq_some_iff.1 e
  have := h.once.idxOf_getElem b (by simpa using lt)
  simpa [e'] using this
theorem Link.same (h : Link K g s t) {b b' ℓ p p' : ℕ} (e : s.made[b]? = some (ℓ, p)) (e' : s.made[b']? = some (ℓ, p')) : b = b' :=
  (h.index e).symm.trans (h.index e')
/-- The state of the game changes at run `ℓ` of a party that was taken over, and the kept state follows. -/
theorem Link.put_here (h : Link K g s t) {ℓ p r' m} (ks) (kn : s.known p ≠ none) (hp : r'.p = p) (lt : ℓ < m) (le : g.1.next ≤ m)
    (old : ∀ r, g.1.runs ℓ = some r → r.p = p) (l l' : List (ℕ × Vouch × Bytes)) :
    Link K (⟨g.1.keys, g.1.corrupt, update g.1.runs ℓ (some r'), m, l ++ g.1.log⟩, g.2)
      { s with g := ⟨ks, s.g.corrupt, update s.g.runs ℓ (some r'), m, l'⟩ } t := by
  have keep {ℓ' y} (e : g.1.runs ℓ' = some y) : ∃ z, update g.1.runs ℓ (some r') ℓ' = some z ∧ z.p = y.p := by
    by_cases c : ℓ' = ℓ
    · subst c; exact ⟨r', update_self .., hp.trans (old y e).symm⟩
    · exact ⟨y, (update_of_ne c ..).trans e, rfl⟩
  refine ⟨h.keys, h.below, h.corrupt, rfl, h.count, fun q k e => ⟨(h.known q k e).1, (h.known q k e).2.imp_right
    fun ⟨j, hj, y, e1, e2⟩ => let ⟨z, z1, z2⟩ := keep e1; ⟨j, hj, z, z1, z2.trans e2⟩⟩, h.free, fun j y e => ?_, fun j y e k => ?_,
    fun j y e k => ?_, fun j e => ?_, fun b j q e => ⟨(h.made b j q e).1, ?_⟩, h.once, h.beyond,
    fun e => (h.log e).trans (count_more ..), fun j y e => ?_⟩
  all_goals dsimp only at *
  · by_cases c : j = ℓ
    · exact c ▸ lt
    · exact (h.numbered j y (by rwa [update_of_ne c] at e)).trans_le le
  · by_cases c : j = ℓ
    · subst c; rwa [update_self] at e ⊢
    · rw [update_of_ne c] at e ⊢; exact h.here j y e k
  · by_cases c : j = ℓ
    · subst c; rw [update_self] at e; cases e; exact (kn (hp ▸ k)).elim
    · rw [update_of_ne c] at e ⊢; exact h.there j y e k
  · by_cases c : j = ℓ
    · subst c; rw [update_self] at e; cases e
    · rw [update_of_ne c] at e ⊢; exact h.absent j e
  · obtain ⟨y, e1, e2⟩ := (h.made b j q e).2
    obtain ⟨z, z1, z2⟩ := keep e1
    exact ⟨z, z1, z2.trans e2⟩
  · by_cases c : j = ℓ
    · subst c; rw [update_self] at e; cases e
      obtain ⟨k, ek⟩ := Option.ne_none_iff_exists'.1 kn
      rw [hp, (h.known p k ek).1]; nofun
    · exact h.exists j y (by rwa [update_of_ne c] at e)
theorem Link.rekey (h : Link K g s t) (ks) : Link K g { s with g := { s.g with keys := ks } } t :=
  ⟨h.keys, h.below, h.corrupt, h.next, h.count, h.known, h.free, h.numbered, h.here, h.there, h.absent, h.made, h.once, h.beyond, h.log,
    h.exists⟩
/-- A step of a run that stands below. -/
theorem Link.step_there (h : Link K g s t) {ℓ b r r'} (eg : g.1.runs ℓ = some r) (kn : s.known r.p = none)
    (eb : s.made[b]? = some (ℓ, r.p)) (hp : r'.p = r.p) (new) :
    Link K (stepped g.1 ℓ r.p r' new, g.2) s (stepped t b r.p r' new) := by
  have keep {ℓ' y} (e : g.1.runs ℓ' = some y) : ∃ z, update g.1.runs ℓ (some r') ℓ' = some z ∧ z.p = y.p := by
    by_cases c : ℓ' = ℓ
    · subst c; rw [eg] at e; cases e; exact ⟨r', update_self .., hp⟩
    · exact ⟨y, (update_of_ne c ..).trans e, rfl⟩
  refine ⟨h.keys, h.below, h.corrupt, h.next, h.count, fun q k e => ⟨(h.known q k e).1, (h.known q k e).2.imp_right
    fun ⟨j, hj, y, e1, e2⟩ => let ⟨z, z1, z2⟩ := keep e1; ⟨j, hj, z, z1, z2.trans e2⟩⟩, h.free, fun j y e => ?_, fun j y e k => ?_,
    fun j y e k => ?_, fun j e => ?_, fun c j q e => ⟨?_, ?_⟩, h.once, fun c hc => ?_, fun e => ?_, fun j y e => ?_⟩
  all_goals simp only [stepped] at *
  · by_cases c : j = ℓ
    · exact c ▸ h.numbered ℓ r eg
    · exact h.numbered j y (by rwa [update_of_ne c] at e)
  · by_cases c : j = ℓ
    · subst c; rw [update_self] at e; cases e; exact (k (hp ▸ kn)).elim
    · rw [update_of_ne c] at e; exact h.here j y e k
  · by_cases c : j = ℓ
    · subst c; rw [update_self] at e; cases e
      exact ⟨(h.there j r eg kn).1, b, hp ▸ eb, update_self ..⟩
    · rw [update_of_ne c] at e
      obtain ⟨k1, b', k2, k3⟩ := h.there j y e k
      have : b' ≠ b := fun d => by rw [d, eb] at k2; exact c (congrArg Prod.fst (Option.some.inj k2)).symm
      exact ⟨k1, b', k2, (update_of_ne this ..).trans k3⟩
  · by_cases c : j = ℓ
    · subst c; rw [update_self] at e; cases e
    · rw [update_of_ne c] at e; exact h.absent j e
  · by_cases d : c = b
    · subst d; rw [eb] at e; cases e; exact ⟨r', update_self .., hp⟩
    · rw [update_of_ne d]; exact (h.made c j q e).1
  · obtain ⟨y, e1, e2⟩ := (h.made c j q e).2
    obtain ⟨z, z1, z2⟩ := keep e1
    exact ⟨z, z1, z2.trans e2⟩
  · have := (List.getElem?_eq_some_iff.1 eb).1
    rw [update_of_ne (by omega)]; exact h.beyond c hc
  · rw [List.count_append, List.count_append]; exact Nat.add_le_add_left (h.log e) _
  · by_cases c : j = ℓ
    · subst c; rw [update_self] at e; cases e; exact hp ▸ h.exists j r eg
    · exact h.exists j y (by rwa [update_of_ne c] at e)
/-- An Offer that goes below. -/
theorem Link.offer_there (h : Link K g s t) {p : ℕ} {r : Run I.PK P.b} (er : r.p = p) (kn : s.known p = none) (ex : K[p]? ≠ none) :
    Link K ({ g.1 with runs := update g.1.runs g.1.next (some r), next := g.1.next + 1 }, g.2)
      { s with g := { s.g with next := s.g.next + 1 }, made := s.made ++ [(s.g.next, p)] }
      { t with runs := update t.runs t.next (some r), next := t.next + 1 } := by
  have ne {ℓ y} (e : g.1.runs ℓ = some y) : ℓ ≠ g.1.next := (h.numbered ℓ y e).ne
  have fresh : g.1.runs g.1.next = none := by
    cases e : g.1.runs g.1.next with
    | none => rfl
    | some y => exact (ne e rfl).elim
  have old {b e} (m : s.made[b]? = some e) : (s.made ++ [(g.1.next, p)])[b]? = some e ∧ b ≠ s.made.length := by
    have := (List.getElem?_eq_some_iff.1 m).1
    exact ⟨by rw [List.getElem?_append_left this, m], this.ne⟩
  refine ⟨h.keys, h.below, h.corrupt, congrArg (· + 1) h.next, by simp [h.count], fun q k e => ⟨(h.known q k e).1,
    (h.known q k e).2.imp_right fun ⟨j, hj, y, e1, e2⟩ => ⟨j, hj, y, (update_of_ne (ne e1) ..).trans e1, e2⟩⟩, h.free,
    fun j y e => ?_, fun j y e k => ?_, fun j y e k => ?_, fun j e => ?_, fun c j q e => ?_, ?_, fun c hc => ?_, h.log,
    fun j y e => ?_⟩
  all_goals simp only [h.next, h.count] at *
  · by_cases c : j = g.1.next
    · omega
    · exact Nat.lt_succ_of_lt (h.numbered j y (by rwa [update_of_ne c] at e))
  · by_cases c : j = g.1.next
    · subst c; rw [update_self] at e; cases e; exact (k (er ▸ kn)).elim
    · rw [update_of_ne c] at e; exact h.here j y e k
  · by_cases c : j = g.1.next
    · subst c; rw [update_self] at e; cases e
      exact ⟨h.absent _ fresh, s.made.length, by simp [er], update_self ..⟩
    · rw [update_of_ne c] at e
      obtain ⟨k1, b, k2, k3⟩ := h.there j y e k
      exact ⟨k1, b, (old k2).1, (update_of_ne (old k2).2 ..).trans k3⟩
  · by_cases c : j = g.1.next
    · subst c; rw [update_self] at e; cases e
    · rw [update_of_ne c] at e; exact h.absent j e
  · by_cases d : c < s.made.length
    · rw [List.getElem?_append_left d] at e
      obtain ⟨k1, y, k2, k3⟩ := h.made c j q e
      rw [update_of_ne d.ne]
      exact ⟨k1, y, (update_of_ne (ne k2) ..).trans k2, k3⟩
    · have := (List.getElem?_eq_some_iff.1 e).1
      obtain rfl : c = s.made.length := by simp at this; omega
      simp only [List.getElem?_concat_length, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨⟨r, update_self .., er⟩, r, update_self .., er⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.once, List.nodup_singleton _, fun x hx y hy e => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb⟩ := List.getElem?_of_mem hz
    obtain ⟨w, e1, -⟩ := (h.made b z.1 z.2 hb).2
    exact ne e1 (e.trans (by simpa using hy))
  · rw [List.length_append] at hc
    rw [update_of_ne (by simp at hc; omega)]; exact h.beyond c (by omega)
  · by_cases c : j = g.1.next
    · subst c; rw [update_self] at e; cases e; exact er ▸ ex
    · exact h.exists j y (by rwa [update_of_ne c] at e)

theorem get_filterMap {β : Type} (F : ℕ → Option β) {n b : ℕ} (lt : b < n) {y} (e : F b = some y) :
    ((List.range n).filterMap F)[((List.range b).filterMap F).length]? = some y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [Nat.add_assoc, List.range_add, List.filterMap_append, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.range_succ_eq_map, List.map_cons, List.filterMap_cons]
  simp [e]
/-- A take-over ends in a linked state, in which the party is known if it exists. -/
theorem law_takeParty (h : Link K g s t) (p : ℕ) : ∃ s' t', lawWith (answers γ a K) (takeParty P I (K.map (·.1)) p s) t =
    .pure (s', t') ∧ s'.g.corrupt = g.1.corrupt ∧ s'.g.next = g.1.next ∧ s'.known p = K[p]? ∧
    ∀ (c l : List ℕ), (∀ q ∈ g.1.corrupt, q ∈ c) → (∀ q ∈ c, q ∈ g.1.corrupt ∨ (q = p ∧ K[p]? ≠ none)) → (∀ ℓ ∈ g.2, ℓ ∈ l) →
      (K[p]? ≠ none → p ∈ c ∨ ∃ ℓ ∈ l, ∃ r, g.1.runs ℓ = some r ∧ r.p = p) →
      Link K ({ g.1 with corrupt := c }, l) { s' with g := { s'.g with corrupt := c } } t' := by
  have more {q k} (c l : List ℕ) (hc : ∀ q ∈ g.1.corrupt, q ∈ c) (hl : ∀ ℓ ∈ g.2, ℓ ∈ l) (e : s.known q = some k) :
      K[q]? = some k ∧ (q ∈ c ∨ ∃ ℓ ∈ l, ∃ r, g.1.runs ℓ = some r ∧ r.p = q) :=
    ⟨(h.known q k e).1, (h.known q k e).2.imp (hc _) fun ⟨j, hj, r⟩ => ⟨j, hl j hj, r⟩⟩
  have stay (e : s.known p = K[p]?) : ∀ (c l : List ℕ), (∀ q ∈ g.1.corrupt, q ∈ c) →
      (∀ q ∈ c, q ∈ g.1.corrupt ∨ (q = p ∧ K[p]? ≠ none)) → (∀ ℓ ∈ g.2, ℓ ∈ l) →
      (K[p]? ≠ none → p ∈ c ∨ ∃ ℓ ∈ l, ∃ r, g.1.runs ℓ = some r ∧ r.p = p) →
      Link K ({ g.1 with corrupt := c }, l) { s with g := { s.g with corrupt := c } } t := fun c l hc hc' hl _ =>
    ⟨h.keys, h.below, rfl, h.next, h.count, fun q k e => more c l hc hl e, fun q k => ⟨(h.free q k).1, fun m =>
      (hc' q m).elim (h.free q k).2 fun d => d.2 (e ▸ d.1 ▸ k)⟩, h.numbered, h.here, h.there, h.absent, h.made, h.once,
      h.beyond, h.log, h.exists⟩
  unfold takeParty
  cases kn : s.known p with
  | some k => exact ⟨s, t, rfl, h.corrupt, h.next, kn.trans (h.known p k kn).1.symm, stay (kn.trans (h.known p k kn).1.symm)⟩
  | none =>
    rw [if_neg (by simp), lawWith_call_seq]
    cases e : K[p]? with
    | none =>
      rw [answers_nobody γ a _ (h.below ▸ e), PMF.pure_bind]
      exact ⟨s, t, rfl, h.corrupt, h.next, kn, e ▸ stay (kn.trans e.symm)⟩
    | some k =>
      rw [answers_corrupt γ a _ (h.below ▸ e), PMF.pure_bind]
      simp only [List.getElem?_map, e, Option.map_some]
      refine ⟨_, _, rfl, h.corrupt, h.next, update_self .., fun c l hc hc' hl why => ⟨h.keys, h.below, rfl, h.next, h.count,
        fun q y d => ?_, fun q d => ?_, h.numbered, fun j y d kq => ?_, fun j y d kq => ?_, fun j d => ?_, h.made, h.once,
        h.beyond, h.log, h.exists⟩⟩
      all_goals dsimp only at *
      · by_cases c : q = p
        · subst c; rw [update_self] at d; cases d; exact ⟨e, why nofun⟩
        · rw [update_of_ne c] at d; exact more _ l hc hl d
      · have ne : q ≠ p := fun c => by rw [c, update_self] at d; cases d
        rw [update_of_ne ne] at d
        exact ⟨fun m => (List.mem_cons.1 m).elim ne (h.free q d).1, fun m => (hc' q m).elim (h.free q d).2 fun x => ne x.1⟩
      · by_cases c : y.p = p
        · obtain ⟨-, b, k2, k3⟩ := h.there j y d (c ▸ kn)
          rw [c] at k2
          obtain ⟨lt, eb⟩ := List.getElem?_eq_some_iff.1 k2
          have nd : s.made.Nodup := h.once.of_map _
          have ix : s.made.idxOf (j, p) = b := eb ▸ nd.idxOf_getElem b lt
          rw [if_pos (List.mem_of_getElem? k2), ix, ← get_filterMap (fun ℓ => (t.runs ℓ).filter (·.p = p)) (h.count ▸ lt)
            (by simp [k3, Option.filter, c])]
          congr 1
          rw [List.length_filterMap_eq_countP, ← List.countP_eq_length_filter]
          refine List.countP_congr fun i hi => ?_
          have li : i < s.made.length := (List.mem_range.1 hi).trans lt
          obtain ⟨z, z1, z2⟩ := (h.made i s.made[i].1 s.made[i].2 (List.getElem?_eq_getElem li)).1
          by_cases w : s.made[i].2 = p <;> simp [List.getElem?_eq_getElem li, z1, Option.filter, z2, w]
        · rw [update_of_ne c] at kq
          rw [if_neg, h.here j y d kq]
          intro m
          obtain ⟨b, hb⟩ := List.getElem?_of_mem m
          obtain ⟨z, z1, z2⟩ := (h.made b j p hb).2
          rw [d] at z1; cases z1; exact c z2
      · have ne : y.p ≠ p := fun c => by rw [c, update_self] at kq; cases kq
        rw [update_of_ne ne] at kq
        refine ⟨?_, (h.there j y d kq).2⟩
        rw [if_neg, (h.there j y d kq).1]
        intro m
        obtain ⟨b, hb⟩ := List.getElem?_of_mem m
        obtain ⟨z, z1, z2⟩ := (h.made b j p hb).2
        rw [d] at z1; cases z1; exact ne z2
      · rw [if_neg, h.absent j d]
        intro m
        obtain ⟨b, hb⟩ := List.getElem?_of_mem m
        obtain ⟨z, z1, -⟩ := (h.made b j p hb).2
        rw [d] at z1; cases z1
end Nilas.Leak
