import Sylvanite.Proof.Math.Uc.RareBase
/-! The invariant of the world of keys. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc
open Model Sylvanite.Comp
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {v : Bool} {lim : ℕ∞} {α β : Type} {H : Q → A}

theorem findRef_append (ks : List (Option (S.SK × Bytes))) (k r) : findRef S (ks ++ [k]) r =
    (findRef S ks r).or (k.bind fun o => if S.ref o.1 = r then some (o.1, ks.length) else none) := by
  simp [findRef, List.zipIdx_append, List.findSome?_append]

theorem findRef_some {ks : List (Option (S.SK × Bytes))} {r sk i} (h : findRef S ks r = some (sk, i)) :
    S.ref sk = r ∧ ∃ pk, ks[i]? = some (some (sk, pk)) := by
  obtain ⟨⟨a, j⟩, hm, e⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨⟨sk', pk⟩, rfl, e⟩ := Option.bind_eq_some_iff.1 e
  split_ifs at e with e'
  cases e
  exact ⟨e', pk, List.mem_zipIdx_iff_getElem?.1 hm⟩

/-- The references of the keys. -/
abbrev refs (ks : List (Option (S.SK × Bytes))) : List (Option Bytes) := ks.map (·.map (S.ref ·.1))

theorem findRef_none {ks : List (Option (S.SK × Bytes))} {r} :
    findRef S ks r = none ↔ some r ∉ refs ks := by
  induction ks using List.reverseRecOn with
  | nil => simp [findRef]
  | append_singleton ks k ih =>
    rw [findRef_append, Option.or_eq_none_iff, ih]
    rcases k with _ | k <;> simp [eq_comm]

theorem idxOf_refs (ks : List (Option (S.SK × Bytes))) (r) :
    (refs ks).idxOf? (some r) = (findRef S ks r).map Prod.snd := by
  induction ks using List.reverseRecOn with
  | nil => simp [findRef]
  | append_singleton ks k ih =>
    rw [findRef_append, refs, List.map_append, List.idxOf?, List.findIdx?_append, ← List.idxOf?, ih]
    cases findRef S ks r <;> rcases k with _ | k <;> simp

/-- The reference was probed, loaded or given to an honest key. -/
def Used (k : Keys P) (r : Bytes) : Prop := r ∈ k.seen.map Prod.fst ∨ findRef S k.servers.keys r ≠ none

def HasKey (k : Keys P) (r : Bytes) (K : Option P.Key) : Prop :=
  (r, K) ∈ k.seen ∨ ∃ sk i, findRef S k.servers.keys r = some (sk, i) ∧ K = some (P.key sk)

theorem HasKey.used {k : Keys P} {r K} (h : HasKey k r K) : Used k r :=
  h.imp (List.mem_map_of_mem (f := Prod.fst)) fun ⟨_, _, e, _⟩ => by simp [e]

variable (U) in
/-- A key that a client has loaded. -/
def Held (k : Keys P) (ck : S.CK) : Prop :=
  ck ∈ k.cks ∧ (S.cref ck, some (U.keyOf ck)) ∈ k.seen ∧ S.cref ck ∈ k.clients.valid.map Prod.fst

structure KeyInv (H : Q → A) (k : Keys P) : Prop where
  masters : ∀ e ∈ k.servers.masters, e.2 ∈ S.master.support
  made : ∀ sk pk, some (sk, pk) ∈ k.servers.keys → Made S H sk pk ∧ ∃ l, ∃ ck ∈ k.cks,
    Gives H (S.validate pk (some (S.ref sk))) (l, some ck) ∧ S.cref ck = S.ref sk
  valid : ∀ a ∈ k.clients.valid, ∃ l r, ∃ ck ∈ k.cks, Gives H (S.validate a.2 r) (l, some ck) ∧
    S.cref ck = a.1
  first : ¬ k.Bad → ∀ i sk pk, k.servers.keys[i]? = some (some (sk, pk)) →
    findRef S k.servers.keys (S.ref sk) = some (sk, i)
  own : ¬ k.Bad → ∀ r K sk i, (r, K) ∈ k.seen → findRef S k.servers.keys r = some (sk, i) →
    K = some (P.key sk)

theorem KeyInv.unique {k : Keys P} (h : KeyInv H k) (hb : ¬ k.Bad) {r K K'} (a : HasKey k r K)
    (b : HasKey k r K') : K = K' := by
  rcases a with a | ⟨sk, i, a, rfl⟩ <;> rcases b with b | ⟨sk', i', b, rfl⟩
  · by_contra e; exact hb (.inr (.inl ⟨_, a, _, b, rfl, e⟩))
  · exact h.own hb _ _ _ _ a b
  · exact (h.own hb _ _ _ _ b a).symm
  · rw [a] at b; cases b; rfl

/-- A later state. -/
structure Later (k k' : Keys P) : Prop where
  keys : k.servers.keys <+: k'.servers.keys
  seen : k.seen ⊆ k'.seen
  cks : k.cks ⊆ k'.cks
  valid : k.clients.valid ⊆ k'.clients.valid
  stale : k.stale → k'.stale
  find : ¬ k'.Bad → ∀ r, Used k r → findRef S k'.servers.keys r = findRef S k.servers.keys r

theorem Later.refl (k : Keys P) : Later k k :=
  ⟨List.prefix_refl _, .refl _, .refl _, .refl _, id, fun _ _ _ => rfl⟩

theorem Later.bad {k k' : Keys P} (h : Later k k') (b : k.Bad) : k'.Bad :=
  b.imp h.stale (.imp (fun ⟨a, ha, b, hb, e⟩ => ⟨a, h.seen ha, b, h.seen hb, e⟩)
    fun ⟨a, ha, b, hb, e⟩ => ⟨a, h.cks ha, b, h.cks hb, e⟩)

theorem Later.get {k k' : Keys P} (h : Later k k') {i : ℕ} {a} (e : k.servers.keys[i]? = some a) :
    k'.servers.keys[i]? = some a := by
  obtain ⟨t, ht⟩ := h.keys
  rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]

theorem Later.hasKey {k k' : Keys P} (h : Later k k') (hb : ¬ k'.Bad) {r K} (a : HasKey k r K) :
    HasKey k' r K :=
  a.imp (h.seen ·) fun ⟨sk, i, e, e'⟩ => ⟨sk, i, (h.find hb r a.used).trans e, e'⟩

theorem Later.used {k k' : Keys P} (h : Later k k') {r} (a : Used k r) : Used k' r :=
  a.imp (List.map_subset _ h.seen ·) fun a b => a <| findRef_none.2 fun c =>
    findRef_none.1 b ((h.keys.map _).subset c)

theorem Later.held {k k' : Keys P} (h : Later k k') {ck} (a : Held U k ck) : Held U k' ck :=
  ⟨h.cks a.1, h.seen a.2.1, List.map_subset _ h.valid a.2.2⟩

variable (hl : Laws U bytes H) (ha : Apart U) {k k' : Keys P} {L L' : P.L} (hk : KeyInv H k)

theorem may_onKey {s : S.Servers} {i d} {c : S.SK → Bytes → Comp Q (fun _ => A) β} {o}
    (h : May H (S.onKey s i d c) o) : o.2 = s ∧
      (o.1 = d ∨ ∃ sk pk, s.keys[i]? = some (some (sk, pk)) ∧ May H (c sk pk) o.1) := by
  unfold Scheme.onKey at h
  split at h
  · replace h := may_map.1 h; obtain ⟨a, h, rfl⟩ := h; exact ⟨rfl, .inr ⟨_, _, ‹_›, h⟩⟩
  · cases may_pure.1 h; exact ⟨rfl, .inl rfl⟩

theorem Avoids.onKey {p} {s : S.Servers} {i d} {c : S.SK → Bytes → Comp Q (fun _ => A) β}
    (h : ∀ a b, Avoids (c a b) p) : Avoids (S.onKey s i d c) p := by
  unfold Scheme.onKey; split
  exacts [(h _ _).map _, .pure _]

section avoid
include ha
theorem avoids_key (src s) : Avoids (keyCall U (.srv (.key src)) s) (P.read · ≠ none) := by
  refine .bind (.logged (.bind ?_ ?_) _) fun o => .bind ?_ fun _ => .pure _
  · rcases src with _ | ⟨j, l⟩
    · exact .map _ (.coin _)
    · simp only [Scheme.newSeed]; split
      exacts [.pure _, .bind (.coin _) fun _ => .bind (ha.derive ..) fun _ => .pure _]
  · rintro ⟨_ | seed, s⟩
    exacts [.pure _, .bind (ha.keyGen _) fun _ => .pure _]
  · cases o.1.1.2
    exacts [.pure _, .map _ (ha.validate ..)]
omit ha in
theorem avoids_corrupt (i s) : Avoids (keyCall U (.srv (.corrupt i)) s) (P.read · ≠ none) :=
  .map _ (.logged (by simp only [Scheme.servers]; exact .onKey fun _ _ => .pure _) _)
theorem avoids_upkeep (i s) : Avoids (keyCall U (.srv (.upkeep i)) s) (P.read · ≠ none) :=
  .map _ (.logged (by simp only [Scheme.servers]; exact .onKey fun _ _ => .map _ (ha.upkeep _)) _)
theorem avoids_eval (i t r s) : Avoids (keyCall U (.srv (.eval i t r)) s) (P.read · ≠ none) :=
  .map _ (.logged (by simp only [Scheme.servers]; exact .onKey fun _ _ => .map _ (ha.blindEval ..)) _)
theorem avoids_load (l s) : Avoids (keyCall U (.load l) s) (P.read · ≠ none) := by
  refine .bind (.logged ?_ _) fun _ => .pure _
  rcases l with ⟨pk, r⟩ | ⟨sh, r⟩
  · exact .bind (ha.validate ..) fun _ => .pure _
  · simp only [Scheme.clients]; split
    exacts [.pure _, .bind (ha.stored ..) fun _ => .pure _]
theorem avoids_probe (r s) : Avoids (keyCall U (.probe r) s) (P.read · ≠ none) := by
  refine .map _ ?_
  unfold Shape.keyFor; split
  · exact .pure _
  refine .map _ ?_
  unfold Shape.foreign; split
  · exact .pure _
  refine .bind (.logged (ha.validate ..) _) ?_
  rintro ⟨⟨l, _ | ck⟩, L⟩
  exacts [.pure _, .logged (ha.extract ..) _]
end avoid

theorem may_same {i d} {c : S.SK → Bytes → Comp Q (fun _ => A) β} {r : β}
    (h : May H ((fun o => (o.1.1, { k with servers := o.1.2 }, o.2)) <$>
      P.logged (S.onKey k.servers i d c) L) (r, k', L')) :
    k' = k ∧ (r = d ∨ ∃ sk pk, k.servers.keys[i]? = some (some (sk, pk)) ∧ May H (c sk pk) r) := by
  replace h := may_map.1 h; obtain ⟨o, h, e⟩ := h
  replace h := may_onKey (may_logged h); obtain ⟨e1, h⟩ := h
  cases e; rw [e1]; exact ⟨rfl, h⟩

include hk in
theorem may_probe {ref r} (h : May H (keyCall U (.probe ref) (k, L)) (r, k', L')) :
    KeyInv H k' ∧ Later k k' ∧ k'.servers = k.servers ∧ (ref, r.2) ∈ k'.seen ∧
      r.1 = (findRef S k.servers.keys ref).map Prod.snd := by
  replace h := may_map.1 h; obtain ⟨o, h, e⟩ := h
  cases e
  have hl : Later k { k with seen := (ref, o.1.2) :: k.seen } :=
    ⟨List.prefix_refl _, List.subset_cons_self .., .refl _, .refl _, id, fun _ _ _ => rfl⟩
  have : o.1.1 = (findRef S k.servers.keys ref).map Prod.snd ∧
      ∀ sk i, findRef S k.servers.keys ref = some (sk, i) → o.1.2 = some (P.key sk) := by
    unfold Shape.keyFor at h
    split at h <;> rename_i e
    · cases may_pure.1 h; exact ⟨by simp [e], fun _ _ a => by cases e.symm.trans a; rfl⟩
    · replace h := may_map.1 h; obtain ⟨a, -, rfl⟩ := h; simp [e]
  refine ⟨⟨hk.masters, hk.made, hk.valid, fun b => hk.first (mt hl.bad b), fun b r K sk i a e => ?_⟩,
    hl, rfl, List.mem_cons_self, this.1⟩
  rcases List.mem_cons.1 a with a | a
  · cases a; exact this.2 _ _ e
  · exact hk.own (mt hl.bad b) _ _ _ _ a e

include hl hk in
theorem may_load {l r} (h : May H (keyCall U (.load l) (k, L)) (r, k', L')) :
    KeyInv H k' ∧ Later k k' ∧ k'.servers = k.servers ∧ r.1.2 = r.2.map S.cref ∧
      ∀ ck, r.2 = some ck → Held U k' ck ∧ (∀ pk w, l = .full pk w → ∃ l,
        Gives H (S.validate pk w) (l, some ck)) ∧ ∀ sh w, l = .short sh w → S.cref ck = w := by
  replace h := may_bind.1 h; obtain ⟨⟨⟨r, cl⟩, L₁⟩, h, e⟩ := h
  cases may_pure.1 e
  replace h := may_logged h
  have key : ∃ o, cl.keys.getLast?.join = o ∧ r.2 = o.map S.cref ∧ k.clients.valid ⊆ cl.valid ∧
      (∀ a ∈ cl.valid, a ∈ k.clients.valid ∨ ∃ l w ck, o = some ck ∧
        Gives H (S.validate a.2 w) (l, some ck) ∧ S.cref ck = a.1) ∧
      ∀ ck, o = some ck → S.cref ck ∈ cl.valid.map Prod.fst ∧ (∀ pk w, l = .full pk w → ∃ l,
        Gives H (S.validate pk w) (l, some ck)) ∧ ∀ sh w, l = .short sh w → S.cref ck = w := by
    rcases l with ⟨pk, w⟩ | ⟨sh, w⟩
    · replace h := may_bind.1 h; obtain ⟨⟨l, o⟩, h, e⟩ := h
      cases may_pure.1 e
      obtain ⟨_, g⟩ := hl.key.validate pk w
      cases Gives.eq g h
      refine ⟨o, by simp, rfl, by simp, fun a ha => ?_, ?_⟩
      · refine (List.mem_append.1 ha).imp_right fun ha => ?_
        obtain ⟨ck, hc, rfl⟩ := List.mem_map.1 ha
        obtain rfl : o = some ck := by simpa using hc
        exact ⟨l, w, ck, rfl, g, rfl⟩
      · rintro ck rfl
        exact ⟨by simp, fun _ _ e => by cases e; exact ⟨_, g⟩, fun _ _ e => by cases e⟩
    · simp only [Scheme.clients] at h
      split at h
      · cases may_pure.1 h; exact ⟨none, by simp, rfl, .refl _, fun _ => .inl, by simp⟩
      rename_i hw
      replace h := may_bind.1 h; obtain ⟨⟨l, o⟩, h, e⟩ := h
      cases may_pure.1 e
      obtain ⟨_, g⟩ := hl.key.stored sh w
      cases Gives.eq g h
      refine ⟨o, by simp, rfl, .refl _, fun _ => .inl, ?_⟩
      rintro ck rfl
      have := hl.pinnedShort _ _ _ _ g
      exact ⟨by rw [this]; exact not_not.1 hw, fun _ _ e => (by cases e), fun _ _ e => by cases e; exact this⟩
  obtain ⟨o, e, e1, e2, e3, e4⟩ := key
  simp only [e]
  have hL : Later k { k with
      clients := cl, cks := o.toList ++ k.cks
      seen := o.toList.map (fun k => (S.cref k, some (U.keyOf k))) ++ k.seen } :=
    ⟨List.prefix_refl _, List.subset_append_right .., List.subset_append_right .., e2, id, fun _ _ _ => rfl⟩
  refine ⟨⟨hk.masters, fun sk pk a => ?_, fun a ha => ?_, fun b => hk.first (mt hL.bad b),
    fun b r K sk i a f => ?_⟩, hL, trivial, e1, ?_⟩
  · obtain ⟨m, l, ck, c, g⟩ := hk.made sk pk a
    exact ⟨m, l, ck, hL.cks c, g⟩
  · rcases e3 a ha with ha | ⟨l, w, ck, rfl, g⟩
    · obtain ⟨l, r, ck, c, g⟩ := hk.valid a ha
      exact ⟨l, r, ck, hL.cks c, g⟩
    · exact ⟨l, w, ck, by simp, g⟩
  · rcases List.mem_append.1 a with a | a
    · obtain ⟨ck, hc, a⟩ := List.mem_map.1 a
      cases a
      obtain ⟨e, pk, m⟩ := findRef_some f
      obtain ⟨m, l, ck', c, g, e'⟩ := hk.made sk pk (List.mem_of_getElem? m)
      obtain rfl : ck = ck' := by
        by_contra n
        exact b (.inr (.inr ⟨ck, List.mem_append_left _ hc, ck', hL.cks c, by rw [e', e], n⟩))
      rw [hl.keyOf _ _ _ _ m g]
    · exact hk.own (mt hL.bad b) _ _ _ _ a f
  · rintro ck rfl
    exact ⟨⟨by simp, by simp, (e4 _ rfl).1⟩, (e4 _ rfl).2⟩

include hl hk in
theorem may_key {src r} (h : May H (keyCall U (.srv (.key src)) (k, L)) (r, k', L')) :
    KeyInv H k' ∧ Later k k' ∧ ∃ o, k'.servers.keys = k.servers.keys ++ [o] ∧
      r.2 = o.map (fun o => (o.2, S.ref o.1)) ∧ ∀ a, o = some a → Used k (S.ref a.1) → k'.Bad := by
  replace h := may_bind.1 h; obtain ⟨⟨⟨r, sv⟩, L₁⟩, h, e⟩ := h
  replace e := may_bind.1 e; obtain ⟨ck, hc, e⟩ := e
  cases may_pure.1 e
  have key : (∀ e ∈ sv.masters, e.2 ∈ S.master.support) ∧ ∃ o, sv.keys = k.servers.keys ++ [o] ∧
      r.2 = o.map (fun o => (o.2, S.ref o.1)) ∧ ∀ a, o = some a → Made S H a.1 a.2 := by
    replace h := may_bind.1 (may_logged h); obtain ⟨⟨seed, s⟩, h, e⟩ := h
    have : s.keys = k.servers.keys ∧ (∀ e ∈ s.masters, e.2 ∈ S.master.support) ∧
        ∀ a, seed = some a → a ∈ S.seed.support := by
      rcases src with _ | ⟨j, l⟩
      · replace h := may_map.1 h; obtain ⟨a, h, e⟩ := h
        cases e; exact ⟨rfl, hk.masters, by simpa [May] using h⟩
      · simp only [Scheme.newSeed] at h
        split at h
        · cases may_pure.1 h; exact ⟨rfl, hk.masters, by simp⟩
        replace h := may_bind.1 h; obtain ⟨⟨m, ms⟩, h, e⟩ := h
        replace e := may_bind.1 e; obtain ⟨a, ha, e⟩ := e
        cases may_pure.1 e
        have : m ∈ S.master.support ∧ ∀ e ∈ ms, e.2 ∈ S.master.support := by
          rcases mem_support_ro (fun _ => S.master) (q := j) (L := k.servers.masters) (o := (m, ms))
            (by simpa [May] using h) with ⟨a, b⟩ | ⟨-, a, b⟩
          · obtain rfl : ms = _ := b; exact ⟨hk.masters _ (Log.mem_of_get a), hk.masters⟩
          · obtain rfl : ms = ⟨j, m⟩ :: k.servers.masters := b; exact ⟨a, by simpa using ⟨a, hk.masters⟩⟩
        obtain ⟨a', b, g⟩ := hl.derive m this.1 l
        cases Gives.eq g ha
        exact ⟨rfl, this.2, by simpa using b⟩
    rcases seed with _ | seed
    · cases may_pure.1 e; exact ⟨this.2.1, none, by simp [this.1], rfl, by simp⟩
    replace e := may_bind.1 e; obtain ⟨⟨l, o⟩, g, e⟩ := e
    cases may_pure.1 e
    exact ⟨this.2.1, o, by simp [this.1], rfl, by rintro a rfl; exact ⟨seed, this.2.2 _ rfl, l, g⟩⟩
  obtain ⟨hm, o, e, er, ho⟩ := key
  have stale : ∀ a, o = some a → Used k (S.ref a.1) → Keys.Bad { k with
      servers := sv, cks := ck.toList ++ k.cks
      stale := k.stale ∨ ∃ a ∈ r.2, a.2 ∈ k.seen.map Prod.fst ∨ findRef S k.servers.keys a.2 ≠ none } := by
    rintro a rfl u; exact .inl (.inr ⟨_, er, u⟩)
  have hL : Later k { k with
      servers := sv, cks := ck.toList ++ k.cks
      stale := k.stale ∨ ∃ a ∈ r.2, a.2 ∈ k.seen.map Prod.fst ∨ findRef S k.servers.keys a.2 ≠ none } := by
    refine ⟨e ▸ List.prefix_append .., .refl _, List.subset_append_right .., .refl _, .inl,
      fun b x u => ?_⟩
    simp only [e, findRef_append]
    rcases o with _ | a
    · simp
    · have : S.ref a.1 ≠ x := fun n => b (stale a rfl (n ▸ u))
      simp [this]
  refine ⟨⟨hm, fun sk pk a => ?_, fun a ha => ?_, fun b i sk pk a => ?_, fun b x K sk i a f => ?_⟩,
    hL, o, e, er, stale⟩
  · rcases List.mem_append.1 (e ▸ a) with a | a
    · obtain ⟨m, l, ck, c, g⟩ := hk.made sk pk a
      exact ⟨m, l, ck, hL.cks c, g⟩
    · obtain rfl : o = some (sk, pk) := by simpa [eq_comm] using a
      obtain ⟨s, hs, l, g⟩ := ho _ rfl
      obtain ⟨l', ck', g', e'⟩ := hl.honest.loads s hs l sk pk g
      rw [er] at hc
      replace hc := may_map.1 hc; obtain ⟨_, hc, rfl⟩ := hc
      cases Gives.eq g' hc
      exact ⟨ho _ rfl, l', ck', by simp, g', e'⟩
  · obtain ⟨l, r, ck, c, g⟩ := hk.valid a ha
    exact ⟨l, r, ck, hL.cks c, g⟩
  · simp only [e] at a
    by_cases hi : i < k.servers.keys.length
    · rw [List.getElem?_append_left hi] at a
      have := hk.first (mt hL.bad b) i sk pk a
      rw [hL.find b _ (.inr (by simp [this])), this]
    · rw [List.getElem?_append_right (not_lt.1 hi)] at a
      obtain ⟨hi', a⟩ := List.getElem?_eq_some_iff.1 a
      obtain rfl : i = k.servers.keys.length := by simp at hi'; omega
      obtain rfl : o = some (sk, pk) := by simpa using a
      have : findRef S k.servers.keys (S.ref sk) = none := by
        by_contra n; exact b (stale _ rfl (.inr n))
      simp [e, findRef_append, this]
  · rw [hL.find b _ (.inl (List.mem_map_of_mem (f := Prod.fst) a))] at f
    exact hk.own (mt hL.bad b) _ _ _ _ a f

end Sylvanite.Final.Uc
