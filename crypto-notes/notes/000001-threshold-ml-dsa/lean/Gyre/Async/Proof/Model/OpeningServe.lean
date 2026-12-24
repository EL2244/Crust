import Gyre.Async.Statement.Model.Attempts

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A]
variable {c : Ctx K A P}

def Compat (ms ms' : List ℕ) : Prop := ∀ (i m m' : ℕ), ms[i]? = some m → ms'[i]? = some m' → m = m'

theorem take_eq_of_compat {ms ms' : List ℕ} (hc : Compat ms ms') {j : ℕ} (h : j ≤ ms.length)
    (h' : j ≤ ms'.length) : ms.take j = ms'.take j := by
  apply List.ext_getElem (by simp only [List.length_take]; omega)
  intro i h1 h2
  simp only [List.length_take] at h1 h2
  simp only [List.getElem_take]
  exact hc i _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))

theorem eq_of_compat {ms ms' : List ℕ} (hc : Compat ms ms') (h : ms.length = ms'.length) : ms = ms' :=
  List.ext_getElem h fun i h1 h2 => hc i _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)

theorem prefix_of_compat {ms ms' : List ℕ} (hc : Compat ms ms') (h : ms.length ≤ ms'.length) : ms <+: ms' := by
  have e := take_eq_of_compat hc (le_refl _) h
  rw [List.take_of_length_le (le_refl _)] at e
  exact ⟨ms'.drop ms.length, by
    conv_lhs => rw [e]
    rw [List.length_take, Nat.min_eq_left h, List.take_append_drop]⟩

theorem get_of_prefix {ms ms' : List ℕ} (hp : ms <+: ms') {i : ℕ} (h : i < ms.length) : ms'[i]? = ms[i]? := by
  obtain ⟨t, rfl⟩ := hp
  exact List.getElem?_append_left h

theorem compat_of_prefix {ms ms' : List ℕ} (hp : ms <+: ms') : Compat ms ms' := by
  intro i m m' h h'
  rw [get_of_prefix hp (List.getElem?_eq_some_iff.1 h).1, h] at h'
  exact Option.some.inj h'

section Agree

variable {F : Faults} {s : Sid P A} {η : Shape} {V V' : Step → List A} {L : List ℕ}

def Both (V V' : Step → List A) (l l' : List Step) : Prop := ∀ u ∈ l, u ∈ l' → V u = V' u

theorem Both.mono {l l' m m' : List Step} (h : Both V V' l l') (hm : ∀ u ∈ m, u ∈ l) (hm' : ∀ u ∈ m', u ∈ l') :
    Both V V' m m' := fun u hu hu' => h u (hm u hu) (hm' u hu')

theorem valsOn_congr {sts : List Step} (h : ∀ u ∈ sts, V u = V' u) : valsOn V sts = valsOn V' sts :=
  List.map_congr_left fun u hu => by rw [h u hu]

theorem liveAttempts_congr (h : ∀ u ∈ c.preSteps s η, V u = V' u) : c.liveAttempts s η V = c.liveAttempts s η V' := by
  unfold Ctx.liveAttempts
  rw [valsOn_congr h]

theorem test_congr {r : ℕ} (h : Both V V' (c.testReads s η V r) (c.testReads s η V' r)) :
    c.voided s η V r = c.voided s η V' r ∧ c.accepted F s η V r = c.accepted F s η V' r ∧
      c.testReads s η V r = c.testReads s η V' r := by
  have hv : c.voided s η V r = c.voided s η V' r := by
    unfold Ctx.voided
    rw [valsOn_congr fun u hu => h u (List.mem_append_left _ hu) (List.mem_append_left _ hu)]
  refine ⟨hv, ?_, by unfold Ctx.testReads; rw [hv]⟩
  unfold Ctx.accepted
  cases e : c.voided s η V' r
  · have k : ∀ u ∈ c.circ.reads s η (.lam r), V u = V' u := fun u hu =>
      h u (List.mem_append_right _ (by simp [hv, e, hu])) (List.mem_append_right _ (by simp [e, hu]))
    rw [hv, e, valsOn_congr k]
  · rw [hv, e]
    rfl

theorem mem_attemptSetAttempts {k r : ℕ} : r ∈ c.attemptSetAttempts L k ↔ r ∈ L ∧ c.attemptSetOf L r = k := by
  simp [Ctx.attemptSetAttempts]

theorem picked_congr {r : ℕ} (hr : c.accepted F s η V r = c.accepted F s η V' r)
    (h : ∀ r' ∈ c.attemptSetAttempts L (c.attemptSetOf L r), r' < r → c.accepted F s η V r' = c.accepted F s η V' r') :
    c.picked F s η L V r = c.picked F s η L V' r := by
  unfold Ctx.picked
  rw [hr]
  congr 2
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine forall₂_congr fun r' hr' => ?_
  by_cases k : r ≤ r'
  · simp [k]
  · rw [h r' hr' (by omega)]

theorem attemptResult_congr {m r : ℕ} (h : ∀ u ∈ Step.lam r :: c.circ.reads s η (.lam r), V u = V' u) :
    c.attemptResult s η m V r = c.attemptResult s η m V' r := by
  unfold Ctx.attemptResult
  rw [valsOn_congr h]

theorem result_settles {r : ℕ} (hp : c.picked F s η L V r = true) :
    ∀ u ∈ Step.lam r :: c.circ.reads s η (.lam r), u ∈ c.settleReads F s η L V r := by
  have hv : c.voided s η V r = false := by
    simp only [Ctx.picked, Ctx.accepted, Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact hp.1.1
  intro u hu
  rcases List.mem_cons.1 hu with rfl | hu
  · exact List.mem_append_right _ (by simp [hp])
  · exact List.mem_append_left _ (List.mem_append_right _ (by simp [hv, hu]))

theorem settle_congr {k : ℕ}
    (h : ∀ r ∈ c.attemptSetAttempts L k, Both V V' (c.settleReads F s η L V r) (c.settleReads F s η L V' r)) :
    (∀ r ∈ c.attemptSetAttempts L k, c.settleReads F s η L V r = c.settleReads F s η L V' r) ∧
      ∀ m, c.attemptSetSigns F s η L V m k = c.attemptSetSigns F s η L V' m k := by
  have ht : ∀ r ∈ c.attemptSetAttempts L k, _ := fun r hr => test_congr (F := F)
    ((h r hr).mono (fun u hu => List.mem_append_left _ hu) fun u hu => List.mem_append_left _ hu)
  have hp : ∀ r ∈ c.attemptSetAttempts L k, c.picked F s η L V r = c.picked F s η L V' r := fun r hr =>
    picked_congr (ht r hr).2.1 fun r' hr' _ => (ht r' ((mem_attemptSetAttempts.1 hr).2 ▸ hr')).2.1
  have hs : ∀ r ∈ c.attemptSetAttempts L k, c.settleReads F s η L V r = c.settleReads F s η L V' r := fun r hr => by
    unfold Ctx.settleReads
    rw [(ht r hr).2.2, hp r hr]
  refine ⟨hs, fun m => ?_⟩
  unfold Ctx.attemptSetSigns
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  refine exists_congr fun r => and_congr_right fun hr => ?_
  rw [← hp r hr]
  cases e : c.picked F s η L V r
  · simp
  · rw [attemptResult_congr fun u hu => h r hr u (result_settles e u hu) (hs r hr ▸ result_settles e u hu)]

theorem mem_earlier {k r : ℕ} {u : Step} (hr : r ∈ L) (hk : c.attemptSetOf L r < k) (hu : u ∈ c.settleReads F s η L V r) :
    u ∈ c.earlierReads F s η L V k :=
  List.mem_flatMap.2 ⟨r, List.mem_filter.2 ⟨hr, by simpa using hk⟩, hu⟩

theorem earlier_congr {k k' : ℕ} (hk : k ≤ k')
    (h : Both V V' (c.earlierReads F s η L V k) (c.earlierReads F s η L V' k')) :
    c.earlierReads F s η L V k = c.earlierReads F s η L V' k ∧
      ∀ a < k, ∀ m, c.attemptSetSigns F s η L V m a = c.attemptSetSigns F s η L V' m a := by
  have hw : ∀ a < k, _ := fun a ha => settle_congr (F := F) (k := a) fun r hr =>
    h.mono (fun u hu => mem_earlier (mem_attemptSetAttempts.1 hr).1 (by rw [(mem_attemptSetAttempts.1 hr).2]; exact ha) hu)
      fun u hu => mem_earlier (mem_attemptSetAttempts.1 hr).1 (by rw [(mem_attemptSetAttempts.1 hr).2]; omega) hu
  refine ⟨?_, fun a ha => (hw a ha).2⟩
  unfold Ctx.earlierReads
  refine List.flatMap_congr fun r hr => ?_
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hr
  exact (hw _ (by simpa using h2)).1 r (mem_attemptSetAttempts.2 ⟨h1, rfl⟩)

end Agree

section Serves

variable {F : Faults} {s : Sid P A} {η : Shape} {f f' : ℕ → Option ℕ} {V V' : Step → List A} {L : List ℕ}

theorem serves_succ {k j : ℕ} (h : c.serves F s η f L V (k + 1) = some j) :
    ∃ a m, c.serves F s η f L V k = some a ∧ f a = some m ∧
      j = if c.attemptSetSigns F s η L V m k then a + 1 else a := by
  simp only [Ctx.serves, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, m, hm, rfl⟩ := h
  exact ⟨a, m, ha, hm, rfl⟩

theorem serves_pos : ∀ {k j : ℕ}, c.serves F s η f L V k = some j → 1 ≤ j
  | 0, j, h => by
    simp only [Ctx.serves, Option.some.injEq] at h
    omega
  | k + 1, j, h => by
    obtain ⟨a, m, ha, -, rfl⟩ := serves_succ h
    have := serves_pos ha
    split_ifs <;> omega

theorem serves_mono {k' k j : ℕ} (h : c.serves F s η f L V k = some j) (hk : k' ≤ k) :
    ∃ j', c.serves F s η f L V k' = some j' ∧ j' ≤ j := by
  induction k generalizing j with
  | zero =>
    obtain rfl : k' = 0 := by omega
    exact ⟨j, h, le_refl _⟩
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · obtain ⟨a, m, ha, -, rfl⟩ := serves_succ h
      obtain ⟨j', h1, h2⟩ := ih ha (by omega)
      exact ⟨j', h1, by split_ifs <;> omega⟩
    · exact ⟨j, h, le_refl _⟩

theorem serves_agree (hf : ∀ i m m', f i = some m → f' i = some m' → m = m') : ∀ {k j j' : ℕ},
    (∀ a < k, ∀ m, c.attemptSetSigns F s η L V m a = c.attemptSetSigns F s η L V' m a) →
    c.serves F s η f L V k = some j → c.serves F s η f' L V' k = some j' → j = j'
  | 0, j, j', _, h, h' => by
    simp only [Ctx.serves, Option.some.injEq] at h h'
    omega
  | k + 1, j, j', hv, h, h' => by
    obtain ⟨a, m, ha, hm, rfl⟩ := serves_succ h
    obtain ⟨a', m', ha', hm', rfl⟩ := serves_succ h'
    obtain rfl : a = a' := serves_agree hf (fun b hb => hv b (by omega)) ha ha'
    obtain rfl : m = m' := hf a m m' hm hm'
    rw [hv k (by omega)]

theorem serves_ext : ∀ {k j : ℕ}, c.serves F s η f L V k = some j → (∀ i, 1 ≤ i → i ≤ j → f' i = f i) →
    (∀ a < k, ∀ m, c.attemptSetSigns F s η L V m a = c.attemptSetSigns F s η L V' m a) → c.serves F s η f' L V' k = some j
  | 0, j, h, _, _ => h
  | k + 1, j, h, hf, hv => by
    obtain ⟨a, m, ha, hm, rfl⟩ := serves_succ h
    have hle : a ≤ (if c.attemptSetSigns F s η L V m k then a + 1 else a) := by split_ifs <;> omega
    have ha' := serves_ext ha (fun i h1 h2 => hf i h1 (le_trans h2 hle)) fun b hb => hv b (by omega)
    have e : f' a = some m := (hf a (serves_pos ha) hle).trans hm
    simp only [Ctx.serves, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    exact ⟨a, ha', m, e, by rw [hv k (by omega)]⟩

theorem serves_unsigned {k k' j : ℕ} (h : c.serves F s η f L V k = some j) (h' : c.serves F s η f L V k' = some j)
    (hk : k < k') : ∃ m, f j = some m ∧ c.attemptSetSigns F s η L V m k = false := by
  obtain ⟨j', h1, h2⟩ := serves_mono h' (show k + 1 ≤ k' from hk)
  obtain ⟨a, m, ha, hm, rfl⟩ := serves_succ h1
  obtain rfl : a = j := Option.some.inj (ha.symm.trans h)
  refine ⟨m, hm, ?_⟩
  cases e : c.attemptSetSigns F s η L V m k with
  | false => rfl
  | true =>
    simp only [e, if_true] at h2
    omega

end Serves

theorem needs_msg_iff {st : Step} : st.needs = some .msg ↔ ∃ r, st.attemptNo = some r := by
  constructor
  · intro h
    cases st
    all_goals first | exact ⟨_, rfl⟩ | cases h
  · rintro ⟨r, h⟩
    cases st
    all_goals first | rfl | cases h

theorem attempt_le_of_rank {m : ℕ} {st u : Step} {r r' : ℕ} (hs : st.attemptNo = some r) (hu : u.attemptNo = some r')
    (h : u.rank m < st.rank m) : r' ≤ r := by
  have key : ∀ {v : Step} {a : ℕ}, v.attemptNo = some a → m + 3 * a ≤ v.rank m ∧ v.rank m ≤ m + 3 * a + 2 := by
    intro v a hv
    cases v
    case w b =>
      obtain rfl : b = a := Option.some.inj hv
      exact ⟨le_refl _, Nat.le_add_right _ _⟩
    case psi b =>
      obtain rfl : b = a := Option.some.inj hv
      exact ⟨Nat.le_succ _, Nat.add_le_add_left (by decide) _⟩
    case lam b =>
      obtain rfl : b = a := Option.some.inj hv
      exact ⟨Nat.le_add_right _ _, le_refl _⟩
    all_goals cases hv
  have k1 := key hs
  have k2 := key hu
  omega

theorem idxOf_mono : ∀ {L : List ℕ}, L.Pairwise (· < ·) → ∀ {a b : ℕ}, b ∈ L → b ≤ a → L.idxOf b ≤ L.idxOf a
  | [], _, _, _, hb, _ => by simp at hb
  | y :: L, hL, a, b, hb, hab => by
    by_cases e : y = b
    · subst e
      simp
    · have hb' : b ∈ L := (List.mem_cons.1 hb).resolve_left (Ne.symm e)
      have hlt := (List.pairwise_cons.1 hL).1 b hb'
      rw [List.idxOf_cons_ne _ e, List.idxOf_cons_ne _ (show y ≠ a by omega)]
      exact Nat.succ_le_succ (idxOf_mono (List.pairwise_cons.1 hL).2 hb' hab)

section Needs

variable {s : Sid P A} {η : Shape} {f f' : ℕ → Option ℕ} {V V' : Step → List A}

theorem attemptSetOf_mono {a b : ℕ} (hb : b ∈ c.liveAttempts s η V) (hab : b ≤ a) :
    c.attemptSetOf (c.liveAttempts s η V) b ≤ c.attemptSetOf (c.liveAttempts s η V) a :=
  Nat.div_le_div_right (idxOf_mono (List.pairwise_lt_range.filter _) hb hab)

theorem needList_attempt {st : Step} {r : ℕ} (hr : st.attemptNo = some r) : c.needList Faults.none s η V st =
    c.preSteps s η ++ c.circ.reads s η st ++ c.pickReads s η (c.liveAttempts s η V) V st ++
      c.earlierReads Faults.none s η (c.liveAttempts s η V) V (c.attemptSetOf (c.liveAttempts s η V) r) := by
  simp only [Ctx.needList, hr, Faults.none, Bool.false_eq_true, if_false]

theorem needList_other {F : Faults} {st : Step} (hr : st.attemptNo = none) :
    c.needList F s η V st = c.circ.reads s η st := by
  simp only [Ctx.needList, hr]

theorem servedBy_attempt {st : Step} {r j : ℕ} (hr : st.attemptNo = some r) : c.servedBy Faults.none s η f V st = some j ↔
    c.runsAttempt Faults.none s η (c.liveAttempts s η V) V st = true ∧
      c.serves Faults.none s η f (c.liveAttempts s η V) V (c.attemptSetOf (c.liveAttempts s η V) r) = some j := by
  simp [Ctx.servedBy, hr, Faults.none]

theorem servedBy_other {F : Faults} {st : Step} (hr : st.attemptNo = none) : c.servedBy F s η f V st = some 0 := by
  simp only [Ctx.servedBy, hr]

theorem live_of_runs {L : List ℕ} {st : Step} {r : ℕ} (hr : st.attemptNo = some r)
    (h : c.runsAttempt Faults.none s η L V st = true) : r ∈ L := by
  cases st <;> simp_all [Step.attemptNo, Ctx.runsAttempt, Ctx.looseAttempt, Faults.none]

theorem reads_needs {F : Faults} {st u : Step} (h : u ∈ c.circ.reads s η st) : u ∈ c.needList F s η V st := by
  unfold Ctx.needList
  split
  · exact h
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem pre_needs {st u : Step} {r : ℕ} (hr : st.attemptNo = some r) (h : u ∈ c.preSteps s η) :
    u ∈ c.needList Faults.none s η V st := by
  rw [needList_attempt hr]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem earlier_needs {st u : Step} {r : ℕ} (hr : st.attemptNo = some r)
    (h : u ∈ c.earlierReads Faults.none s η (c.liveAttempts s η V) V (c.attemptSetOf (c.liveAttempts s η V) r)) :
    u ∈ c.needList Faults.none s η V st := by
  rw [needList_attempt hr]
  exact List.mem_append_right _ h

theorem test_needs {u : Step} {r r' : ℕ}
    (hr' : r' ∈ c.attemptSetAttempts (c.liveAttempts s η V) (c.attemptSetOf (c.liveAttempts s η V) r)) (hle : r' ≤ r)
    (h : u ∈ c.testReads s η V r') : u ∈ c.needList Faults.none s η V (.lam r) := by
  rw [needList_attempt rfl]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨r', List.mem_filter.2 ⟨hr', by simpa using hle⟩, h⟩))

theorem needs_cases {st u : Step} (h : u ∈ c.needList Faults.none s η V st) :
    u ∈ c.circ.reads s η st ∨ ∃ r, st.attemptNo = some r ∧ (u ∈ c.preSteps s η ∨ ∃ r' ∈ c.liveAttempts s η V,
      c.attemptSetOf (c.liveAttempts s η V) r' ≤ c.attemptSetOf (c.liveAttempts s η V) r ∧
        (u = .lam r' ∨ u ∈ c.circ.reads s η (.psi r') ∨ u ∈ c.circ.reads s η (.lam r'))) := by
  have test : ∀ {r'}, u ∈ c.testReads s η V r' → u ∈ c.circ.reads s η (.psi r') ∨ u ∈ c.circ.reads s η (.lam r') := by
    intro r' k
    rcases List.mem_append.1 k with k | k
    · exact Or.inl k
    · split_ifs at k
      · simp at k
      · exact Or.inr k
  cases hr : st.attemptNo with
  | none =>
    rw [needList_other hr] at h
    exact Or.inl h
  | some r =>
    rw [needList_attempt hr] at h
    rcases List.mem_append.1 h with g | g
    · rcases List.mem_append.1 g with g1 | g2
      · rcases List.mem_append.1 g1 with g3 | g3
        · exact Or.inr ⟨r, rfl, Or.inl g3⟩
        · exact Or.inl g3
      · cases st with
        | lam a =>
          obtain rfl : a = r := Option.some.inj hr
          obtain ⟨r', h1, h2⟩ := List.mem_flatMap.1 g2
          obtain ⟨h3, h4⟩ := mem_attemptSetAttempts.1 (List.mem_filter.1 h1).1
          exact Or.inr ⟨a, rfl, Or.inr ⟨r', h3, h4.le, Or.inr (test h2)⟩⟩
        | _ => simp [Ctx.pickReads] at g2
    · obtain ⟨r', h1, h2⟩ := List.mem_flatMap.1 g
      obtain ⟨h3, h4⟩ := List.mem_filter.1 h1
      refine Or.inr ⟨r, rfl, Or.inr ⟨r', h3, le_of_lt (by simpa using h4), ?_⟩⟩
      rcases List.mem_append.1 h2 with k | k
      · exact Or.inr (test k)
      · split_ifs at k
        · exact Or.inl (List.mem_singleton.1 k)
        · simp at k

theorem pre_plain {u : Step} (h : u ∈ c.preSteps s η) : u.attemptNo = none ∧ u.needs = none := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
  exact ⟨rfl, rfl⟩

theorem needs_needs (hG : c.Good) {st u : Step} (h : u ∈ c.needList Faults.none s η V st) :
    u.needs = none ∨ u.needs = st.needs := by
  rcases needs_cases h with h | ⟨a, ha, h | ⟨b, -, -, h⟩⟩
  · exact (hG.reads_lower s η st u h).2.2
  · exact Or.inl (pre_plain h).2
  · rw [needs_msg_iff.2 ⟨a, ha⟩]
    rcases h with rfl | h | h
    · exact Or.inr rfl
    · exact (hG.reads_lower s η _ u h).2.2
    · exact (hG.reads_lower s η _ u h).2.2

theorem needs_attemptSet (hG : c.Good) {st u : Step} {b : ℕ} (h : u ∈ c.needList Faults.none s η V st)
    (hu : u.attemptNo = some b) (hb : b ∈ c.liveAttempts s η V) :
    ∃ a, st.attemptNo = some a ∧ c.attemptSetOf (c.liveAttempts s η V) b ≤ c.attemptSetOf (c.liveAttempts s η V) a := by
  rcases needs_cases h with k | ⟨a, ha, k | ⟨r, -, hle, k⟩⟩
  · have hm := needs_msg_iff.2 ⟨b, hu⟩
    rcases needs_needs hG h with e | e
    · rw [hm] at e
      cases e
    · obtain ⟨a, ha⟩ := needs_msg_iff.1 (e.symm.trans hm)
      exact ⟨a, ha, attemptSetOf_mono hb (attempt_le_of_rank ha hu (hG.reads_lower s η st u k).2.1)⟩
  · rw [(pre_plain k).1] at hu
    cases hu
  · refine ⟨a, ha, le_trans (attemptSetOf_mono hb ?_) hle⟩
    rcases k with rfl | k | k
    · cases hu
      exact le_refl _
    · exact attempt_le_of_rank (st := .psi r) rfl hu (hG.reads_lower s η _ u k).2.1
    · exact attempt_le_of_rank (st := .lam r) rfl hu (hG.reads_lower s η _ u k).2.1

theorem live_eq {st st' : Step} {r r' : ℕ} (hr : st.attemptNo = some r) (hr' : st'.attemptNo = some r')
    (h : Both V V' (c.needList Faults.none s η V st) (c.needList Faults.none s η V' st')) :
    c.liveAttempts s η V = c.liveAttempts s η V' :=
  liveAttempts_congr fun u hu => h u (pre_needs hr hu) (pre_needs hr' hu)

theorem signs_eq {st st' : Step} {r r' : ℕ} (hr : st.attemptNo = some r) (hr' : st'.attemptNo = some r')
    (h : Both V V' (c.needList Faults.none s η V st) (c.needList Faults.none s η V' st'))
    (hle : c.attemptSetOf (c.liveAttempts s η V) r ≤ c.attemptSetOf (c.liveAttempts s η V) r') :
    c.earlierReads Faults.none s η (c.liveAttempts s η V) V (c.attemptSetOf (c.liveAttempts s η V) r) =
        c.earlierReads Faults.none s η (c.liveAttempts s η V) V' (c.attemptSetOf (c.liveAttempts s η V) r) ∧
      ∀ a < c.attemptSetOf (c.liveAttempts s η V) r, ∀ m, c.attemptSetSigns Faults.none s η (c.liveAttempts s η V) V m a =
        c.attemptSetSigns Faults.none s η (c.liveAttempts s η V) V' m a :=
  earlier_congr hle (h.mono (fun _ hu => earlier_needs hr hu) fun _ hu =>
    earlier_needs hr' (live_eq hr hr' h ▸ hu))

theorem needList_congr {st : Step}
    (h : Both V V' (c.needList Faults.none s η V st) (c.needList Faults.none s η V' st)) :
    c.needList Faults.none s η V st = c.needList Faults.none s η V' st ∧
      c.runsAttempt Faults.none s η (c.liveAttempts s η V) V st = c.runsAttempt Faults.none s η (c.liveAttempts s η V) V' st := by
  cases hr : st.attemptNo with
  | none =>
    refine ⟨by rw [needList_other hr, needList_other hr], ?_⟩
    cases st <;> first | rfl | cases hr
  | some r =>
    have hL := live_eq hr hr h
    have ht : ∀ a, st = .lam a → ∀ r' ∈ c.attemptSetAttempts (c.liveAttempts s η V) (c.attemptSetOf (c.liveAttempts s η V) a), r' ≤ a → _ :=
      fun a e r' h1 h2 => test_congr (F := Faults.none) (r := r')
        ((e ▸ h).mono (fun u hu => test_needs h1 h2 hu) fun u hu => test_needs (hL ▸ h1) h2 hu)
    constructor
    · rw [needList_attempt hr, needList_attempt hr, ← hL, (signs_eq hr hr h (le_refl _)).1]
      congr 2
      cases st
      case lam a =>
        refine List.flatMap_congr fun r' hr' => ?_
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hr'
        exact (ht a rfl r' h1 (by simpa using h2)).2.2
      all_goals rfl
    · cases st
      case psi a =>
        simp only [Ctx.runsAttempt, Ctx.looseAttempt_none, Ctx.voided]
        rw [valsOn_congr fun u hu => h u (reads_needs hu) (reads_needs hu)]
      case lam a =>
        simp only [Ctx.runsAttempt, Ctx.looseAttempt_none]
        by_cases ha : a ∈ c.liveAttempts s η V
        · rw [picked_congr (ht a rfl a (mem_attemptSetAttempts.2 ⟨ha, rfl⟩) (le_refl _)).2.1
            fun r' h1 h2 => (ht a rfl r' h1 h2.le).2.1]
        · simp [ha, Faults.none]
      all_goals rfl

theorem servedBy_agree {st : Step} {j j' : ℕ} (hf : ∀ i m m', f i = some m → f' i = some m' → m = m')
    (h : Both V V' (c.needList Faults.none s η V st) (c.needList Faults.none s η V' st))
    (k : c.servedBy Faults.none s η f V st = some j) (k' : c.servedBy Faults.none s η f' V' st = some j') :
    j = j' := by
  cases hr : st.attemptNo with
  | none =>
    rw [servedBy_other hr] at k k'
    exact Option.some.inj (k.symm.trans k')
  | some r =>
    have k2 := ((servedBy_attempt hr).1 k').2
    rw [← live_eq hr hr h] at k2
    exact serves_agree hf (signs_eq hr hr h (le_refl _)).2 ((servedBy_attempt hr).1 k).2 k2

theorem servedBy_ext {st : Step} {j : ℕ} (k : c.servedBy Faults.none s η f V st = some j)
    (hf : ∀ i, 1 ≤ i → i ≤ j → f' i = f i)
    (h : Both V V' (c.needList Faults.none s η V st) (c.needList Faults.none s η V' st)) :
    c.servedBy Faults.none s η f' V' st = some j := by
  cases hr : st.attemptNo with
  | none =>
    rw [servedBy_other hr] at k ⊢
    exact k
  | some r =>
    obtain ⟨k1, k2⟩ := (servedBy_attempt hr).1 k
    rw [servedBy_attempt hr, ← live_eq hr hr h, ← (needList_congr h).2]
    exact ⟨k1, serves_ext k2 hf (signs_eq hr hr h (le_refl _)).2⟩

end Needs

theorem lookup_mem {α β : Type} [DecidableEq α] {u : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup u = some b → (u, b) ∈ l
  | [], h => by simp at h
  | (a, b') :: l, h => by
    by_cases hu : u = a
    · subst hu
      simp at h
      simp [h]
    · have hb : (u == a) = false := by simpa using hu
      exact List.mem_cons_of_mem _ (lookup_mem (by simpa only [List.lookup, hb] using h))

theorem lookup_some {α β : Type} [DecidableEq α] {u : α} :
    ∀ {l : List (α × β)}, u ∈ l.map (·.1) → ∃ b, l.lookup u = some b
  | [], h => by simp at h
  | (a, b') :: l, h => by
    by_cases hu : u = a
    · subst hu
      exact ⟨b', by simp⟩
    · have hb : (u == a) = false := by simpa using hu
      obtain ⟨b, e⟩ := lookup_some ((List.mem_cons.1 h).resolve_left hu)
      exact ⟨b, by simpa only [List.lookup, hb] using e⟩

theorem key_mem {vals : List (Step × List A)} {y : Step × List A} (hy : y ∈ vals) : y.1 ∈ vals.map (·.1) :=
  List.mem_map_of_mem hy

theorem valsAt_mem {vals : List (Step × List A)} {u : Step} (h : u ∈ vals.map (·.1)) :
    (u, valsAt vals u) ∈ vals := by
  obtain ⟨b, e⟩ := lookup_some h
  have e' : valsAt vals u = b := by rw [valsAt, e, Option.getD_some]
  rw [e']
  exact lookup_mem e

end Opening

end Gyre.Async
