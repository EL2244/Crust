import Moulin.Proof.Majority.Link.FirmScribeDefs
noncomputable section
namespace Moulin.Proof.Real.Firm.Scribe
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.FirmUp (Book Plea Entry taken)
open Moulin.Proof.Box (X)
variable {G : Setup} {s s' : State G} {n : Notes G} {F : ℕ → Run G → Prop} {l : Book} {c : ℕ} {a b : Request G}

theorem led_same (hr : s'.runs = s.runs) (hw : s'.requests[c]? = s.requests[c]?) : s'.led c = s.led c := by
  simp only [State.led, hr, hw]
theorem cook_congr {n' : Notes G} (ho : n'.order = n.order)
    (h : ∀ c ∈ n.order, (s'.led c).elim [] (sheet n'.ties F c) = (s.led c).elim [] (sheet n.ties F c)) :
    cook s' n' F = cook s n F := by rw [cook, ho]; exact List.flatMap_congr h
theorem kept_init : Kept (State.init : State G) .empty (fun _ _ => False) [] :=
  ⟨rfl, fun _ _ => nofun, nofun, fun c h => by simp [Notes.empty] at h, rfl⟩
namespace Kept
variable (K : Kept s n F l)
include K
theorem members (hr : s'.runs = s.runs) (hw : s'.requests = s.requests) (hp : ∀ r j, Pooled (n.ties r j) (s'.place r j).stage) :
    Kept s' n F l :=
  ⟨hr ▸ K.runs, hp, hr ▸ hw ▸ K.waves, fun c h => by rw [Turned, hw]; exact K.turned c h,
    K.book.trans (cook_congr rfl fun c _ => by rw [led_same hr (by rw [hw])]).symm⟩
theorem same (hr : s'.runs = s.runs) (hw : s'.requests = s.requests) (hm : s'.place = s.place) : Kept s' n F l :=
  K.members hr hw (hm ▸ K.pools)
theorem put_pools {r j} {m : PartyRun G} (h : Pooled (n.ties r j) m.stage) (r' j') :
    Pooled (n.ties r' j') ((s.put r j m).place r' j').stage := by
  simp only [State.put]
  by_cases e : r' = r
  · subst e
    rw [update_self]
    by_cases e : j' = j
    · subst e; rwa [update_self]
    · rw [update_of_ne e]; exact K.pools _ _
  · rw [update_of_ne e]; exact K.pools _ _
theorem put {r j} {m : PartyRun G} (h : Pooled (n.ties r j) m.stage) (hr : s'.runs = s.runs) (hw : s'.requests = s.requests)
    (hm : s'.place = (s.put r j m).place) : Kept s' n F l := K.members hr hw (hm ▸ K.put_pools h)
theorem append (hr : s'.runs = s.runs) (hw : s'.requests = s.requests ++ [b]) (hm : s'.place = s.place)
    (hb : b.run < s.runs.length ∧ Shaped (n.ties b.run b.party) b) : Kept s' n F l := by
  have old {c} (h : Turned s c) : s'.requests[c]? = s.requests[c]? := by
    obtain ⟨a, ha, -⟩ := h
    rw [hw, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1]
  refine ⟨hr ▸ K.runs, hm ▸ K.pools, fun a ha => ?_, fun c h => ?_, K.book.trans (cook_congr rfl fun c h => ?_).symm⟩
  · rw [hw, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    exacts [hr ▸ K.waves a ha, hr ▸ hb]
  · rw [Turned, old (K.turned c h)]; exact K.turned c h
  · rw [led_same hr (old (K.turned c (.inl h)))]
theorem set (ha : s.requests[c]? = some a) (hr : s'.runs = s.runs) (hw : s'.requests = s.requests.set c b) (hm : s'.place = s.place)
    (e : b.party = a.party ∧ b.run = a.run) (hb : Shaped (n.ties a.run a.party) b)
    (late : (∀ ts, a.attempts ≠ .two ts) → (∀ ts, b.attempts ≠ .two ts) ∧ ∀ u, sheet n.ties F c (u, b) = sheet n.ties F c (u, a)) :
    Kept s' n F l := by
  have hc := (List.getElem?_eq_some_iff.1 ha).1
  have new : s'.requests[c]? = some b := by rw [hw, List.getElem?_set_self hc]
  have old {k} (h : k ≠ c) : s'.requests[k]? = s.requests[k]? := by rw [hw, List.getElem?_set_ne h.symm]
  have was (h : Turned s c) : ∀ ts, a.attempts ≠ .two ts := by
    obtain ⟨a', ha', h⟩ := h
    rwa [Option.some.inj (ha.symm.trans ha')]
  refine ⟨hr ▸ K.runs, hm ▸ K.pools, fun x hx => ?_, fun k h => ?_, K.book.trans (cook_congr rfl fun k h => ?_).symm⟩
  · rcases List.mem_or_eq_of_mem_set (hw ▸ hx) with hx | rfl
    · exact hr ▸ K.waves x hx
    · rw [e.1, e.2, hr]; exact ⟨(K.waves a (List.mem_of_getElem? ha)).1, hb⟩
  · by_cases hk : k = c
    · subst hk; exact ⟨b, new, (late (was (K.turned k h))).1⟩
    · rw [Turned, old hk]; exact K.turned k h
  · by_cases hk : k = c
    · subst hk
      simp only [State.led, new, ha, hr, e.1, e.2, Option.bind_some]
      cases s.runs[a.run]? with
      | none => rfl
      | some u =>
        simp only [Option.bind_some]
        split_ifs
        exacts [(late (was (K.turned k (.inl h)))).2 u, rfl]
    · rw [led_same hr (old hk)]
theorem began {τ} {r : Firsts G × State G} (h : Began τ s r) : Kept r.2 (if r.1.isSome then n.began τ else n) F l := by
  rcases h with ⟨e, e'⟩ | ⟨e, u, m, hr, hw, hm, hp⟩
  · rw [e, e']; exact K
  rw [if_pos e]
  have tie {a} (ha : a ∈ s.requests) : (n.began τ).ties a.run = n.ties a.run :=
    update_of_ne (K.runs ▸ (K.waves a ha).1.ne) ..
  refine ⟨by rw [hr, List.length_append, ← K.runs]; rfl, fun r j => ?_, fun a ha => ?_, fun c h => ?_,
    K.book.trans (cook_congr (n' := n.began τ) (n := n) rfl fun c _ => ?_).symm⟩
  · simp only [hm, Notes.began, K.runs]
    by_cases e : r = s.runs.length
    · subst e; simpa only [update_self] using hp j
    · simpa only [update_of_ne e] using K.pools r j
  · rw [hw] at ha
    rw [tie ha, hr, List.length_append]
    exact ⟨Nat.lt_add_right _ (K.waves a ha).1, (K.waves a ha).2⟩
  · rw [Turned, hw]; exact K.turned c h
  · simp only [State.led, hw]
    cases e : s.requests[c]? with
    | none => exact (rfl : ([] : Book) = [])
    | some a =>
      have ha := List.mem_of_getElem? e
      simp only [Option.bind_some, hr, List.getElem?_append_left (K.waves a ha).1]
      cases s.runs[a.run]? with
      | none => exact (rfl : ([] : Book) = [])
      | some u =>
        simp only [Option.bind_some]
        split_ifs
        · simp only [Option.elim, sheet, tie ha]
        · exact (rfl : ([] : Book) = [])
theorem ordered (h : Turned s c) : Kept s { n with order := n.order ++ [c] } F (l ++ (s.led c).elim [] (sheet n.ties F c)) :=
  ⟨K.runs, K.pools, K.waves, fun k e => by
    rcases e with e | e
    · rcases List.mem_append.1 e with e | e
      exacts [K.turned k (.inl e), List.mem_singleton.1 e ▸ h]
    · exact K.turned k (.inr e), by rw [K.book]; simp only [cook, List.flatMap_append, List.flatMap_singleton]⟩
theorem counted (h : Turned s c) (B : Run G → Prop) (p : Entry → Prop) {l'}
    (hl : ∀ u a, s.led c = some (u, a) → (∀ e ∈ sheet n.ties F c (u, a), p e ↔ (a.picks e.i).isSome) ∧
      l' = if B u then l.map fun e => if e.c = c ∧ p e then { e with counted := true } else e else l)
    (hn : s.led c = none → l' = l) : Kept s n (fun k u => F k u ∨ k = c ∧ B u) l' := by
  refine ⟨K.runs, K.pools, K.waves, fun k e => ?_, ?_⟩
  · rcases e with e | ⟨u, e | ⟨rfl, -⟩⟩
    exacts [K.turned k (.inl e), K.turned k (.inr ⟨u, e⟩), h]
  have off {k} (hk : k ≠ c) (x) : sheet n.ties (fun k u => F k u ∨ k = c ∧ B u) k x = sheet n.ties F k x := by
    simp only [sheet, hk, false_and, or_false]
  have at_k {k x e} (he : e ∈ sheet n.ties F k x) : e.c = k := by
    obtain ⟨i, -, he⟩ := List.mem_filterMap.1 he
    split_ifs at he
    cases he; rfl
  cases e : s.led c with
  | none =>
    rw [hn e, K.book]
    refine List.flatMap_congr fun k _ => ?_
    by_cases hk : k = c
    · rw [hk, e]; rfl
    · rw [funext (off hk)]
  | some x =>
    obtain ⟨hp, rfl⟩ := hl x.1 x.2 e
    rw [K.book]
    split_ifs with hB
    · rw [cook, List.map_flatMap]
      refine List.flatMap_congr fun k _ => ?_
      by_cases hk : k = c
      · subst hk
        rw [e, Option.elim, Option.elim, List.map_congr_left
          (g := fun e => if (x.2.picks e.i).isSome then { e with counted := true } else e)
          fun e he => by simp only [at_k he, true_and, hp e he]]
        rw [sheet, sheet, List.map_filterMap]
        refine congrArg (List.filterMap · _) (funext fun i => ?_)
        split_ifs
        · by_cases hi : (x.2.picks i).isSome <;> simp [hi, hB]
        · rfl
      · rw [funext (off hk)]
        cases s.led k with
        | none => rfl
        | some y => exact (List.map_congr_left fun e he => if_neg fun z => hk ((at_k he).symm.trans z.1)).trans (List.map_id' _)
    · refine List.flatMap_congr fun k _ => ?_
      by_cases hk : k = c
      · rw [hk, e]; simp only [Option.elim, sheet, hB, and_false, or_false]
      · rw [funext (off hk)]
end Kept
end Moulin.Proof.Real.Firm.Scribe
