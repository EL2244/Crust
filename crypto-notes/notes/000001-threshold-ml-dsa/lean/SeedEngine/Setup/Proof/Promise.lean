import SeedEngine.Setup.Proof.Goals
/-! What the ideal step keeps, whatever calls are made. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Promise
open Finset Classical Common Setting
open Function hiding eval
open scoped ENNReal
variable {G : Setting} {α β : Type}

variable (G) in
/-- The state of the ideal step with its table. -/
abbrev St := G.Func × Tab (Draw.Ans G)
/-- The host. -/
abbrev host : (c : G.Both) → St G → PMF (c.Ans × St G) := under (ro (Draw.law G)) step
variable (G) in
/-- The first state. -/
abbrev first : St G := (⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩, fun _ => none)

theorem law_eq (p : G.Uses α) : G.func.law p = (lawWith host p (first G)).map Prod.fst := by
  simp only [Env.law, func, Env.served, Env.random, PMF.pure_map, PMF.pure_bind]; rfl

/-- The result that head, named keys and hidden keys give. -/
def made (h : G.Head) (keys hid : G.S → G.K) : G.Result :=
  ⟨h, fun U => if h.party ∈ G.members h.terms U then some (if Hidden h.terms U then hid U else keys U) else none⟩

/-- The new state after a call that gets no answer. -/
def next : G.Both → G.Func → G.Func
  | .inl (.start m i τ), s =>
    if s.opened m = none ∧ i ∉ G.corrupt ∧ i ∈ G.holders τ then { s with opened := update s.opened m (some (i, τ)) } else s
  | .inr (.join m n), s =>
    if s.name m = none ∧ ∃ i τ, s.opened m = some (i, τ) ∧
        ∀ m' i' τ', s.name m' = some n → s.opened m' = some (i', τ') → τ' = τ ∧ i' ≠ i then
      { s with name := update s.name m (some n) } else s
  | .inr (.store m keys streams), s =>
    match s.opened m, s.name m with
    | some (_, τ), some n =>
      if ∀ j ∈ G.holders τ, j ∉ G.corrupt → ∃ m', s.opened m' = some (j, τ) ∧ s.name m' = some n then
        { s with stored := update s.stored m True, named := update s.named n (some ((s.named n).getD (keys, streams))) }
      else s
    | _, _ => s
  | .inl (.look _), s => s

theorem host_start (m i τ) (s : St G) : host (.inl (.start m i τ)) s = .pure ((), next (.inl (.start m i τ)) s.1, s.2) :=
  PMF.pure_map _ _
theorem host_adv (c : G.Adv) (s : St G) : host (.inr c) s = .pure ((), next (.inr c) s.1, s.2) := by
  cases c <;> exact PMF.pure_map _ _
theorem host_result_none {m} {s : St G} (h : s.1.kept m = none) : host (.inl (.look (.result m))) s = .pure (none, s) := by
  simp only [under, step, h]; exact PMF.pure_map _ _
theorem host_result {m h keys str} {s : St G} (e : s.1.kept m = some (h, keys, str)) : host (.inl (.look (.result m))) s =
    (ro (Draw.law G) (.inl h.name) s.2).map fun r => (some (made h keys r.1), s.1, r.2) := by
  simp only [under, step, e, lawWith, PMF.map_bind, lawWith_pure, PMF.pure_map]; rfl
theorem host_read_none {m l y} {s : St G} (h : ∀ v ∈ s.1.kept m, l ∉ (G.holders v.1.terms).erase v.1.party) :
    host (.inl (.look (.read m l y))) s = .pure (none, s) := by
  cases e : s.1.kept m with
  | none => simp only [under, step, e]; exact PMF.pure_map _ _
  | some v => simp only [under, step, e, if_neg (h v e)]; exact PMF.pure_map _ _
theorem host_read_known {m l y h keys str} {s : St G} (e : s.1.kept m = some (h, keys, str))
    (a : l ∈ (G.holders h.terms).erase h.party) (b : l ∈ G.corrupt) :
    host (.inl (.look (.read m l y))) s = .pure (some (str h.party l y), s) := by
  simp only [under, step, e, if_pos a, if_pos b]; exact PMF.pure_map _ _
theorem host_read {m l y h keys str} {s : St G} (e : s.1.kept m = some (h, keys, str))
    (a : l ∈ (G.holders h.terms).erase h.party) (b : l ∉ G.corrupt) :
    host (.inl (.look (.read m l y))) s =
      (ro (Draw.law G) (.inr (h.name, s(h.party, l), y)) s.2).map fun r => (some r.1, s.1, r.2) := by
  simp only [under, step, e, if_pos a, if_neg b, lawWith, PMF.map_bind, lawWith_pure, PMF.pure_map]; rfl

/-- After each call the state is `next`, and the table has grown. -/
theorem mem_host {c : G.Both} {s : St G} {r} (hr : r ∈ (host c s).support) : r.2.1 = next c s.1 ∧ Grows s.2 r.2.2 := by
  have pu {A : Type} {a : A} {u : St G} {x : A × St G} (h : x ∈ (PMF.pure (a, u)).support) : x.2 = u := by
    rw [(PMF.mem_support_pure_iff _ _).1 h]
  rcases c with (⟨m, i, τ⟩ | m | ⟨m, l, y⟩) | c
  · rw [host_start] at hr; rw [pu hr]; exact ⟨rfl, Grows.refl _⟩
  · cases e : s.1.kept m with
    | none => rw [host_result_none e] at hr; rw [pu hr]; exact ⟨rfl, Grows.refl _⟩
    | some v =>
      rw [host_result e] at hr
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact ⟨rfl, ro_grows _ hu⟩
  · by_cases h : ∀ v ∈ s.1.kept m, l ∉ (G.holders v.1.terms).erase v.1.party
    · rw [host_read_none h] at hr; rw [pu hr]; exact ⟨rfl, Grows.refl _⟩
    · push Not at h
      obtain ⟨v, e, a⟩ := h
      by_cases b : l ∈ G.corrupt
      · rw [host_read_known e a b] at hr; rw [pu hr]; exact ⟨rfl, Grows.refl _⟩
      · rw [host_read e a b] at hr
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact ⟨rfl, ro_grows _ hu⟩
  · rw [host_adv] at hr; rw [pu hr]; exact ⟨rfl, Grows.refl _⟩

/-! ## What stays -/

/-- Each entry of the first state stands in the second. -/
structure Le (s s' : G.Func) : Prop where
  opened : ∀ m v, s.opened m = some v → s'.opened m = some v
  name : ∀ m v, s.name m = some v → s'.name m = some v
  stored : ∀ m, s.stored m → s'.stored m
  named : ∀ n v, s.named n = some v → s'.named n = some v

theorem Le.refl (s : G.Func) : Le s s := ⟨fun _ _ => id, fun _ _ => id, fun _ => id, fun _ _ => id⟩
theorem Le.trans {s s' s'' : G.Func} (a : Le s s') (b : Le s' s'') : Le s s'' :=
  ⟨fun m v h => b.1 m v (a.1 m v h), fun m v h => b.2 m v (a.2 m v h), fun m h => b.3 m (a.3 m h),
    fun m v h => b.4 m v (a.4 m v h)⟩
theorem keep_update {ι γ : Type} {f : ι → Option γ} {m : ι} (h : f m = none) (w : Option γ) (m' v) (e : f m' = some v) :
    update f m w m' = some v := by
  rwa [update_of_ne fun c : m' = m => by rw [c, h] at e; cases e]
theorem le_next (c : G.Both) (s : G.Func) : Le s (next c s) := by
  rcases c with (⟨m, i, τ⟩ | _) | (⟨m, n⟩ | ⟨m, k, t⟩) <;> simp only [next]
  · split_ifs with h
    exacts [⟨keep_update h.1 _, fun _ _ => id, fun _ => id, fun _ _ => id⟩, .refl s]
  · exact .refl s
  · split_ifs with h
    exacts [⟨fun _ _ => id, keep_update h.1 _, fun _ => id, fun _ _ => id⟩, .refl s]
  · split
    · rename_i n _ _
      split_ifs
      · refine ⟨fun _ _ => id, fun _ _ => id, fun m' h => ?_, fun n' v h => ?_⟩
        · by_cases c : m' = m
          · simp [c]
          · simpa [c] using h
        · by_cases c : n' = n
          · subst c; simp [h]
          · simpa [c] using h
      · exact .refl s
    · exact .refl s

theorem kept_iff {s : G.Func} {m h v} : s.kept m = some (h, v) ↔
    s.opened m = some (h.party, h.terms) ∧ s.name m = some h.name ∧ s.named h.name = some v ∧ s.stored m := by
  unfold Func.kept
  cases a : s.opened m with
  | none => simp
  | some o =>
    cases b : s.name m with
    | none => simp
    | some n =>
      obtain ⟨i, τ⟩ := o
      obtain ⟨j, τ', n'⟩ := h
      cases c : s.named n with
      | none => simp only [Option.bind_eq_bind, Option.bind_some, c, Option.bind_none, reduceCtorEq, false_iff]
                rintro ⟨-, e, k, -⟩; cases e; rw [c] at k; cases k
      | some w =>
        simp only [Option.bind_eq_bind, Option.bind_some, c]
        constructor
        · intro e; split_ifs at e with k; cases e; exact ⟨rfl, rfl, c, k⟩
        · rintro ⟨e, e', k, k'⟩; cases e; cases e'; rw [c] at k; cases k; exact if_pos k'
theorem Le.kept {s s' : G.Func} (l : Le s s') {m h v} (e : s.kept m = some (h, v)) : s'.kept m = some (h, v) := by
  rw [kept_iff] at e ⊢
  exact ⟨l.1 _ _ e.1, l.2 _ _ e.2.1, l.4 _ _ e.2.2.1, l.3 _ e.2.2.2⟩

theorem run_le (p : G.Uses α) (s : St G) : ∀ r ∈ (lawWith host p s).support, Le s.1 r.2.1 ∧ Grows s.2 r.2.2 :=
  lawWith_inv (Inv := fun u : St G => Le s.1 u.1 ∧ Grows s.2 u.2) (fun c u i r hr => by
    obtain ⟨a, b⟩ := mem_host hr
    exact ⟨a ▸ i.1.trans (le_next c u.1), i.2.trans b⟩) p ⟨.refl _, .refl _⟩

/-- The facts on all states that are reached. -/
structure Inv (s : G.Func) : Prop where
  fine : ∀ m i τ, s.opened m = some (i, τ) → i ∉ G.corrupt ∧ i ∈ G.holders τ
  joined : ∀ m n, s.name m = some n → ∃ v, s.opened m = some v
  once : ∀ m m' n i τ i' τ', s.name m = some n → s.name m' = some n → s.opened m = some (i, τ) → s.opened m' = some (i', τ') →
    τ = τ' ∧ (i = i' → m = m')
  all : ∀ m i τ, s.stored m → s.opened m = some (i, τ) → ∀ j ∈ G.holders τ, j ∉ G.corrupt → ∃ m', s.opened m' = some (j, τ)
  live : ∀ m, s.stored m → ∃ v, s.opened m = some v

theorem inv_first : Inv (first G).1 :=
  ⟨fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ _ _ _ _ h => (nomatch h), fun _ _ _ h => h.elim, fun _ h => h.elim⟩
theorem Inv.next {s : G.Func} (I : Inv s) (c : G.Both) : Inv (next c s) := by
  have le := le_next c s
  rcases c with (⟨m, i, τ⟩ | _) | (⟨m, n⟩ | ⟨m, k, t⟩) <;> simp only [Promise.next] at le ⊢
  · split_ifs at le ⊢ with h
    swap
    · exact I
    have old {m' v} (e : s.opened m' = some v) : update s.opened m (some (i, τ)) m' = s.opened m' := by
      rw [e]; exact le.1 _ _ e
    refine ⟨fun m' j τ' e => ?_, fun m' n e => ?_, fun a b n j τ₁ j' τ₂ x y z w => ?_, fun a j τ₁ x y l hl hc => ?_, fun a x => ?_⟩
    · by_cases c : m' = m
      · subst c; simp only [update_self] at e; cases e; exact h.2
      · exact I.fine m' j τ' (by simpa [c] using e)
    · obtain ⟨v, k⟩ := I.joined m' n e; exact ⟨v, le.1 _ _ k⟩
    · obtain ⟨_, k⟩ := I.joined a n x
      obtain ⟨_, k'⟩ := I.joined b n y
      exact I.once a b n j τ₁ j' τ₂ x y ((old k).symm.trans z) ((old k').symm.trans w)
    · obtain ⟨_, k⟩ := I.live a x
      obtain ⟨b, e⟩ := I.all a j τ₁ x ((old k).symm.trans y) l hl hc
      exact ⟨b, le.1 _ _ e⟩
    · obtain ⟨v, k⟩ := I.live a x; exact ⟨v, le.1 _ _ k⟩
  · exact I
  · split_ifs at le ⊢ with h
    swap
    · exact I
    obtain ⟨h0, i, τ, h1, h2⟩ := h
    refine ⟨I.fine, fun a n' e => ?_, fun a b n' j τ₁ j' τ₂ x y z w => ?_, I.all, I.live⟩
    · by_cases c : a = m
      · exact ⟨_, c ▸ h1⟩
      · exact I.joined a n' (by simpa [c] using e)
    · dsimp only at x y z w
      by_cases c : a = m <;> by_cases c' : b = m
      · subst c c'; rw [z] at w; cases w; exact ⟨rfl, fun _ => rfl⟩
      · subst c; rw [update_self] at x; cases x; rw [update_of_ne c'] at y; rw [h1] at z; cases z
        exact ⟨(h2 _ _ _ y w).1.symm, fun e => ((h2 _ _ _ y w).2 e.symm).elim⟩
      · subst c'; rw [update_self] at y; cases y; rw [update_of_ne c] at x; rw [h1] at w; cases w
        exact ⟨(h2 _ _ _ x z).1, fun e => ((h2 _ _ _ x z).2 e).elim⟩
      · rw [update_of_ne c] at x; rw [update_of_ne c'] at y; exact I.once a b n' j τ₁ j' τ₂ x y z w
  · split
    · rename_i i τ n e e'
      split_ifs with h
      swap
      · exact I
      refine ⟨I.fine, I.joined, I.once, fun a j τ₁ x y l hl hc => ?_, fun a x => ?_⟩
      · by_cases c : a = m
        · subst c; rw [show s.opened a = _ from y] at e; cases e
          exact (h l hl hc).imp fun _ k => k.1
        · exact I.all a j τ₁ (by simpa [c] using x) y l hl hc
      · by_cases c : a = m
        · exact ⟨_, c ▸ e⟩
        · exact I.live a (by simpa [c] using x)
    · exact I

theorem run_inv (p : G.Uses α) {s : St G} (I : Inv s.1) : ∀ r ∈ (lawWith host p s).support, Inv r.2.1 :=
  lawWith_inv (Inv := fun u : St G => Inv u.1) (fun c _ i _ hr => (mem_host hr).1 ▸ i.next c) p I

/-! ## Looks -/

/-- The state holds this result. -/
def Holds (s : St G) (m : G.Id) (a : G.Result) : Prop :=
  ∃ keys str hid, s.1.kept m = some (a.toHead, keys, str) ∧ s.2 (.inl a.name) = some hid ∧ a = made a.toHead keys hid

theorem Holds.mono {s s' : St G} {m a} (h : Holds s m a) (l : Le s.1 s'.1 ∧ Grows s.2 s'.2) : Holds s' m a :=
  let ⟨k, t, u, a, b, c⟩ := h; ⟨k, t, u, l.1.kept a, l.2 _ _ b, c⟩
theorem lawWith_look (c : G.Look) (s : St G) : lawWith host (look c) s = host (.inl (.look c)) s := lawWith_call ..
theorem holds_of_result {m} {s : St G} {r} (hr : r ∈ (lawWith host (look (.result m)) s).support) :
    ∀ a ∈ r.1, Holds r.2 m a := by
  rw [lawWith_look] at hr
  cases e : s.1.kept m with
  | none => rw [host_result_none e, PMF.mem_support_pure_iff] at hr; subst hr; exact fun _ h => nomatch h
  | some v =>
    rw [host_result e] at hr
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rintro _ ⟨⟩
    exact ⟨_, _, u.1, e, by rw [(mem_ro _ hu).1]; simp [made], rfl⟩

/-- Two results that one state holds under one name agree. -/
theorem Holds.agree {s : St G} (I : Inv s.1) {m m' a b} (h : Holds s m a) (h' : Holds s m' b) (e : a.name = b.name) :
    a.terms = b.terms ∧ (a.party = b.party → m = m') ∧ ∀ U, ∀ k ∈ a.keys U, ∀ k' ∈ b.keys U, k = k' := by
  obtain ⟨k, t, u, x, y, z⟩ := h
  obtain ⟨k', t', u', x', y', z'⟩ := h'
  rw [kept_iff] at x x'
  obtain ⟨p, q⟩ := I.once m m' _ _ _ _ _ x.2.1 (e ▸ x'.2.1) x.1 x'.1
  refine ⟨p, q, fun U c hc c' hc' => ?_⟩
  have e1 := x.2.2.1.symm.trans (e ▸ x'.2.2.1)
  have e2 := y.symm.trans (e ▸ y')
  cases e1; cases e2
  rw [z] at hc; rw [z'] at hc'
  simp only [made, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hc hc'
  rw [← hc.2, ← hc'.2, p]

theorem mem_law {p : G.Uses α} {a} (h : a ∈ (G.func.law p).support) : ∃ s, (a, s) ∈ (lawWith host p (first G)).support := by
  rw [law_eq, PMF.mem_support_map_iff] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r.2, hr⟩

theorem agree : Agree := fun G p p' m m' r hr a ha b hb e => by
  obtain ⟨s, h⟩ := mem_law hr
  have I := run_inv _ inv_first _ h
  obtain ⟨x, -, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨y, hy, h⟩ := mem_lawWith_seq.1 h
  have l := run_le _ _ _ h
  obtain ⟨z, -, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨w, hw, h⟩ := mem_lawWith_seq.1 h
  cases mem_lawWith_pure.1 h
  exact ((holds_of_result hy a ha).mono l).agree I (holds_of_result hw b hb) e

/-- A read toward an honest peer gives the entry of the table. -/
theorem read_eq {m l y h v} {s : St G} (e : s.1.kept m = some (h, v)) {r}
    (hr : r ∈ (lawWith host (look (.read m l y)) s).support) (b : l ∉ G.corrupt) :
    r.1 = if l ∈ (G.holders h.terms).erase h.party then r.2.2 (.inr (h.name, s(h.party, l), y)) else none := by
  rw [lawWith_look] at hr
  split_ifs with a
  · rw [host_read e a b] at hr
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    dsimp only; rw [(mem_ro _ hu).1]; simp
  · rw [host_read_none fun w hw => by rw [e] at hw; cases hw; exact a, PMF.mem_support_pure_iff] at hr
    rw [hr]
theorem read_some {m l y h v} {s : St G} (e : s.1.kept m = some (h, v)) {r}
    (hr : r ∈ (lawWith host (look (.read m l y)) s).support) (b : l ∉ G.corrupt) (a : l ∈ (G.holders h.terms).erase h.party) :
    ∃ o, r.1 = some o := by
  rw [lawWith_look, host_read e a b] at hr
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨_, rfl⟩

theorem oneStream : OneStream := fun G p p' m m' j l y r hr a ha b hb e ej el => by
  obtain ⟨s, h⟩ := mem_law hr
  have I := run_inv _ inv_first _ h
  obtain ⟨x₀, -, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨x₁, h₁, h⟩ := mem_lawWith_seq.1 h
  have l₁ := run_le _ _ _ h
  obtain ⟨x₂, h₂, h⟩ := mem_lawWith_seq.1 h
  have l₂ := run_le _ _ _ h
  obtain ⟨x₃, -, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨x₄, h₄, h⟩ := mem_lawWith_seq.1 h
  have l₄ := run_le _ _ _ h
  obtain ⟨x₅, h₅, h⟩ := mem_lawWith_seq.1 h
  cases mem_lawWith_pure.1 h
  have A := holds_of_result h₁ a ha
  have B := holds_of_result h₄ b hb
  obtain ⟨t, -, -⟩ := (A.mono l₁).agree I (B.mono l₄) e
  obtain ⟨_, _, _, ka, -⟩ := A
  obtain ⟨_, _, _, kb, -⟩ := B
  have fa := I.fine _ _ _ (kept_iff.1 (l₁.1.kept ka)).1
  have fb := I.fine _ _ _ (kept_iff.1 (l₄.1.kept kb)).1
  subst ej el
  have u := read_eq ka h₂ fb.1
  have v := read_eq kb h₅ fa.1
  dsimp only at u v ⊢
  by_cases c : a.party = b.party
  · rw [u, v, if_neg (by simp [c]), if_neg (by simp [c])]
  · have ma : b.party ∈ (G.holders a.terms).erase a.party := mem_erase.2 ⟨Ne.symm c, t ▸ fb.2⟩
    have mb : a.party ∈ (G.holders b.terms).erase b.party := mem_erase.2 ⟨c, t ▸ fa.2⟩
    obtain ⟨o, ho⟩ := read_some ka h₂ fb.1 ma
    rw [if_pos ma, ho] at u
    rw [ho, v, if_pos mb, ← e, Sym2.eq_swap]
    exact (l₂.2 _ _ u.symm).symm

/-- With no start of `j` on `τ`, no run is opened so. -/
theorem unopened {j τ} (p : G.Uses α) (hp : p.Calls (fun c => decide (∃ m, c = .inl (.start m j τ))) 0) {s : St G}
    (hs : ∀ m, s.1.opened m ≠ some (j, τ)) : ∀ r ∈ (lawWith host p s).support, ∀ m, r.2.1.opened m ≠ some (j, τ) := fun r hr => by
  obtain ⟨_, h⟩ := lawWith_inv_calls (Inv := fun n (u : St G) => n = 0 ∧ ∀ m, u.1.opened m ≠ some (j, τ)) (fun c u n a i r hr => by
    obtain ⟨rfl, i⟩ := i
    refine ⟨by simp, fun m => ?_⟩
    rw [(mem_host hr).1]
    rcases c with (⟨m', i', τ'⟩ | _) | (⟨m', n⟩ | ⟨m', k, t⟩) <;> simp only [next]
    · split_ifs
      · by_cases c : m = m'
        · subst c; simp only [update_self]; intro e; cases e; simp at a
        · simpa [c] using i m
      · exact i m
    · exact i m
    · split_ifs <;> exact i m
    · split
      · split_ifs <;> exact i m
      · exact i m) hp.law ⟨rfl, hs⟩ r hr
  exact h.2

theorem allStart : AllStart := fun G p m j τ hj hc hp r hr a ha e => by
  obtain ⟨s, h⟩ := mem_law hr
  have I := run_inv _ inv_first _ h
  have n := unopened _ (hp.bind (f := fun _ => look (.result m)) (b := 0) fun _ => ⟨by simp, fun _ => trivial⟩)
    (s := first G) (fun _ h => nomatch h) _ h
  obtain ⟨x, -, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨_, _, _, k, -⟩ := holds_of_result h a ha
  rw [kept_iff] at k
  obtain ⟨m', k'⟩ := I.all m _ _ k.2.2.2 k.1 j (e ▸ hj) hc
  exact n m' (e ▸ k')

end SeedEngine.Setup.Proof.Promise
