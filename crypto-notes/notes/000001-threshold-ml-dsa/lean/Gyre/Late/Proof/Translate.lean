import Gyre.Late.Proof.Facts
import Gyre.Engine.Proof.Points
import Gyre.Engine.Proof.Natural
/-! # The translation under a sane record is one to one -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {p : Setup} {κ : Kinds p} {ρ : Record κ}

theorem mem_zipIdx_of_mem {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ n, (a, n) ∈ l.zipIdx := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h
  exact ⟨n, List.mem_zipIdx_iff_getElem?.2 (by simpa using hn)⟩

theorem listOf_eq (hB : Bound ρ.log) {job M obj key sid} (hl : .datum (.list job M obj key) sid ∈ ρ.log) :
    ∃ n, listOf ρ sid = some (job, M, n) := by
  unfold listOf
  cases hf : ρ.log.zipIdx.findSome? (fun | (.datum (.list job M ..) d, n) => if d = sid then some (job, M, n) else none | _ => none) with
  | none =>
    obtain ⟨n, hn⟩ := mem_zipIdx_of_mem hl
    have := List.findSome?_eq_none_iff.1 hf _ hn
    simp at this
  | some y =>
    obtain ⟨⟨e, n⟩, he, hy⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨e', -⟩ := List.mem_zipIdx_iff_getElem?.1 he |> fun h => (⟨e, h⟩ : ∃ e', _)
    match e, hy with
    | .datum (.list job' M' obj' key') d, hy =>
      simp only at hy
      split at hy
      · rename_i hd; subst hd
        have hm : Entry.datum (.list job' M' obj' key') d ∈ ρ.log := by
          have := List.mem_zipIdx_iff_getElem?.1 he; exact List.mem_of_getElem? (by simpa using this)
        have := hB _ _ _ hl hm
        simp only [Datum.list.injEq] at this
        obtain ⟨rfl, rfl, rfl, rfl⟩ := this
        exact ⟨n, hy.symm⟩
      · cases hy

theorem findSome_of_unique {α β : Type} {l : List α} {f : α → Option β} {a : α} {b : β} (ha : a ∈ l) (hb : f a = some b)
    (u : ∀ a' ∈ l, ∀ b', f a' = some b' → b' = b) : l.findSome? f = some b := by
  cases hf : l.findSome? f with
  | none => have := List.findSome?_eq_none_iff.1 hf a ha; rw [hb] at this; cases this
  | some c => obtain ⟨a', ha', hc⟩ := List.exists_of_findSome?_eq_some hf; rw [u a' ha' c hc]

theorem view_eq (hB : Bound ρ.log) {sid D h u head} (hl : .datum (.first sid D h u) head ∈ ρ.log) (rest : View p) :
    view ρ head rest = .dealt D (fun i => (h i).map (header' ρ sid i)) :: rest := by
  unfold view
  rw [findSome_of_unique (b := .dealt D (fun i => (h i).map (header' ρ sid i)) :: rest) hl (by simp) ?_]; · rfl
  intro a ha b hb
  match a, hb with
  | .datum (.first sid' D' h' u') d, hb =>
    simp only at hb; split at hb
    · rename_i hd; subst hd
      have := hB _ _ _ hl ha; simp only [Datum.first.injEq] at this
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this; cases hb; rfl
    · cases hb

theorem name'_eq (hB : Bound ρ.log) {sid V rho t d} (hl : .datum (.name sid V rho t) d ∈ ρ.log) :
    name' ρ d = ⟨members ρ sid, viewAt ρ V, rho, t⟩ := by
  unfold name'
  rw [findSome_of_unique (b := (⟨members ρ sid, viewAt ρ V, rho, t⟩ : Name p)) hl (by simp) ?_]; · rfl
  intro a ha b hb
  match a, hb with
  | .datum (.name sid' V' rho' t') d', hb =>
    simp only at hb; split at hb
    · rename_i hd; subst hd
      have := hB _ _ _ hl ha; simp only [Datum.name.injEq] at this
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this; cases hb; rfl
    · cases hb

theorem body_eq (hB : Bound ρ.log) {v d} (hl : .datum (.body v) d ∈ ρ.log) : body ρ d = v := by
  have e : ∃ v, Entry.datum (.body v) d ∈ ρ.log := ⟨v, hl⟩
  have := hB _ _ _ (epsilon_spec e) hl
  simpa [body] using this

theorem gamma_eq {ν} (hI : Inv ν ρ) {sid i d a γ} (h₁ : .datum (.dealt sid i d) a ∈ ρ.log) (h₂ : .read (.challenge a) γ ∈ ρ.log) :
    gamma ρ sid i d = γ := by
  have e : ∃ γ a, Entry.datum (.dealt sid i d) a ∈ ρ.log ∧ Entry.read (.challenge a) γ ∈ ρ.log := ⟨γ, a, h₁, h₂⟩
  obtain ⟨a', h₁', h₂'⟩ := epsilon_spec e
  obtain rfl := hI.data _ _ _ h₁ h₁'
  exact hI.reads _ _ _ h₂' h₂

variable {ν : Fin p.procs → κ.Digest}
theorem hello_inj (hν : Function.Injective ν) (hI : Inv ν ρ) {n n' : ℕ} {y y'} (h : ρ.procs[n]? = some y)
    (h' : ρ.procs[n']? = some y') (e : y.hello = y'.hello) : n = n' := by
  obtain ⟨-, ⟨hn, a⟩, -⟩ := hI.honest n y h
  obtain ⟨-, ⟨hn', a'⟩, -⟩ := hI.honest n' y' h'
  have := hν (a.symm.trans ((congrArg Prod.fst e).trans a'))
  simpa using this

theorem list_unique (hB : Bound ρ.log) {j₁ j₂ M₁ M₂ o₁ o₂ k₁ k₂ sid} (h₁ : .datum (.list j₁ M₁ o₁ k₁) sid ∈ ρ.log)
    (h₂ : .datum (.list j₂ M₂ o₂ k₂) sid ∈ ρ.log) : j₁ = j₂ ∧ M₁ = M₂ ∧ o₁ = o₂ ∧ k₁ = k₂ := by
  have := hB _ _ _ h₁ h₂; simpa using this

theorem find_of_unique {α : Type} {l : List α} {f : α → Bool} {a : α} (ha : a ∈ l) (hf : f a) (u : ∀ b ∈ l, f b → b = a) :
    l.find? f = some a := by
  cases h : l.find? f with
  | none => have := List.find?_eq_none.1 h a ha; simp_all
  | some b => rw [u b (List.mem_of_find?_eq_some h) (List.find?_some h)]

theorem batch_of {b : Option (κ.Digest × Hellos κ)} {sid : κ.Digest} (h : b.map (·.1) = some sid) : ∃ M, b = some (sid, M) := by
  cases b with
  | none => cases h
  | some c => obtain ⟨a, M⟩ := c; simp only [Option.map_some, Option.some.injEq] at h; subst h; exact ⟨M, rfl⟩

theorem member_eq (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {sid i} {n : ℕ} {y} (hy : ρ.procs[n]? = some y)
    (hp : y.party = i) (hb : y.batch.map (·.1) = some sid) : ρ.member sid i = some (y, n) := by
  unfold State.member
  refine find_of_unique (List.mem_zipIdx_iff_getElem?.2 (by simpa using hy)) (by simp [hp, hb]) fun ⟨y', n'⟩ hm hf => ?_
  have hy' : ρ.procs[n']? = some y' := by simpa using List.mem_zipIdx_iff_getElem?.1 hm
  simp only [decide_eq_true_eq] at hf
  obtain ⟨hp', hb'⟩ := hf
  obtain ⟨M, e₁⟩ := batch_of hb
  obtain ⟨M', e₂⟩ := batch_of hb'
  have m₁ := List.mem_of_getElem? hy; have m₂ := List.mem_of_getElem? hy'
  obtain ⟨o₁, l₁, -⟩ := hI.joined y m₁ sid M e₁
  obtain ⟨o₂, l₂, -⟩ := hI.joined y' m₂ sid M' e₂
  obtain ⟨-, rfl, -, -⟩ := list_unique hB l₁ l₂
  have a₁ := hI.listed y m₁ _ e₁; have a₂ := hI.listed y' m₂ _ e₂
  simp only [hp, hp'] at a₁ a₂
  have := hello_inj hν hI hy' hy (Option.some.inj (a₂.symm.trans a₁))
  subst this; rw [hy] at hy'; cases hy'; rfl

theorem members_eq (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {job M obj key sid}
    (hl : .datum (.list job M obj key) sid ∈ ρ.log) (i : Party p) : ((members ρ sid i).isSome ↔ (M i).isSome) ∧
    (i ∉ p.C → ∀ m ∈ M i, ∃ n, members ρ sid i = some n ∧ ∃ y, ρ.procs[n]? = some y ∧ y.hello = m ∧ y.party = i) := by
  obtain ⟨n₀, e⟩ := listOf_eq hB hl
  refine ⟨by simp [members, e], fun hi m hm => ?_⟩
  obtain ⟨y, hy, hp, -, hh⟩ := (hI.lists _ _ _ _ _ hl).2.2.2.1 i hi m hm
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hy
  have ex : ∃ a ∈ ρ.procs, (fun z : Proc κ => decide (z.hello = m)) a = true := ⟨y, hy, by simp [hh]⟩
  have lt := List.findIdx_lt_length_of_exists ex
  have ok := List.findIdx_getElem (w := lt)
  simp only [decide_eq_true_eq] at ok
  refine ⟨ρ.procs.findIdx (·.hello = m), by
    have hm' : M i = some m := hm
    simp [members, e, hm', hi], _, List.getElem?_eq_getElem lt, ok, ?_⟩
  have := hello_inj hν hI (List.getElem?_eq_getElem lt) hk (ok.trans hh.symm)
  have h2 : ρ.procs[ρ.procs.findIdx (·.hello = m)]? = some y := by rw [this]; exact hk
  rw [List.getElem?_eq_getElem lt] at h2; cases h2; exact hp

/-- A transcript's digest has one first digest and one list of events. -/
theorem chain_unique (hB : Bound ρ.log) {h₁ h₂ : κ.Digest} (hh₁ : Heads ρ h₁) (hh₂ : Heads ρ h₂) {r₁ : View p} {V : κ.Digest}
    (c₁ : Chain ρ.log h₁ r₁ V) : ∀ {r₂}, Chain ρ.log h₂ r₂ V → h₁ = h₂ ∧ r₁ = r₂ := by
  obtain ⟨sid₁, D₁, g₁, u₁, f₁⟩ := hh₁
  obtain ⟨sid₂, D₂, g₂, u₂, f₂⟩ := hh₂
  induction c₁ with
  | nil =>
    intro r₂ c₂
    cases c₂ with
    | nil => exact ⟨rfl, rfl⟩
    | snoc _ hm => have := hB _ _ _ f₁ hm; cases this
  | snoc c₁' hm₁ ih =>
    intro r₂ c₂
    cases c₂ with
    | nil => have := hB _ _ _ f₂ hm₁; cases this
    | snoc c₂' hm₂ =>
      have := hB _ _ _ hm₁ hm₂
      simp only [Datum.next.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      obtain ⟨rfl, rfl⟩ := ih c₂'
      exact ⟨rfl, rfl⟩

theorem viewAt_eq (hB : Bound ρ.log) {head : κ.Digest} {rest : View p} {V : κ.Digest} (hh : Heads ρ head)
    (c : Chain ρ.log head rest V) : viewAt ρ V = view ρ head rest := by
  have e : ∃ y : κ.Digest × View p, Heads ρ y.1 ∧ Chain ρ.log y.1 y.2 V := ⟨(head, rest), hh, c⟩
  obtain ⟨a, b⟩ := epsilon_spec e
  obtain ⟨h1, h2⟩ := chain_unique hB a hh b c
  simp only [viewAt]; rw [h1, h2]

theorem listOf_spec {sid : κ.Digest} {j M} {n : ℕ} (h : listOf ρ sid = some (j, M, n)) :
    ∃ obj key, ρ.log[n]? = some (.datum (.list j M obj key) sid) := by
  obtain ⟨⟨e, n'⟩, he, hy⟩ := List.exists_of_findSome?_eq_some h
  have hn := List.mem_zipIdx_iff_getElem?.1 he
  cases e with
  | datum a d =>
    cases a with
    | list j' M' obj key =>
      simp only at hy; split at hy
      · rename_i hd; subst hd; cases hy; exact ⟨obj, key, by simpa using hn⟩
      · cases hy
    | _ => simp at hy
  | read _ _ => simp at hy

/-- The key that a list names is the key of the task. -/
theorem key_of_list (hI : Inv ν ρ) (hB : Bound ρ.log) {j M obj key sid} (hl : .datum (.list j M obj key) sid ∈ ρ.log) :
    ∃ x ∈ ρ.procs, x.job = j ∧ key = ρ.named x := by
  obtain ⟨⟨x, hx, hj, hb, -⟩, -⟩ := hI.lists _ _ _ _ _ hl
  obtain ⟨obj', l', -⟩ := hI.joined x hx sid M hb
  obtain ⟨-, -, -, rfl⟩ := list_unique hB hl l'
  exact ⟨x, hx, hj, rfl⟩

theorem named_eq (hI : Inv ν ρ) (hB : Bound ρ.log) {x y : Proc κ} (hx : x ∈ ρ.procs) (hy : y ∈ ρ.procs) (e : x.job = y.job) :
    ρ.named x = ρ.named y := by
  unfold State.named State.key
  rw [e]
  cases hj : y.job with
  | keygen c => rfl
  | sign c a w B =>
    simp only
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hy
    obtain ⟨-, -, hs, -⟩ := hI.honest n x hn
    obtain ⟨-, -, hs', -⟩ := hI.honest m y hm
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hs c a w B (e.trans hj))
    obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 (hs' c a w B hj)
    rw [hk, hk']
    have m₁ := List.mem_of_find?_eq_some hk; have m₂ := List.mem_of_find?_eq_some hk'
    have n₁ := List.find?_some hk; have n₂ := List.find?_some hk'
    simp only [decide_eq_true_eq] at n₁ n₂
    obtain ⟨-, -, -, -, -, -, -, -, V, -, -, d₁⟩ := hI.disk k m₁
    obtain ⟨-, -, -, -, -, -, -, -, V', -, -, d₂⟩ := hI.disk k' m₂
    rw [n₁.2] at d₁; rw [n₂.2] at d₂
    have := hB _ _ _ d₁ d₂
    simp only [Datum.name.injEq] at this
    obtain ⟨-, -, a1, a2⟩ := this
    simp [a1, a2]

theorem members_inj (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {sid₁ sid₂ j₁ j₂ M₁ M₂ o₁ o₂ k₁ k₂}
    (h₁ : .datum (.list j₁ M₁ o₁ k₁) sid₁ ∈ ρ.log) (h₂ : .datum (.list j₂ M₂ o₂ k₂) sid₂ ∈ ρ.log)
    (em : members ρ sid₁ = members ρ sid₂) : sid₁ = sid₂ := by
  have iso (i : Party p) : (M₁ i).isSome ↔ (M₂ i).isSome :=
    ((members_eq hν hI hB h₁ i).1.symm.trans (by rw [em])).trans (members_eq hν hI hB h₂ i).1
  obtain ⟨n₁, l₁⟩ := listOf_eq hB h₁
  obtain ⟨n₂, l₂⟩ := listOf_eq hB h₂
  by_cases hc : ∃ i ∈ p.C, (M₁ i).isSome
  · obtain ⟨i, hi, hs⟩ := hc
    obtain ⟨m₁, hm₁⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨m₂, hm₂⟩ := Option.isSome_iff_exists.1 ((iso i).1 hs)
    have a : members ρ sid₁ i = some n₁ := by simp [members, l₁, hm₁, hi]
    have b : members ρ sid₂ i = some n₂ := by simp [members, l₂, hm₂, hi]
    rw [em, b] at a; cases a
    obtain ⟨oa, ka, x₁⟩ := listOf_spec l₁
    obtain ⟨ob, kb, x₂⟩ := listOf_spec l₂
    rw [x₁] at x₂; cases x₂; rfl
  · push Not at hc
    have none₁ : ∀ i ∈ p.C, M₁ i = none := fun i hi => by simpa using hc i hi
    have none₂ : ∀ i ∈ p.C, M₂ i = none := fun i hi => by simpa using mt (iso i).2 (by simpa using hc i hi)
    have eM : M₁ = M₂ := by
      funext i
      by_cases hi : i ∈ p.C
      · rw [none₁ i hi, none₂ i hi]
      cases hm : M₁ i with
      | none =>
        cases hm2 : M₂ i with
        | none => rfl
        | some m' => exact absurd ((iso i).2 (by simp [hm2])) (by simp [hm])
      | some m =>
        obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 ((iso i).1 (by simp [hm]))
        obtain ⟨n, a, y, hy, hh, -⟩ := (members_eq hν hI hB h₁ i).2 hi m hm
        obtain ⟨n', b, y', hy', hh', -⟩ := (members_eq hν hI hB h₂ i).2 hi m' hm'
        rw [em, b] at a; cases a
        rw [hy] at hy'; cases hy'
        rw [hm', ← hh, hh']
    subst eM
    have eo (o : Finset (Party p × Party p)) (ho : ∀ a ∈ o, (M₁ a.1).isSome ∧ (M₁ a.2).isSome ∧ (a.1 ∈ p.C ∨ a.2 ∈ p.C)) : o = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
      obtain ⟨s₁, s₂, c⟩ := ho a ha
      rcases c with c | c
      · simp [none₁ _ c] at s₁
      · simp [none₁ _ c] at s₂
    have o₁e := eo o₁ (hI.lists _ _ _ _ _ h₁).2.2.2.2
    have o₂e := eo o₂ (hI.lists _ _ _ _ _ h₂).2.2.2.2
    obtain ⟨x, hx, hj, hb, hxm⟩ := (hI.lists _ _ _ _ _ h₁).1
    have hxC : x.party ∉ p.C := by
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx; exact (hI.honest n x hn).1
    obtain ⟨y, hy, -, hyj, hyh⟩ := (hI.lists _ _ _ _ _ h₂).2.2.2.1 x.party hxC x.hello hxm
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨n', hn'⟩ := List.mem_iff_getElem?.1 hy
    have := hello_inj hν hI hn hn' hyh.symm
    subst this; rw [hn] at hn'; cases hn'
    have ej : j₁ = j₂ := hj.symm.trans hyj
    subst ej
    obtain ⟨a, ha, ja, ka⟩ := key_of_list hI hB h₁
    obtain ⟨b, hb', jb, kb⟩ := key_of_list hI hB h₂
    have ek : k₁ = k₂ := by rw [ka, kb]; exact named_eq hI hB ha hb' (ja.trans jb.symm)
    subst ek; subst o₁e; subst o₂e
    exact hI.data _ _ _ h₁ h₂

theorem accepted_unique {sid : κ.Digest} {i j : Party p} {d : Digests κ} {v v' : Rows p Fq}
    (ha : ρ.Accepted sid i d j v) (hb : ρ.Accepted sid i d j v') : v = v' := by
  obtain ⟨x, hx, -, -, -, rfl⟩ := ha
  obtain ⟨x', hx', -, -, -, rfl⟩ := hb
  rw [Option.mem_def] at hx hx'; rw [hx] at hx'; cases hx'; rfl

theorem accepted {sid : κ.Digest} {i j : Party p} {d : Digests κ} {v : Rows p Fq} (hi : i ∈ p.C) (hj : j ∉ p.C)
    (ha : ρ.Accepted sid i d j v) : pointsFor ρ sid i d j = v := by
  have hne : j ≠ i := fun e => hj (e ▸ hi)
  have ex : ∃ v, ρ.Accepted sid i d j v := ⟨v, ha⟩
  simp only [pointsFor, if_neg hne, dif_pos ex]
  exact accepted_unique ex.choose_spec ha

theorem heads_unique (hB : Bound ρ.log) {x : Proc κ} {h h' : Party p → Option (Head κ)} (a : ρ.heads x h) (b : ρ.heads x h') :
    h = h' := by
  obtain ⟨sid, V, u, e1, e2, d⟩ := a
  obtain ⟨sid', V', u', e1', e2', d'⟩ := b
  rw [e1] at e1'; cases e1'; rw [e2] at e2'; cases e2'
  have := hB _ _ _ d d'; simp only [Datum.first.injEq] at this; exact this.2.2.1

/-- The first process of each party in the batch, with the header that it tested. -/
theorem heads_of_first (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {sid D g u head}
    (hf : .datum (.first sid D g u) head ∈ ρ.log) : ∃ (n : ℕ) (x : Proc κ), ρ.procs[n]? = some x ∧ ρ.member sid x.party = some (x, n) ∧
      ρ.heads x g ∧ ∃ M, x.batch = some (sid, M) ∧ ∃ V, x.seen = some V ∧ V.head = head ∧ V.D = D := by
  obtain ⟨x, hx, hb, V, hV, hh, hD⟩ := hI.firsts _ _ _ _ _ hf
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨M, hM⟩ := batch_of hb
  obtain ⟨-, -, -, g', u', df, -⟩ := hI.tested x hx _ hM V hV
  rw [hh, hD] at df
  have := hB _ _ _ hf df; simp only [Datum.first.injEq] at this; obtain ⟨-, -, rfl, rfl⟩ := this
  exact ⟨n, x, hn, member_eq hν hI hB hn rfl hb, ⟨sid, V, u, hb, hV, by rw [hh, hD]; exact hf⟩, M, hM, V, hV, hh, hD⟩

/-- The header that a member tested, for each dealer. -/
theorem tested_first (hI : Inv ν ρ) (hB : Bound ρ.log) {x : Proc κ} (hx : x ∈ ρ.procs) {sid M} (hb : x.batch = some (sid, M)) {V}
    (hV : x.seen = some V) {g u} (hf : .datum (.first sid V.D g u) V.head ∈ ρ.log) (i : Party p) :
    if i ∈ V.D then (M i).isSome ∧ ∃ k ∈ g i, if i ∈ p.C then ∃ w key a γ u,
        (∃ d ∈ κ.pick (listed M) x.party k.digests, Entry.datum (.parcel w) d ∈ ρ.log) ∧
        .read (.kappa key sid i x.party) (κ.kappa w) ∈ ρ.log ∧ .read (.stream key sid i x.party) u ∈ ρ.log ∧
        .datum (.dealt sid i k.digests) a ∈ ρ.log ∧ .read (.challenge a) γ ∈ ρ.log ∧
        x.points i = κ.spread (rows x.job M) u + κ.item (rows x.job M) w ∧
        ∑ e, point x.party ^ e.val • k.sigma M i e = total γ (x.points i)
      else ∃ y ∈ ρ.member sid i, y.1.own = some k else g i = none := by
  obtain ⟨-, -, -, g', u', df, hall⟩ := hI.tested x hx _ hb V hV
  have := hB _ _ _ hf df; simp only [Datum.first.injEq] at this; obtain ⟨-, -, rfl, -⟩ := this
  exact hall i

theorem view_inj (hp : p.Ok) (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {sid D₁ D₂ g₁ g₂ u₁ u₂ h₁ h₂}
    {r₁ r₂ : View p} (f₁ : .datum (.first sid D₁ g₁ u₁) h₁ ∈ ρ.log) (f₂ : .datum (.first sid D₂ g₂ u₂) h₂ ∈ ρ.log)
    (e : view ρ h₁ r₁ = view ρ h₂ r₂) : h₁ = h₂ ∧ r₁ = r₂ := by
  rw [view_eq hB f₁, view_eq hB f₂] at e
  simp only [List.cons.injEq, Event.dealt.injEq] at e
  obtain ⟨⟨rfl, eh⟩, rfl⟩ := e
  have eu := hI.aux _ _ _ _ _ _ _ _ _ f₁ f₂; subst eu
  obtain ⟨n₁, x₁, hn₁, hm₁, hh₁, M₁, hb₁, V₁, hV₁, hd₁, hD₁⟩ := heads_of_first hν hI hB f₁
  obtain ⟨n₂, x₂, hn₂, hm₂, hh₂, M₂, hb₂, V₂, hV₂, hd₂, hD₂⟩ := heads_of_first hν hI hB f₂
  have hx₁ := List.mem_of_getElem? hn₁; have hx₂ := List.mem_of_getElem? hn₂
  obtain ⟨o₁, l₁, -⟩ := hI.joined x₁ hx₁ sid M₁ hb₁
  obtain ⟨o₂, l₂, -⟩ := hI.joined x₂ hx₂ sid M₂ hb₂
  obtain ⟨-, rfl, -, -⟩ := list_unique hB l₁ l₂
  obtain ⟨nl, el⟩ := listOf_eq hB l₁
  have t₁ := tested_first hI hB hx₁ hb₁ hV₁ (by rw [hD₁, hd₁]; exact f₁)
  have t₂ := tested_first hI hB hx₂ hb₂ hV₂ (by rw [hD₂, hd₂]; exact f₂)
  have eg : g₁ = g₂ := by
    funext i
    have a₁ := t₁ i; have a₂ := t₂ i
    rw [hD₁] at a₁; rw [hD₂] at a₂
    by_cases hi : i ∈ D₁
    · rw [if_pos hi] at a₁ a₂
      obtain ⟨-, k₁, hk₁, c₁⟩ := a₁
      obtain ⟨-, k₂, hk₂, c₂⟩ := a₂
      rw [Option.mem_def] at hk₁ hk₂
      rw [hk₁, hk₂]
      congr 1
      by_cases hC : i ∈ p.C
      · have ehi := congrFun eh i
        rw [hk₁, hk₂] at ehi
        simp only [Option.map_some, Option.some.injEq, header', if_pos hC, el, Option.elim] at ehi
        obtain ⟨ep, es, -, -⟩ := (Header.mk.injEq ..).mp ehi
        have acc (x : Proc κ) (n : ℕ) (hm : ρ.member sid x.party = some (x, n)) (g) (hh : ρ.heads x g) (k : Head κ)
            (hk : g i = some k) : ∃ a v, ρ.Accepted sid i k.digests a v :=
          ⟨x.party, x.points i, ⟨(x, n), hm, g, hh, by simp [hk], rfl⟩⟩
        have d₁ : ∃ v, ρ.Accepted sid i k₁.digests (epsilon (h := ⟨i⟩) fun a => ∃ v, ρ.Accepted sid i k₁.digests a v) v :=
          epsilon_spec (acc x₁ n₁ hm₁ g₁ hh₁ k₁ hk₁)
        have d₂ : ∃ v, ρ.Accepted sid i k₂.digests (epsilon (h := ⟨i⟩) fun a => ∃ v, ρ.Accepted sid i k₂.digests a v) v :=
          epsilon_spec (acc x₂ n₂ hm₂ g₂ hh₂ k₂ hk₂)
        have pe := congrFun (Option.some.inj ep) i
        simp only [pointsFor] at pe
        have ea := point_injective hp.1 (congrFun pe ⟨0, by omega⟩)
        rw [ea] at d₁
        obtain ⟨v₁, y₁, hy₁, h'₁, hh'₁, hd'₁, -⟩ := d₁
        obtain ⟨v₂, y₂, hy₂, h'₂, hh'₂, hd'₂, -⟩ := d₂
        rw [Option.mem_def] at hy₁ hy₂; rw [hy₁] at hy₂; cases hy₂
        obtain rfl := heads_unique hB hh'₁ hh'₂
        rw [hd'₁] at hd'₂
        have ed := Option.some.inj hd'₂
        have esum : k₁.sums = k₂.sums := (κ.coeff (listed M₁) i).injective es
        cases k₁; cases k₂; simp_all
      · rw [if_neg hC] at c₁ c₂
        obtain ⟨y, hy, hk⟩ := c₁
        obtain ⟨y', hy', hk'⟩ := c₂
        rw [Option.mem_def] at hy hy'; rw [hy] at hy'; cases hy'
        exact Option.some.inj (hk.symm.trans hk')
    · rw [if_neg hi] at a₁ a₂; rw [a₁, a₂]
  subst eg
  exact ⟨hI.data _ _ _ f₁ f₂, rfl⟩

theorem sid_inj (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {sid₁ sid₂ j₁ j₂ M₁ M₂ o₁ o₂ k₁ k₂}
    (h₁ : .datum (.list j₁ M₁ o₁ k₁) sid₁ ∈ ρ.log) (h₂ : .datum (.list j₂ M₂ o₂ k₂) sid₂ ∈ ρ.log) (e : sid' ρ sid₁ = sid' ρ sid₂) :
    sid₁ = sid₂ := members_inj hν hI hB h₁ h₂ (congrArg Prod.snd e)

theorem Chain.inv {l : List (Entry κ)} {h : κ.Digest} {r : View p} {V : κ.Digest} (c : Chain l h r V) :
    (r = [] ∧ V = h) ∨ ∃ rest e V₀, r = rest ++ [e] ∧ Chain l h rest V₀ ∧ .datum (.next V₀ e) V ∈ l := by
  cases c with
  | nil => exact .inl ⟨rfl, rfl⟩
  | snoc c hm => exact .inr ⟨_, _, _, rfl, c, hm⟩

theorem chain_det (hI : Inv ν ρ) {h : κ.Digest} {r : View p} {V V' : κ.Digest} (c : Chain ρ.log h r V) : Chain ρ.log h r V' → V = V' := by
  induction c generalizing V' with
  | nil =>
    intro c'
    rcases c'.inv with ⟨-, rfl⟩ | ⟨rest, e, V₀, he, -, -⟩
    · rfl
    · exact absurd he.symm (by simp)
  | snoc c₁ hm ih =>
    intro c'
    rcases c'.inv with ⟨he, -⟩ | ⟨rest, e, V₀, he, c₂, hm₂⟩
    · exact absurd he (by simp)
    · obtain ⟨rfl, h2⟩ := List.append_inj' he rfl
      simp only [List.cons.injEq, and_true] at h2; subst h2
      obtain rfl := ih c₂
      exact hI.data _ _ _ hm hm₂

/-- A name in the record has a list, a first transcript and a chain. -/
theorem name_src (hI : Inv ν ρ) (hB : Bound ρ.log) {sid V rho t a}
    (hn : .datum (.name sid V rho t) a ∈ ρ.log) : (∃ j M o k, .datum (.list j M o k) sid ∈ ρ.log) ∧
      ∃ D g u head rest, .datum (.first sid D g u) head ∈ ρ.log ∧ Chain ρ.log head rest V := by
  obtain ⟨k, hk, hka, hks⟩ := hI.names _ _ _ _ _ hn
  obtain ⟨x, hx, -, -, hb, W, hW, rest, V', -, c, hd⟩ := hI.disk k hk
  rw [hka, hks] at hd
  have := hB _ _ _ hn hd; simp only [Datum.name.injEq] at this; obtain ⟨-, rfl, -, -⟩ := this
  obtain ⟨M, hM⟩ := batch_of (hks ▸ hb)
  obtain ⟨o, l, -⟩ := hI.joined x hx _ M hM
  obtain ⟨-, -, -, g, u, f, -⟩ := hI.tested x hx _ hM W hW
  exact ⟨⟨_, _, _, _, l⟩, _, _, _, _, _, f, c⟩

theorem name_inj (hp : p.Ok) (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {a₁ a₂ : κ.Digest}
    (h₁ : ∃ sid V rho t, .datum (.name sid V rho t) a₁ ∈ ρ.log) (h₂ : ∃ sid V rho t, .datum (.name sid V rho t) a₂ ∈ ρ.log)
    (e : name' ρ a₁ = name' ρ a₂) : a₁ = a₂ := by
  obtain ⟨sid₁, V₁, rho₁, t₁, n₁⟩ := h₁
  obtain ⟨sid₂, V₂, rho₂, t₂, n₂⟩ := h₂
  rw [name'_eq hB n₁, name'_eq hB n₂] at e
  simp only [Name.mk.injEq] at e
  obtain ⟨em, ev, rfl, rfl⟩ := e
  obtain ⟨⟨_, _, _, _, l₁⟩, D₁, g₁, u₁, hd₁, r₁, f₁, c₁⟩ := name_src hI hB n₁
  obtain ⟨⟨_, _, _, _, l₂⟩, D₂, g₂, u₂, hd₂, r₂, f₂, c₂⟩ := name_src hI hB n₂
  obtain rfl := members_inj hν hI hB l₁ l₂ em
  rw [viewAt_eq hB ⟨_, _, _, _, f₁⟩ c₁, viewAt_eq hB ⟨_, _, _, _, f₂⟩ c₂] at ev
  obtain ⟨rfl, rfl⟩ := view_inj hp hν hI hB f₁ f₂ ev
  obtain rfl := chain_det hI c₁ c₂
  exact hI.data _ _ _ n₁ n₂

theorem leads_unique (hB : Bound ρ.log) {a : κ.Digest} {y₁ y₂ : HashIn p} (h₁ : Leads ρ a y₁) (h₂ : Leads ρ a y₂) :
    y₁ = y₂ := by
  have notChain {sid i d s D g u head rest} (hd : Entry.datum (.dealt sid i d) a ∈ ρ.log) (hf : .datum (.first s D g u) head ∈ ρ.log)
      (c : Chain ρ.log head rest a) : False := by
    rcases c.inv with ⟨-, rfl⟩ | ⟨_, _, _, -, -, hm⟩
    · have := hB _ _ _ hd hf; cases this
    · have := hB _ _ _ hd hm; cases this
  rcases h₁ with ⟨sid, i, d, hd, c₁⟩ | ⟨sid, D, g, u, head, rest, hf, c, rfl⟩ <;>
    rcases h₂ with ⟨sid', i', d', hd', c₂⟩ | ⟨sid', D', g', u', head', rest', hf', c', rfl⟩
  · have := hB _ _ _ hd hd'; simp only [Datum.dealt.injEq] at this; obtain ⟨rfl, rfl, rfl⟩ := this
    split at c₁ <;> split at c₂ <;> simp_all
  · exact (notChain hd hf' c').elim
  · exact (notChain hd' hf c).elim
  · obtain ⟨rfl, rfl⟩ := chain_unique hB ⟨_, _, _, _, hf⟩ ⟨_, _, _, _, hf'⟩ c c'
    have := hB _ _ _ hf hf'; simp only [Datum.first.injEq] at this; obtain ⟨rfl, -, -, -⟩ := this
    rfl

theorem routeG_eq (hB : Bound ρ.log) {a : κ.Digest} {y : HashIn p} (h : Leads ρ a y) : routeG ρ a = some y := by
  have ex : ∃ y, Leads ρ a y := ⟨y, h⟩
  simp only [routeG, dif_pos ex]
  exact congrArg some (leads_unique hB ex.choose_spec h)

section Shape
variable {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat)
include G in
/-- The length of a vector that a program opens reads no value. -/
theorem front_len (n : ℕ) (task : Task p) (s1 s1' : Vec 5 Fq) (τ τ' : ℕ → Fq) (V : View p) :
    ((programIn Γ H E n s1 τ task).run V).1.front.2.1.length = ((programIn Γ H E n s1' τ' task).run V).1.front.2.1.length := by
  have a := programIn_map (forget Fq) G H E n s1 τ task
  have b := programIn_map (forget Fq) G H E n s1' τ' task
  have e : (programIn Γ H E n (⇑(forget Fq) ∘ s1) (⇑(forget Fq) ∘ τ) task) = programIn Γ H E n (⇑(forget Fq) ∘ s1') (⇑(forget Fq) ∘ τ') task := rfl
  rw [a, b] at e
  have := congrArg (fun c => (c.run V).1.front.2.1.length) e
  simpa only [Plan.run_map, Plan.front_map, List.length_map] using this
end Shape

theorem key_eq (hI : Inv ν ρ) (hB : Bound ρ.log) {x y : Proc κ} (hx : x ∈ ρ.procs) (hy : y ∈ ρ.procs) (e : x.job = y.job) :
    (ρ.key x).1 = (ρ.key y).1 ∧ (ρ.key x).2.1 = (ρ.key y).2.1 := by
  have := named_eq hI hB hx hy e
  unfold State.named at this; unfold State.key
  rw [e] at this ⊢
  cases hj : y.job with
  | keygen c => exact ⟨rfl, rfl⟩
  | sign c a w B =>
    rw [hj] at this; simp only [Option.some.injEq, Prod.mk.injEq] at this
    unfold State.key at this; rw [e, hj] at this; exact this

theorem member_spec {sid : κ.Digest} {j : Party p} {x : Proc κ × ℕ} (h : x ∈ ρ.member sid j) :
    ρ.procs[x.2]? = some x.1 ∧ x.1.party = j ∧ x.1.batch.map (·.1) = some sid := by
  rw [Option.mem_def] at h
  have m := List.mem_of_find?_eq_some h
  have s := List.find?_some h
  simp only [decide_eq_true_eq] at s
  exact ⟨by simpa using List.mem_zipIdx_iff_getElem?.1 m, s⟩

theorem pads_unique {Γ H E} (G : Γ.Good) (hI : Inv ν ρ) (hB : Bound ρ.log) {F : Format κ} {k sid d u i l} {y₁ y₂ : PadIn p}
    (h₁ : Pads ρ F Γ H E k sid d u i l y₁) (h₂ : Pads ρ F Γ H E k sid d u i l y₂) : y₁ = y₂ := by
  obtain ⟨j₁, x₁, hx₁, W₁, hW₁, rest₁, V₁, G₁, v₁, a₁, -, -, -, -, -, c₁, g₁, -, lt₁, inj₁, u₁, rfl⟩ := h₁
  obtain ⟨j₂, x₂, hx₂, W₂, hW₂, rest₂, V₂, G₂, v₂, a₂, -, -, -, -, -, c₂, g₂, -, lt₂, inj₂, u₂, rfl⟩ := h₂
  have := hB _ _ _ g₁ g₂; simp only [Datum.group.injEq] at this; obtain ⟨rfl, rfl⟩ := this
  obtain ⟨n₁, p₁, b₁⟩ := member_spec hx₁
  obtain ⟨n₂, p₂, b₂⟩ := member_spec hx₂
  have m₁ := List.mem_of_getElem? n₁; have m₂ := List.mem_of_getElem? n₂
  obtain ⟨M₁, e₁⟩ := batch_of b₁; obtain ⟨M₂, e₂⟩ := batch_of b₂
  obtain ⟨-, -, -, f₁, w₁, df₁, -⟩ := hI.tested _ m₁ _ e₁ W₁ hW₁
  obtain ⟨-, -, -, f₂, w₂, df₂, -⟩ := hI.tested _ m₂ _ e₂ W₂ hW₂
  obtain ⟨eh, rfl⟩ := chain_unique hB ⟨_, _, _, _, df₁⟩ ⟨_, _, _, _, df₂⟩ c₁ c₂
  rw [eh] at df₁
  have := hB _ _ _ df₁ df₂; simp only [Datum.first.injEq] at this; obtain ⟨-, eD, -, -⟩ := this
  obtain ⟨o₁, l₁, -⟩ := hI.joined _ m₁ _ _ e₁
  obtain ⟨o₂, l₂, -⟩ := hI.joined _ m₂ _ _ e₂
  obtain ⟨ej, rfl, -, -⟩ := list_unique hB l₁ l₂
  obtain ⟨k₁, k₂⟩ := key_eq hI hB m₁ m₂ ej
  have en : (node Γ H E ρ x₁.1 W₁.D rest₁).1.front.2.1.length = (node Γ H E ρ x₂.1 W₂.D rest₁).1.front.2.1.length := by
    simp only [node, e₁, e₂, Option.elim, program_eq, ej, k₁, k₂, eD]
    exact front_len G H E _ _ _ _ _ _ _
  rw [eD] at inj₁ lt₁ u₁ en; rw [en] at inj₁ lt₁ u₁
  obtain rfl := inj₁ lt₁ lt₂ (u₁.symm.trans u₂)
  rw [eh]

theorem routeP_eq {Γ H E} (G : Γ.Good) (hI : Inv ν ρ) (hB : Bound ρ.log) {F : Format κ} {k sid d u i l} {y : PadIn p}
    (h : Pads ρ F Γ H E k sid d u i l y) : routeP ρ F Γ H E k sid d u i l = some y := by
  have ex : ∃ y, Pads ρ F Γ H E k sid d u i l y := ⟨y, h⟩
  simp only [routeP, dif_pos ex]
  exact congrArg some (pads_unique G hI hB ex.choose_spec h)

/-- What the steps read of a sane record. -/
theorem facts {Γ H E} (F : Format κ) (hp : p.Ok) (G : Γ.Good) (h : Sane ν ρ) : Facts F Γ H E ν ρ := by
  obtain ⟨hν, hI, hB, -⟩ := h
  exact ⟨fun _ _ _ _ _ hl => listOf_eq hB hl, fun _ _ _ _ _ hl i => members_eq hν hI hB hl i,
    fun _ _ _ _ _ rest hl => view_eq hB hl rest, fun _ _ _ hh c => viewAt_eq hB hh c, fun _ _ _ _ _ hl => name'_eq hB hl,
    fun _ _ hl => body_eq hB hl, fun _ _ _ _ _ h₁ h₂ => gamma_eq hI h₁ h₂, fun _ _ _ _ _ _ _ _ _ _ h₁ h₂ e => sid_inj hν hI hB h₁ h₂ e,
    fun _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ e => view_inj hp hν hI hB h₁ h₂ e, fun _ _ h₁ h₂ e => name_inj hp hν hI hB h₁ h₂ e,
    fun _ _ _ _ h₁ h₂ e => hello_inj hν hI h₁ h₂ e, fun _ _ _ _ hy hp' hb => member_eq hν hI hB hy hp' hb,
    fun _ _ _ _ _ hi hj ha => accepted hi hj ha, fun _ _ hl => routeG_eq hB hl, fun _ _ _ _ _ _ _ hl => routeP_eq G hI hB hl⟩

/-- A dealing or a first transcript of the record lies in a batch with a list. -/
theorem listed_of_member (hI : Inv ν ρ) {sid : κ.Digest} {j : Party p} {x : Proc κ × ℕ} (hx : x ∈ ρ.member sid j) :
    ∃ job M o k, .datum (.list job M o k) sid ∈ ρ.log := by
  obtain ⟨hn, -, hb⟩ := member_spec hx
  obtain ⟨M, e⟩ := batch_of hb
  obtain ⟨o, l, -⟩ := hI.joined _ (List.mem_of_getElem? hn) _ _ e
  exact ⟨_, _, _, _, l⟩

theorem listed_of_first (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {sid D g u head}
    (hf : .datum (.first sid D g u) head ∈ ρ.log) : ∃ job M o k, .datum (.list job M o k) sid ∈ ρ.log := by
  obtain ⟨n, x, -, hm, -⟩ := heads_of_first hν hI hB hf
  exact listed_of_member hI (x := (x, n)) hm

theorem leads_inj (hp : p.Ok) (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {a a' : κ.Digest} {y : HashIn p}
    (h : Leads ρ a y) (h' : Leads ρ a' y) : a = a' := by
  rcases h with ⟨sid, i, d, hd, c⟩ | ⟨sid, D, g, u, head, rest, hf, ch, rfl⟩ <;>
    rcases h' with ⟨sid', i', d', hd', c'⟩ | ⟨sid', D', g', u', head', rest', hf', ch', e⟩
  · by_cases hi : i ∈ p.C <;> by_cases hi' : i' ∈ p.C <;> simp only [hi, hi', if_true, if_false] at c c'
    · obtain ⟨⟨j, v, ha⟩, rfl⟩ := c
      obtain ⟨⟨j', v', ha'⟩, e⟩ := c'
      simp only [Prod.mk.injEq, Sum.inl.injEq, Option.some.injEq] at e
      obtain ⟨es, rfl, ep⟩ := e
      obtain ⟨x, hx, -⟩ := id ha; obtain ⟨x', hx', -⟩ := id ha'
      obtain ⟨_, _, _, _, l⟩ := listed_of_member hI hx
      obtain ⟨_, _, _, _, l'⟩ := listed_of_member hI hx'
      obtain rfl := sid_inj hν hI hB l l' es
      have pe := congrFun (congrFun ep i) ⟨0, by omega⟩
      simp only [pointsFor, if_true] at pe
      have ea := point_injective hp.1 pe
      have d₁ : ∃ v, ρ.Accepted sid i d (epsilon (h := ⟨i⟩) fun a => ∃ v, ρ.Accepted sid i d a v) v :=
        epsilon_spec (p := fun a => ∃ v, ρ.Accepted sid i d a v) ⟨j, v, ha⟩
      have d₂ : ∃ v, ρ.Accepted sid i d' (epsilon (h := ⟨i⟩) fun a => ∃ v, ρ.Accepted sid i d' a v) v :=
        epsilon_spec (p := fun a => ∃ v, ρ.Accepted sid i d' a v) ⟨j', v', ha'⟩
      rw [ea] at d₁
      obtain ⟨v₁, y₁, hy₁, h'₁, hh'₁, hd'₁, -⟩ := d₁
      obtain ⟨v₂, y₂, hy₂, h'₂, hh'₂, hd'₂, -⟩ := d₂
      rw [Option.mem_def] at hy₁ hy₂; rw [hy₁] at hy₂; cases hy₂
      obtain rfl := heads_unique hB hh'₁ hh'₂
      rw [hd'₁] at hd'₂; cases hd'₂
      exact hI.data _ _ _ hd hd'
    · obtain ⟨-, e₁⟩ := c; obtain ⟨-, e₂⟩ := c'; rw [e₁] at e₂; simp at e₂
    · obtain ⟨-, e₁⟩ := c; obtain ⟨-, e₂⟩ := c'; rw [e₁] at e₂; simp at e₂
    · obtain ⟨⟨x, hx, ho⟩, rfl⟩ := c
      obtain ⟨⟨x', hx', ho'⟩, e⟩ := c'
      simp only [Prod.mk.injEq, Sum.inl.injEq] at e
      obtain ⟨es, rfl, -⟩ := e
      obtain ⟨_, _, _, _, l⟩ := listed_of_member hI hx
      obtain ⟨_, _, _, _, l'⟩ := listed_of_member hI hx'
      obtain rfl := sid_inj hν hI hB l l' es
      rw [Option.mem_def] at hx hx'; rw [hx] at hx'; cases hx'
      rw [ho] at ho'; cases ho'
      exact hI.data _ _ _ hd hd'
  · split at c <;> (obtain ⟨-, rfl⟩ := c; simp at e)
  · split at c' <;> (obtain ⟨-, e⟩ := c'; simp at e)
  · simp only [Prod.mk.injEq, Sum.inr.injEq] at e
    obtain ⟨es, ev⟩ := e
    obtain ⟨_, _, _, _, l⟩ := listed_of_first hν hI hB hf
    obtain ⟨_, _, _, _, l'⟩ := listed_of_first hν hI hB hf'
    obtain rfl := sid_inj hν hI hB l l' es
    obtain ⟨rfl, rfl⟩ := view_inj hp hν hI hB hf hf' ev
    exact chain_det hI ch ch'

theorem pair_eq {a j a' j' : Party p} (h₁ : min a j = min a' j') (h₂ : max a j = max a' j') :
    (a = a' ∧ j = j') ∨ (a = j' ∧ j = a') := by
  rcases le_total a j with h | h <;> rcases le_total a' j' with h' | h' <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h'] at h₁ h₂ <;> simp_all

theorem pads_inj {Γ H E} (hp : p.Ok) (G : Γ.Good) (hν : Function.Injective ν) (hI : Inv ν ρ) (hB : Bound ρ.log) {F : Format κ}
    {k k' sid sid₂ d d' u u' i i' l l'} {y : PadIn p} (h₁ : Pads ρ F Γ H E k sid d u i l y) (h₂ : Pads ρ F Γ H E k' sid₂ d' u' i' l' y) :
    k = k' ∧ sid = sid₂ ∧ d = d' ∧ u = u' ∧ i = i' ∧ l = l' := by
  obtain ⟨j₁, x₁, hx₁, W₁, hW₁, rest₁, V₁, G₁, v₁, a₁, ha₁, hj₁, ei₁, el₁, -, c₁, g₁, ek₁, lt₁, inj₁, u₁, rfl⟩ := h₁
  obtain ⟨j₂, x₂, hx₂, W₂, hW₂, rest₂, V₂, G₂, v₂, a₂, ha₂, hj₂, ei₂, el₂, -, c₂, g₂, ek₂, lt₂, inj₂, u₂, e⟩ := h₂
  simp only [Prod.mk.injEq] at e
  obtain ⟨es, ev, rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨n₁, p₁, b₁⟩ := member_spec hx₁
  obtain ⟨n₂, p₂, b₂⟩ := member_spec hx₂
  have m₁ := List.mem_of_getElem? n₁; have m₂ := List.mem_of_getElem? n₂
  obtain ⟨M₁, e₁⟩ := batch_of b₁; obtain ⟨M₂, e₂⟩ := batch_of b₂
  obtain ⟨o₁, l₁, -⟩ := hI.joined _ m₁ _ _ e₁
  obtain ⟨o₂, l₂, -⟩ := hI.joined _ m₂ _ _ e₂
  obtain rfl := sid_inj hν hI hB l₁ l₂ es
  obtain ⟨ej, rfl, -, -⟩ := list_unique hB l₁ l₂
  obtain ⟨-, -, -, f₁, w₁, df₁, -⟩ := hI.tested _ m₁ _ e₁ W₁ hW₁
  obtain ⟨-, -, -, f₂, w₂, df₂, -⟩ := hI.tested _ m₂ _ e₂ W₂ hW₂
  obtain ⟨eh, rfl⟩ := view_inj hp hν hI hB df₁ df₂ ev
  rw [eh] at c₁ df₁
  obtain rfl := chain_det hI c₁ c₂
  obtain rfl := hI.data _ _ _ g₁ g₂
  have := hB _ _ _ df₁ df₂; simp only [Datum.first.injEq] at this; obtain ⟨-, eD, -, -⟩ := this
  obtain ⟨k₁, k₂⟩ := key_eq hI hB m₁ m₂ ej
  have en : (node Γ H E ρ x₁.1 W₁.D rest₁).1.front.2.1.length = (node Γ H E ρ x₂.1 W₂.D rest₁).1.front.2.1.length := by
    simp only [node, e₁, e₂, Option.elim, program_eq, ej, k₁, k₂, eD]
    exact front_len G H E _ _ _ _ _ _ _
  have hc₁ : j₁ ∉ p.C := p₁ ▸ (hI.honest _ _ n₁).1
  have hc₂ : j₂ ∉ p.C := p₂ ▸ (hI.honest _ _ n₂).1
  have ne₁ : a₁ ≠ j₁ := (Finset.mem_erase.1 ha₁).1
  refine ⟨?_, rfl, rfl, by rw [u₁, u₂, en, eD], rfl, rfl⟩
  rw [ek₁, ek₂]
  rcases pair_eq (ei₁.symm.trans ei₂) (el₁.symm.trans el₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Option.mem_def] at hx₁ hx₂; rw [hx₁] at hx₂; cases hx₂; rfl
  · rw [if_neg hc₂, if_neg hc₁]

theorem routeG_some {a : κ.Digest} {y : HashIn p} (h : routeG ρ a = some y) : Leads ρ a y := by
  unfold routeG at h; split at h
  · rename_i ex; cases h; exact ex.choose_spec
  · cases h
theorem routeP_some {Γ H E} {F : Format κ} {k sid d u i l} {y : PadIn p} (h : routeP ρ F Γ H E k sid d u i l = some y) :
    Pads ρ F Γ H E k sid d u i l y := by
  unfold routeP at h; split at h
  · rename_i ex; cases h; exact ex.choose_spec
  · cases h

theorem route_cases {Γ H E} {F : Format κ} (x : In κ) : (∃ a y, x = .challenge a ∧ routeG ρ a = some y ∧ route ρ F Γ H E x = .inl (.inl y)) ∨
    (∃ k sid d u i l y, x = .pad k sid d u i l ∧ routeP ρ F Γ H E k sid d u i l = some y ∧ route ρ F Γ H E x = .inl (.inr y)) ∨
    route ρ F Γ H E x = .inr x := by
  cases x with
  | challenge a =>
    cases h : routeG ρ a with
    | none => exact .inr (.inr (by simp [route, h]))
    | some y => exact .inl ⟨a, y, rfl, h, by simp [route, h]⟩
  | pad k sid d u i l =>
    cases h : routeP ρ F Γ H E k sid d u i l with
    | none => exact .inr (.inr (by simp [route, h]))
    | some y => exact .inr (.inl ⟨k, sid, d, u, i, l, y, rfl, h, by simp [route, h]⟩)
  | _ => exact .inr (.inr rfl)

theorem routes : Routes := by
  rintro p κ F Γ G H E ν ρ hp ⟨hν, hI, hB, -⟩ x x' e
  rcases route_cases (ρ := ρ) (Γ := Γ) (H := H) (E := E) (F := F) x with ⟨a, y, rfl, hy, ex⟩ | ⟨k, sid, d, u, i, l, y, rfl, hy, ex⟩ | ex <;>
  rcases route_cases (ρ := ρ) (Γ := Γ) (H := H) (E := E) (F := F) x' with ⟨a', y', rfl, hy', ex'⟩ | ⟨k', sid', d', u', i', l', y', rfl, hy', ex'⟩ | ex' <;>
  rw [ex, ex'] at e <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
  · subst e; rw [leads_inj hp hν hI hB (routeG_some hy) (routeG_some hy')]
  · subst e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := pads_inj hp G hν hI hB (routeP_some hy) (routeP_some hy')
    rfl
  · exact e
end Gyre.Late
