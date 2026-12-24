import Seed.Witness.PhaseGoes
/-! # A whole batch in step -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Seed.Witness Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}
  [hk : Fact (∀ r i j s s', w.Opens r i j s s')]
variable {n : w.τ.Name} {y y' : Slot w.τ → F} {s s' : Step}

/-- The parties of S have made their posts of the step s. -/
def Stand (z : w.Draws) (n : w.τ.Name) (y : Slot w.τ → F) (s : Step) (S : Finset F) (σ : w.State) : Prop :=
  (σ.shift.poly = 0 ∧ σ.shift.tail = none) ∧ ∀ j ∈ S, Free σ j ∧ Has z n y s j (σ.mem j)
/-- σ' follows σ by rounds of parties of S in the batch n. -/
structure Onward (z : w.Draws) (n : w.τ.Name) (S : Finset F) (σ σ' : w.State) : Prop where
  same : σ'.corrupt = σ.corrupt ∧ σ'.wiped = σ.wiped ∧ σ'.exposed = σ.exposed ∧ σ'.fixed = σ.fixed ∧ σ'.shift = σ.shift
  log : σ.log ⊆ σ'.log
  mem : ∀ j ∉ S, σ'.mem j = σ.mem j
  sec : #(n.2 ∪ σ.exposed) ≤ f → Sec z σ → Sec z σ'
  set : σ.secret ≠ none → σ'.secret ≠ none
theorem Onward.trans {S} {σ'' : w.State} (h : Onward z n S σ σ') (h' : Onward z n S σ' σ'') : Onward z n S σ σ'' :=
  let ⟨a1, a2, a3, a4, a5⟩ := h.same; let ⟨b1, b2, b3, b4, b5⟩ := h'.same
  ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩, List.Subset.trans h.log h'.log,
    fun j hj => (h'.mem j hj).trans (h.mem j hj), fun a b => h'.sec (a3 ▸ a) (h.sec a b), fun a => h'.set (h.set a)⟩
theorem Next.free {L O} (h : Next z L O σ σ') {j} (a : Free σ j) : Free σ' j := by rwa [Free, h.same.1, h.same.2.1]

/-- The parties of S take the posts P of the step s, and P0 fills the board at the other places. -/
def relay (S : Finset F) (s : Step) (P P0 : w.Board) (c : w.Board → w.Adversary α) : w.Adversary α :=
  stage (give s P) S.toList P0 c
theorem relay_runs (real : Bool) {S : Finset F} {P : w.Board} {o : F → Post F w.τ} (h : Stand z n y s S σ)
    (hP : ∀ j ∈ S, ∀ i u, P i = some u → u.2.1.step = s ∧ Sig σ i u.1 u.2.1)
    (hg : ∀ j ∈ S, ∀ m, Has z n y s j m → Turns z j m s P (o j) (Has z n y' s' j)) (hw : real = true ∨ s'.rank < 7) :
    ∃ σ', Onward z n S σ σ' ∧ Stand z n y' s' S σ' ∧ (∀ j ∈ S, (j, (o j).1, (o j).2.1) ∈ σ'.log) ∧
      (7 ≤ s'.rank → S.Nonempty → σ'.secret ≠ none) ∧ (s'.rank < 7 → σ'.secret = σ.secret) ∧
      ∀ P0 (c : w.Board → w.Adversary α) r, Runs (host real z) (c fun i => if i ∈ S then some (o i) else P0 i) σ' r →
        Runs (host real z) (relay S s P P0 c) σ r := by
  obtain ⟨σ', hn, hQ, -, run⟩ := stage_runs (α := α) real (give s P) (Has z n y' s') (fun j => some (o j)) S.toList σ
    S.nodup_toList h.1 (fun j hj => (h.2 j (mem_toList.1 hj)).1) (fun j hj => filtered_give (hP j (mem_toList.1 hj)))
    (fun j hj => hg j (mem_toList.1 hj) _ (h.2 j (mem_toList.1 hj)).2) (hw.imp id fun a j M q b => by
      have := q.went.1 b; omega)
  refine ⟨σ', ⟨hn.same, hn.log, fun j hj => hn.mem j (by simpa using hj), fun a => hn.sec fun j hj _ => (hQ j hj).out ▸
      a,
    fun a => hn.set (.inl a)⟩, ⟨hn.same.2.2.2.2 ▸ h.1, fun j hj => ⟨hn.free (h.2 j hj).1, hQ j (mem_toList.2 hj)⟩⟩,
    fun j hj => hn.posted j (mem_toList.2 hj) _ rfl, fun a ⟨j, hj⟩ => hn.set (.inr ⟨j, mem_toList.2 hj,
      (hQ j (mem_toList.2 hj)).went.2 a⟩), fun a => hn.keep fun j hj b => by have := (hQ j hj).went.1 b; omega,
    fun P0 c r a => run P0 c r (by simpa only [mem_toList] using a)⟩

/-- All active parties take the posts of each step in turn. -/
def chain (n : w.τ.Name) : List Step → w.Board → (w.Board → w.Adversary α) → w.Adversary α
  | [], P, c => c P
  | s :: ss, P, c => relay (w.act n) s P (fun _ => none) fun P' => chain n ss P' c
/-- From σ, the steps ss on the posts p lead to a state with the posts o of the step s'. -/
def Leads (real : Bool) (z : w.Draws) (n : w.τ.Name) (σ : w.State) (ss : List Step) (P : w.Board) (y' : Slot w.τ → F)
    (s' : Step) (o : F → Post F w.τ) (α : Type) : Prop :=
  ∃ σ', Onward z n (w.act n) σ σ' ∧ Stand z n y' s' (w.act n) σ' ∧ (∀ j ∈ w.act n, (j, (o j).1, (o j).2.1) ∈ σ'.log) ∧
    (7 ≤ s'.rank → (w.act n).Nonempty → σ'.secret ≠ none) ∧ (s'.rank < 7 → σ'.secret = σ.secret) ∧
    ∀ ts (c : w.Board → w.Adversary α) r, Runs (host real z) (chain n ts (on n o) c) σ' r →
      Runs (host real z) (chain n (ss ++ ts) P c) σ r
theorem Leads.step {real ss P} {o o' : F → Post F w.τ} (h : Leads real z n σ ss P y s o α) (hs : s.rank < s'.rank)
    (hc : ∀ i, (o i).2.1.step = s ∧ ∀ j m, Has z n y s j m → context w.plan m s = (o i).1)
    (hg : ∀ j ∈ w.act n, ∀ m, Has z n y s j m → Turns z j m s (on n o) (o' j) (Has z n y' s' j))
    (hw : real = true ∨ s'.rank < 7) : Leads real z n σ (ss ++ [s]) P y' s' o' α := by
  obtain ⟨σ₁, l1, h1, p1, -, k1, r1⟩ := h
  obtain ⟨σ₂, l2, h2, p2, s2, k2, r2⟩ := relay_runs (α := α) real h1 (fun j hj i u e => by
    by_cases hi : i ∈ w.act n
    · obtain rfl := Option.some.inj ((on_pos o hi).symm.trans e)
      exact ⟨(hc i).1, .inr (p1 i hi)⟩
    · cases (on_neg o hi).symm.trans e) hg hw
  exact ⟨σ₂, l1.trans l2, h2, p2, s2, fun a => (k2 a).trans (k1 (by omega)), fun ts c r a => by
    rw [List.append_assoc]; exact r1 _ c r (r2 _ _ r a)⟩

/-- The active parties are about to start the batch n. -/
def Ready (n : w.τ.Name) (σ : w.State) : Prop := (σ.shift.poly = 0 ∧ σ.shift.tail = none) ∧ n.1.val ≤ f ∧ #n.2 ≤ f ∧
  ∀ j ∈ w.act n, Free σ j ∧ (σ.mem j).batch = n.1 ∧ (σ.mem j).out = n.2 ∧ (σ.mem j).last = none ∧ (σ.mem j).went =
      false ∧
    (σ.mem j).squares = none
theorem round_join {j : F} {m : Member F w.τ} (h1 : m.batch = n.1) (h2 : m.out = n.2) (h3 : m.last = none)
    (hb : n.1.val ≤ f) (hn : #n.2 ≤ f) (hj : j ∈ w.act n) (x) :
    round w.plan (raw z) (env0 z j) m x = some ({ m with last := some .join }, some (pJoin n j)) := by
  obtain ⟨b, X⟩ := n
  subst h1 h2
  unfold round
  simp only [h3]
  exact if_pos ⟨hb, hn, hj⟩
theorem leads_join (real : Bool) (h : Ready n σ) : Leads real z n σ [.join] (fun _ => none) y .join (pJoin n) α := by
  obtain ⟨h1, hb, hn, h⟩ := h
  obtain ⟨σ', nx, hQ, -, run⟩ := stage_runs (z := z) (α := α) real (give .join fun _ => none) (Has z n y .join)
      (fun j => some (pJoin n j))
    (w.act n).toList σ (nodup_toList _) h1 (fun j hj => (h j (mem_toList.1 hj)).1)
    (fun j hj => filtered_give (σ := σ) nofun) (fun j hj => by
      obtain ⟨-, a1, a2, a3, a4, a5⟩ := h j (mem_toList.1 hj)
      exact ⟨_, round_join a1 a2 a3 hb hn (mem_toList.1 hj) _, a1, a2, rfl, nofun, nofun, nofun, nofun, nofun, nofun,
          by simp [a4, Step.rank], fun _ => a5⟩)
    (.inr fun j M q b => by have := q.went.1 b; simp [Step.rank] at this)
  have k := nx.keep fun j hj b => by have := (hQ j hj).went.1 b; simp [Step.rank] at this
  exact ⟨σ', ⟨nx.same, nx.log, fun j hj => nx.mem j (by simpa using hj), fun _ a => by rwa [Sec, k], fun a => k ▸ a⟩,
    ⟨nx.same.2.2.2.2 ▸ h1, fun j hj => ⟨nx.free (h j hj).1, hQ j (mem_toList.2 hj)⟩⟩,
    fun j hj => nx.posted j (mem_toList.2 hj) _ rfl, nofun, fun _ => k,
    fun ts c r a => run _ _ r (by simp only [mem_toList]; exact a)⟩

variable (hl : w.Live) (real : Bool) (h : Ready n σ)
include hl h
theorem leads_spread : Leads real z n σ [.join, .join, .deal, .state] (fun _ => none) y .spread
    (pSpread z n (maskedN z n)) α :=
  (((leads_join real h).step (by decide) (fun _ => ⟨rfl, fun _ _ a => congrArg Ctx.name a.name⟩)
    (fun _ hj _ => goes_deal hl hj) (.inr (by decide))).step (by decide)
    (fun _ => ⟨rfl, fun _ _ a => congrArg Ctx.run (a.run le_rfl)⟩) (fun _ hj _ => goes_state hl hj)
        (.inr (by decide))).step
    (by decide) (fun _ => ⟨rfl, fun _ _ a => congrArg Ctx.run (a.run (by decide))⟩) (fun _ hj _ => goes_spread hl hj)
    (.inr (by decide))
theorem leads_gather : Leads real z n σ [.join, .join, .deal, .state, .spread] (fun _ => none) y .gather
    (pGather z n (maskedN z n) (maskedN z n 0)) α :=
  (leads_spread hl real h).step (by decide) (fun _ => ⟨rfl, fun _ _ a => congrArg Ctx.counted (a.counted (by decide))⟩)
    (fun _ hj _ => goes_gather hl h.2.2.1 hj (low_masked hl h.2.2.1) fun _ _ => rfl) (.inr (by decide))
omit hl h in
def squaresN (z : w.Draws) (n : w.τ.Name) : Slot w.τ → F := trim w.plan (colAt (maskedN z n 0))
theorem leads_decide : Leads real z n σ [.join, .join, .deal, .state, .spread, .gather] (fun _ => none) (squaresN z n)
    .decide
    (pDecide z n (some (squaresN z n))) α :=
  (leads_gather (y := 0) hl real h).step (by decide)
      (fun _ => ⟨rfl, fun _ _ a => congrArg Ctx.counted (a.counted (by decide))⟩)
    (fun _ hj _ => goes_go hl h.2.2.1 hj) (.inr (by decide))
theorem leads_digits (hT : w.base.T ≤ #(w.act n)) : Leads true z n σ
    [.join, .join, .deal, .state, .spread, .gather, .decide]
    (fun _ => none) (squaresN z n) .digits (pDigits z n (squaresN z n)) α :=
  (leads_decide hl true h).step (by decide) (fun _ => ⟨rfl, fun _ _ a => congrArg Ctx.name a.name⟩)
    (fun _ _ _ => goes_digits hl hT) (.inl rfl)
theorem leads_show (hT : w.base.T ≤ #(w.act n)) (hh : w.act n ⊆ w.holds) : Leads true z n σ
    [.join, .join, .deal, .state, .spread, .gather, .decide, .digits, .spreadKeys, .gatherKeys] (fun _ => none)
    (squaresN z n) .show (pShow z n (squaresN z n)) α :=
  (((leads_digits hl h hT).step (by decide) (fun _ => ⟨rfl, fun _ _ a => a.go (by decide)⟩)
    (fun _ hj _ => goes_keys hl h.2.2.1 hj (hh hj)) (.inl rfl)).step (by decide)
    (fun _ => ⟨rfl, fun _ _ a => a.go (by decide)⟩) (fun _ hj _ => goes_result hl h.2.2.1 hj) (.inl rfl)).step
    (by decide) (fun _ => ⟨rfl, fun _ _ a => a.go (by decide)⟩) (fun _ hj _ => goes_show hl h.2.2.1 hj) (.inl rfl)

omit hl h in
/-- Runs the batch n, makes the root that j shows final, and says whether the secret is answered. -/
def wholeBatch (n : w.τ.Name) (j : F) : w.Adversary Bool :=
  chain n [.join, .join, .deal, .state, .spread, .gather, .decide, .digits, .spreadKeys, .gatherKeys] (fun _ => none)
    fun P => match P j with
      | some (_, .show t, _) => .ask (.fix t) fun _ => .ask .secret fun a => .ret a.isSome
      | _ => .ret false
theorem wholeBatch_runs (hT : w.base.T ≤ #(w.act n)) (hh : w.act n ⊆ w.holds) {j : F} (hj : j ∈ w.act n) (hs : Sec z σ)
    (he : σ.exposed ⊆ σ.corrupt ∩ w.base.committee) (hp : #(n.2 ∪ {i ∈ w.base.committee | i ∈ σ.corrupt}) ≤ f)
    (ho : ∀ i ∉ w.act n, (σ.mem i).out ⊆ n.2) :
    ∃ σ', Runs (host true z) (wholeBatch n j) σ (true, σ') ∧ (∃ t, (t, true) ∈ σ'.fixed) ∧
      ∀ i ∈ w.act n, (σ'.mem i).batch = n.1 ∧ (σ'.mem i).out = n.2 := by
  obtain ⟨σ₁, l, st, p, s1, -, run⟩ := leads_show (z := z) (α := Bool) hl h hT hh
  have e : step z σ₁ true (.fix (rootN z n (squaresN z n))) =
      { σ₁ with fixed := (rootN z n (squaresN z n), true) :: σ₁.fixed } := by
    simp only [step]
    rw [if_pos (hT.trans (card_le_card fun i hi => mem_filter.2 ⟨(mem_sdiff.1 hi).1, .inr (p i hi)⟩)),
      @decide_eq_true _ (propDecidable _)]
    intro i
    refine le_trans (card_le_card ?_) hp
    rw [l.same.1]
    by_cases hi : i ∈ w.act n
    · rw [(st.2 i hi).2.out]
    · rw [l.mem i hi]; exact union_subset_union_left (ho i hi)
  obtain ⟨a, ha⟩ := (l.sec (le_trans (card_le_card (union_subset_union_right fun i hi =>
    mem_filter.2 (mem_inter.1 (he hi)).symm)) hp) hs).resolve_left (s1 (by decide) ⟨j, hj⟩)
  refine ⟨{ σ₁ with fixed := (rootN z n (squaresN z n), true) :: σ₁.fixed }, run [] _ _ ?_, ⟨_, List.mem_cons_self⟩,
    fun i hi => ⟨(st.2 i hi).2.batch, (st.2 i hi).2.out⟩⟩
  simp only [chain, on_pos _ hj, pShow, lone]
  refine Runs.ask (Runs.ask ?_)
  dsimp only [host]
  rw [e]
  simp only [reply, step, ha]
  exact Runs.ret ..
end Seed.Phase.Game
