import Seed.Witness.PhaseHost
/-! # The first batch in step, over any host: an adversary that relays posts reaches a final root -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Host
open Classical Finset Common Seed.Witness
variable {F : Type} [Field F] {τ : Types} {g : Host F τ} {tl : F → τ.Tl → F} {α Q : Type} {R : Q → Type}
  (emb : Act F τ → Q) (back : ∀ a, R (emb a) → a.Reply) {h : (x : Q) → Scene F τ → R x × Scene F τ}

/-- Each party of the list takes its delivery, and the adversary notes its post. -/
def stage (x : F → Inbox F τ) : List F → Board F τ → (Board F τ → Prog Q R α) → Prog Q R α
  | [], P, c => c P
  | j :: L, P, c => .ask (emb (.round j (x j))) fun r => stage x L (Function.update P j (back _ r).join) c
/-- The parties of A take the posts of each step in turn. -/
def chain (A : Finset F) : List Step → Board F τ → (Board F τ → Prog Q R α) → Prog Q R α
  | [], P, c => c P
  | s :: ss, P, c => stage emb back (give s P) A.toList (fun _ => none) fun P' => chain A ss P' c
/-- Runs the first batch and makes the root that j shows final. -/
def wholeBatch (A : Finset F) (j : F) : Prog Q R Unit :=
  chain emb back A [.join, .join, .deal, .state, .spread, .gather, .decide, .digits, .spreadKeys, .gatherKeys]
    (fun _ => none) fun P => match P j with
      | some (_, .show t, _) => .ask (emb (.fix t)) fun _ => .ret ()
      | _ => .ret ()

variable {emb back} (hh : ∀ a σ, back a (h (emb a) σ).1 = g.reply σ a ∧ (h (emb a) σ).2 = g.step σ a)
/-- Nobody is corrupt, has erased or is exposed. -/
def Calm (σ : Scene F τ) : Prop := σ.corrupt = ∅ ∧ σ.wiped = ∅ ∧ σ.exposed = ∅
include hh
theorem stage_runs (x : F → Inbox F τ) (E : F → Member F τ → Prop) (O : Board F τ) :
    ∀ (L : List F) (σ : Scene F τ), L.Nodup → Calm σ → (∀ j ∈ L, j ∈ g.act) →
      (∀ j ∈ L, ∀ σ' : Scene F τ, σ.log ⊆ σ'.log → g.filtered σ' (x j) = x j) →
      (∀ j ∈ L, ∃ M, round g.plan (g.tablesOf (σ.mem j) (x j)) (g.env j) (σ.mem j) (x j) = some (M, O j) ∧ E j M) →
      ∃ σ', Calm σ' ∧ σ.log ⊆ σ'.log ∧ (∀ j ∉ L, σ'.mem j = σ.mem j) ∧
        (∀ j ∈ L, E j (σ'.mem j) ∧ ∀ y ∈ O j, (j, y.1, y.2.1) ∈ σ'.log) ∧ ∀ P (c : Board F τ → Prog Q R α) r,
          Runs h (c fun i => if i ∈ L then O i else P i) σ' r → Runs h (stage emb back x L P c) σ r
  | [], σ, _, hc, _, _, _ => ⟨σ, hc, List.Subset.refl _, fun _ _ => rfl, nofun, fun P c r h => by simpa [stage] using h⟩
  | j :: L, σ, hn, hc, hf, hx, hr => by
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨M, hM, hE⟩ := hr j (by simp)
    have ho : g.out σ j (x j) = some (M, O j) := by
      rw [out, if_pos ⟨hf j (by simp), by simp [hc.1], .inl (by simp [hc.2.1])⟩,
        hx j (by simp) σ (List.Subset.refl _), hM]
    have e1 : g.reply σ (.round j (x j)) = some (O j) := by rw [reply, ho]; rfl
    have e2 : Calm (g.step σ (.round j (x j))) ∧ (g.step σ (.round j (x j))).mem = Function.update σ.mem j M ∧
        (g.step σ (.round j (x j))).log = ((O j).map fun y => (j, y.1, y.2.1)).toList ++ σ.log := by
      simp only [step, ho]; exact ⟨hc, trivial, trivial⟩
    generalize hσ : g.step σ (.round j (x j)) = σ₁ at e2
    have l1 : σ.log ⊆ σ₁.log := e2.2.2 ▸ List.subset_append_right _ _
    have hm : ∀ i ≠ j, σ₁.mem i = σ.mem i := fun i a => by rw [e2.2.1, Function.update_of_ne a]
    obtain ⟨σ', c', l2, m2, k2, run⟩ := stage_runs x E O L σ₁ hn e2.1 (fun i hi => hf i (by simp [hi]))
      (fun i hi σ' a => hx i (by simp [hi]) σ' (List.Subset.trans l1 a))
      (fun i hi => hm i (fun e => hj (e ▸ hi)) ▸ hr i (by simp [hi]))
    refine ⟨σ', c', List.Subset.trans l1 l2, fun i hi => ?_, fun i hi => ?_, fun P c r a => Runs.ask ?_⟩
    · rw [m2 i fun a => hi (by simp [a]), hm i fun a => hi (by simp [a])]
    · rcases List.mem_cons.1 hi with rfl | hi
      · refine ⟨by rwa [m2 i hj, e2.2.1, Function.update_self], fun y hy => l2 ?_⟩
        rw [e2.2.2, Option.mem_def.1 hy]; simp
      · exact k2 i hi
    · rw [(hh _ _).1, (hh _ _).2, e1, hσ]
      refine run _ c r ?_
      convert a using 2
      funext i
      by_cases a : i ∈ L
      · simp [a]
      · by_cases b : i = j <;> simp [a, b]

omit hh in
theorem filtered_give {s : Step} {P : Board F τ} {j : F} {σ : Scene F τ}
    (k : ∀ i y, P i = some y → y.2.1.step = s ∧ g.parses y.2.1 ∧ (i, y.1, y.2.1) ∈ σ.log) (σ' : Scene F τ)
    (a : σ.log ⊆ σ'.log) : g.filtered σ' (give s P j) = give s P j := by
  refine Prod.ext (funext fun s' => funext fun i => ?_) rfl
  simp only [filtered, give]
  split_ifs with e
  · subst e
    cases hP : P i with
    | none => rfl
    | some y => exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true (p := g.Counts σ' y.1 s' i y.2.1)
        ⟨(k i y hP).1, (k i y hP).2.1, .inr (a (k i y hP).2.2)⟩⟩
  · rfl
omit hh in
variable (g tl) in
/-- All active parties have made their posts of the step s. -/
def Stand (s : Step) (σ : Scene F τ) : Prop := Calm σ ∧ (∀ j ∉ g.act, (σ.mem j).out = g.first) ∧
  ∀ j ∈ g.act, g.Has s j (σ.mem j) ∧ (j, (g.posts tl s j).1, (g.posts tl s j).2.1) ∈ σ.log
variable (hl : g.Live tl)
include hl
theorem joins_run : ∃ σ', g.Stand tl .join σ' ∧ ∀ ts (c : Board F τ → Prog Q R α) r,
    Runs h (chain emb back g.act ts (g.on (g.posts tl .join)) c) σ' r →
      Runs h (chain emb back g.act (.join :: ts) (fun _ => none) c) (.start g.first) r := by
  obtain ⟨σ', c', -, m, k, run⟩ := stage_runs (α := α) hh (give .join fun _ => none) (g.Has .join)
    (fun j => some (g.posts tl .join j)) g.act.toList (.start g.first) (nodup_toList _) ⟨rfl, rfl, rfl⟩
    (fun _ => mem_toList.1) (fun j _ => filtered_give nofun) fun j a =>
      ⟨{ out := g.first, last := some .join }, (if_pos ⟨Nat.zero_le _, hl.sizes.2.1, (hl.me j).symm ▸ mem_toList.1 a⟩ :
        join _ _ _ _ = _).trans
        (by rw [hl.me]; rfl), rfl, rfl, rfl, nofun, nofun, nofun, nofun, nofun, nofun⟩
  exact ⟨σ', ⟨c', fun j a => by rw [m j (mt mem_toList.1 a)],
    fun j a => ⟨(k j (mem_toList.2 a)).1, (k j (mem_toList.2 a)).2 _ rfl⟩⟩,
    fun ts c r a => run _ _ r (by simp only [mem_toList]; exact a)⟩
theorem step_runs {s s' : Step} (hs : rank s' = rank s + 1) (h10 : s' ≠ .reveal) {σ} (st : g.Stand tl s σ) :
    ∃ σ', g.Stand tl s' σ' ∧ ∀ ts (c : Board F τ → Prog Q R α) r,
      Runs h (chain emb back g.act ts (g.on (g.posts tl s')) c) σ' r →
        Runs h (chain emb back g.act (s :: ts) (g.on (g.posts tl s)) c) σ r := by
  obtain ⟨σ', c', -, m, k, run⟩ := stage_runs (α := α) hh (give s (g.on (g.posts tl s))) (g.Has s')
    (fun j => some (g.posts tl s' j)) g.act.toList σ (nodup_toList _) st.1 (fun _ => mem_toList.1)
    (fun j _ => filtered_give fun i y e => by
      obtain ⟨hi, e⟩ := Option.ite_none_right_eq_some.1 e
      cases e
      exact ⟨by cases s <;> first | rfl | (cases s' <;> simp [rank] at hs), hl.parses s i, (st.2.2 i hi).2⟩)
    fun j a => goes hl hs h10 (mem_toList.1 a) (st.2.2 j (mem_toList.1 a)).1
  exact ⟨σ', ⟨c', fun j a => by rw [m j (mt mem_toList.1 a)]; exact st.2.1 j a,
    fun j a => ⟨(k j (mem_toList.2 a)).1, (k j (mem_toList.2 a)).2 _ rfl⟩⟩,
    fun ts c r a => run _ _ r (by simp only [mem_toList]; exact a)⟩
/-- The relayed batch ends with a root that is final under the premise on X. -/
theorem wholeBatch_runs {j : F} (hj : j ∈ g.act) :
    ∃ r, Runs h (wholeBatch emb back g.act j) (.start g.first) r ∧ ∃ t, (t, true) ∈ r.2.fixed := by
  obtain ⟨_, s1, r1⟩ := joins_run (α := Unit) hh hl
  obtain ⟨_, s2, r2⟩ := step_runs (α := Unit) hh hl (s' := .deal) rfl nofun s1
  obtain ⟨_, s3, r3⟩ := step_runs (α := Unit) hh hl (s' := .state) rfl nofun s2
  obtain ⟨_, s4, r4⟩ := step_runs (α := Unit) hh hl (s' := .spread) rfl nofun s3
  obtain ⟨_, s5, r5⟩ := step_runs (α := Unit) hh hl (s' := .gather) rfl nofun s4
  obtain ⟨_, s6, r6⟩ := step_runs (α := Unit) hh hl (s' := .decide) rfl nofun s5
  obtain ⟨_, s7, r7⟩ := step_runs (α := Unit) hh hl (s' := .digits) rfl nofun s6
  obtain ⟨_, s8, r8⟩ := step_runs (α := Unit) hh hl (s' := .spreadKeys) rfl nofun s7
  obtain ⟨_, s9, r9⟩ := step_runs (α := Unit) hh hl (s' := .gatherKeys) rfl nofun s8
  obtain ⟨σ, st, r10⟩ := step_runs (α := Unit) hh hl (s' := .show) rfl nofun s9
  refine ⟨((), g.step σ (.fix (g.plan.root g.sq g.dgt (listOf (colAt (g.keys tl 0)))))), r1 _ _ _ (r2 _ _ _ (r3 _ _ _
    (r4 _ _ _ (r5 _ _ _ (r6 _ _ _ (r7 _ _ _ (r8 _ _ _ (r9 _ _ _ (r10 _ _ _ ?_))))))))),
    g.plan.root g.sq g.dgt (listOf (colAt (g.keys tl 0))), ?_⟩
  · simp only [chain, on_pos _ hj, posts, bare]
    exact Runs.ask (by rw [(hh _ _).2]; exact Runs.ret ..)
  · simp only [step]
    rw [if_pos (hl.sizes.2.2.2.1.trans (card_le_card fun i hi =>
      mem_filter.2 ⟨(mem_sdiff.1 hi).1, .inr (st.2.2 i hi).2⟩)), @decide_eq_true _ (propDecidable _)]
    · exact List.mem_cons_self
    · intro i
      rw [st.1.1, show (σ.mem i).out = g.first from (Classical.em _).elim (fun a => (st.2.2 i a).1.out) (st.2.1 i)]
      simpa using hl.sizes.2.1
end Seed.Phase.Host
