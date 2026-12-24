import SeedEngine.Specified.Witness.DealTools
/-! # An honest deal is taken, and no holder takes keys twice under a name -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Finset Classical Common
open Function hiding eval
open Setup Setup.Setting Setup.Proof Dealing Specified.Proof.Deals Setup.Witness
open GyreHelped.Links (eachOf)
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
namespace Deal

variable {P : Setup.Setting} (D : Dealing P) {α σ : Type}
  (g : (c : (ℕ × P.Terms) ⊕ D.Hash) → σ → PMF (Two (fun _ => Lot P) (Hash.Ans D) c × σ)) {s : St P} {t : σ}

/-- The parties of a list take their keys. The result says whether all took them. -/
def takes (runs : P.H → P.Id) : List P.H → D.Network Prop
  | [] => pure True
  | j :: l => do
    let a ← post D (.take (runs j))
    let b ← takes runs l
    pure (a ∧ b)

theorem on_takes {τ : P.Terms} {runs : P.H → P.Id} (inj : Injective runs) (a : Lot P) {l : List P.H} (nd : l.Nodup)
    (sent : ∀ j ∈ l, s.2 (runs j) = .sent ⟨j, τ, a.1⟩ a.2) (none : ∀ m h k, s.2 m = .stored h k → h.party ∉ l) :
    ∃ s' : St P, (∀ t, lawWith (under g (asking D)) (takes D runs l) (s, t) = .pure (True, s', t)) ∧
      (∀ j ∈ l, s'.2 (runs j) = .stored ⟨j, τ, a.1⟩ a.2) ∧ ∀ m, (∀ j ∈ l, runs j ≠ m) → s'.2 m = s.2 m := by
  induction l generalizing s with
  | nil => exact ⟨s, fun _ => rfl, nofun, fun _ _ => rfl⟩
  | cons j l ih =>
    have nj := (List.nodup_cons.1 nd).1
    have ne {i} (hi : i ∈ l) : runs i ≠ runs j := fun k => nj (inj k ▸ hi)
    obtain ⟨s', u, v, w⟩ := ih (s := (s.1, update s.2 (runs j) (.stored ⟨j, τ, a.1⟩ a.2))) (List.nodup_cons.1 nd).2
      (fun i hi => (update_of_ne (ne hi) ..).trans (sent i (List.mem_cons_of_mem _ hi))) fun m h k e c => by
        by_cases z : m = runs j
        · subst z; dsimp only at e; rw [update_self] at e; cases e; exact nj c
        · exact none m h k ((update_of_ne z ..).symm.trans e) (List.mem_cons_of_mem _ c)
    refine ⟨s', fun t => ?_, fun i hi => ?_, fun m hm => (w m fun i hi => hm i (List.mem_cons_of_mem _ hi)).trans
      (update_of_ne (hm j (List.mem_cons_self ..)).symm ..)⟩
    · rw [takes, on_take D g (sent j (List.mem_cons_self ..)) fun ⟨m, h, k, e, p, _⟩ => none m h k e (p ▸ List.mem_cons_self ..),
        lawWith_seq, u, PMF.pure_bind, lawWith_pure, and_self]
    · rcases List.mem_cons.1 hi with rfl | hi
      exacts [(w _ fun _ => ne).trans (update_self _ _ s.2), v i hi]

/-- What the holder `j` stores. -/
def kept (τ : P.Terms) (n : P.Dg) (keys : P.S → P.K) (j : P.H) : P.Result :=
  ⟨⟨j, τ, n⟩, fun U => if j ∈ P.members τ U then some (keys U) else none⟩

/-- All honest holders open a run, the dealer deals, and they take their keys. It gives what the deal shows and whether all took keys. -/
def whole (τ : P.Terms) (runs : P.H → P.Id) : D.Network (Option (P.Dg × (Dealt P → Option P.K)) × Prop) := do
  let a ← offer D τ runs
  let ok ← takes D runs (honestOf τ).toList
  pure (a, ok)

theorem on_whole {τ : P.Terms} {runs : P.H → P.Id} (inj : Injective runs) :
    ∃ after : Lot P → St P, (∀ a, ∀ j ∈ honestOf τ, shows D (after a).2 (.result (runs j)) = some (kept τ a.1 (fun U => a.2 (.inr U)) j)) ∧
      ∀ (β : Type) (f : _ → D.Network β), lawWith (under g (asking D)) (whole D τ runs >>= f) ((0, fun _ => .unused), t) =
        (g (.inl (0, τ)) t).bind fun r => lawWith (under g (asking D)) (f (shownOf τ r.1, True)) (after r.1, r.2) := by
  have free : ∀ j ∈ honestOf τ, ((0, fun _ => .unused) : St P).2 (runs j) = .unused := fun _ _ => rfl
  have k (a : Lot P) : ∃ s' : St P, (∀ t, lawWith (under g (asking D)) (takes D runs (honestOf τ).toList)
      (offered τ runs a (0, fun _ => .unused), t) = .pure (True, s', t)) ∧ ∀ j ∈ honestOf τ, s'.2 (runs j) = .stored ⟨j, τ, a.1⟩ a.2 := by
    obtain ⟨s', u, v, -⟩ := on_takes D g inj a (nodup_toList (honestOf τ)) (fun j hj => offered_sent inj free a (mem_toList.1 hj))
      fun m h k e _ => by
        by_cases c : ∃ j ∈ honestOf τ, runs j = m
        · obtain ⟨j, hj, rfl⟩ := c; rw [offered_sent inj free a hj] at e; cases e
        · rw [offered_other inj free a fun j hj z => c ⟨j, hj, z⟩] at e; cases e
    exact ⟨s', u, fun j hj => v j (mem_toList.2 hj)⟩
  choose after a b using k
  refine ⟨after, fun x j hj => by simp only [shows, b x j hj]; rfl, fun β f => ?_⟩
  rw [whole, LawfulMonad.bind_assoc, on_offer D g inj free]
  simp only [LawfulMonad.bind_assoc, pure_bind, lawWith_seq, a, PMF.pure_bind]

theorem whole_calls (τ runs) {o : D.Post ⊕ P.Look → Bool} {n : ℕ} (a : ∀ m i τ, o (.inl (.wait m i τ)) = false)
    (b : ∀ m, o (.inl (.take m)) = false) (c : (o (.inl (.deal τ runs))).toNat ≤ n) : (whole D τ runs).Calls o n := by
  have k (l) : (takes D runs l).Calls o 0 := by
    induction l with
    | nil => trivial
    | cons j l ih => exact ⟨by simp [b], fun a => (ih.map (f := (a ∧ ·))).mono zero_le⟩
  exact Prog.Calls.bind_le (((waits_calls D τ runs _ a).bind fun _ => calls_ask _ c)) (fun _ => (k _).bind (b := 0) fun _ => trivial)
    (by omega)

/-- **An honest deal.** The result is true if all honest holders take their keys under the name of the deal, each set has one key at all its honest
members, and corrupt members got this key. -/
def honestDeal (τ : P.Terms) (runs : P.H → P.Id) : D.Network Prop := do
  let x ← whole D τ runs
  let res ← eachOf fun j => result (runs j)
  pure (x.2 ∧ ∃ a ∈ x.1, ∃ keys, (∀ j ∈ honestOf τ, res j = some (kept τ a.1 keys j)) ∧ ∀ U, ¬ Hidden τ U → a.2 (.inr U) = some (keys U))

theorem honestDeal_sure {τ : P.Terms} {runs : P.H → P.Id} (inj : Injective runs) : chance g (opened D (honestDeal D τ runs)) t = 1 := by
  obtain ⟨after, a, b⟩ := on_whole D g (t := t) (τ := τ) inj
  rw [chance_opened, chance, honestDeal, b, mean_bind, mean_congr _ (g' := fun _ => 1) fun r _ => ?_, mean_const, ENNReal.toReal_one]
  rw [(Stored.Still.eachOf (v := fun j => shows D (after r.1).2 (.result (runs j))) fun j => .ask (f := id) (PMF.pure_map ..)).seq,
    mean_lawWith_pure]
  exact ind_pos ⟨trivial, _, rfl, _, a r.1, fun U h => if_pos h⟩

/-! ## Keys are taken once -/

/-- No party has stored twice under a name. -/
def Once (s : St P) : Prop := ∀ m m' h k h' k', s.2 m = .stored h k → s.2 m' = .stored h' k' → h.party = h'.party → h.name = h'.name → m = m'

theorem once_step (c : D.Post ⊕ P.Look) (i : Once s) : Leaves (fun r => Once r.2) (asking D c s) := by
  have less {s' : St P} (e : ∀ m h k, s'.2 m = .stored h k → s.2 m = .stored h k) : Once s' :=
    fun m m' h k h' k' a b => i m m' h k h' k' (e _ _ _ a) (e _ _ _ b)
  rcases c with (⟨m, j, τ⟩ | ⟨τ, runs⟩ | m | z) | c
  · refine less (s' := waited m j τ s) fun n h k e => ?_
    unfold waited at e
    split_ifs at e
    · by_cases c : n = m
      · subst c; dsimp only at e; rw [update_self] at e; cases e
      · exact (update_of_ne c ..).symm.trans e
    · exact e
  · by_cases h : Ready τ runs s
    · simp only [desk, posts_deal D _ _ h]
      refine fun a => less (s' := after τ runs a s) fun n h k e => ?_
      dsimp only [after] at e
      split at e
      exacts [(nomatch e), e]
    · simp only [desk, posts_idle D _ _ h]; exact i
  · by_cases h : ∃ h k, s.2 m = .sent h k ∧ ¬ Taken s h
    · obtain ⟨h, k, e, n⟩ := h
      simp only [desk, posts_take D _ _ e n]
      intro x y a u b v p q r w
      dsimp only at p q
      by_cases c : x = m <;> by_cases c' : y = m
      · rw [c, c']
      · subst c; rw [update_self] at p; cases p; exact (n ⟨y, b, v, (update_of_ne c' ..).symm.trans q, r.symm, w.symm⟩).elim
      · subst c'; rw [update_self] at q; cases q; exact (n ⟨x, a, u, (update_of_ne c ..).symm.trans p, r, w⟩).elim
      · exact i x y a u b v ((update_of_ne c ..).symm.trans p) ((update_of_ne c' ..).symm.trans q) r w
    · push Not at h
      simp only [desk, posts_refuse D _ _ h]; exact i
  · exact fun _ => i
  · exact i

/-- After `p`, two runs hold results of one party under one name. -/
def twice (p : D.Network Unit) (m m' : P.Id) : D.Network Prop := do
  p
  let a ← result m
  let b ← result m'
  pure (m ≠ m' ∧ ∃ x ∈ a, ∃ y ∈ b, x.party = y.party ∧ x.name = y.name)

theorem shows_result {m a} (h : a ∈ shows D s.2 (.result m)) : ∃ k, s.2 m = .stored a.toHead k := by
  simp only [shows] at h
  split at h
  · cases h; exact ⟨_, by assumption⟩
  · cases h
end Deal
open Deal

/-- **An honest deal is taken.** In each setting, on all terms and with a run for each holder, all honest holders take their keys, with equal keys at
all members of a set. This is sure in the real world and in the ideal world, with one deal and no call of a hash. -/
theorem deal_taken (P : Setup.Setting) (D : Dealing P) (τ : P.Terms) (runs : P.H → P.Id) (inj : Injective runs) :
    (honestDeal D τ runs).Calls (Sum.elim Post.deals fun _ => false) 1 ∧ (honestDeal D τ runs).Calls (Sum.elim Post.hashes fun _ => false) 0 ∧
    dealtFresh D (honestDeal D τ runs) = 1 ∧ (idealWith Post.opens (dealtSimulator D)).Pr (honestDeal D τ runs) = 1 := by
  have k {o : D.Post ⊕ P.Look → Bool} {n : ℕ} (a : (whole D τ runs).Calls o n) (b : ∀ m, o (.inr (.result m)) = false) :
      (honestDeal D τ runs).Calls o n :=
    a.bind (b := 0) fun _ => Prog.Calls.bind_le (calls_eachOf (a := 0) fun _ => calls_ask _ (by simp [b])) (fun _ => .pure _ 0) (by simp)
  have a : (honestDeal D τ runs).Calls (Sum.elim Post.deals fun _ => false) 1 :=
    k (whole_calls D τ runs (fun _ _ _ => rfl) (fun _ => rfl) le_rfl) fun _ => rfl
  refine ⟨a, k (whole_calls D τ runs (fun _ _ _ => rfl) (fun _ => rfl) le_rfl) fun _ => rfl,
    (fresh_eq ..).trans (honestDeal_sure D _ inj), le_antisymm (Env.pr_le_one ..) ?_⟩
  exact (honestDeal_sure D _ inj).ge.trans (le_ideal D a (k (whole_calls D τ runs (fun _ _ _ => rfl) (fun _ => rfl) le_rfl) fun _ => rfl))

/-- **Keys are taken once.** Whatever the environment does, and also if names repeat, no party holds two results under one name. -/
theorem taken_once (P : Setup.Setting) (D : Dealing P) (p : D.Network Unit) (m m' : P.Id) : dealtFresh D (twice D p m m') = 0 := by
  refine (fresh_eq ..).trans ((chance_opened D _ _).trans ?_)
  rw [chance, (mean_ind_eq_zero _ _).2 fun r hr => ?_, ENNReal.toReal_zero]
  obtain ⟨⟨_, s, t⟩, hx, hr⟩ := mem_lawWith_seq.1 hr
  have i : Once s := lawWith_inv (Inv := fun u : St P × _ => Once u.1) (fun c u i r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_leaves (once_step D c i) _ y hy) p (fun _ _ _ _ _ _ h => by cases h) _ hx
  dsimp only at hr
  rw [on_look, on_look, mem_lawWith_pure] at hr
  subst hr
  rintro ⟨n, x, hx, y, hy, a, b⟩
  obtain ⟨k, e⟩ := shows_result D hx
  obtain ⟨k', e'⟩ := shows_result D hy
  exact n (i _ _ _ _ _ _ e e' a b)

end SeedEngine.Specified.Witness
