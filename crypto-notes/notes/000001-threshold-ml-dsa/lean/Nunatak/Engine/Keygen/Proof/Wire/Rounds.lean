import Nunatak.Engine.Keygen.Proof.Wire.Heads
/-! # What each round takes and sends -/
noncomputable section
namespace Nunatak.Engine.Keygen.Wire
open Classical Function Common Nunatak.Protocol Sound Hybrids
variable {G : FieldQ} {κ : Kem} {τ : (x : PCall G κ) → x.Reply → Prop} {st st' : PState G κ} {ib out : Outbox G κ}
  {ext : Over} {A : Rho → Mat}

theorem Gave.stage {r : ℕ} (h : Gave τ st r out) (n : ℕ) (k : Option Share) : Gave τ { st with stage := n, kept := k } r out := h
theorem all_roles {P : Party → Prop} (ρ : Roles) (h : ∀ y, P (ρ y)) (j : Party) : P j := ρ.apply_symm_apply j ▸ h _
theorem ok_expect {l : List Party} {u : Unit} (h : Ok τ (st.expect ib l) u) : ∀ j, j ≠ st.me → ((ib j).isSome ↔ j ∈ l) :=
  ok_need.1 h
theorem mem_others {j : Party} : j ∈ st.others ↔ j ≠ st.me := by simp [PState.others]
theorem role_ne {x y : Role} (e : st.role = x) (h : st.roles y ≠ st.me) : y ≠ x := by
  rintro rfl
  exact h ((Equiv.symm_apply_eq _).1 e).symm

theorem tail_gave (h : Ok τ (tail₂ st) (out, st')) : st' = st ∧ Gave τ st 2 out ∧
    (st.role = 0 → ∃ hd o lv, out (st.roles 2) = some (.body hd (.dealt o lv)) ∧ Ok τ st.dealtTwoAtD o) := by
  have cases : ∀ x : Role, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases cases st.role with e | e | e <;>
    simp only [tail₂, e, Fin.reduceEq, if_true, if_false, ok_bind, ok_pure] at h
  · obtain ⟨xA, h₁, xB, h₂, o₁, h₃, ⟨lv, g⟩, hp, _, ho, h⟩ := h
    cases h
    have fit := post_prove _ _ _ _ _ _ _ _ _ hp
    have e' : st.roles.symm st.me = 0 := e
    refine ⟨rfl, gave_of ho (all_roles st.roles fun y hy => ?_) fun j B hj hm => ?_, fun _ => ?_⟩
    · fin_cases y <;> simp [dueAt, e]
    · replace hj : st.me ≠ j := Ne.symm hj
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Due, due, e', hj, Body.kind, Body.levels, fit]
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (sendWith_some ho (j := st.roles 2) (by simp; exact rfl))
      obtain ⟨B, hd, h₄, rfl, -⟩ := ok_sendWith ho hm
      obtain rfl : B = .dealt _ lv := by simpa using h₄
      refine ⟨hd, _, lv, hm, ?_⟩
      simp only [PState.dealtTwoAtD, ok_bind, ok_pure]
      exact ⟨_, h₁, _, h₂, _, h₃, rfl⟩
  · obtain ⟨o₁, -, xC, -, sA, -, δ, -, ⟨lv, g⟩, hp, _, ho, h⟩ := h
    cases h
    have fit := post_prove _ _ _ _ _ _ _ _ _ hp
    have e' : st.roles.symm st.me = 1 := e
    refine ⟨rfl, gave_of ho (all_roles st.roles fun y hy => ?_) fun j B hj hm => ?_, fun x => by simp [e] at x⟩
    · fin_cases y <;> simp [dueAt, e]
    · replace hj : st.me ≠ j := Ne.symm hj
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Due, due, e', hj, Body.kind, Body.levels, fit]
  · cases h
    exact ⟨rfl, gave_none fun j => by simp [dueAt, e], fun x => by simp [e] at x⟩

theorem round₃_both (h : Ok τ (st.round₃ ib) (out, st')) : Took τ st 2 ib st' ∧ Gave τ st' 3 out := by
  have cases : ∀ x : Role, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases cases st.role with e | e | e <;>
    simp only [PState.round₃, e, Fin.reduceEq, if_true, if_false, ok_bind, ok_pure] at h
  iterate 2
    obtain ⟨_, he, ⟨b, st₁⟩, ht, f, -, _, ho, h⟩ := h
    cases h
    refine ⟨took_one (ok_expect he) (by rw [e]; decide) ht rfl, ?_⟩
    obtain rfl := take_eq ht
    have e' : st.roles.symm st.me = _ := e
    refine Gave.stage (gave_of ho (all_roles st.roles fun y hy => ?_) fun j B hj hm => ?_) _ _
    · fin_cases y <;> simp [dueAt, e', PState.keep, PState.role]
    · replace hj : st.me ≠ j := Ne.symm hj
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp [Due, due, e', PState.keep, hj, Body.kind, Body.levels]
  · obtain ⟨_, he, ⟨b, st₁⟩, ht, ⟨b', st₂⟩, ht', f₀, -, f₁, -, o₂, -, xC, -, sB, -, δ, -, ⟨lv, g⟩, hp, _, ho, h⟩ := h
    cases h
    refine ⟨took_two (by simp) (ok_expect he) (all_roles st.roles fun y hy => ?_) ht ht' rfl, ?_⟩
    · fin_cases y <;> simp [dueAt, e]
    obtain rfl := take_eq ht
    obtain rfl := take_eq ht'
    have fit := post_prove _ _ _ _ _ _ _ _ _ hp
    have e' : st.roles.symm st.me = _ := e
    refine Gave.stage (gave_of ho (all_roles st.roles fun y hy => ?_) fun j B hj hm => ?_) _ _
    · fin_cases y <;> simp [dueAt, e', PState.keep, PState.role]
    · replace hj : st.me ≠ j := Ne.symm hj
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Due, due, e', PState.keep, hj, Body.kind, Body.levels, fit]

theorem round₄_both (h : Ok τ (st.round₄ ib) (out, st')) : Took τ st 3 ib st' ∧ Gave τ st' 4 out := by
  have cases : ∀ x : Role, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases cases st.role with e | e | e <;>
    simp only [PState.round₄, e, Fin.reduceEq, if_true, if_false, ok_bind, ok_pure] at h
  iterate 2
    obtain ⟨_, he, ⟨b, st₁⟩, ht, _, rfl, h⟩ := h
    dsimp only at h
    split at h
    swap
    · simp at h
    simp only [ok_bind, ok_pure, ok_need] at h
    obtain ⟨a, -, _, -, f, -, _, ho, h⟩ := h
    cases h
    refine ⟨took_one (ok_expect he) (by rw [e]; decide) ht rfl, ?_⟩
    obtain rfl := take_eq ht
    have e' : st.roles.symm st.me = _ := e
    refine Gave.stage (gave_of ho (all_roles st.roles fun y hy => ?_) fun j B hj hm => ?_) _ _
    · fin_cases y <;> simp [dueAt, e', PState.keep, PState.role]
    · replace hj : st.me ≠ j := Ne.symm hj
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp [Due, due, e', PState.keep, hj, Body.kind, Body.levels]
  · obtain ⟨_, he, ⟨b, st₁⟩, ht, ⟨b', st₂⟩, ht', _, rfl, h⟩ := h
    dsimp only at h
    split at h
    swap
    · simp at h
    simp only [ok_bind, ok_pure] at h
    obtain ⟨_, rfl, h⟩ := h
    split at h
    swap
    · simp at h
    simp only [ok_bind, ok_pure, ok_need] at h
    obtain ⟨a, -, _, -, a', -, _, -, h⟩ := h
    cases h
    refine ⟨took_two (by simp) (ok_expect he) (all_roles st.roles fun y hy => ?_) ht ht' rfl, ?_⟩
    · fin_cases y <;> simp [dueAt, e]
    obtain rfl := take_eq ht
    obtain rfl := take_eq ht'
    exact gave_none fun j => show dueAt 4 st.role j = false by simp [dueAt, e]

/-- The bodies of a round in which the party sends one to each other party. -/
theorem gave_others {r : ℕ} {ms : List (Party × Body G)} {f : Party → PProg G κ (Party × Body G)}
    (hm : Ok τ (st.others.mapM f) ms) (ho : Ok τ (st.sendWith r ms) out)
    (hf : ∀ j y, j ≠ st.me → Ok τ (f j) y → y.1 = j ∧ Due st.roles r st.me j y.2) : Gave τ st r out := by
  refine gave_of ho (fun j hj _ => ?_) fun j B _ h => ?_
  · obtain ⟨⟨j', B⟩, h₁, h₂⟩ := ok_mapM_all hm j (mem_others.2 hj)
    obtain rfl : j' = j := (hf j _ hj h₂).1
    exact ⟨B, h₁⟩
  · obtain ⟨j', h₁, h₂⟩ := ok_mapM hm _ h
    obtain ⟨rfl, d⟩ := hf j' _ (mem_others.1 h₁) h₂
    exact d

theorem round₅_both (h : Ok τ (st.round₅ ext ib) (out, st')) : Took τ st 4 ib st' ∧ Gave τ st' 5 out := by
  have cases : ∀ x : Role, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have opens {s : PState G κ} (e : s.role ≠ 0) (j : Party) (y : Party × Body G) (hj : j ≠ s.me)
      (h : Ok τ (do pure (j, Body.rho (← s.rhoOpening ext j))) y) : y.1 = j ∧ Due s.roles 5 s.me j y.2 := by
    simp only [ok_bind, ok_pure] at h
    obtain ⟨x, -, rfl⟩ := h
    have e' : s.roles.symm s.me ≠ 0 := e
    simp [Due, due, e', hj.symm, Body.kind, Body.levels]
  rcases cases st.role with e | e | e <;>
    simp only [PState.round₅, e, Fin.reduceEq, if_true, if_false, ok_bind, ok_pure] at h
  · obtain ⟨_, he, ⟨b, st₁⟩, ht, _, rfl, h⟩ := h
    dsimp only at h
    split at h
    swap
    · simp at h
    simp only [ok_bind, ok_pure, ok_need] at h
    obtain ⟨a, -, _, -, h⟩ := h
    cases h
    refine ⟨took_one (ok_expect he) (by rw [e]; decide) ht rfl, ?_⟩
    obtain rfl := take_eq ht
    exact gave_none fun j => show dueAt 5 st.role j = false by simp [dueAt, e]
  · obtain ⟨_, he, ⟨b, st₁⟩, ht, _, rfl, h⟩ := h
    dsimp only at h
    split at h
    swap
    · simp at h
    simp only [ok_bind, ok_pure, ok_need] at h
    obtain ⟨a, -, _, -, _, rfl, ms, hm, _, ho, h⟩ := h
    cases h
    refine ⟨took_one (ok_expect he) (by rw [e]; decide) ht rfl, ?_⟩
    obtain rfl := take_eq ht
    exact Gave.stage (gave_others hm ho (opens (show st.role ≠ 0 by simp [e]))) _ _
  · obtain ⟨_, he, _, rfl, ms, hm, _, ho, h⟩ := h
    cases h
    exact ⟨took_none (ok_expect he) (by rw [e]; decide) rfl, Gave.stage (gave_others hm ho (opens (by simp [e]))) _ _⟩

theorem round₆_both (h : Ok τ (st.round₆ ext A ib) (out, st')) : Took τ st 5 ib st' ∧ Gave τ st' 6 out := by
  have cases : ∀ x : Role, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases cases st.role with e | e | e <;>
    simp only [PState.round₆, e, Fin.reduceEq, if_true, if_false, ok_bind, ok_pure] at h
  · obtain ⟨_, he, ⟨b, st₁⟩, ht, ⟨b', st₂⟩, ht', ρ, -, ms, hm, _, ho, h⟩ := h
    cases h
    refine ⟨took_two (by simp) (ok_expect he) (all_roles st.roles fun y hy => ?_) ht ht' rfl, ?_⟩
    · fin_cases y <;> simp [dueAt, e]
    obtain rfl := take_eq ht
    obtain rfl := take_eq ht'
    have e' : st.roles.symm st.me = _ := e
    refine Gave.stage (gave_of ho (all_roles st.roles fun y hy d => ?_) fun j B hj h => ?_) _ _
    · obtain ⟨x, h₁, h₂⟩ := ok_mapM_all hm (st.roles y) (by have := role_ne e hy; fin_cases y <;> simp_all)
      simp only [ok_bind, ok_pure] at h₂
      obtain ⟨_, -, _, -, rfl⟩ := h₂
      exact ⟨_, h₁⟩
    · replace hj : st.me ≠ j := Ne.symm hj
      obtain ⟨j', -, h₂⟩ := ok_mapM hm _ h
      simp only [ok_bind, ok_pure] at h₂
      obtain ⟨_, -, y, hy, h₂⟩ := h₂
      cases h₂
      have := post_tOpening _ _ _ _ _ hy
      simp only [PState.keep] at this
      simp [Due, due, e', PState.keep, hj, Body.kind, Body.levels, this]
      exact decide_eq_decide.2 Iff.rfl
  all_goals
    obtain ⟨_, he, ⟨b, st₁⟩, ht, h⟩ := h
    cases h
    refine ⟨took_one (ok_expect he) (by rw [e]; decide) ht rfl, ?_⟩
    obtain rfl := take_eq ht
    exact gave_none fun j => show dueAt 6 st.role j = false by simp [dueAt, e]

theorem round₇_both (h : Ok τ (st.round₇ ext A ib) (out, st')) : Took τ st 6 ib st' ∧ Gave τ st' 7 out := by
  by_cases e : st.role = 0 <;> simp only [PState.round₇, e, if_true, if_false, ok_bind, ok_pure] at h
  · obtain ⟨_, he, h⟩ := h
    cases h
    exact ⟨took_none (ok_expect he) (by rw [e]; decide) rfl, gave_none fun j => show dueAt 7 st.role j = false by simp [dueAt, e]⟩
  · obtain ⟨_, he, ⟨b, st₁⟩, ht, ρ, -, ms, hm, _, ho, h⟩ := h
    cases h
    refine ⟨took_one (ok_expect he) (by revert e; generalize st.role = x; revert x; decide) ht rfl, ?_⟩
    obtain rfl := take_eq ht
    refine Gave.stage (gave_others hm ho fun j y hj h => ?_) _ _
    replace hj : st.me ≠ j := Ne.symm hj
    simp only [ok_bind, ok_pure] at h
    obtain ⟨y, hy, rfl⟩ := h
    have := post_tOpening _ _ _ _ _ hy
    simp only [PState.keep] at this
    have e' : st.roles.symm st.me ≠ 0 := e
    simp [Due, due, e', PState.keep, hj, Body.kind, Body.levels, this]

theorem round₈_both (h : Ok τ (st.round₈ ext A ib) (out, st')) : Took τ st 7 ib st' ∧ Gave τ st' 8 out := by
  simp only [PState.round₈, ok_bind, ok_pure] at h
  obtain ⟨_, he, st₂, ht, ρ, -, ⟨v, w⟩, -, t, -, ms, hm, _, ho, h⟩ := h
  cases h
  have kp := post_fold st 7 ib _ _ _ ht
  refine ⟨?_, Gave.stage (gave_others hm ho fun j y hj h => ?_) _ _⟩
  · have cases : ∀ x : Role, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases cases st.role with e | e | e <;> have e' : st.me = st.roles _ := (Equiv.symm_apply_eq _).1 e
    · rw [show [st.roles 1, st.roles 2].filter (· ≠ st.me) = [st.roles 1, st.roles 2] by simp [e']] at he ht
      simp only [List.foldlM_cons, List.foldlM_nil, ok_bind, ok_pure] at ht
      obtain ⟨_, ⟨⟨b, st₁⟩, t₁, rfl⟩, _, ⟨⟨b', _⟩, t₂, rfl⟩, rfl⟩ := ht
      refine took_two (by simp) (ok_expect he) (all_roles st.roles fun y hy => ?_) t₁ t₂ rfl
      fin_cases y <;> simp [dueAt, e]
    · rw [show [st.roles 1, st.roles 2].filter (· ≠ st.me) = [st.roles 2] by simp [e']] at he ht
      simp only [List.foldlM_cons, List.foldlM_nil, ok_bind, ok_pure] at ht
      obtain ⟨_, ⟨⟨b, st₁⟩, t₁, rfl⟩, rfl⟩ := ht
      exact took_one (ok_expect he) (by rw [e]; decide) t₁ rfl
    · rw [show [st.roles 1, st.roles 2].filter (· ≠ st.me) = [st.roles 1] by simp [e']] at he ht
      simp only [List.foldlM_cons, List.foldlM_nil, ok_bind, ok_pure] at ht
      obtain ⟨_, ⟨⟨b, st₁⟩, t₁, rfl⟩, rfl⟩ := ht
      exact took_one (ok_expect he) (by rw [e]; decide) t₁ rfl
  · simp only [ok_bind, ok_pure] at h
    obtain ⟨_, -, _, -, rfl⟩ := h
    simp [Due, due, hj.symm, Body.kind, Body.levels]

theorem last_both (h : Ok τ (st.last ext A ib) (out, st')) : Took τ st 8 ib st' ∧ Gave τ st' 9 out := by
  have o : Post (fun o => o.1 = fun _ => none) (st.last ext A ib) := by
    unfold PState.last
    repeat' first
      | with_reducible refine Post.bind fun _ => ?_
      | with_reducible refine Post.pure ?_
      | split
    rfl
  obtain rfl : out = fun _ => none := o _ _ h
  refine ⟨?_, gave_none fun j => by simp [dueAt]⟩
  rw [PState.last, ok_bind] at h
  obtain ⟨_, he, h⟩ := h
  obtain ⟨st₂, ht, h⟩ := ok_bind.1 h
  have g : st'.got = st₂.got := by
    refine (?_ : Post (fun o => o.2.got = st₂.got) _) _ _ h
    repeat' first
      | with_reducible refine Post.bind fun _ => ?_
      | with_reducible refine Post.pure ?_
      | split
    rfl
  obtain ⟨a, b, ne, e, all⟩ : ∃ a b, a ≠ b ∧ st.others = [a, b] ∧ ∀ j, j ≠ st.me → j = a ∨ j = b := by
    unfold PState.others
    generalize st.me = i
    revert i; decide
  rw [e] at he ht
  simp only [List.foldlM_cons, List.foldlM_nil, ok_bind, ok_pure] at ht
  obtain ⟨_, ⟨⟨x, st₁⟩, t₁, rfl⟩, _, ⟨⟨y, _⟩, t₂, rfl⟩, rfl⟩ := ht
  refine took_two ne (ok_expect he) (fun j hj => ?_) t₁ t₂ g
  have : st.roles.symm j ≠ st.role := fun z => hj (st.roles.symm.injective z)
  simp [dueAt, this, all j hj]

/-- **A step from round 3 on** takes the messages of the round before and gives those of its round. -/
theorem late_both (h3 : 3 ≤ st.stage) (h : Ok τ (st.step ext A ib) (out, st')) :
    Took τ st (st.stage - 1) ib st' ∧ Gave τ st' st.stage out := by
  unfold PState.step at h
  split at h
  iterate 3 omega
  all_goals rename_i e
  exacts [e ▸ round₃_both h, e ▸ round₄_both h, e ▸ round₅_both h, e ▸ round₆_both h, e ▸ round₇_both h, e ▸ round₈_both h,
    e ▸ last_both h, (ok_fail.1 h).elim]

end Nunatak.Engine.Keygen.Wire
