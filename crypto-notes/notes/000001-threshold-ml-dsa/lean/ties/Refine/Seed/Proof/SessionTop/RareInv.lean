import Refine.Seed.Proof.SessionTop.RareCells

/-! # What each state of the game keeps, whatever the digests -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Joins Dealing File dom runOf countedCtx echoCtx)
open _root_.Seed.Session.Real (In Secrets joinList)

variable {Pr : Type} {st : setup.Setup} {G : Given Pr}
variable {vk : Pr ⊕ Party → Vk} {z : Z st G} {T : Posts}
open Refine.Seed.Session.Proof

section Machine
open _root_.Seed _root_.Seed.Session Finset
variable {K S U W P : Type} [Field K] {p : Setup K S U W P} {τ : Types} {q : Plan p τ} {e : Env p τ}
  {m m' : Member p τ} {i : Inbox p τ} {y : Post p τ} {l : List K}

theorem settle_keeps (h : settle q e m = some (m', y)) : m'.joins = m.joins ∧ m'.held = m.held ∧ m'.files = m.files ∧
    (∀ j, m.held j = none → m'.counted j = none) ∧ p.T e.s ≤ #(dom (p := p) e.s m'.counted) := by
  unfold settle plain at h
  dsimp only at h
  split_ifs at h with k1 k2 <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h) <;>
    exact ⟨rfl, rfl, rfl, fun j c => by dsimp only; rw [c]; rfl, Nat.le_of_not_lt k1⟩

/-- A round keeps the values within the committee, takes joins from the posts, and counts T members and T dealers. -/
theorem round_keeps (hl : ∀ j ∈ p.committee e.s, j ∈ l) (hm : Within l m) (h : Session.round q e m i = some (m', y)) :
    Within l m' ∧ (m'.joins = m.joins ∨ (p.T e.s ≤ #(dom (p := p) e.s m'.joins) ∧
      ∀ j, ∀ k ∈ m'.joins j, ∃ a, i j = some (.join k.1 k.2, a))) ∧
    (number m'.last = 2 → p.T e.s ≤ #(dom (p := p) e.s m'.joins)) ∧
    (number m.last < 2 → number m'.last = number m.last + 1) ∧
    (5 ≤ number m'.last → (m'.counted = m.counted ∧ 5 ≤ number m.last) ∨ p.T e.s ≤ #(dom (p := p) e.s m'.counted)) := by
  have out {j : K} (c : j ∉ l) : j ∉ members e m := fun k => c (hl j (mem_filter.1 k).1)
  have st {m₁ : Member p τ} (h : settle q e m₁ = some (m', y)) (a : m₁.joins = m.joins) (b : m₁.held = m.held)
      (c : m₁.files = m.files) : Within l m' ∧ m'.joins = m.joins ∧ (number m'.last = 5 ∨ number m'.last = 6) ∧
      p.T e.s ≤ #(dom (p := p) e.s m'.counted) := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := settle_keeps h
    refine ⟨⟨fun j k => by rw [a1, a, hm.joins j k], fun j k => by rw [a2, b, hm.held j k],
      fun j k => a4 j (by rw [b, hm.held j k]), fun j k => by rw [a3, c, hm.files j k]⟩, a1.trans a, ?_, a5⟩
    unfold settle plain at h
    dsimp only at h
    split_ifs at h <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    · exact .inr rfl
    · exact .inl rfl
  unfold Session.round at h
  rcases hs : m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [hs] at h
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨⟨hm.1, hm.2, hm.3, hm.4⟩, .inl rfl, by simp [number], fun _ => rfl, by simp [number]⟩
  · obtain ⟨⟨k, -⟩, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨⟨fun j c => ?_, hm.2, hm.3, hm.4⟩, .inr ⟨k, fun j a c => ?_⟩, fun _ => k, fun _ => rfl,
      by simp [number]⟩
    · dsimp only
      split
      · exact if_neg fun d => c (hl j d)
      · rfl
    · dsimp only at c
      split at c
      · obtain ⟨-, c⟩ := Option.ite_none_right_eq_some.1 c
        obtain rfl := Option.some.inj c
        exact ⟨_, ‹_›⟩
      · cases c
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨⟨hm.1, fun j c => ?_, hm.3, hm.4⟩, .inl rfl, by simp [number], by simp [number], by simp [number]⟩
    have : receive q e m i j = none := by
      unfold receive
      split
      · exact if_pos (out c)
      · rfl
    exact congrArg (Option.map _) this
  · rw [answer_eq, answered] at h
    split_ifs at h
    · obtain ⟨a, b, c, d⟩ := st h rfl rfl rfl
      exact ⟨a, .inl b, by omega, by simp [number], fun _ => .inr d⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨⟨hm.1, hm.2, hm.3, hm.4⟩, .inl rfl, by simp [number], by simp [number], by simp [number]⟩
  · obtain ⟨a, b, c, d⟩ := st h rfl rfl rfl
    exact ⟨a, .inl b, by omega, by simp [number], fun _ => .inr d⟩
  · unfold echo at h
    dsimp only at h
    split_ifs at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨⟨hm.1, hm.2, hm.3, fun j c => ?_⟩, .inl rfl, by simp [number], by simp [number],
      fun _ => .inl ⟨rfl, by decide⟩⟩
    dsimp only
    split_ifs
    · split
      · exact if_neg fun d => out c d.1
      · rfl
    · rfl
  · obtain ⟨-, h⟩ := Option.ite_none_left_eq_some.1 h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨⟨hm.1, hm.2, hm.3, hm.4⟩, .inl rfl, by simp [number], by simp [number], fun _ => .inl ⟨rfl, by decide⟩⟩
  · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact ⟨⟨hm.1, hm.2, hm.3, hm.4⟩, .inl rfl, by simp [number], by simp [number], fun _ => .inl ⟨rfl, by decide⟩⟩
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨⟨hm.1, hm.2, hm.3, hm.4⟩, .inl rfl, by simp [number], by simp [number], fun _ => .inl ⟨rfl, by decide⟩⟩
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨⟨hm.1, hm.2, hm.3, hm.4⟩, .inl rfl, by simp [number], by simp [number], fun _ => .inl ⟨rfl, by decide⟩⟩
  · cases h
end Machine

theorem block_back {n : ℕ} {l : List ℕ} (h : l.length = n) (hb : ∀ v ∈ l, v < 256) : ofBlock (toBlock n l) = l :=
  List.ext_getElem (by simp [ofBlock, h]) fun k _ hk => by
    simp only [ofBlock, toBlock, List.getElem_ofFn, Fin.val_ofNat, List.getD_eq_getElem _ _ hk]
    exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem hk))

/-- A message of a delivery comes from an entry of its party. -/
theorem message_entry (hs : SetupOk st) {m : Member (model st) (τ st G)} {π : Pr} {c : Dig} {b : List ℕ}
    (hb : ∀ v ∈ b, v < 256) {ms} (h : messages vk z T m π c b = some ms) {j : F} {s : Log.Message} (hj : ms j = some s) :
    j ∈ parties st ∧ (∀ v ∈ s.body, v < 256) ∧ ∃ e ∈ (Log.entriesFrom b 0).getD [], e.sender % 256 = j.val ∧
      s.id = (reading vk z T m).post c j.val (Log.within b e.head) ∧ (Log.within b e.head).getD 0 0 = number m.last ∧
      (Log.Proof.Formed st.n.val (Log.within b e.head) →
        s.parts = Log.digestsIn (Log.within b e.head) ((Log.within b e.head).getD 1 0) ∧
        s.body = (Log.within b e.head).drop (2 + 48 * (Log.within b e.head).getD 1 0)) := by
  unfold messages at h
  dsimp only at h
  split_ifs at h with c0
  · obtain rfl := Option.some.inj h; cases hj
  all_goals
    obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨es, he, rfl⟩ := Option.map_eq_some_iff.1 hps
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨k1, k2, k3, k4⟩ := Log.Proof.posts_mem hb he (List.mem_of_find?_eq_some hp)
    have hv : j.val = p.sender := by
      rw [← (by simpa using List.find?_some hp : (p.sender : F) = j), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨-, q, hq, -, pt, -, e⟩ := Log.Proof.firstOf_some k4
    obtain ⟨u, hu, ha⟩ := List.mem_filterMap.1 hq
    obtain ⟨a1, a2, a0, -, a4, -⟩ := Log.Proof.accept_some hb ha
    have es' : u.sender % 256 = j.val := by rw [hv, e, ← a1]; exact Nat.mod_eq_of_lt (by rw [e] at k3; exact k3)
    refine ⟨(Params.mem_parties hs).2 (by omega), Log.Proof.within_lt hb _, u, by rw [he]; exact hu, es',
      by rw [← es', e]; exact a2, a0.2, fun f => ?_⟩
    rcases a4 with ⟨-, g2, g3, -⟩ | ⟨g1, -⟩
    · have hl : q.parts.length = (Log.within b u.head).getD 1 0 := by rw [g2]; simp [Log.digestsIn]
      refine ⟨by rw [e]; exact g2, ?_⟩
      rw [← hl, e]
      conv_rhs => rw [g3]
      exact (List.drop_left' (by rw [List.length_append, Log.Proof.flat_length]; rfl)).symm
    · exact absurd f g1

theorem inboxUp_some {m : Member (model st) (τ st G)} {π : Pr} {ms} {j : F} {y} (h : inboxUp vk z T m π ms j = some y) :
    ¬ y.1 matches .show _ ∧ ∃ s ∈ ms j, readUp vk z T m π j s = some y.1 := by
  obtain ⟨h, c⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨s, h1, h2⟩ := Option.bind_eq_some_iff.1 hu
  exact ⟨of_decide_eq_true c, s, h1, by rw [readUp, h2]; rfl⟩

/-- A join that a member reads holds a key that passes the input check. -/
theorem join_valid {m : Member (model st) (τ st G)} {π : Pr} {j : F} {s : Log.Message} (hb : ∀ v ∈ s.body, v < 256)
    {ek v} (h : readUp vk z T m π j s = some (.join ek v)) : G.base.kemValid (ofBlock ek) := by
  obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨b, o⟩ := u
  cases b <;> cases e
  unfold bodyOf at hu
  dsimp only at hu
  split at hu
  · cases hu
  · obtain ⟨k, hu⟩ := Option.ite_none_right_eq_some.1 hu
    cases hu
    rw [block_back (List.length_take_of_le (by omega)) fun v c => hb v (List.mem_of_mem_take c)]
    exact k.2
  · split_ifs at hu
    obtain ⟨_, -, hu⟩ := Option.map_eq_some_iff.1 hu
    cases hu
  all_goals first | cases hu | (split_ifs at hu <;> cases hu)

variable [Fintype Pr] {x : Secrets (frame st G)} {g : Ghost x} {π : Pr} {b : List ℕ}
theorem outcome_post {m y} (h : outcome vk z T π g b = .post m y) :
    ((g.σ.mem π).last = none → joinKey st G vk π ≠ none) ∧
    ∃ ms ∈ messages vk z T (g.σ.mem π) π (contextAt z π g) b, _root_.Seed.Session.round (qz z x) (ez z x π
      (if (g.σ.mem π).last = some .join then joinList (w := frame st G) () (inboxUp vk z T (g.σ.mem π) π ms)
        else (g.σ.mem π).joins)) (g.σ.mem π) (inboxUp vk z T (g.σ.mem π) π ms) = some (m, y) := by
  unfold outcome at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i c2
  refine ⟨fun a k => c2 ⟨a, k⟩, ?_⟩
  split at h
  · cases h
  · rename_i ms hms
    split at h
    · cases h
    · rename_i m' y' e
      cases h
      exact ⟨ms, hms, e⟩

theorem good_post (hs : SetupOk st) (hb : ∀ v ∈ b, v < 256) (hg : Good G (g.σ.mem π)) {m y}
    (h : outcome vk z T π g b = .post m y) : Good G m := by
  obtain ⟨-, ms, hms, e⟩ := outcome_post h
  obtain ⟨a1, a2, a3, a6, a7⟩ := round_keeps
    (fun j c => (Params.mem_parties hs).2 ((Params.mem_committee hs).1 c)) hg.within e
  refine ⟨a1, fun j k hk => ?_, fun c => ?_, fun c => ?_⟩
  · rcases a2 with a2 | ⟨-, a2⟩
    · exact hg.valid j k (a2 ▸ hk)
    · obtain ⟨a, ha⟩ := a2 j k hk
      obtain ⟨-, s, h1, h2⟩ := inboxUp_some ha
      exact join_valid (message_entry hs hb hms h1).2.1 h2
  · rcases a2 with a2 | ⟨a2, -⟩
    · by_cases d : number m.last = 2
      · exact a3 d
      · rw [a2]; exact hg.joined (by by_contra k; have := a6 (by omega); omega)
    · exact a2
  · rcases a7 c with ⟨a, d⟩ | a
    · rw [a]; exact hg.dealt d
    · exact a

theorem step_mem (c : _root_.Seed.Session.Real.Call (frame st G) Dig)
    (hc : ¬ _root_.Seed.Session.Real.KCall.Bare (.game c)) :
    let σ := _root_.Seed.Session.Real.step (z.to (secured x)) g.σ _root_.Seed.Session.Frame.Safe (c.to _)
    σ.mem = g.σ.mem ∧ σ.log = g.σ.log := by
  cases c with
  | round => exact absurd trivial hc
  | fix => exact absurd trivial hc
  | hash a => cases a <;> exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-- What a call changes of the members, the log and the signed messages. -/
theorem moved_cases (cert) (c : CCall st G) : let g' := moved vk z T g cert c
    (g'.σ.mem = g.σ.mem ∧ g'.σ.log = g.σ.log ∧ g'.signed = ((outside T c).map fun r => (r.1, r.2.1)).toList ++ g.signed) ∨
    ∃ π b m y, c = .round π b ∧ outcome vk z T π g (Rust.nats b.val) = .post m y ∧
      g'.σ.mem = Function.update g.σ.mem π m ∧ g'.σ.log = (π, y.1, y.2.1) :: g.σ.log ∧
      g'.signed = ((toSign vk z T m π y).1, (toSign vk z T m π y).2.1) :: g.signed := by
  cases c with
  | kem k =>
    cases k with
    | game c =>
      simp only [moved]
      split_ifs with hc
      · exact .inl ⟨rfl, rfl, rfl⟩
      · exact .inl ⟨(step_mem c hc).1, (step_mem c hc).2, rfl⟩
    | _ => exact .inl ⟨rfl, rfl, rfl⟩
  | round π b =>
    simp only [moved, asked]
    rcases h : outcome vk z T π g (Rust.nats b.val) with _ | _ | ⟨m, y⟩
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨π, b, m, y, rfl, h, rfl, rfl, rfl⟩
  | fix t b =>
    simp only [moved]
    split_ifs <;> exact .inl ⟨rfl, rfl, rfl⟩
  | _ => exact .inl ⟨rfl, rfl, rfl⟩

theorem nats_byte (b : List U8) : ∀ v ∈ Rust.nats b, v < 256 := fun v h => by
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 h
  exact u.hBounds

theorem inv_play (hs : SetupOk st) (real sd) (c : CCall st G) (hg : Inv g) : Inv (play vk z T g real sd c).2 := by
  intro ρ
  show Good G ((moved vk z T g (fun _ _ => False) c).σ.mem ρ)
  rcases moved_cases (vk := vk) (z := z) (T := T) (g := g) (fun _ _ => False) c with h | ⟨π, b, m, y, -, h, e, -⟩
  · rw [h.1]; exact hg ρ
  · rw [e]
    by_cases k : ρ = π
    · rw [k, Function.update_self]; exact good_post hs (nats_byte _) (hg π) h
    · rw [Function.update_of_ne k]; exact hg ρ

end Refine.Seed.SessionTop.Proof.Cells
