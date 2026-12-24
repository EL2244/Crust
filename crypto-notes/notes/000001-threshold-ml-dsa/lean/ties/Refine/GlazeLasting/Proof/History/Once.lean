import Refine.GlazeLasting.Statement.History
import Refine.GlazeLasting.Proof.Rules
/-! # Single use over a history -/
noncomputable section
namespace Refine.GlazeLasting.Sign.Rules
open Aeneas Aeneas.Std Rust glaze_lasting Classical
open glaze_lasting.error (Abort)
open Common (Bytes)
open Fips204 (R)
open Glaze (F cshake digest pack)
open Glaze.Steering (challenge Admits)
open GlazeJoined (Setting Key Drawn Bound setting keyOf context cut zeros packF unpackF padCommit cellPad)

variable {S : Pool.Fns} {C : Check.Fns} {O : Relation.Fns} {Γ : Setting} {κ : Key} {σ σ' : Signer O.Part} {l l' : Loaded} {c : Call} {r : Except Abort Out}
theorem block_named {P : Type} {p : Pool P} {m b} (h : p.block m = .ok b) : named m = b := by
  simp only [Pool.block, test_ok, need_ok, pure, Except.pure, Except.ok.injEq, exists_const] at h
  exact h.2.2
/-- Ranks and groups that served lie behind the pool, and a verdict that waits has given no response. -/
def Behind (Γ : Setting) (h : List Event) (σ : Signer O.Part) : Prop := Once Γ h ∧ ∀ p ∈ σ.pool,
  (∀ x ∈ h.filterMap Event.reply, x.1 < p.state[x.2]!.rank ∨ x.1 = 7 ∧ p.state[x.2]!.rank = 7) ∧
  (∀ g ∈ h.filterMap (Event.group Γ), p.called[g]? = some true) ∧
  ∀ b w t y, p.waiting = some (.answer b w t y) → (7, b) ∉ h.filterMap Event.reply ∧ p.state[b]!.rank = 7
theorem stays [Ext] (s : σ.step cshake S C Γ κ l c = some (r, σ', l')) {i m x} (n : c.needs = some (i, m)) (e : r = .ok x) : ∃ p, σ'.pool = some p := by
  subst e
  cases c <;> simp only [Call.needs, reduceCtorEq] at n <;> simp only [Signer.step] at s
  case answer =>
    rcases answer_cases s with ⟨⟨_, h⟩, -⟩ | ⟨_, -, -, -, _, -, -, _, q, -, hq, -⟩
    · cases h
    · exact ⟨q, hq⟩
  all_goals
    rcases onBlock_cases s with ⟨⟨_, h⟩, -⟩ | ⟨_, -, -, -, -, _, q, -, -, hq⟩
    · cases h
    · exact ⟨q, hq⟩
theorem group_needs {e : Event} {g} (h : e.group Γ = some g) : ∃ m x, e.1.needs = some (3, m) ∧ e.2.1 = .ok x ∧ ∃ y ∈ readCall Γ m, y.group = g := by
  obtain ⟨c, r, z⟩ := e
  cases c <;> cases r <;> simp only [Event.group, reduceCtorEq] at h <;> exact ⟨_, _, rfl, rfl, Option.map_eq_some_iff.1 h⟩
theorem reply_needs {e : Event} {y} (h : e.reply = some y) : (∃ m x, e.1.needs = some (y.1, m) ∧ e.2.1 = .ok x ∧ y.2 = named m) ∨
    e.1 = .resume ∧ (∃ x, e.2.1 = .ok x) ∧ ∃ x ∈ e.2.2.2, ∃ b w t v, x.waiting = some (.Answer b w t v) ∧ y = (7, b.val) := by
  unfold Event.reply at h
  split at h
  · cases h; exact .inr ⟨rfl, ⟨_, rfl⟩, _, rfl, _, _, _, _, rfl, rfl⟩
  · obtain ⟨⟨i, m⟩, a, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨m, _, a, rfl, rfl⟩
  · cases h
theorem Behind.step [Ext] {h z} (B : Behind Γ h σ) (s : σ.step cshake S C Γ κ l c = some (r, σ', l')) (n : ¬ Event.Starts (c, r, z))
    (tie : ∀ x ∈ z.2, ∀ b w t v, x.waiting = some (.Answer b w t v) → ∃ p ∈ σ.pool, ∃ w t v, p.waiting = some (.answer b.val w t v)) :
    Behind Γ (h ++ [(c, r, z)]) σ' := by
  have fw := forward cshake S C O Γ κ σ l c r σ' l' s fun a t k u e => by
    subst e; cases r
    · exact ⟨_, rfl⟩
    · exact absurd trivial n
  have gt := gated cshake S C O Γ κ σ l c r σ' l' s
  obtain ⟨⟨o1, o2⟩, B⟩ := B
  have new {y} (e : Event.reply (c, r, z) = some y) : ∃ p ∈ σ.pool, (∀ x ∈ h.filterMap Event.reply, x.2 = y.2 → x.1 < y.1) ∧
      ∀ p' ∈ σ'.pool, (y.1 < p'.state[y.2]!.rank ∨ y.1 = 7 ∧ p'.state[y.2]!.rank = 7) ∧ (y.1 = 7 → p'.waiting = none) := by
    rcases reply_needs e with ⟨m, x, a1, a2, a3⟩ | ⟨a1, ⟨x, a2⟩, v, hv, b, w, t, u, a3, rfl⟩
    · obtain ⟨p', hp'⟩ := stays s a1 a2
      obtain ⟨p, hp, -, -, -, f⟩ := fw p' hp'
      obtain ⟨d, hd, -, rk, lt, -⟩ := f _ _ _ a1 a2
      have := rank_le p'.state[d]!
      refine ⟨p, hp, fun x hx q => ?_, fun q hq => ?_⟩
      · have := (B p hp).1 x hx
        rw [q, a3, block_named hd, rk] at this; omega
      · obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp') hq)
        rw [a3, block_named hd]; exact ⟨.inl lt, by omega⟩
    · obtain ⟨p, hp, w, t, u, e'⟩ := tie v hv b w t u a3
      obtain ⟨c1, c2⟩ := (B p hp).2.2 _ _ _ _ e'
      refine ⟨p, hp, fun x hx q => ?_, fun q hq => ?_⟩
      · rcases (B p hp).1 x hx with a | ⟨a, -⟩
        · exact a.trans_le (rank_le _)
        · exact absurd (show (7, b.val) ∈ _ from by rw [← a, ← show x.2 = b.val from q]; exact hx) c1
      · obtain ⟨p₁, hp₁, -, f, -⟩ := fw q hq
        obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp) hp₁)
        obtain ⟨-, ⟨q', hq', nw⟩, -⟩ := gt.2.2.2 p hp _ _ _ _ x a1 e' a2
        obtain rfl := Option.some.inj (Eq.trans (Eq.symm hq) hq')
        exact ⟨.inr ⟨rfl, le_antisymm (rank_le _) (c2 ▸ f _)⟩, fun _ => nw⟩
  refine ⟨⟨fun b => ?_, ?_⟩, fun p' hp' => ?_⟩
  · cases e : Event.reply (c, r, z) with
    | none => simpa [List.filterMap_append, e] using o1 b
    | some y =>
      obtain ⟨p, hp, f, -⟩ := new e
      simp only [List.filterMap_append, List.filterMap_cons, e, List.filterMap_nil, List.filter_append, List.map_append, List.pairwise_append]
      refine ⟨o1 b, by by_cases q : y.2 = b <;> simp [q], fun i hi j hj => ?_⟩
      obtain ⟨x, hz, rfl⟩ := List.mem_map.1 hi
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hj
      obtain ⟨z1, z2⟩ := List.mem_filter.1 hz
      obtain ⟨z3, z4⟩ := List.mem_filter.1 hz'
      obtain rfl := List.mem_singleton.1 z3
      exact f x z1 ((of_decide_eq_true z2).trans (of_decide_eq_true z4).symm)
  · cases e : Event.group Γ (c, r, z) with
    | none => simpa [List.filterMap_append, e] using o2
    | some g =>
      obtain ⟨m, x, a1, a2, y, hy, rfl⟩ := group_needs e
      obtain ⟨p', hp'⟩ := stays s a1 a2
      obtain ⟨p, hp, -, -, -, f⟩ := fw p' hp'
      obtain ⟨d, -, -, -, -, f⟩ := f _ _ _ a1 a2
      obtain ⟨y', hy', free, -⟩ := f rfl
      obtain rfl := Option.some.inj (Eq.trans (Eq.symm hy) hy')
      simp only [List.filterMap_append, List.filterMap_cons, e, List.filterMap_nil]
      refine List.Nodup.append o2 (List.nodup_singleton _) (List.disjoint_singleton.2 fun q => ?_)
      rw [(B p hp).2.1 _ q] at free; cases free
  · obtain ⟨p, hp, -, f1, f2, f3⟩ := fw p' hp'
    simp only [List.filterMap_append, List.mem_append]
    refine ⟨?_, ?_, fun b w t y wait => ?_⟩
    · rintro y (hy | hy)
      · have := (B p hp).1 y hy; have := f1 y.2; have := rank_le p'.state[y.2]!; omega
      · obtain ⟨_, q, e⟩ := List.mem_filterMap.1 hy
        obtain rfl := List.mem_singleton.1 q
        exact let ⟨_, _, _, f⟩ := new e; (f p' hp').1
    · rintro g (hg | hg)
      · exact f2 g ((B p hp).2.1 g hg)
      · obtain ⟨_, q, e⟩ := List.mem_filterMap.1 hg
        obtain rfl := List.mem_singleton.1 q
        obtain ⟨m, x, a1, a2, y, hy, rfl⟩ := group_needs e
        obtain ⟨d, -, -, -, -, f⟩ := f3 _ _ _ a1 a2
        obtain ⟨y', hy', -, t⟩ := f rfl
        exact Option.some.inj (Eq.trans (Eq.symm hy) hy') ▸ t
    · have fresh : (7, b) ∉ List.filterMap Event.reply [(c, r, z)] := fun q => by
        obtain ⟨_, q, e⟩ := List.mem_filterMap.1 q
        obtain rfl := List.mem_singleton.1 q
        obtain ⟨_, _, _, f⟩ := new e
        rw [(f p' hp').2 rfl] at wait; cases wait
      rcases gt.2.2.1 p' hp' b w t y wait with ⟨m, x, rfl, rfl⟩ | ⟨rfl, -⟩
      · obtain ⟨p₁, hp₁, d, w', k, -, e, _, -, _, _, _, -, -, q, hq, wq, sp⟩ := answered (show σ.answer C l m = _ from s)
        obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp) hp₁)
        obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp') hq)
        rw [wq] at wait; cases wait
        refine ⟨fun q => q.elim (fun q => ?_) fresh, by rw [sp]; rfl⟩
        have := (B p hp).1 _ q
        simp only [e, Phase.rank] at this; omega
      · exact ⟨fun q => q.elim ((B p' hp').2.2 _ _ _ _ wait).1 fresh, ((B p' hp').2.2 _ _ _ _ wait).2⟩

end Refine.GlazeLasting.Sign.Rules
