import Refine.GlazeLevers.Statement.History
import Refine.GlazeLevers.Proof.Rules
import Refine.GlazeLasting.Proof.History
/-! # Single use over a history -/
noncomputable section
namespace Refine.GlazeLevers.Sign.Rules
open Aeneas Aeneas.Std Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open glaze_lasting.error (Abort)
open GlazeLasting.Sign (Taken Run Premises Trace named readCall keep after orElse)
open GlazeLasting.Sign.Rules (sure_ok draw_ok pure_ok throw_ok need_ok orElse_ok test_ok keep_ok keep_error after_cases padded ran_some some_ran)
open Common (Bytes)
open Fips204 (R)
open Glaze (F cshake digest pack)
open Glaze.Steering (challenge Admits)
open GlazeJoined (Setting Key Drawn Bound setting keyOf context cut zeros packF unpackF padCommit cellPad)

variable {S : Pool.Fns} {C : Check.Fns} {O : GlazeSamples.Prover.Fns} {Γ : Setting} {κ : Key} {σ σ' : Signer} {l l' : Loaded} {c : Call} {r : Except Abort Out}
theorem block_named {p : Pool} {m b} (h : p.block m = .ok b) : named m = b := by
  simp only [Pool.block, test_ok, need_ok, pure, Except.pure, Except.ok.injEq, exists_const] at h
  exact h.2.2
/-- Ranks and groups that served lie behind the pool, and a verdict waits just if the last turn was an Answer. -/
def Behind (Γ : Setting) (h : List Event) (σ : Signer) : Prop := Once Γ h ∧ ∀ p ∈ σ.pool,
  (∀ x ∈ h.filterMap Event.reply, x.1 < p.state[x.2]!.rank) ∧ (∀ g ∈ h.filterMap (Event.group Γ), p.called[g]? = some true) ∧
  ((false :: h.filterMap Event.turn).getLast (by simp) = true ↔ ∃ w t, p.waiting = some (.answer w t))
theorem stays [Ext] (s : σ.step cshake S C O Γ κ l c = some (r, σ', l')) {i m x} (n : c.needs = some (i, m)) (e : r = .ok x) : ∃ p, σ'.pool = some p := by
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
  cases c <;> cases r <;> simp only [Event.group, reduceCtorEq] at h
  exact ⟨_, _, rfl, rfl, Option.map_eq_some_iff.1 h⟩
theorem reply_needs {e : Event} {y} (h : e.reply = some y) : ∃ m x, e.1.needs = some (y.1, m) ∧ e.2.1 = .ok x ∧ y.2 = named m := by
  unfold Event.reply at h
  split at h
  · obtain ⟨⟨i, m⟩, a, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨m, _, a, rfl, rfl⟩
  · cases h
theorem turn_needs {e : Event} {y} (h : e.turn = some y) : (y = true ∧ ∃ m x, e.1 = .answer m ∧ e.2.1 = .ok x) ∨
    y = false ∧ e.1 = .resume ∧ (∃ x, e.2.1 = .ok x) ∧ ∃ x ∈ e.2.2.2, ∃ w t, x.waiting = some (.Answer w t) := by
  unfold Event.turn at h
  split at h <;> cases h
  exacts [.inl ⟨rfl, _, _, rfl, rfl⟩, .inr ⟨rfl, rfl, ⟨_, rfl⟩, _, rfl, _, _, rfl⟩]
/-- A verdict that waits stays, but for a resume that passes. -/
theorem still [Ext] (s : σ.step cshake S C O Γ κ l c = some (r, σ', l')) (n : ∀ a t k u, c = .start a t k u → ∃ e, r = .error e) {p p' w t}
    (hp : p ∈ σ.pool) (hp' : p' ∈ σ'.pool) (wait : p.waiting = some (.answer w t)) : σ' = σ ∨ c = .resume ∧ ∃ x, r = .ok x := by
  have one {q} (hq : q ∈ σ.pool) (e : q.waiting = none) : False := by
    obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp) hq); rw [e] at wait; cases wait
  have refused (x : (∃ x, r = .error x) ∧ (σ' = σ ∨ σ'.pool = none)) : σ' = σ ∨ c = .resume ∧ ∃ x, r = .ok x :=
    x.2.elim .inl fun e => by rw [e] at hp'; cases hp'
  cases c <;> simp only [Signer.step] at s
  case start a t k u =>
    obtain ⟨e, rfl⟩ := n _ _ _ _ rfl
    split at s <;> cases s; exact .inl rfl
  case round => exact (round_cases s).elim refused fun ⟨_, hq, _, e, _⟩ => (one hq e).elim
  case resume =>
    rcases r with e | x
    · rcases resume_cases s with x | ⟨q, hq, -, -, -, -, -, -, -, g⟩
      · exact refused x
      · obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp) hq); cases (g w t wait).2
    · exact .inr ⟨rfl, x, rfl⟩
  case «end» => cases s; cases hp'
  case retire =>
    split at s
    · rename_i q hq
      split at s <;> cases s
      · rename_i a; exact (one hq (Option.isNone_iff_eq_none.1 a.2.2)).elim
      · exact .inl rfl
    · cases s; exact .inl rfl
  case answer => exact (answer_cases s).elim refused fun ⟨_, hq, _, e, _⟩ => (one hq e).elim
  all_goals exact (onBlock_cases s).elim refused fun ⟨_, hq, _, e, _⟩ => (one hq e).elim
theorem Behind.step [Ext] {h z} (B : Behind Γ h σ) (s : σ.step cshake S C O Γ κ l c = some (r, σ', l')) (n : ¬ Event.Starts (c, r, z))
    (tie : (∃ x ∈ z.2, ∃ w t, x.waiting = some (.Answer w t)) ↔ ∃ p ∈ σ.pool, ∃ w t, p.waiting = some (.answer w t)) :
    Behind Γ (h ++ [(c, r, z)]) σ' := by
  have st : ∀ a t k u, c = .start a t k u → ∃ e, r = .error e := fun a t k u e => by
    subst e; cases r
    · exact ⟨_, rfl⟩
    · exact absurd trivial n
  have fw := forward cshake S C O Γ κ σ l c r σ' l' s st
  have gt := gated cshake S C O Γ κ σ l c r σ' l' s
  have gd := guarded cshake S C O Γ κ σ l c r σ' l' s
  obtain ⟨⟨o1, o2, o3⟩, B⟩ := B
  have new {y} (e : Event.reply (c, r, z) = some y) : ∃ p ∈ σ.pool, (∀ x ∈ h.filterMap Event.reply, x.2 = y.2 → x.1 < y.1) ∧
      ∀ p' ∈ σ'.pool, y.1 < p'.state[y.2]!.rank := by
    obtain ⟨m, x, a1, a2, a3⟩ := reply_needs e
    obtain ⟨p', hp'⟩ := stays s a1 a2
    obtain ⟨p, hp, -, -, -, f⟩ := fw p' hp'
    obtain ⟨d, hd, -, rk, lt, -⟩ := f _ _ _ a1 a2
    refine ⟨p, hp, fun x hx q => ?_, fun q hq => ?_⟩
    · have := (B p hp).1 x hx
      rwa [q, a3, block_named hd, rk] at this
    · obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp') hq)
      rwa [a3, block_named hd]
  have turned {y} (e : Event.turn (c, r, z) = some y) : (false :: h.filterMap Event.turn).getLast (by simp) ≠ y ∧
      ∀ p' ∈ σ'.pool, (y = true ↔ ∃ w t, p'.waiting = some (.answer w t)) := by
    rcases turn_needs e with ⟨rfl, m, x, rfl, rfl⟩ | ⟨rfl, rfl, ⟨x, rfl⟩, hx⟩
    · obtain ⟨p, hp, -, idle⟩ := (gd.2 x rfl).1 (.inl rfl)
      obtain ⟨_, -, _, w, _, t, _, -, -, -, -, q, hq, wq⟩ := gt.1 m x rfl rfl
      refine ⟨fun a => ?_, fun p' hp' => ?_⟩
      · obtain ⟨_, _, b⟩ := (B p hp).2.2.1 a
        rw [idle nofun] at b; cases b
      · obtain rfl := Option.some.inj (Eq.trans (Eq.symm hq) hp'); exact iff_of_true rfl ⟨w, t, wq⟩
    · obtain ⟨p, hp, w, t, wait⟩ := tie.1 hx
      obtain ⟨-, ⟨q, hq, nw⟩, -⟩ := gt.2.2.1 p hp w t x rfl wait rfl
      refine ⟨by rw [(B p hp).2.2.2 ⟨w, t, wait⟩]; nofun, fun p' hp' => ?_⟩
      obtain rfl := Option.some.inj (Eq.trans (Eq.symm hq) hp'); simp [nw]
  refine ⟨⟨fun b => ?_, ?_, ?_⟩, fun p' hp' => ?_⟩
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
  · cases e : Event.turn (c, r, z) with
    | none => simpa [List.filterMap_append, e] using o3
    | some y =>
      simp only [List.filterMap_append, List.filterMap_cons, e, List.filterMap_nil, ← List.cons_append]
      exact List.isChain_append.2 ⟨o3, List.isChain_singleton _, fun a ha b hb => by
        rw [List.getLast?_eq_some_getLast (by simp)] at ha
        cases ha; cases hb; exact (turned e).1⟩
  · obtain ⟨p, hp, -, f1, f2, f3⟩ := fw p' hp'
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.filterMap_append, List.mem_append]
      rintro y (hy | hy)
      · exact ((B p hp).1 y hy).trans_le (f1 y.2)
      · obtain ⟨_, q, e⟩ := List.mem_filterMap.1 hy
        obtain rfl := List.mem_singleton.1 q
        exact let ⟨_, _, _, f⟩ := new e; f p' hp'
    · simp only [List.filterMap_append, List.mem_append]
      rintro g (hg | hg)
      · exact f2 g ((B p hp).2.1 g hg)
      · obtain ⟨_, q, e⟩ := List.mem_filterMap.1 hg
        obtain rfl := List.mem_singleton.1 q
        obtain ⟨m, x, a1, a2, y, hy, rfl⟩ := group_needs e
        obtain ⟨d, -, -, -, -, f⟩ := f3 _ _ _ a1 a2
        obtain ⟨y', hy', -, t⟩ := f rfl
        exact Option.some.inj (Eq.trans (Eq.symm hy) hy') ▸ t
    · cases e : Event.turn (c, r, z) with
      | some y =>
        simp only [List.filterMap_append, List.filterMap_cons, e, List.filterMap_nil, ← List.cons_append, List.getLast_concat]
        exact (turned e).2 p' hp'
      | none =>
        simp only [List.filterMap_append, List.filterMap_cons, e, List.filterMap_nil, List.append_nil]
        rw [(B p hp).2.2]
        refine ⟨fun ⟨w, t, wait⟩ => ?_, fun ⟨w, t, wait⟩ => ?_⟩
        · rcases still s st hp hp' wait with rfl | ⟨rfl, x, rfl⟩
          · obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp) hp'); exact ⟨w, t, wait⟩
          · obtain ⟨⟨_, _, _, _⟩, hx, _, _, rfl⟩ := tie.2 ⟨p, hp, w, t, wait⟩
            obtain ⟨_, _⟩ := z
            cases hx; cases e
        · rcases gt.2.1 p' hp' w t wait with ⟨m, x, rfl, rfl⟩ | ⟨rfl, -⟩
          · cases e
          · obtain rfl := Option.some.inj (Eq.trans (Eq.symm hp) hp'); exact ⟨w, t, wait⟩

end Refine.GlazeLevers.Sign.Rules
