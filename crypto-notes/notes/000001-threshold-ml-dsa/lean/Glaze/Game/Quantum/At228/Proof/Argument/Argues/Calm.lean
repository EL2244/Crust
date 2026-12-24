import Glaze.Game.Quantum.At228.Proof.Argument.Argues.Keeps
import Glaze.Game.Proof.Argument.Argues.Calm
/-! # Steps over the check that call neither coins nor board -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Fixed Hashy Only Quiet Shadow Spent echoAt eval_hashy innerAt inner_pure ledgerAt number_mod only_digest only_members only_steer opAt op_commit op_open op_ora op_score op_tag serve_hashy steer_short value)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Argument.Host.Quiet
export Glaze.Game.Argument.Host.Quiet (map serve_each)
end Glaze.Game.At228.Argument.Host.Quiet
noncomputable section
namespace Glaze.Game.At228.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} {g : Fixed Γ} {k : Public} {i : Party Γ.ρ} {s t : State₂ Γ} {G : Ghost Γ} {id : B32} {run : ℕ}
  {sent : Party Γ.ρ → Option Four}

/-- What holds after a step over the check that leaves rounds and ghost alone. -/
def Plain (g : Fixed Γ) (k : Public) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In Γ) (s : State₂ Γ) (G : Ghost Γ)
    (r : Said Γ × State₂ Γ) : Prop :=
  Sound i k r.2 G ∧ ∀ t, Shadow s t → Shadow r.2 ((t.1.1, ledgerAt g k i run x (.inner r.1) t, t.1.2.2), t.2)
theorem plain_still {x} (h : Sound i k s G) (e : control s.1.1 i run x s.1.2.1 = pure (.refused, s.1.2.1)) :
    Plain g k i run x s G (.refused, s) := ⟨h, fun t ht => by
  rw [ht.ledgerAt, ← h.key, e]; exact ⟨ht.key, rfl, ht.rounds, ht.link⟩⟩
theorem quiet_still {x} (h : Sound i k s G) (e : control s.1.1 i run x s.1.2.1 = pure (.refused, s.1.2.1)) :
    Quiet (Plain g k i run x s G) (innerAt g i sent run x s) := by rw [inner_pure e]; exact plain_still h e

theorem plain_command (h : Sound i k s G) (c) : Quiet (Plain g k i run (.inl c) s G) (innerAt g i sent run (.inl c) s) := by
  cases c <;> try exact quiet_still h rfl
  rename_i r
  by_cases m : r.share = holding s.1.1
  · have e : control s.1.1 i run (.inl (.sign r)) s.1.2.1 = pure (.done, _) := congrArg pure (if_pos m)
    rw [inner_pure e]
    exact ⟨⟨h.key, h.round, h.held, h.committed, h.proved⟩, fun t ht => by
      rw [ht.ledgerAt, ← h.key, e]; exact ⟨ht.key, rfl, ht.rounds, ht.link⟩⟩
  · exact quiet_still h (congrArg pure (if_neg m))
theorem plain_ready (h : Sound i k s G) : Quiet (Plain g k i run (.inr (.ready id)) s G) (innerAt g i sent run (.inr (.ready id)) s) := by
  cases e : s.1.2.1.pools id with
  | none => exact quiet_still h (by simp only [control, e])
  | some x =>
    obtain ⟨p, e₁, e₂, e₃, e₄, e₅, e₆⟩ := h.held id x e
    simp only [innerAt, control, e, op, serve_seq, serve_call, op_tag, pure_bind, serve_pure, map_pure, e₁, Option.bind_some]
    by_cases m : x.tag = none ∧ p.step = 7
    · simp only [m, if_true, ne_eq, reduceCtorEq, not_false_eq_true, and_self]
      refine ⟨h.holds (Grows.refl none G).toRises h.committed ⟨p, e₁, e₂, e₃, e₄, fun _ => m.2, fun b => ⟨fun n => ?_, (e₆ b).2⟩⟩
        fun id' b n => ?_, fun t ht => ?_⟩
      · exact (((e₆ b).1 n).1 m.1).elim
      · split
        · subst id'; obtain ⟨y, e', sp⟩ := h.proved id b n; rwa [Option.some_inj.1 (e'.symm.trans e)] at sp
        · exact n
      · obtain ⟨p', e', f⟩ := ht.of e₁ e₄
        have : p'.seed = p.seed := congrArg (·.2.2.2.2.1) f
        simp only [ht.ledgerAt, control, e, op, eval_bind, eval_call, echoAt, echo, eval_pure, if_true, e', Option.map_some, this, m.1,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self]
        exact ht.plain fun b ct n c os st => ⟨x, e, st⟩
    · have : ¬ (x.tag = none ∧ (if p.step = 7 then some p.seed else none) ≠ none) := fun n => m ⟨n.1, by simpa using n.2⟩
      simp only [if_neg this]
      refine ⟨h, fun t ht => ?_⟩
      simp only [ht.ledgerAt, control, e, op, eval_bind, eval_call, echoAt, echo, eval_pure, Said₂.inner.injEq, reduceCtorEq, if_false,
        ne_eq, not_true_eq_false, and_false]
      exact ⟨ht.key, rfl, ht.rounds, ht.link⟩
theorem plain_commit (h : Sound i k s G) (b) :
    Quiet (Plain g k i run (.inr (.commit id b)) s G) (innerAt g i sent run (.inr (.commit id b)) s) := by
  cases e : s.1.2.1.pools id with
  | none => exact quiet_still h (by simp only [control, e])
  | some x =>
    by_cases m : x.tag ≠ none ∧ b < x.blocks ∧ x.stage b = .fresh
    · simp only [innerAt, control, e, if_pos m, op, serve_seq, serve_call, serve_pure, _root_.map_bind, map_pure]
      refine (op_commit g _ i _ sent id _ _ b).bind fun r hr => ?_
      rw [hr]
      refine ⟨h.staged e (Grows.refl none G).toRises rfl (.inr ⟨m.1, m.2.1⟩) (by simp) (.inl ⟨by simp [m.2.2, Spent], rfl⟩), fun t ht => ?_⟩
      simp only [ht.ledgerAt, control, e, if_pos m, op, eval_bind, eval_call, echoAt, echo, eval_pure]
      exact ht.staged e (by simp)
    · exact quiet_still h (by simp only [control, e, if_neg m])
theorem plain_reveal (h : Sound i k s G) (b cms sums) :
    Quiet (Plain g k i run (.inr (.reveal id b cms sums)) s G) (innerAt g i sent run (.inr (.reveal id b cms sums)) s) := by
  cases e : s.1.2.1.pools id with
  | none => exact quiet_still h (by simp only [control, e])
  | some x =>
    cases e' : s.1.2.1.approved run with
    | none => exact quiet_still h (by simp only [control, e, e'])
    | some M =>
      by_cases m : x.stage b = .committed (cms i)
      · have d (pk m) : Only Hashy (digest (fun x => op (Γ := Γ) (.hash x)) pk m) := only_digest (fun _ => .call trivial) ..
        simp only [innerAt, control, e, e', if_pos m, serve_seq, serve_hashy (d ..), pure_bind]
        simp only [op, serve_call, op_ora, op_open, pure_bind, serve_pure, map_pure]
        refine ⟨h.staged e (Grows.refl none G).toRises rfl (.inl (by simp [m])) (by simp) (.inl ⟨by simp [m, Spent], rfl⟩), fun t ht => ?_⟩
        simp only [ht.ledgerAt, control, e, e', if_pos m, eval_bind, fun pk m => eval_hashy (g := g) (d pk m), eval_pure, ← h.key]
        exact ht.staged e (y := .bound ..) nofun
      · exact quiet_still h (by simp only [control, e, e', if_neg m])
theorem plain_score (h : Sound i k s G) (b seeds) :
    Quiet (Plain g k i run (.inr (.score id b seeds)) s G) (innerAt g i sent run (.inr (.score id b seeds)) s) := by
  cases e : s.1.2.1.pools id with
  | none => exact quiet_still h (by simp only [control, e])
  | some x =>
    cases st : x.stage b <;> try (refine quiet_still h ?_; simp only [control, e, st]; done)
    rename_i v ct
    have d (pk m) : Only Hashy (digest (fun x => op (Γ := Γ) (.hash x)) pk m) := only_digest (fun _ => .call trivial) ..
    have c₁ : Only Hashy (forMembers x.set 0 fun j => op (.ora (.padCommit id j b (seeds j)))) := only_members fun _ => .call trivial
    have c₂ (n) : Only Hashy (forMembers x.set 0 fun j => op (.ora (.cellPad id j b (seeds j) n))) := only_members fun _ => .call trivial
    have c₃ (k mu y) : Only Hashy (steer (Γ := Γ) k mu y) := only_steer (fun _ => trivial) ..
    simp only [innerAt, control, e, st, serve_seq, serve_hashy c₁, pure_bind]
    split
    · rename_i m
      simp only [serve_seq, serve_hashy (d ..), pure_bind, serve_pure, _root_.map_bind, map_pure]
      refine (Quiet.serve_each (I := (· = (s.1.2.2, s.2))) (A := fun n r => r.1 = value g (steer s.1.1 (value g (digest
        (fun x => op (.hash x)) s.1.1.pk v.msg)) (v.sums n - ∑ j ∈ x.set, value g (forMembers x.set 0 fun j =>
          op (.ora (.cellPad id j b (seeds j) n))) j)) ∧ (r.1 = none → r.2 = 0)) (fun n u eu => ?_) rfl).bind fun r hr => ?_
      · simp only [serve_seq, serve_hashy (c₂ _), serve_hashy (c₃ ..), pure_bind, serve_map]
        generalize value g (steer ..) = c
        rcases c with _ | c
        · exact ⟨⟨rfl, fun _ => rfl⟩, eu⟩
        · refine Quiet.map (P := (·.2 = u)) ?_ fun r hr => ⟨⟨rfl, nofun⟩, hr.trans eu⟩
          exact (serve_call (opAt g s.1.1 i s.1.2.2.pair sent) (.score id x.set (number b n) c) u).symm ▸ op_score g _ i _ sent id _ _ _ _
      rw [hr.2]
      refine ⟨h.staged e (Grows.refl none G).toRises rfl (.inl (by simp [st])) (fun _ _ _ q n c e => ?_) (.inl ⟨by simp [st, Spent], rfl⟩),
        fun t ht => ?_⟩
      · obtain ⟨-, rfl, -⟩ := Stage.scored.inj q
        exact steer_short ((hr.1 n).1.symm.trans e)
      simp only [ht.ledgerAt, control, e, st, eval_bind, eval_hashy c₁, if_pos m, fun pk m => eval_hashy (g := g) (d pk m), eval_each,
        fun n => eval_hashy (g := g) (c₂ n), fun k mu y => eval_hashy (g := g) (c₃ k mu y), eval_map, eval_pure, ← h.key, ← fun n => (hr.1 n).1]
      have (n : Fin Γ.ρ.K) : Hop.eval (echoAt g t.2 (.inner (.scores fun m => (r.1 m).2)))
          ((r.1 n).1.elim (pure 0) fun c => op (.score id x.set (number b n) c)) = (r.1 n).2 := by
        cases q : (r.1 n).1
        · exact ((hr.1 n).2 q).symm
        · have w : ∃ j : Fin Γ.ρ.K, number b n % Γ.ρ.K = j.val := ⟨n, number_mod b n⟩
          show ((anyOf fun j : Fin Γ.ρ.K => number b n % Γ.ρ.K = j.val).map fun m => (r.1 m).2).getD 0 = _
          rw [anyOf, dif_pos w, Fin.ext (w.choose_spec.symm.trans (number_mod b n))]; rfl
      simp only [this]
      exact ht.staged e (by simp)
    · rename_i m
      refine ⟨h, fun t ht => ?_⟩
      simp only [ht.ledgerAt, control, e, st, eval_bind, eval_hashy c₁, if_neg m, eval_pure]
      exact ⟨ht.key, rfl, ht.rounds, ht.link⟩

end Glaze.Game.At228.Argument.Host
