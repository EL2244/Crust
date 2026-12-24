import Ml87.Glaze.Joined.Proof.Argument.Argues.Keeps
-- A copy of `Glaze.Joined.Proof.Argument.Argues.Calm` at the constants of ML-DSA-87.
/-! # Steps over the check that call neither session nor board -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Common.Hop Glaze.Game.Argument.Host Matrix
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} {g : Fixed Γ} {k : Public} {i : Party Γ.ρ} {s t : State₂ Γ} {o : Own} {n : Noted Γ} {id : Sid} {run : ℕ}
  {marked : Party Γ.ρ → Bool}

/-- The answers to operations that the reduction reads off the reply `y`. -/
def echoAt (g : Fixed Γ) (S : Session Γ) (r : Rounds Γ) (y : Said₂ Γ) (x : Op Γ) : x.Ans := Hop.eval (asMoves g S) (echo r y x)
theorem Shadow.ledgerAt (h : Shadow s t) (x y) :
    ledgerAt g i S k run x y t = (Hop.eval (echoAt g S t.2 y) (control k i run x s.1.2.1)).2 := by
  rw [Arguing.ledgerAt, eval_via, h.ledger]; rfl
def Hashy : Op Γ → Prop | .hash _ | .ora _ => True | _ => False
/-- The value of code that calls oracles alone. -/
def value {α : Type} (g : Fixed Γ) (p : Code Γ α) : α := Hop.eval (echoAt g (early Γ) (fun _ => none) (.inner .refused)) p
theorem serve_hashy {α : Type} {p : Code Γ α} (h : Only Hashy p) (pair u) : p.serve (opAt g k i pair marked) u = pure (value g p, u) :=
  h.serve fun x hx => by cases x <;> first | rfl | exact hx.elim
theorem eval_hashy {α : Type} {p : Code Γ α} (h : Only Hashy p) (r y) : Hop.eval (echoAt g S r y) p = value g p :=
  h.congr fun x hx => by cases x <;> first | rfl | exact hx.elim
theorem only_among {Q α : Type} {R : Q → Type} {A : Q → Prop} {T : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
    (h : ∀ l ∈ T, Only A (f l)) : Only A (forMembers T d f) := Only.each fun l => by split; exacts [h l ‹_›, trivial]
theorem only_digest {Q : Type} {R : Q → Type} {A : Q → Prop} {hash : Bytes → Prog Q R Out} (h : ∀ x, Only A (hash x)) (pk m) :
    Only A (digest hash pk m) := (h _).bind fun _ => (h _).bind fun _ => trivial
theorem only_steer {A : Op Γ → Prop} (h : ∀ x, A (.hash x)) (t k mu x) : Only A (steer (Γ := Γ) t k mu x) := by
  refine Only.bind (Only.each fun _ => .call (h _)) fun y => Only.bind (p := challenges _ y) ?_ fun _ => trivial
  exact Only.each (n := 1024) fun _ => .map (.call (h _))
theorem only_climb {Q δ : Type} {R : Q → Type} {A : Q → Prop} {node : δ → δ → Prog Q R δ} (h : ∀ l r, Only A (node l r)) (d p x s) :
    Only A (HashTree.climb node d p x s) := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    obtain _ | ⟨y, s⟩ := s
    · trivial
    · refine (ih ..).bind fun z => ?_
      cases z
      · trivial
      · refine Only.map ?_; split <;> exact h ..
theorem only_rebound {A : Op Γ → Prop} (h : ∀ x, A (.ora x)) (p b m sum path seeds) : Only A (rebound (Γ := Γ) id p b m sum path seeds) := by
  unfold rebound
  refine Only.bind (only_among fun _ _ => .call (h _)) fun _ => Only.bind (.call (h _)) fun _ => Only.bind (.call (h _)) fun _ =>
    Only.bind ?_ fun z => ?_
  · apply only_climb; exact fun _ _ => .call (h _)
  cases z
  · trivial
  · exact Only.map (.call (h _))

/-- What holds after a step over the check that leaves rounds and notes alone. -/
def Plain (g : Fixed Γ) (S : Session Γ) (k : Public) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In Γ) (s : State₂ Γ) (o : Own) (n : Noted Γ)
    (r : Said Γ × State₂ Γ) : Prop :=
  Sound i k r.2 o n ∧ r.2.2 = s.2 ∧ ∀ t, Shadow s t → Shadow r.2 ((t.1.1, ledgerAt g i S k run x (.inner r.1) t, t.1.2.2), t.2)
theorem inner_pure {x y l} (e : control s.1.1 i run x s.1.2.1 = pure (y, l)) :
    innerAt g i marked run x s = pure (y, (s.1.1, l, s.1.2.2), s.2) := by rw [innerAt, e]; rfl
theorem plain_still {x} (h : Sound i k s o n) (e : control s.1.1 i run x s.1.2.1 = pure (.refused, s.1.2.1)) :
    Plain g S k i run x s o n (.refused, s) := ⟨h, rfl, fun t ht => by
  rw [ht.ledgerAt, ← h.key, e]; exact ⟨ht.key, rfl, ht.rounds⟩⟩
theorem quiet_still {x} (h : Sound i k s o n) (e : control s.1.1 i run x s.1.2.1 = pure (.refused, s.1.2.1)) :
    Quiet (Plain g S k i run x s o n) (innerAt g i marked run x s) := by rw [inner_pure e]; exact plain_still h e

theorem plain_command (h : Sound i k s o n) (c) : Quiet (Plain g S k i run (.inl c) s o n) (innerAt g i marked run (.inl c) s) := by
  cases c <;> try exact quiet_still h rfl
  rename_i r
  by_cases m : r.share = holding s.1.1
  · have e : control s.1.1 i run (.inl (.sign r)) s.1.2.1 = pure (.done, _) := congrArg pure (if_pos m)
    rw [inner_pure e]
    exact ⟨⟨h.key, h.short, h.round, h.held, h.committed, h.proved, h.tied⟩, rfl, fun t ht => by
      rw [ht.ledgerAt, ← h.key, e]; exact ⟨ht.key, rfl, ht.rounds⟩⟩
  · exact quiet_still h (congrArg pure (if_neg m))
theorem plain_ready (h : Sound i k s o n) : Quiet (Plain g S k i run (.inr (.ready id)) s o n) (innerAt g i marked run (.inr (.ready id)) s) := by
  cases e : s.1.2.1.pools id with
  | none => exact quiet_still h (by simp only [control, e])
  | some x =>
    obtain ⟨p, e₁, f⟩ := h.held id x e
    simp only [innerAt, control, e, op, serve_seq, serve_call, op_tag, pure_bind, serve_pure, map_pure, e₁, Option.bind_some]
    by_cases m : x.tag = none ∧ p.step = 5
    · simp only [m, if_true, ne_eq, reduceCtorEq, not_false_eq_true, and_self]
      refine ⟨h.holds (.refl n) rfl (fun _ => .inr) ⟨p, e₁, f.set, f.order, fun _ => m.2, fun b c => ((f.begun b c).1 m.1).elim, f.scored, f.proved⟩
        (fun id' b c => ?_) fun _ c => c, rfl, fun t ht => ?_⟩
      · split
        · subst id'; obtain ⟨y, e', sp⟩ := h.proved id b c; rwa [Option.some_inj.1 (e'.symm.trans e)] at sp
        · exact c
      · obtain ⟨p', e', f⟩ := ht.of e₁
        simp only [ht.ledgerAt, control, e, op, eval_bind, eval_call, echoAt, echo, eval_pure, if_true, e', Option.map_some, face_eq f, m.1,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self]
        exact ⟨ht.key, rfl, ht.rounds⟩
    · have : ¬ (x.tag = none ∧ (if p.step = 5 then some p.seed else none) ≠ none) := fun n => m ⟨n.1, by simpa using n.2⟩
      simp only [if_neg this]
      refine ⟨h, rfl, fun t ht => ?_⟩
      simp only [ht.ledgerAt, control, e, op, eval_bind, eval_call, echoAt, echo, eval_pure, Said₂.inner.injEq, reduceCtorEq, if_false,
        ne_eq, not_true_eq_false, and_false]
      exact ⟨ht.key, rfl, ht.rounds⟩
theorem plain_commit (h : Sound i k s o n) (b) :
    Quiet (Plain g S k i run (.inr (.commit id b)) s o n) (innerAt g i marked run (.inr (.commit id b)) s) := by
  cases e : s.1.2.1.pools id with
  | none => exact quiet_still h (by simp only [control, e])
  | some x =>
    by_cases m : x.tag ≠ none ∧ b < x.order.blocks ∧ x.stage b = .fresh
    · simp only [innerAt, control, e, if_pos m, op, serve_seq, serve_call, serve_pure, _root_.map_bind, map_pure]
      refine (op_commit g _ i _ marked id _ _ _ b).bind fun r hr => ?_
      rw [hr.2]
      refine ⟨h.staged e (.refl n) hr.1 rfl (.inr ⟨m.1, m.2.1⟩) nofun nofun (.inl ⟨by simp [m.2.2, Spent], rfl⟩), rfl, fun t ht => ?_⟩
      simp only [ht.ledgerAt, control, e, if_pos m, op, eval_bind, eval_call, echoAt, echo, eval_pure]
      exact ⟨ht.key, rfl, ht.rounds⟩
    · exact quiet_still h (by simp only [control, e, if_neg m])
theorem plain_reveal (h : Sound i k s o n) (b c) :
    Quiet (Plain g S k i run (.inr (.reveal id b c)) s o n) (innerAt g i marked run (.inr (.reveal id b c)) s) := by
  cases e : s.1.2.1.pools id with
  | none => exact quiet_still h (by simp only [control, e])
  | some x =>
    cases e' : s.1.2.1.approved run with
    | none => exact quiet_still h (by simp only [control, e, e'])
    | some M =>
      by_cases m : x.stage b = .committed
      · have d (pk m) : Only Hashy (digest (fun x => op (Γ := Γ) (.hash x)) pk m) := only_digest (fun _ => .call trivial) ..
        simp only [innerAt, control, e, e', if_pos m, serve_seq, serve_hashy (d ..), pure_bind]
        simp only [op, serve_call, op_ora, op_open, pure_bind, serve_pure, map_pure]
        refine ⟨h.staged e (.refl n) rfl rfl (.inl (by simp [m])) nofun nofun (.inl ⟨by simp [m, Spent], rfl⟩), rfl, fun t ht => ?_⟩
        simp only [ht.ledgerAt, control, e, e', if_pos m, eval_bind, fun pk m => eval_hashy (g := g) (S := S) (d pk m), eval_pure, ← h.key]
        exact ⟨ht.key, rfl, ht.rounds⟩
      · exact quiet_still h (by simp only [control, e, e', if_neg m])
theorem fit_abs {c : Chal} (h : Fit c) (t) : |c t| ≤ 1 := h.2.2 t
theorem plain_score (h : Sound i k s o n) (b picks) :
    Quiet (Plain g S k i run (.inr (.score id b picks)) s o n) (innerAt g i marked run (.inr (.score id b picks)) s) := by
  cases e : s.1.2.1.pools id with
  | none => exact quiet_still h (by simp only [control, e])
  | some x =>
    cases st : x.stage b <;> try (refine quiet_still h ?_; simp only [control, e, st]; done)
    rename_i v
    let c (m : ℕ) : Chal := sampleInBall (g (.inl (List.ofFn (picks m))))
    simp only [innerAt, control, e, st, serve_seq, pure_bind, serve_pure, _root_.map_bind, map_pure]
    refine (Quiet.serve_each (I := (· = (s.1.2.2, s.2))) (A := fun (m : Fin x.order.K) r => r.1 = (if Fit (c m) then some (picks m, c m) else none) ∧
      (¬ Fit (c m) → r.2 = 0)) (fun m u eu => ?_) rfl).bind fun r hr => ?_
    · show Quiet _ ((if Fit (c m) then _ else _ : Code Γ _).serve _ u)
      by_cases f : Fit (c m)
      · simp only [if_pos f, serve_map, op, serve_call]
        exact Quiet.map (op_score g _ i _ marked id u _ _ _ _) fun r hr => ⟨⟨rfl, fun n => (n f).elim⟩, hr.trans eu⟩
      · simp only [if_neg f]; exact ⟨⟨rfl, fun _ => rfl⟩, eu⟩
    rw [hr.2]
    refine ⟨h.staged e (.refl n) rfl rfl (.inl (by simp [st])) (fun _ _ _ q m y e => ?_) nofun (.inl ⟨by simp [st, Spent], rfl⟩), rfl, fun t ht => ?_⟩
    · obtain ⟨-, rfl, -⟩ := Stage.scored.inj q
      unfold padWith at e; split at e
      · replace e := (hr.1 _).1.symm.trans e
        obtain ⟨f, e⟩ := Option.ite_none_right_eq_some.1 e
        rw [← Option.some_inj.1 e]; dsimp only; exact fit_abs f
      · cases e
    simp only [ht.ledgerAt, control, e, st, eval_bind, eval_each, eval_pure]
    have (m : Fin x.order.K) : Hop.eval (echoAt g S t.2 (.inner (.scores (padWith 0 fun m => (r.1 m).2)))) (if Fit (c m) then
        (some (picks m, c m), ·) <$> op (.score id x.set x.order (x.order.number b m) (c m)) else pure (none, 0)) = r.1 m := by
      refine Prod.ext ?_ ?_
      · rw [(hr.1 m).1]; split <;> rfl
      · by_cases f : Fit (c m)
        · rw [if_pos f]
          show padWith 0 (fun m => (r.1 m).2) (x.order.number b m % x.order.K) = _
          rw [number_mod b m.2, padWith, dif_pos m.2]
        · rw [if_neg f, (hr.1 m).2 f]; rfl
    exact (congrArg (fun u : Fin x.order.K → Option (Dig × Chal) × Score => Shadow _ ((t.1.1, s.1.2.1.staged id x b (.scored v (padWith none fun m => (u m).1) (padWith 0 fun m => (u m).2)),
      t.1.2.2), t.2)) (funext this)).mpr ⟨ht.key, rfl, ht.rounds⟩

end Glaze.Game.Joined.Arguing
