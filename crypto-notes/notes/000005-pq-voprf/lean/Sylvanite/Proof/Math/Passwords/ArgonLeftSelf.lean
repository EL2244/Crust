import Sylvanite.Proof.Math.Passwords.ArgonLeftHyb
import Sylvanite.Proof.Math.Passwords.RaidLogEq
/-! With the second function in the oracle, the changed simulator differs only in the points counted as tested,
and so in whether the budget is spent. -/
open ENNReal
namespace Sylvanite.Pw.Raid.Argon
open Harden Final Final.Uc Final.Model Sylvanite.Comp LogEq
variable [Channel]

variable {O : Type} [Fintype O] [Nonempty O] [AddCommGroup O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par} {φA : Arg → O} {φF : Triple → O} {F : ∀ q : MQ ef blank, MR ef blank q}
  (he : IsEmpty ef.E) (hF : ∀ i t, F (.inl (.inr (.inr (.own i, t)))) = φF (i, t))

/-- Equal but for the tested points and the budget. -/
def AR (a a' : Aux) : Prop := ∃ t s, a' = { a with tested := t, spent := s }

/-- The changed simulator knows the corrupt keys. -/
def Kn (s : X.σ × Uc.Fn × Aux) (s' : (X.σ × List ℕ × Seen O) × Uc.Fn × Aux) : Prop :=
  s.1 = s'.1.1 ∧ s.2.1 = s'.2.1 ∧ s'.1.2.1 = s'.2.1.corrupt ∧ AR s.2.2 s'.2.2

include he hF in
theorem pass_self (q t c l f a a') (h : corAfter q c = f.corrupt) (k : AR a a') :
    LE F F (fun o o' => o.1.1 = o'.1.1 ∧ Kn (X := X) (o.1.2, o.2) (o'.1.2, o'.2))
      ((X.step q t).sim (acc ef ob blank π false) (f, a))
      ((pass ef ob blank X (fun t => Pure.pure (φF t)) (rd ef ob blank) q (t, c, l)).sim (acc ef ob blank π false) (f, a')) := by
  simp only [pass, h]
  erw [sim_map, sim_sim, Functor.map_map]
  refine LE.mapR (LE.sim' _ (fun (u : Uc.Fn × Aux) (u' : Seen O × Uc.Fn × Aux) =>
    u.1 = u'.2.1 ∧ u.1.corrupt = f.corrupt ∧ AR u.2 u'.2.2) ?_ (s := (f, a)) (t := (l, f, a')) ⟨rfl, rfl, k⟩) ?_
  swap
  · exact fun _ _ e => ⟨congrArg Prod.fst e.1, congrArg Prod.snd e.1, e.2.1, e.2.1 ▸ e.2.2.1.symm, e.2.2.2⟩
  rintro ((e | x | ⟨i | _, p⟩) | ⟨i, p⟩) ⟨u, a⟩ ⟨l, _, _⟩ ⟨rfl, k, t, s, rfl⟩ <;> simp only [inner, ← k]
  · exact he.elim e.1
  · exact LE.of_eq rfl rfl ⟨rfl, rfl, rfl, _, _, rfl⟩
  · by_cases m : i ∈ u.corrupt
    · simp only [acc, Uc.Fn.locked, m, not_true, if_true, if_false]
      exact LE.of_eq (b := (φF (i, p), l ++ [((i, p), φF (i, p), 0)], u, _)) rfl rfl ⟨hF .., rfl, rfl, _, _, rfl⟩
    · simp only [acc, Uc.Fn.locked, m, not_false_eq_true, if_true, if_false]
      exact LE.of_eq (a := (blank, u, a)) (b := (blank, l, u, _)) rfl rfl ⟨rfl, rfl, rfl, _, _, rfl⟩
  · exact LE.of_eq rfl rfl ⟨rfl, rfl, rfl, _, _, rfl⟩
  · split_ifs with m
    · simp only [acc, Uc.Fn.spend, m, if_true]
      exact LE.of_eq rfl rfl ⟨congrArg some (hF ..), rfl, rfl, _, _, rfl⟩
    · erw [sim_bind, sim_ask]
      simp only [acc]
      cases e : u.spend i p.1 1 with
      | some g =>
        exact LE.of_eq (b := (some (φF (i, p)), l ++ [((i, p), φF (i, p), F (.inl (.inr (.inr (.own i, p)))))], g, _)) rfl rfl
          ⟨congrArg some (hF ..), rfl, (spend_lists e).2.2.2.2, _, _, rfl⟩
      | none => exact LE.of_eq (a := (none, u, a)) (b := (none, l, u, _)) rfl rfl ⟨rfl, rfl, rfl, _, _, rfl⟩

include he hF
theorem simA_self (q t c l f a a') (h : corAfter q c = f.corrupt) (k : AR a a') :
    LE F F (fun o o' => o.1 = o'.1 ∧ Kn (X := X) o.2 o'.2) (simA ef ob blank (selfSim X φA) π false q t (f, a))
      (simA ef ob blank (fixedSim ef ob blank X φA φF false) π false q (t, c, l) (f, a')) := by
  rcases q with ((q | x) | q) | q
  · exact (pass_self he hF (.inl q) t c l f a a' h k).map fun _ _ e => e
  · have : ∃ a'', AR a a'' ∧ ((argCall ef ob blank (fun a _ m => Pure.pure (ob (if false then m + φA a else φA a))) c l x).sim
        (acc ef ob blank π false) (f, a')).eval F = PMF.pure (ob (φA x), f, a'') := by
      obtain ⟨_, _, rfl⟩ := k
      unfold argCall
      split
      · exact ⟨_, ⟨_, _, rfl⟩, rfl⟩
      · simp only [Bool.false_eq_true, if_false]
        split_ifs
        · change ∃ a'', _ ∧ Comp.eval F (acc ef ob blank π false (.inl (.inr (.inr _))) _ >>= _) = _
          simp only [acc]; split_ifs
          · exact ⟨_, ⟨_, _, rfl⟩, rfl⟩
          · exact ⟨_, ⟨_, _, rfl⟩, rfl⟩
        · exact ⟨_, ⟨_, _, rfl⟩, rfl⟩
    obtain ⟨a'', k', e⟩ := this
    refine LE.of_eq (a := (ob (φA x), t, f, a)) (b := (ob (φA x), (t, c, l), f, a'')) rfl ?_ ⟨rfl, rfl, rfl, h, k'⟩
    simp only [simA, fixedSim, mk]
    erw [sim_map, eval_map, eval_map, e, PMF.pure_map, PMF.pure_map]
  · exact (pass_self he hF (.inl (.inr q)) t c l f a a' h k).map fun _ _ e => e
  · have := pass_self (π := π) (X := X) he hF (.inr q) t c l f a a' (by cases q <;> exact h) k
    exact LE.map (k := fun o => (o.1.1, o.1.2, o.2)) (k' := fun o => (o.1.1, o.1.2, o.2))
      (Ψ := fun o o' => o.1 = o'.1 ∧ Kn (X := X) o.2 o'.2) this fun _ _ e => e

theorem tcall_self (q : Pw.Call ℕ ℕ ℕ) (s : TS ef ob blank (selfSim X φA)) (s' : TS ef ob blank (fixedSim ef ob blank X φA φF false))
    (h : s.1 = s'.1 ∧ Kn s.2 s'.2) :
    LE F F (fun o o' => o.1 = o'.1 ∧ (∃ r, o.1 = q.ans LogEq.toSt r) ∧ o.2.1 = o'.2.1 ∧ Kn o.2.2 o'.2.2)
      (tcall ef ob blank hard S (selfSim X φA) ver π false (q.map LogEq.toSt) s)
      (tcall ef ob blank hard S (fixedSim ef ob blank X φA φF false) ver π false (q.map LogEq.toSt) s') := by
  obtain ⟨l, t, f, a⟩ := s
  obtain ⟨_, ⟨_, c, n⟩, _, _⟩ := s'
  obtain ⟨rfl, rfl, rfl, h, u, v, rfl⟩ := h
  dsimp only at h
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [Call.map, tcall, id]
  · exact LE.of_eq rfl rfl ⟨rfl, ⟨_, rfl⟩, rfl, rfl, rfl, h, _, _, rfl⟩
  · split_ifs
    · exact LE.of_eq rfl rfl ⟨rfl, ⟨_, rfl⟩, rfl, rfl, rfl, h, _, _, rfl⟩
    · exact (LE.coin _).map fun _ _ e => ⟨e.1, ⟨_, rfl⟩, rfl, rfl, rfl, h, _, _, rfl⟩
  · exact .pure ⟨rfl, ⟨_, rfl⟩, rfl, rfl, rfl, h, _, _, rfl⟩
  · refine LE.bind (simA_self he hF _ _ _ _ _ _ _ (by exact h) ⟨_, _, rfl⟩) ?_
    rintro ⟨⟨_, _⟩, _, _, _⟩ ⟨_, ⟨_, _, _⟩, _, _⟩ ⟨rfl, rfl, rfl, e⟩
    exact .pure ⟨rfl, ⟨_, (Option.map_id' ..).symm⟩, rfl, rfl, rfl, e⟩
  · split_ifs
    · exact .pure ⟨rfl, ⟨_, rfl⟩, rfl, rfl, rfl, h, _, _, rfl⟩
    · rename_i i _
      exact (simA_self he hF (.inr (.corrupt i)) t c n { f with corrupt := i :: f.corrupt } _ _ (congrArg (List.cons _) h)
        ⟨_, _, rfl⟩).map fun _ _ e => ⟨by rw [e.1], ⟨_, rfl⟩, rfl, e.2⟩
  · split_ifs
    · exact .pure ⟨rfl, ⟨_, rfl⟩, rfl, rfl, rfl, h, _, _, rfl⟩
    refine LE.bind (simA_self he hF _ _ _ _ _ _ _ (by exact h) ⟨_, _, rfl⟩) ?_
    rintro ⟨⟨_, ok⟩, _, f, _⟩ ⟨_, ⟨_, _, _⟩, _, _⟩ ⟨rfl, rfl, rfl, e⟩
    cases ok
    · exact .pure ⟨rfl, ⟨_, rfl⟩, rfl, rfl, rfl, e⟩
    refine LE.bind (simA_self he hF _ _ _ _ _ _ _ (Eq.trans e.1 ?_) e.2) ?_
    · unfold Uc.Fn.grant; split_ifs <;> rfl
    rintro ⟨_, _, _, _⟩ ⟨_, ⟨_, _, _⟩, _, _⟩ ⟨rfl, rfl, rfl, e⟩
    exact .pure ⟨rfl, ⟨_, rfl⟩, rfl, rfl, rfl, e⟩
  · refine LE.bind (simA_self he hF _ _ _ _ _ _ _ (by exact h) ⟨_, _, rfl⟩) ?_
    rintro ⟨⟨_, _⟩, _, _, _⟩ ⟨_, ⟨_, _, _⟩, _, _⟩ ⟨rfl, rfl, rfl, e⟩
    exact .pure ⟨rfl, ⟨_, (Option.map_id' ..).symm⟩, rfl, rfl, rfl, e⟩
  · split
    · exact .pure ⟨rfl, ⟨none, rfl⟩, rfl, rfl, rfl, h, _, _, rfl⟩
    refine LE.bind (simA_self he hF _ _ _ _ _ _ _ (by exact h) ⟨_, _, rfl⟩) ?_
    rintro ⟨⟨_, r⟩, _, g, _⟩ ⟨_, ⟨_, _, _⟩, _, _⟩ ⟨rfl, rfl, rfl, e⟩
    refine .pure ⟨rfl, ⟨Option.map (·, f.sessions.length) _, (Option.map_map (Prod.map id Sum.inl) (·, f.sessions.length) _).symm⟩, rfl, rfl, rfl, e⟩
  · split
    · exact .pure ⟨rfl, ⟨_, rfl⟩, rfl, rfl, rfl, h, _, _, rfl⟩
    refine LE.bind (simA_self he hF _ _ _ _ _ _ _ (by exact h) ⟨_, _, rfl⟩) ?_
    rintro ⟨⟨_, _⟩, _, _, _⟩ ⟨_, ⟨_, _, _⟩, _, _⟩ ⟨rfl, rfl, rfl, e, _, _, rfl⟩
    dsimp only
    split
    · exact .pure ⟨rfl, ⟨_, rfl⟩, rfl, rfl, rfl, e, _, _, rfl⟩
    · rename_i z
      refine LE.map (Lift.refl _ fun _ _ => rfl) fun _ _ x => ⟨by cases x; rfl, ⟨_, rfl⟩, rfl, rfl, rfl, e.trans ?_,
        by cases x; exact ⟨_, _, rfl⟩⟩
      split_ifs at z
      exact (settle_corrupt z).symm

theorem nat_self {γ δ} {m : γ → δ} {c : Hon ℕ ℕ ℕ γ} {c' : Hon ℕ St' ℕ δ} (h : Nat' LogEq.toSt m c c')
    {s : TS ef ob blank (selfSim X φA)} {s' : TS ef ob blank (fixedSim ef ob blank X φA φF false)} (e : s.1 = s'.1 ∧ Kn s.2 s'.2) :
    LE F F (fun o o' => o.1 = o'.1 ∧ (∃ r, o.1 = m r) ∧ o.2.1 = o'.2.1 ∧ Kn o.2.2 o'.2.2)
      (c'.sim (tcall ef ob blank hard S (selfSim X φA) ver π false) s)
      (c'.sim (tcall ef ob blank hard S (fixedSim ef ob blank X φA φF false) ver π false) s') := by
  induction c generalizing c' s s' with
  | pure a => cases h; exact .pure ⟨rfl, ⟨_, rfl⟩, e⟩
  | sample p k ih =>
    obtain ⟨k', rfl, h⟩ := h
    change LE F F _ (Comp.coin p >>= fun b => (k' b).sim _ s) (Comp.coin p >>= fun b => (k' b).sim _ s')
    exact (LE.coin p).bind (by rintro a _ ⟨rfl, -⟩; exact ih a (h a) e)
  | query q k ih =>
    obtain ⟨k', rfl, h⟩ := h
    refine (tcall_self he hF q s s' e).bind ?_
    rintro ⟨_, u⟩ ⟨_, w⟩ ⟨rfl, ⟨r, rfl⟩, e⟩
    exact ih r (h r) e

theorem top_self (b) (A : Adv (argM M) Leak Op Op.Ans α) :
    LE F F (fun o o' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ (o.2.aux.Clash ↔ o'.2.aux.Clash))
      (top ef ob blank hard S (selfSim X φA) ver shape rates π false b A)
      (top ef ob blank hard S (fixedSim ef ob blank X φA φF false) ver shape rates π false b A) := by
  refine (LE.sim' A (fun (s : GS ef ob blank (selfSim X φA)) (s' : GS ef ob blank (fixedSim ef ob blank X φA φF false)) =>
    s.1 = s'.1 ∧ (∃ z : Site ℕ ℕ ℕ, s.1 = z.by LogEq.toSt) ∧ s.2.1 = s'.2.1 ∧ Kn s.2.2 s'.2.2) ?_
    ⟨rfl, ⟨{}, rfl⟩, rfl, rfl, rfl, rfl, _, _, rfl⟩).mono ?_
  swap
  · rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ ⟨e, e', -, -, -, -, -, _, _, rfl⟩; exact ⟨e, e', Iff.rfl⟩
  rintro (q | q | q) ⟨_, l, t, f, a⟩ ⟨_, _, ⟨_, c, n⟩, _, a'⟩ ⟨rfl, ⟨z, rfl⟩, rfl, rfl, rfl, h, k⟩
  · exact (simA_self he hF (.inl q) t c n f a a' h k).map fun _ _ e =>
      ⟨e.1, rfl, ⟨{ z with corrupt := z.corrupt.map (Prod.map id (· + Sum.elim (argM M).cost (fun _ => 1) q)) }, rfl⟩, rfl, e.2⟩
  · simp only [tstep, Bool.false_eq_true, if_false]
    have kb : AR (before shape π false q (z.by LogEq.toSt) f a) (before shape π false q (z.by LogEq.toSt) f a') := by
      obtain ⟨_, _, rfl⟩ := k
      have x : ∀ k t u v, AR (exposeAt π false f k t a) (exposeAt π false f k t { a with tested := u, spent := v }) :=
        fun k t u v => by unfold exposeAt; split <;> exact ⟨_, _, rfl⟩
      have y : ∀ {a a' : Aux} b, AR a a' → AR { a with second := b } { a' with second := b } := by
        rintro _ _ _ ⟨_, _, rfl⟩; exact ⟨_, _, rfl⟩
      cases q
      case steal i =>
        refine y _ ?_
        cases (z.by LogEq.toSt).made[i]?
        · exact ⟨_, _, rfl⟩
        · simp only [Option.elim]; split_ifs; exacts [⟨_, _, rfl⟩, x ..]
      case deliver | reply => refine y _ ?_; dsimp only; split <;> (try split_ifs) <;> first | exact x .. | exact ⟨_, _, rfl⟩
      all_goals exact ⟨_, _, rfl⟩
    refine (nat_self he hF (nat_all (shape := shape) (rates := rates) b q z) 
      (s := (l, t, f, before shape π false q (z.by LogEq.toSt) f a)) (s' := (l, (t, c, n), f, before shape π false q (z.by LogEq.toSt) f a'))
      ⟨rfl, rfl, rfl, h, kb⟩).bind ?_
    rintro ⟨_, l, t, f, a⟩ ⟨_, _, ⟨_, c, n⟩, _, _⟩ ⟨rfl, ⟨⟨r, z'⟩, rfl⟩, rfl, rfl, rfl, h, u, v, rfl⟩
    obtain ⟨a₁, a₂, e₁, e₂, k⟩ : ∃ a₁ a₂, after ef ob blank (selfSim X φA) π false q (z.by LogEq.toSt) (z'.by LogEq.toSt) (l, t, f, a) = (l, t, f, a₁) ∧
        after ef ob blank (fixedSim ef ob blank X φA φF false) π false q (z.by LogEq.toSt) (z'.by LogEq.toSt)
          (l, (t, c, n), f, { a with tested := u, spent := v }) = (l, (t, c, n), f, a₂) ∧ AR a₁ a₂ := by
      unfold after; split
      iterate 2
        split
        · split_ifs <;> exact ⟨_, _, rfl, rfl, _, _, rfl⟩
        · exact ⟨_, _, rfl, rfl, _, _, rfl⟩
      exact ⟨_, _, rfl, rfl, _, _, rfl⟩
    obtain ⟨_, _, rfl⟩ := k
    simp only [Prod.map, id, e₁, e₂, drawn]
    split
    · exact LE.of_eq rfl rfl ⟨rfl, rfl, ⟨_, rfl⟩, rfl, rfl, rfl, h, _, _, rfl⟩
    · exact .pure ⟨rfl, rfl, ⟨_, rfl⟩, rfl, rfl, rfl, h, _, _, rfl⟩
  · exact .pure ⟨rfl, rfl, ⟨_, rfl⟩, rfl, rfl, rfl, h, k⟩

end Sylvanite.Pw.Raid.Argon
