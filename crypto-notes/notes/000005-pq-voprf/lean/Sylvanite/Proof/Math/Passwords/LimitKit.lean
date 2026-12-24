import Sylvanite.Proof.Math.Passwords.LimitDefs
/-! Rules for counting refused responses, and games behind a layer. -/
namespace Sylvanite
set_option linter.unusedSimpArgs false
open Final Final.Model Sylvanite.Comp

namespace Comp.Spends
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {w : ∀ q, R q → ℕ} {w' : ∀ q, R' q → ℕ}
  {Φ Φ' : α → ℕ → Prop} {Ψ : β → ℕ → Prop} {c : Comp Q R α} {n : ℕ}

theorem bind {f : α → Comp Q R β} (h : c.Spends w Φ n) (hf : ∀ a m, Φ a m → (f a).Spends w Ψ m) :
    (c >>= f).Spends w Ψ n := by
  induction c generalizing n with
  | pure a => exact hf a n h
  | query q k ih => exact fun r => ⟨(h r).1, ih r (h r).2⟩
  | sample p k ih => exact fun b => ih b (h b)
theorem map {f : α → β} (h : c.Spends w Φ n) (hf : ∀ a m, Φ a m → Ψ (f a) m) : (f <$> c).Spends w Ψ n :=
  h.bind fun a m x => hf a m x
theorem mono (h : c.Spends w Φ n) (hf : ∀ a m, Φ a m → Φ' a m) : c.Spends w Φ' n := by
  simpa using h.map (f := id) hf
theorem of_map {f : α → β} (h : (f <$> c).Spends w Ψ n) : c.Spends w (fun a => Ψ (f a)) n := by
  induction c generalizing n with
  | pure a => exact h
  | query q k ih => exact fun r => ⟨(h r).1, ih r (h r).2⟩
  | sample p k ih => exact fun b => ih b (h b)
/-- A larger budget leaves more. -/
theorem more (h : c.Spends w Φ n) {n'} (hn : n ≤ n') : c.Spends w (fun a m' => ∃ m ≤ m', Φ a m) n' := by
  induction c generalizing n n' with
  | pure a => exact ⟨n, hn, h⟩
  | query q k ih => exact fun r => ⟨(h r).1.trans hn, ih r (h r).2 (by omega)⟩
  | sample p k ih => exact fun b => ih b (h b) hn
/-- A program that makes no call that can cost. -/
theorem of_cost {v : Q → ℕ} (hv : ∀ q r, v q = 0 → w q r = 0) (h : c.Cost v 0) (n) : c.Spends w (fun _ m => m = n) n := by
  generalize e : 0 = z at h
  induction h with
  | pure => rfl
  | query q k m _ ih => exact fun r => by rw [hv q r (by omega)]; exact ⟨Nat.zero_le _, ih r (by omega)⟩
  | sample p k m _ ih => exact fun b => ih b e
theorem and_all {P : α → Prop} (h : c.Spends w Φ n) (hP : c.Spends (fun _ _ => 0) (fun a _ => P a) 0) :
    c.Spends w (fun a m => Φ a m ∧ P a) n := by
  induction c generalizing n with
  | pure a => exact ⟨h, hP⟩
  | query q k ih => exact fun r => ⟨(h r).1, ih r (h r).2 (hP r).2⟩
  | sample p k ih => exact fun b => ih b (h b) (hP b)
theorem sim {h : ∀ q, σ → Comp Q' R' (R q × σ)}
    (hs : ∀ q s m, (∀ r, w q r ≤ m) → (h q s).Spends w' (fun o m' => m - w q o.1 ≤ m') m)
    (hc : c.Spends w Φ n) {n'} (hn : n ≤ n') (s) : (c.sim h s).Spends w' (fun o m' => ∃ m ≤ m', Φ o.1 m) n' := by
  induction c generalizing n n' s with
  | pure a => exact ⟨n, hn, hc⟩
  | query q k ih =>
    exact (hs q s n' fun r => (hc r).1.trans hn).bind fun o m e => ih _ (hc _).2 (by omega) _
  | sample p k ih => exact fun b => ih b (hc b) hn s
/-- Any program over a handler that keeps an invariant. -/
theorem inv {h : ∀ q, σ → Comp Q' R' (R q × σ)} (J : ℕ → σ → Prop)
    (hs : ∀ q m s, J m s → (h q s).Spends w' (fun o m' => J m' o.2) m) (c : Comp Q R α) {m s} (e : J m s) :
    (c.sim h s).Spends w' (fun o m' => J m' o.2) m := by
  induction c generalizing m s with
  | pure a => exact e
  | query q k ih => exact (hs q m s e).bind fun o m e => ih _ e
  | sample p k ih => exact fun b => ih b e
theorem prune (h : c.Spends w Φ n) : c.prune.Spends w Φ n := by
  induction c generalizing n with
  | pure a => exact h
  | query q k ih => exact fun r => ⟨(h r).1, ih r (h r).2⟩
  | sample p k ih => exact fun b => ih _ (h _)

/-- Rules for programs that may fail. -/
theorem ebind {ε} {p : ExceptT ε (Comp Q R) α} {f : α → ExceptT ε (Comp Q R) β} {Φ : Except ε α → ℕ → Prop}
    {Ψ : Except ε β → ℕ → Prop} (h : p.run.Spends w Φ n) (he : ∀ e m, Φ (.error e) m → Ψ (.error e) m)
    (hf : ∀ a m, Φ (.ok a) m → (f a).run.Spends w Ψ m) : (p >>= f).run.Spends w Ψ n := by
  refine Spends.bind h ?_
  rintro (e | a) m x
  exacts [he e m x, hf a m x]
end Comp.Spends

namespace Pw
variable {K St SK Leak G G' α β : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H}
  (hard : Stretch → Bytes → Bytes → Bytes) {g : Game G RG α} {F : Front G RG G' RG'}

/-- A program without Finalize. -/
theorem spends_quiet {c : Hon K St SK β} (h : c.Cost (Price.of { fin := 1 }) 0) (n) :
    c.Spends missed (fun _ m => m = n) n :=
  .of_cost (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) r e <;> first | rfl | cases e) h n

theorem sim_layer {Q Q' Q'' ω σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (f : ∀ q, ω → Comp Q' R' (R q × ω)) (h : ∀ q, σ → Comp Q'' R'' (R' q × σ)) (h' : ∀ q, τ → Comp Q'' R'' (R q × τ))
    (e : ω → σ → τ) (he : ∀ q w s, h' q (e w s) = (fun o => (o.1.1, e o.1.2 o.2)) <$> (f q w).sim h s)
    (A : Comp Q R α) (w s) : A.sim h' (e w s) = (fun o => (o.1.1, e o.1.2 o.2)) <$> (A.sim f w).sim h s := by
  induction A generalizing w s with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b ..)
  | query q k ih => simp only [sim_query, sim_bind, map_bind, he, bind_map_left, ih]

theorem play_through (S : Scheme Bytes H Leak) (A : Adv M Leak G' RG' α) :
    (g.through F).play S hard A = g.play S hard (F.adv A) := by
  simp only [Game.play, Game.through, Front.adv, sim_map, hon, subst_map, bind_map_left, Functor.map_map]
  congr 1
  refine bind_congr fun ⟨s, l⟩ => ?_
  dsimp only
  refine (congrArg _ (sim_layer _ _ _ (fun w (s : _ × List Leak) => ((w, s.1), s.2)) ?_ A F.init (s, l))).trans
    (Functor.map_map ..)
  rintro (q | q | q) w s
  · simp only [sim_map, sim_ask, Functor.map_map]
  · simp only [sim_subst, sim_ask, sim_sim, subst_sim, subst_map, Functor.map_map]
  · simp only [sim_map, sim_ask, map_pure]

theorem envOf_through (A : Adv M Leak G' RG' α) : envOf hard (g.through F) A = envOf hard g (F.adv A) := by
  have : (g.through F).init (K := ℕ) (St := ℕ) (SK := ℕ) = (F.init, ·) <$> g.init := rfl
  simp only [envOf, this, Front.adv, sim_map, bind_map_left, Functor.map_map]
  refine ((congrArg (· >>= _) (sim_map ..)).trans (bind_map_left ..)).trans (bind_congr fun ⟨s, l⟩ => ?_)
  refine (congrArg _ (sim_layer _ (envStep hard g) (envStep hard (g.through F)) (fun w (s : _ × Cnt Leak) => ((w, s.1), s.2))
    ?_ A F.init (s, l))).trans (Functor.map_map ..)
  rintro (q | q | q) w s
  · simp only [envStep, Game.through, sim_map, sim_ask, Functor.map_map]
  · simp only [envStep, Game.through, sim_subst, sim_ask, sim_sim, sim_map, Functor.map_map]
  · simp only [envStep, sim_map, sim_ask, map_pure]

theorem Front.cost {x : M.E ⊕ Bytes → ℕ} {v : G → ℕ} {v' : G' → ℕ} (h : ∀ q s, (F.step q s).Cost v (v' q))
    {A : Adv M Leak G' RG' α} {n} (hA : A.Cost (Sum.elim x (Sum.elim v' fun _ => 0)) n) :
    (F.adv A).Cost (Sum.elim x (Sum.elim v fun _ => 0)) n := by
  refine (Cost.sim ?_ hA _).map _
  rintro (q | q | q) s
  · exact (Cost.ask _).map _
  · exact Cost.subst (fun q => Cost.ask _) (h q s)
  · exact (Cost.ask _).map _

theorem Front.bounds {w w'} (h : F.Light w w') {A : Adv M Leak G' RG' α} {b} (hA : w'.Bounds A b) :
    w.Bounds (F.adv A) b ∧ w.count b = w'.count b ∧ w.extra b = w'.extra b := by
  obtain ⟨e1, e2, e3, e4, e5, h⟩ := h
  refine ⟨⟨?_, cost (fun q s => (h q s).1) hA.keys, cost (fun q s => (h q s).2.1) hA.thefts,
    cost (fun q s => (h q s).2.2.1) hA.own, cost (fun q s => (h q s).2.2.2) hA.calls, hA.pos⟩,
    by simp [Weights.count, *], by simp [Weights.extra, *]⟩
  exact (cost (v := fun _ => 0) (v' := fun _ => 0) (fun _ _ => Cost.zero _)
    (hA.hash.mono_weight (by rintro (_ | _ | _) <;> exact le_rfl))).mono_weight (by rintro (_ | _ | _) <;> exact le_rfl)

theorem lower_spends (q : Call ℕ ℕ ℕ) (c : Cnt Leak) (m) (h : ∀ r, missed q r ≤ m) :
    (lower hard (M := M) q c).Spends Uc.refused (fun o m' => m - missed q o.1 ≤ m') m := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
  case rand => exact fun _ => Nat.sub_le ..
  case hard => exact Nat.sub_le ..
  case finalize =>
    rintro ⟨l, _ | y⟩
    · exact ⟨h none, le_rfl⟩
    · exact ⟨Nat.zero_le _, Nat.sub_le ..⟩
  all_goals exact fun _ => ⟨Nat.zero_le _, Nat.sub_le ..⟩

theorem Game.Sparing.envOf {n} (C : g.Sparing n) (A : Adv M Leak G RG α) : Uc.Stops (envOf hard g A) n := by
  refine (Spends.sim (lower_spends hard) C.init le_rfl _).bind fun s m e => ?_
  refine (Spends.inv (fun m (s : g.σ ℕ ℕ ℕ × Cnt Leak) => ∃ m' ≤ m, C.J m' s.1) ?_ A e).map fun _ _ _ => trivial
  rintro (q | q | q) m s ⟨m', a, b⟩
  · exact fun _ => ⟨Nat.zero_le _, m', a, C.tick _ _ _ b⟩
  · exact (Spends.sim (lower_spends hard) (C.step q m' _ b) a _).map fun _ _ e => e
  · exact ⟨m', a, b⟩

theorem Game.Sparing.stops {n} (C : (g.through F).Sparing n) (A : Adv M Leak G' RG' α) :
    Uc.Stops (env hard g (F.adv A)) n := (envOf_through hard A ▸ C.envOf hard A).prune

namespace Limit
theorem Once.quiet {p : Party K St SK α} (h : p.run.Cost (Price.of { fin := 1 }) 0) : Once p :=
  fun _ => (spends_quiet h _).mono fun _ _ e => by omega
/-- What follows a success may again refuse one response. -/
theorem Once.bind {p : Party K St SK α} {f : α → Party K St SK β} (h : Once p) (hf : ∀ a, Once (f a)) : Once (p >>= f) :=
  fun m => Spends.ebind (h m) (fun e _ x => by cases e <;> exact x) fun a m' x => by
    obtain ⟨k, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by simp [bad] at x; omega⟩
    exact (hf a k).mono fun o _ y => by simp only [bad, Bool.toNat_false] at x; omega
theorem Once.pure (a : α) : Once (pure a : Party K St SK α) := .quiet (.pure ..)
theorem Once.check (e p) : Once (check e p : Party K St SK Unit) := .quiet (by cases p <;> exact .pure ..)
theorem Once.need (e) (o : Option α) : Once (need e o : Party K St SK α) := .quiet (by cases o <;> exact .pure ..)

theorem once_finalize (ps : List (Pending St)) (b) : Once (finalize ps b : Party K St SK _) := by
  induction ps generalizing b with
  | nil => exact .pure _
  | cons p ps ih =>
    refine Once.bind (.check _ _) fun _ m => ?_
    rintro (_ | y)
    · exact ⟨by simp [missed], by simp [missed, Spends, bad, need, ExceptT.run, ExceptT.bindCont, throw, throwThe,
        MonadExceptOf.throw, ExceptT.mk, Bind.bind, Comp.bind, Pure.pure, ExceptT.bind]⟩
    · exact ⟨Nat.zero_le _, Once.bind (ih _) (fun _ => .pure _) m⟩

theorem once_agree (ps : List (Pending St)) (b) : Once (agree ps b : Party K St SK _) :=
  Once.bind (once_finalize ps b) fun _ => Once.bind (.need _ _) fun _ => Once.bind (.check _ _) fun _ => Once.pure _

variable {r : Rate} {t₀ t₁ now : ℕ} (W : Window (r, r) t₀ t₁) (h₀ : t₀ ≤ now) (h₁ : now ≤ t₁)
include W h₀ h₁
/-- A unit is taken only if the bucket has room, and the entry becomes `max e now + every`. -/
theorem reserve_room {L L' i} (h : reserve r now L i = .ok L') :
    L' = Function.update L i (max (L i) now + r.every) ∧
      room r t₀ t₁ (max (L i) now + r.every) + 1 ≤ room r t₀ t₁ (L i) := by
  have s := W.s₁; have e := W.e₁
  simp only [reserve, charge, Rate.charge, sat, max_self, one_mul] at *
  split at h
  swap; · cases h
  rename_i z
  have h1 : r.burst ≠ 0 := by rintro h1; simp only [h1, zero_mul] at z s; omega
  have h2 : r.every ≤ r.burst * r.every := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h1)
  have b : max (L i) now + r.every ≤ now + r.burst * r.every ∧
      min (max (L i) now + min r.every (2 ^ 64 - 1)) (2 ^ 64 - 1) = max (L i) now + r.every := by
    generalize r.burst * r.every = x at *; omega
  refine ⟨(Except.ok.inj h).symm.trans (congrArg _ b.2), ?_⟩
  have a1 : (L i - t₀) / r.every + 1 ≤ (max (L i) now + r.every - t₀) / r.every := by
    rw [← Nat.add_div_right _ e]; exact Nat.div_le_div_right (by omega)
  have a2 : (max (L i) now + r.every - t₀) / r.every ≤ r.burst + (t₁ - t₀) / r.every := by
    rw [add_comm r.burst, ← Nat.add_mul_div_right _ _ e]; exact Nat.div_le_div_right (by have := b.1; omega)
  simp only [room, allowance, min_self]; omega

/-- After the step the bucket has lost room if the answer was refused, and has gained none. -/
theorem settle_room {L L' i} (h : reserve r now L i = .ok L') (b : Bool) :
    1 ≤ room r t₀ t₁ (L i) ∧ room r t₀ t₁ (settle r L' i b i) + b.toNat ≤ room r t₀ t₁ (L i) ∧
      ∀ j ≠ i, settle r L' i b j = L j := by
  obtain ⟨rfl, x⟩ := reserve_room W h₀ h₁ h
  refine ⟨by omega, ?_, fun j hj => by cases b <;> simp [settle, hj]⟩
  cases b
  · simp only [settle, Bool.false_eq_true, if_false, Function.update_self, Nat.add_sub_cancel, Bool.toNat_false, room]
    have : (L i - t₀) / r.every ≤ (max (L i) now - t₀) / r.every := Nat.div_le_div_right (by omega)
    omega
  · simpa [settle] using x

omit W h₀ h₁ in
theorem rooms_init (k u) : rooms r t₀ t₁ k (fun _ : Fin u => fun _ => 0) = u * k * allowance (r, r) t₀ t₁ := by
  simp [rooms, room, mul_assoc]

omit W h₀ h₁ in
/-- Changing bucket `i` of ledger `j`. -/
theorem rooms_update {k u} {L : Fin u → Ledger} {j i} (hi : i < k) {L' : Ledger} {d}
    (h : room r t₀ t₁ (L' i) + d ≤ room r t₀ t₁ (L j i)) (h' : ∀ x ≠ i, L' x = L j x) :
    rooms r t₀ t₁ k (Function.update L j L') + d ≤ rooms r t₀ t₁ k L ∧ room r t₀ t₁ (L j i) ≤ rooms r t₀ t₁ k L := by
  have m := Finset.mem_range.2 hi
  simp only [rooms]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ m, ← Finset.add_sum_erase _ _ m, Function.update_self,
    Finset.sum_congr rfl fun x hx => by rw [h' x (Finset.ne_of_mem_erase hx)],
    Finset.sum_congr (s₁ := Finset.univ.erase j) rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]]
  omega
end Limit
end Pw
end Sylvanite
