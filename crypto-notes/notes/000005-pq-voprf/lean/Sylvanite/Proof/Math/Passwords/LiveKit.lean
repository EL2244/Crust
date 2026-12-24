import Sylvanite.Spec.Passwords.Live
import Sylvanite.Proof.Math.Passwords.LimitCap
/-! The bucket against its tally, and from `heeded` to `live`. -/
open ENNReal
namespace Sylvanite
open Final Sylvanite.Comp

/-- The same calls and coins, with related results. -/
inductive Comp.Pair {Q α β} {R : Q → Type} (Φ : α → β → Prop) : Comp Q R α → Comp Q R β → Prop
  | pure {a b} : Φ a b → Pair Φ (.pure a) (.pure b)
  | query (q) {k : R q → _} {k' : R q → _} : (∀ r, Pair Φ (k r) (k' r)) → Pair Φ (.query q k) (.query q k')
  | sample {γ : Type} (p : PMF γ) {k : γ → _} {k' : γ → _} : (∀ r, Pair Φ (k r) (k' r)) → Pair Φ (.sample p k) (.sample p k')

namespace Comp.Pair
variable {Q Q' α β γ δ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {Φ : α → β → Prop} {Ψ : γ → δ → Prop} {c : Comp Q R α} {d : Comp Q R β}
theorem bind {f g} (h : Pair Φ c d) (hf : ∀ a b, Φ a b → Pair Ψ (f a) (g b)) : Pair Ψ (c >>= f) (d >>= g) := by
  induction h with
  | pure h => exact hf _ _ h
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih
theorem map {f : α → γ} {g : β → δ} (h : Pair Φ c d) (hf : ∀ a b, Φ a b → Ψ (f a) (g b)) : Pair Ψ (f <$> c) (g <$> d) :=
  h.bind fun _ _ x => .pure (hf _ _ x)
theorem of_spends {P : α → Prop} (h : c.Spends (fun _ _ => 0) (fun a _ => P a) 0) : Pair (fun a b => a = b ∧ P a) c c := by
  induction c with
  | pure a => exact .pure ⟨rfl, h⟩
  | query q k ih => exact .query q fun r => ih r (h r).2
  | sample p k ih => exact .sample p fun b => ih b (h b)
theorem refl (c : Comp Q R α) : Pair Eq c c := by
  induction c with
  | pure a => exact .pure rfl
  | query q k ih => exact .query q ih
  | sample p k ih => exact .sample p ih
theorem sim (h : Pair Φ c d) (k : ∀ q, σ → Comp Q' R' (R q × σ)) (s) :
    Pair (fun a b => Φ a.1 b.1 ∧ a.2 = b.2) (c.sim k s) (d.sim k s) := by
  induction h generalizing s with
  | pure h => exact .pure ⟨h, rfl⟩
  | query q _ ih => exact (refl (k q s)).bind (by rintro o _ rfl; exact ih _ _)
  | sample p _ ih => exact .sample p fun b => ih b s
theorem subst (h : Pair Φ c d) (k : ∀ q, Comp Q' R' (R q)) : Pair Φ (c.subst k) (d.subst k) := by
  induction h with
  | pure h => exact .pure h
  | query q _ ih => exact (refl (k q)).bind (by rintro o _ rfl; exact ih _)
  | sample p _ ih => exact .sample p ih
theorem both {k : ∀ q, σ → Comp Q' R' (R q × σ)} {k' : ∀ q, τ → Comp Q' R' (R q × τ)} (I : σ → τ → Prop)
    (h : ∀ q s t, I s t → Pair (fun a b => a.1 = b.1 ∧ I a.2 b.2) (k q s) (k' q t)) (c : Comp Q R α) {s t} (e : I s t) :
    Pair (fun a b => a.1 = b.1 ∧ I a.2 b.2) (c.sim k s) (c.sim k' t) := by
  induction c generalizing s t with
  | pure a => exact .pure ⟨rfl, e⟩
  | query q f ih => exact (h q s t e).bind (by rintro ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, x⟩; exact ih a x)
  | sample p f ih => exact .sample p fun b => ih b e
theorem run_le {c d : Comp Q R Bool} (h : Pair (fun a b => a = true → b = true) c d) (k : ∀ q, σ → PMF (R q × σ)) (s) :
    Pr (c.run k s) (·.1 = true) ≤ Pr (d.run k s) (·.1 = true) := by
  induction h generalizing s with
  | pure h => simp only [run_pure, Privacy.Pr_pure]; split_ifs with a b <;> simp_all
  | query q _ ih => simp only [run_query, pr_bind_ex]; exact ex_mono _ fun o _ => ih _ _
  | sample p _ ih => simp only [run_sample, pr_bind_ex]; exact ex_mono _ fun o _ => ih _ _
end Comp.Pair

namespace Pw
variable {G G' α Leak ω : Type} {RG : G → Type} {RG' : G' → Type} {M : Model Bytes H}

/-- The games make the same calls, and the second says yes if the first does. -/
structure Game.Under (g g' : Game G RG α) (K St SK : Type) where
  I : g.σ K St SK → g'.σ K St SK → Prop
  init : Pair I g.init g'.init
  step : ∀ q s t, I s t → Pair (fun a b => a.1 = b.1 ∧ I a.2 b.2) (g.step q s) (g'.step q t)
  tick : ∀ n s t, I s t → I (g.tick n s) (g'.tick n t)
  judge : ∀ a s t, I s t → g.judge a s → g'.judge a t

theorem Game.Under.play {g g' : Game G RG α} (S : Scheme Bytes H Leak) (hard) (h : g.Under g' S.CK S.St S.SK)
    (A : Adv M Leak G RG α) : g.play S hard A true ≤ g'.play S hard A true := by
  simp only [Game.play, Model.run, ← pr_true_eq, pr_bind_ex, Privacy.Pr_map]
  refine ex_mono _ fun t _ => Pair.run_le ?_ _ t
  refine ((h.init.sim _ _).subst _).bind ?_
  rintro ⟨s, l⟩ ⟨t, _⟩ ⟨x, rfl⟩
  refine (Pair.both (fun a b => h.I a.1 b.1 ∧ a.2 = b.2) ?_ A ⟨x, rfl⟩).map fun a b e => e.1 ▸ h.judge _ _ _ e.2.1
  rintro (q | q | q) ⟨s, l⟩ ⟨t, _⟩ ⟨x, rfl⟩
  · exact (Pair.refl _).map (by rintro _ _ rfl; exact ⟨rfl, h.tick _ _ _ x, rfl⟩)
  · exact (((h.step q s t x).sim _ _).map fun _ _ e => ⟨e.1.1, e.1.2, e.2⟩).subst _
  · exact .pure ⟨rfl, x, rfl⟩

section
variable {g : Game G RG Unit} {w₀ : ω} {note alarm}
def Covered.watch {w U} (C : Covered g w U) : Covered (g.watch w₀ note alarm) w U :=
  { C with costed := fun a => have c := C.costed a
      { I := fun m s => c.I m s.1
        init := c.init.map (fun _ e => e) le_rfl
        step := fun q m s h => (c.step q m s.1 h).map (fun _ e => e) le_rfl
        tick := fun n m s h => c.tick n m s.1 h } }

theorem sim_watch {K St SK β} (c : Comp G RG β) (s : g.σ K St SK) (x : ω) :
    Prod.map id Prod.fst <$> c.sim (g.watch w₀ note alarm).step (s, x) = c.sim g.step s := by
  induction c generalizing s x with
  | pure a => rfl
  | query q k ih => simp only [sim_query, map_bind, Game.watch, bind_map_left]; exact bind_congr fun o => ih ..
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b ..)

def Game.Sparing.watch {F : Front G RG G' RG'} {n} (C : (g.through F).Sparing n) :
    ((g.watch w₀ note alarm).through F).Sparing n where
  J m s := C.J m (s.1, s.2.1)
  init := by
    have := C.init
    simp only [Game.through, Game.watch, Functor.map_map] at this ⊢
    exact this.of_map.map fun _ _ e => e
  step q m s h := by
    have := C.step q m _ h
    simp only [Game.through] at this ⊢
    rw [← sim_watch (w₀ := w₀) (note := note) (alarm := alarm) _ _ s.2.2, Functor.map_map] at this
    exact this.of_map.map fun _ _ e => e
  tick k m s h := C.tick k m _ h
end

namespace Limit
variable {r : Rate} {t₀ t₁ now : ℕ} {L L' : Ledger} {b : Tally} {i : ℕ} {l : List ℕ}

/-- The entry of bucket `i` is explained by the clock or by the units in the tally. -/
def Told (r : Rate) (e : ℕ) (b : Tally) (i : ℕ) : Prop :=
  e ≤ b.clock ∨ ∃ t ≤ b.clock, e ≤ t + r.every * b.lost.countP fun x => x.1 = i ∧ t ≤ x.2
def Sound (r : Rate) (L : Ledger) (b : Tally) : Prop := ∀ i, Told r (L i) b i

theorem Sound.init : Sound r (fun _ => 0) {} := fun _ => .inl le_rfl

theorem Told.after {e} (h : Told r e b i) (now l) : Told r e (b.after now l) i :=
  h.imp (·.trans (le_max_left ..)) fun ⟨t, a, c⟩ => ⟨t, a.trans (le_max_left ..), c.trans (by
    simp only [Tally.after, List.countP_append]; gcongr; exact Nat.le_add_left ..)⟩
theorem Told.max {e x} (h : Told r e b i) (hx : x ≤ b.clock) : Told r (max e x) b i := by
  rcases le_total e x with c | c
  · rw [max_eq_right c]; exact .inl hx
  · rwa [max_eq_left c]
/-- A unit lost at a time `x` up to the new clock. -/
theorem Told.lose {e x} (h : Told r e b i) (hx : x ≤ Max.max b.clock now) (hi : i ∈ l) :
    Told r (Max.max e x + r.every) (b.after now l) i := by
  have one : ∀ t ≤ Max.max b.clock now, 1 + b.lost.countP (fun y => y.1 = i ∧ t ≤ y.2) ≤
      (b.after now l).lost.countP fun y => y.1 = i ∧ t ≤ y.2 := fun t ht => by
    simp only [Tally.after, List.countP_append]
    exact Nat.add_le_add_right (List.countP_pos_iff.2 ⟨_, List.mem_map_of_mem hi, by simp only [decide_eq_true_eq]; exact ⟨trivial, ht⟩⟩) _
  by_cases c : e ≤ Max.max b.clock now
  · have := one _ le_rfl
    exact .inr ⟨_, le_rfl, Nat.add_le_add (max_le c hx) (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by omega) this))⟩
  · obtain ⟨t, a, d⟩ := h.resolve_left fun d => c (d.trans (le_max_left ..))
    have := Nat.mul_le_mul_left r.every (one t (a.trans (le_max_left ..)))
    exact .inr ⟨t, a.trans (le_max_left ..), by rw [max_eq_left (by omega)]; rw [mul_add] at this; omega⟩

theorem Sound.after (h : Sound r L b) (now l) : Sound r L (b.after now l) := fun i => (h i).after now l

variable (W : Window (r, r) t₀ t₁) (h₁ : now ≤ t₁)
include W h₁

/-- When a unit is there. -/
theorem reserve_ok_iff : (∃ L', reserve r now L i = .ok L') ↔ Max.max (L i) now + r.every ≤ now + r.burst * r.every := by
  have s := W.s₁; have e := W.e₁
  have h2 : r.burst = 0 ∨ r.every ≤ r.burst * r.every := (Nat.eq_zero_or_pos _).imp id (Nat.le_mul_of_pos_left _)
  simp only [reserve, charge, Rate.charge, sat, max_self, one_mul] at *
  split <;> rename_i z
  · refine iff_of_true ⟨_, rfl⟩ ?_
    rcases h2 with h2 | h2
    · simp only [h2, zero_mul] at *; omega
    · generalize r.burst * r.every = x at *; omega
  · refine iff_of_false (by rintro ⟨_, ⟨⟩⟩) ?_
    generalize r.burst * r.every = x at *; omega

theorem reserve_eq (h : reserve r now L i = .ok L') : L' = Function.update L i (Max.max (L i) now + r.every) :=
  (reserve_room (t₀ := 0) ⟨Nat.zero_le _, W.e₁, W.e₂, W.s₁, W.s₂⟩ (Nat.zero_le _) h₁ h).1

/-- A refusal has an excuse. -/
theorem Told.excuses (h : Told r (L i) b i) {e} (hr : reserve r now L i = .error e) : b.Excuses r now i := by
  have n : ¬ Max.max (L i) now + r.every ≤ now + r.burst * r.every := fun x => by
    obtain ⟨_, y⟩ := (reserve_ok_iff W h₁).2 x; rw [y] at hr; cases hr
  simp only [Tally.Excuses, mul_add, mul_one]
  by_cases d : L i ≤ now
  · exact ⟨now, le_max_right .., by omega⟩
  obtain c | ⟨t, a, f⟩ := h
  · exact ⟨b.clock, le_max_left .., by omega⟩
  · exact ⟨t, a.trans (le_max_left ..), by omega⟩

/-- After a step that ran, if the tally notes its loss. -/
theorem Sound.settle (h : Sound r L b) (hr : reserve r now L i = .ok L') {x : Bool} (hx : x → i ∈ l) :
    Sound r (settle r L' i x) (b.after now l) := fun j => by
  rw [reserve_eq W h₁ hr]
  by_cases e : j = i
  · subst e
    cases x
    · simpa [Limit.settle] using ((h j).after now l).max (le_max_right ..)
    · simpa [Limit.settle] using (h j).lose (le_max_right ..) (hx rfl)
  · cases x <;> simpa [Limit.settle, e] using (h j).after now l
end Limit

namespace Eye
open Limit
variable {g : Game G RG Unit} (e : Eye g) (r : Rate) {u t₀ t₁ : ℕ} (F : Front G RG (Timed G u t₀ t₁) fun q => RG q.1)

/-- `J` ties the layer's state, the game's with the flag of `heeded`, and the record of `live`. -/
structure Keeps (K St SK : Type) where
  J : F.ω → g.σ K St SK × Bool → (Fin u → Tally) × Bool → Prop
  init : (g.init (K := K) (St := St) (SK := SK)).Spends (fun _ _ => 0) (fun s _ => J F.init (s, false) (fun _ => {}, false)) 0
  step : ∀ q w s T, J w s T → ((F.step q w).sim e.heeded.step s).Spends (fun _ _ => 0)
    (fun o _ => J o.1.2 o.2 (e.note r q o.1.1 s.1 o.2.1 T)) 0
  tick : ∀ n w s T, J w s T → J w (g.tick n s.1, s.2) T
  judge : ∀ w s T, J w s T → T.2 → g.judge () s.1 ∨ s.2

variable {e r F}
def Keeps.under {K St SK} (k : e.Keeps r F K St SK) : (e.live r F).Under (e.heeded.through F) K St SK where
  I s t := s.1 = (t.1, t.2.1) ∧ k.J t.1 t.2 s.2
  init := by
    simp only [live, heeded, Game.through, Game.watch, Functor.map_map]
    exact (Pair.of_spends k.init).map (by rintro _ _ ⟨rfl, x⟩; exact ⟨rfl, x⟩)
  step := by
    rintro q ⟨_, T⟩ ⟨w, s, x⟩ ⟨rfl, h⟩
    have := Pair.of_spends (k.step q w _ T h)
    simp only [live, Game.through, Game.watch, Functor.map_map]
    erw [← sim_watch (g := g) (F.step q w) s x, Functor.map_map]
    exact this.map (by rintro _ _ ⟨rfl, x⟩; exact ⟨rfl, rfl, x⟩)
  tick := by rintro n ⟨_, T⟩ ⟨w, s, x⟩ ⟨rfl, h⟩; exact ⟨rfl, k.tick n _ _ _ h⟩
  judge := by
    rintro a ⟨_, T⟩ ⟨w, s, x⟩ ⟨rfl, h⟩ y
    simp only [live, heeded, Game.through, Game.watch, Bool.or_eq_true, id] at y ⊢
    exact y.elim .inl (k.judge _ _ _ h)

theorem live_le_heeded (S : Scheme Bytes H Leak) (hard) (k : e.Keeps r F S.CK S.St S.SK) (A : Adv M Leak _ _ Unit) :
    (e.live r F).play S hard A true ≤ e.heeded.play S hard (F.adv A) true :=
  (k.under.play S hard A).trans_eq (by rw [play_through])

theorem live_of {S : Scheme Bytes H Leak} {hard} {o' o : Oprf M Leak} {R w δ} (k : e.Keeps r F S.CK S.St S.SK)
    (c : o'.Caps hard o R) (l : F.Light w (w.timed u t₀ t₁)) (s : (g.through F).Sparing R)
    (h : e.Heeded (fun g => g.play S hard) o' w δ) : e.Live r (fun g => g.play S hard) o w δ F := fun A b T z =>
  (live_le_heeded S hard k A).trans ((h _ b T (c.covers l z)).trans_eq (by rw [c.at' (g := e.heeded) s.watch]))
end Eye
end Pw
end Sylvanite
