import Sylvanite.Spec.Passwords.LiveWorks
import Sylvanite.Proof.Math.Passwords.Quota
import Sylvanite.Proof.Math.Passwords.Enc
import Sylvanite.Proof.Math.Oracle.Basic
/-!
Programs that make the same calls (`Mim`, `Twin`, `Post`), lemmas on buckets, and lemmas for steps with carried state
(`Start.fits`, `Start.room`).
-/
namespace Sylvanite.Pw.Lock
open Final Login Limit
variable {K St SK α β γ δ : Type}

/-- The same calls and coins, with related results. -/
inductive Mim {Q : Type} {A : Q → Type} (R : α → β → Prop) : Comp Q A α → Comp Q A β → Prop
  | pure {a b} : R a b → Mim R (.pure a) (.pure b)
  | query (q) {k : A q → Comp Q A α} {k' : A q → Comp Q A β} : (∀ r, Mim R (k r) (k' r)) → Mim R (.query q k) (.query q k')
  | sample {τ : Type} (p : PMF τ) {k : τ → Comp Q A α} {k' : τ → Comp Q A β} : (∀ r, Mim R (k r) (k' r)) → Mim R (.sample p k) (.sample p k')

namespace Mim
variable {Q : Type} {A : Q → Type} {R : α → β → Prop} {T : γ → δ → Prop} {c : Comp Q A α} {c' : Comp Q A β}
theorem bind {f : α → Comp Q A γ} {g} (h : Mim R c c') (k : ∀ a b, R a b → Mim T (f a) (g b)) :
    Mim T (c >>= f) (c' >>= g) := by
  induction h with
  | pure h => exact k _ _ h
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih
theorem refl (c : Comp Q A α) : Mim Eq c c := by
  induction c with
  | pure => exact .pure rfl
  | query q _ ih => exact .query q ih
  | sample p _ ih => exact .sample p ih
end Mim

def Rel (R : α → β → Prop) : Except Err α → Except Err β → Prop
  | .ok a, .ok b => R a b
  | .error e, .error e' => e = e'
  | _, _ => False

/-- `Mim` for parties: the same error, or related values. -/
structure Twin (R : α → β → Prop) (c : Party K St SK α) (c' : Party K St SK β) : Prop where
  out : Mim (Rel R) c.run c'.run
/-- What holds of every value of `c`. -/
abbrev Post (P : α → Prop) (c : Party K St SK α) := Twin (fun a b => a = b ∧ P a) c c

namespace Twin
variable {R R' : α → β → Prop} {T : γ → δ → Prop} {c : Party K St SK α} {c' : Party K St SK β} {P : α → Prop}
theorem pure {a b} (h : R a b) : Twin R (Pure.pure a : Party K St SK α) (Pure.pure b) := ⟨.pure h⟩
theorem throw (e) : Twin R (throw e : Party K St SK α) (MonadExcept.throw e) := ⟨.pure rfl⟩
theorem bind {f : α → Party K St SK γ} {g} (h : Twin R c c') (k : ∀ a b, R a b → Twin T (f a) (g b)) :
    Twin T (c >>= f) (c' >>= g) := ⟨h.out.bind fun a b x => by
  rcases a with _ | a <;> rcases b with _ | b
  exacts [.pure x, x.elim, x.elim, (k a b x).out]⟩
theorem mono (h : Twin R c c') (k : ∀ a b, R a b → R' a b) : Twin R' c c' := by
  simpa using h.bind fun a b x => pure (k a b x)
theorem any (c : Party K St SK α) : Post (fun _ => True) c := ⟨by
  simpa using (Mim.refl c.run).bind (T := Rel fun a b => a = b ∧ True) (f := Pure.pure) (g := Pure.pure) (by
    rintro (_ | _) _ rfl <;> exact .pure (by simp [Rel]))⟩
/-- One step that both take. -/
theorem step {f : α → Party K St SK γ} {g} (h : Post P c) (k : ∀ a, P a → Twin T (f a) (g a)) :
    Twin T (c >>= f) (c >>= g) := h.bind (by rintro a _ ⟨rfl, x⟩; exact k a x)
theorem skip {f : α → Party K St SK γ} {g} (k : ∀ a, Twin T (f a) (g a)) : Twin T (c >>= f) (c >>= g) :=
  (any c).step fun a _ => k a
theorem map {f : α → γ} {g : β → δ} (h : Twin R c c') (k : ∀ a b, R a b → T (f a) (g b)) : Twin T (f <$> c) (g <$> c') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun a b x => pure (k a b x)
theorem need (e) (o : Option α) : Post (o = some ·) (need e o : Party K St SK α) := by
  cases o; exacts [throw e, pure ⟨rfl, rfl⟩]
theorem check (e) (p : Bool) : Post (fun _ => p = true) (check e p : Party K St SK Unit) := by
  cases p; exacts [throw e, pure ⟨rfl, rfl⟩]
theorem lift (x : Except Err α) : Post (x = .ok ·) (lift x : Party K St SK α) := by
  cases x; exacts [⟨.pure rfl⟩, ⟨.pure ⟨rfl, rfl⟩⟩]
theorem mapM {ι} {f : ι → Party K St SK α} (l : List ι) (h : ∀ i, Post P (f i)) :
    Post (fun o => o.length = l.length ∧ ∀ x ∈ o, P x) (l.mapM f) := by
  induction l with
  | nil => exact pure ⟨rfl, by simp⟩
  | cons i l ih =>
    rw [List.mapM_cons]
    exact (h i).step fun a x => ih.step fun o y => pure ⟨rfl, by simp [y.1], by simpa using ⟨x, y.2⟩⟩
end Twin

theorem answers_post (seen tg) (ws : List (SK × Bytes × Bytes × ℕ)) :
    Post (·.2.length ≤ ws.length) (answers seen tg ws : Party K St SK _) := by
  induction ws with
  | nil => exact .pure ⟨rfl, le_rfl⟩
  | cons w ws ih =>
    obtain ⟨sk, req, id, len⟩ := w
    unfold answers
    split
    · exact ih.map (by rintro _ _ ⟨rfl, x⟩; exact ⟨rfl, x.trans (Nat.le_succ _)⟩)
    refine .skip ?_
    rintro (_ | r)
    · exact .pure ⟨rfl, Nat.zero_le _⟩
    dsimp only
    split
    · exact .pure ⟨rfl, by simp⟩
    · exact ih.map (by rintro _ _ ⟨rfl, x⟩; exact ⟨rfl, Nat.succ_le_succ x⟩)

theorem evaluate_twin {shape keys seen tg asks} {bud : ℕ → Bool → β → Party K St SK β} {bud' : ℕ → Bool → γ → Party K St SK γ}
    {b b'} {P : β → Prop} (h : ∀ n c, n ≤ asks.length → Twin (fun x _ => P x) (bud n c b) (bud' n c b')) (h₀ : P b) :
    Twin (fun o o' => o.1 = o'.1 ∧ P o.2.2) (evaluate shape keys seen tg asks bud b) (evaluate shape keys seen tg asks bud' b') := by
  unfold evaluate
  refine (Twin.mapM (P := fun _ => True) _ fun _ => .any _).step fun w hw => ?_
  have tail : Twin (fun o o' => o.1 = o'.1 ∧ P o.2.2)
      (do let (out, fresh) ← answers seen tg w
          let b ← if fresh = [] then pure b else bud fresh.length true b
          pure (out, fresh, b))
      (do let (out, fresh) ← answers seen tg w
          let b ← if fresh = [] then pure b' else bud' fresh.length true b'
          pure (out, fresh, b)) := by
    refine (answers_post seen tg w).step fun o ho => ?_
    dsimp only
    split_ifs
    · exact .pure ⟨rfl, h₀⟩
    · exact (h _ _ (hw.1 ▸ ho)).bind fun _ _ x => .pure ⟨rfl, x⟩
  dsimp only
  split_ifs
  · refine Twin.bind (R := fun _ _ => True) ?_ fun _ _ _ => tail
    simp only [discard, Functor.mapConst, Function.comp_def]
    exact (h _ _ (hw.1 ▸ List.countP_le_length)).map fun _ _ _ => trivial
  · exact tail

/-! ### Buckets -/

/-- `n` units are there, in terms of the entries. -/
def Holds (ρ : Rate) (e n now : ℕ) : Prop := max e now + n * ρ.every ≤ now + ρ.burst * ρ.every

theorem Holds.later {ρ e n now m now'} (h : Holds ρ e n now) (hm : m ≤ n) (ht : now ≤ now') : Holds ρ e m now' := by
  have := Nat.mul_le_mul_right ρ.every hm
  unfold Holds at *; omega

theorem charge_iff {r : Rate × Rate} {old n now t₀ t₁} (W : Window r t₀ t₁) (h : now ≤ t₁) {x} :
    charge r old n now = .ok x ↔ Holds r.1 old.1 n now ∧ Holds r.2 old.2 n now ∧
      x = (max old.1 now + n * r.1.every, max old.2 now + n * r.2.every) := by
  have s₁ := W.s₁; have s₂ := W.s₂
  constructor
  · intro e
    obtain ⟨rfl, a, b⟩ := charge_eq_ok e
    obtain ⟨c, d⟩ := Rate.charge_exact (by omega) a
    obtain ⟨c', d'⟩ := Rate.charge_exact (by omega) b
    exact ⟨d, d', by rw [c, c']⟩
  · rintro ⟨a, b, rfl⟩
    have k : ∀ {ρ : Rate} {e}, t₁ + ρ.burst * ρ.every < 2 ^ 64 - 1 → Holds ρ e n now →
        ρ.charge e n now = (max e now + n * ρ.every, 0) := fun s f => by
      simp only [Holds, Rate.charge, sat, Prod.mk.injEq] at *; omega
    simp only [charge, k s₁ a, k s₂ b]; rfl

theorem spare_iff {r q n now t₀ t₁} (W : Window r t₀ t₁) (h : now ≤ t₁) :
    Spare r q n now ↔ ∀ k, Holds r.1 (q k).1 n now ∧ Holds r.2 (q k).2 n now :=
  forall_congr' fun _ => by simp [charge_iff W h]

theorem _root_.Sylvanite.Pw.Spare.later {r q n now m now' t₀ t₁} (W : Window r t₀ t₁) (h : Spare r q n now) (hm : m ≤ n) (ht : now ≤ now')
    (h' : now' ≤ t₁) : Spare r q m now' :=
  (spare_iff W h').2 fun k => ((spare_iff W (ht.trans h')).1 h k).imp (·.later hm ht) (·.later hm ht)

theorem spend_twin {r q q' nm now t₀ t₁ n m u c} (W : Window r t₀ t₁) (h : now ≤ t₁) (s : Spare r q (m + u) now)
    (s' : Spare r q' m now) (hn : n ≤ m) :
    Twin (fun x _ => Spare r x u now) (spend r nm now false n c q : Party K St SK _) (spend r nm now false n c q') := by
  refine .skip fun id => ?_
  obtain ⟨x, e⟩ := s.later W (m := n) (by omega) le_rfl h id
  obtain ⟨y, e'⟩ := s'.later W hn le_rfl h id
  rw [e, e']
  refine .pure (R := fun x _ => Spare r x u now) ?_
  cases c
  · exact s.later W (by omega) le_rfl h
  refine (spare_iff W h).2 fun k => ?_
  have := (spare_iff W h).1 s k
  by_cases g : k = id
  · subst g
    obtain ⟨-, -, rfl⟩ := (charge_iff W h).1 e
    have a := Nat.mul_le_mul_right r.1.every hn
    have b := Nat.mul_le_mul_right r.2.every hn
    simp only [Holds, if_true, Function.update_self, add_mul] at *
    omega
  · simpa [g] using this.imp (·.later (m := u) (by omega) le_rfl) (·.later (m := u) (by omega) le_rfl)

theorem reserve_iff {r : Rate} {now t₀ t₁} (W : Window (r, r) t₀ t₁) (h : now ≤ t₁) {L L' i} :
    reserve r now L i = .ok L' ↔ Holds r (L i) 1 now ∧ L' = Function.update L i (max (L i) now + r.every) := by
  unfold reserve
  rcases e : charge (r, r) (L i, L i) 1 now with _ | x
  · refine ⟨nofun, fun g => ?_⟩
    cases e.symm.trans ((charge_iff W h).2 ⟨g.1, g.1, rfl⟩)
  · obtain ⟨a, -, rfl⟩ := (charge_iff W h).1 e
    simp [a, Functor.map, Except.map, eq_comm]

/-! ### Carried steps -/

theorem _root_.Sylvanite.Pw.Start.fits {r rates t n L q u} (h : Start r rates t n L q u) (i) : Holds r (L 0) 1 (t i).2 :=
  have ⟨_, e⟩ := h.unit
  ((reserve_iff h.client h.client.le).1 e).1.later le_rfl (h.mono (Nat.zero_le i)).2
theorem _root_.Sylvanite.Pw.Start.room {r rates t n L q u} (h : Start r rates t n L q u) (hu : 2 ≤ u) (i) :
    Tables.Room ⟨fun _ => none, (t (min i n)).1, false, q⟩ rates := ⟨fun _ => rfl, rfl, fun k _ m =>
  h.spare.later h.server (m.trans hu) (h.mono (Nat.zero_le _)).1 (h.mono (min_le_right ..)).1 k⟩

end Sylvanite.Pw.Lock
