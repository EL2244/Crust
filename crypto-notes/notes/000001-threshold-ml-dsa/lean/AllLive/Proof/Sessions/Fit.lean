import AllLive.Proof.Sessions.Couple
import AllLive.Proof.Sessions.Calls
/-! # Two ways to answer that fit at each part fit at each request -/
noncomputable section
namespace AllLive.Proof.Couple
open Classical Function Common Common.Hop
variable {Q Q' σ σ' α β : Type} {R : Q → Type} {R' : Q' → Type} {G : Setting}

/-- A state that waits for its Reveal, on each side, or for its Flag if `opened` holds. -/
structure Wait (G : Setting) where (i : G.Party) (gid : Dig) (a a' : Tok G.r) (opened : Bool)
/-- A tie of the hosts' states, given the written cells, the number of Commits and the states that wait. -/
abbrev Tie (G : Setting) (σ σ' : Type) := Outer.Written G → ℕ → Set (Wait G) → σ → σ' → Prop
/-- The records agree in all that steps read. -/
structure Level (K K' : Kept G) : Prop where (written : K'.written = K.written) (log : K'.log = K.log) (sent : K'.sent = K.sent)
theorem Level.note {K K' : Kept G} (k : Level K K') (z d) : Level (K.note z d) (K'.note z d) := ⟨k.1, congrArg ((z, d) :: ·) k.2, k.3⟩
structure Fits (h : Side R σ) (h' : Host R' σ') (m : Sim G R) (m' : Sim G R') (b : Fixed G) (I : Tie G σ σ') : Prop where
  mono : ∀ c n n' S S' t t', I c n S t t' → n ≤ n' → S' ⊆ S → I c n' S' t t'
  read : ∀ x c n S t t', I c n S t t' → Le h h' (m.h b c x) t (m'.h b c x) t' fun v u v' u' => v' = v ∧ I c n S u u'
  f : ∀ y c n S t t', I c n S t t' → Le h h' (m.f y) t (m'.f y) t' fun v u v' u' => v' = v ∧ I c n S u u'
  mask : ∀ i s lb k v K K' n S t t', Level K K' → I K.written n S t t' →
    Le h h' (m.mask b i s lb k v K) t (m'.mask b i s lb k v K') t'
      fun r u r' u' => r'.1 = r.1 ∧ Level r.2 r'.2 ∧ r.2.written = K.written ∧ I K.written n S u u'
  close : ∀ gid i c n S t t', I c n S t t' → (∀ w ∈ S, w.a.n < n) → n < G.qc →
    Le h h' (m.close b gid i n) t (m'.close b gid i n) t' fun o u o' u' => (o = none ∧ o' = none ∧ I c (n + 1) S u u') ∨
      ∃ a a', o = some a ∧ o' = some a' ∧ a.n = n ∧ a'.cm = a.cm ∧ a'.sw = a.sw ∧ I c (n + 1) (insert ⟨i, gid, a, a', false⟩ S) u u'
  shown : ∀ w c n S t t', I c n S t t' → (∀ w ∈ S, w.a.n < n) → w ∈ S → w.opened = false →
    Le h h' (m.shown w.a) t (m'.shown w.a') t' fun a u a' u' => a' = { a with fresh := a'.fresh } ∧ a.n = w.a.n ∧
      I (update c (w.gid, w.i, a.sd) (some (a.cm, a.sw - cellsOf b.k.a.2 a.y))) n
        (insert ⟨w.i, w.gid, a, a', true⟩ {v ∈ S | v.a.n ≠ w.a.n}) u u'
  test : ∀ w lb c n S t t', I c n S t t' → (∀ w ∈ S, w.a.n < n) → w ∈ S → w.opened = true →
    Le h h' (m.test b w.gid w.i w.a lb) t (m'.test b w.gid w.i w.a' lb) t' fun v u v' u' => v' = v ∧ I c n {v ∈ S | v.a.n ≠ w.a.n} u u'
variable {h : Side R σ} {h' : Host R' σ'} {m : Sim G R} {m' : Sim G R'} {b : Fixed G} {I : Tie G σ σ'} {n : ℕ} {S : Set (Wait G)}

/-- Both sides give the same value and records, write no cell, and keep the tie. -/
def Calm (h : Side R σ) (h' : Host R' σ') (I : Tie G σ σ') (n : ℕ) (S : Set (Wait G)) (p : KS G R α) (p' : KS G R' α) : Prop :=
  ∀ K K' t t', Level K K' → I K.written n S t t' → Le h h' (p K) t (p' K') t'
    fun r u r' u' => r'.1 = r.1 ∧ Level r.2 r'.2 ∧ r.2.written = K.written ∧ I K.written n S u u'
namespace Calm
theorem pure (a : α) : Calm (G := G) h h' I n S (Pure.pure a) (Pure.pure a) := fun _ _ _ _ k i => Le.pure ⟨rfl, k, rfl, i⟩
theorem bind {p : KS G R α} {p' : KS G R' α} {f : α → KS G R β} {f' : α → KS G R' β}
    (l : Calm h h' I n S p p') (k : ∀ a, Calm h h' I n S (f a) (f' a)) : Calm h h' I n S (p >>= f) (p' >>= f') :=
  fun K K' t t' v i => Le.bind (l K K' t t' v i) fun r u r' u' ⟨e, v', c, j⟩ => by
    obtain ⟨a, K₁⟩ := r; obtain ⟨a', K₂⟩ := r'; cases e
    exact (k a K₁ K₂ u u' v' (c ▸ j)).mono fun _ _ _ _ ⟨e, v'', c', j'⟩ => ⟨e, v'', c'.trans c, c ▸ j'⟩
theorem map {p : KS G R α} {p' : KS G R' α} (f : α → β) (l : Calm h h' I n S p p') : Calm h h' I n S (f <$> p) (f <$> p') :=
  fun K K' t t' v i => Le.bind (l K K' t t' v i) fun _ _ _ _ ⟨e, c⟩ => Le.pure ⟨congrArg f e, c⟩
theorem ite {x : Prop} {_ : Decidable x} {p q : KS G R α} {p' q' : KS G R' α} (l : Calm h h' I n S p p')
    (l' : Calm h h' I n S q q') : Calm h h' I n S (if x then p else q) (if x then p' else q') := by
  split <;> assumption
theorem each {k : ℕ} {f : Fin k → KS G R α} {f' : Fin k → KS G R' α} (l : ∀ i, Calm h h' I n S (f i) (f' i)) :
    Calm h h' I n S (Common.each k f) (Common.each k f') := by
  induction k with
  | zero => exact pure _
  | succ k ih => exact (l 0).bind fun _ => (ih fun i => l i.succ).bind fun _ => pure _
theorem up {p : Prog Q R α} {p' : Prog Q' R' α}
    (l : ∀ c t t', I c n S t t' → Le h h' p t p' t' fun v u v' u' => v' = v ∧ I c n S u u') :
    Calm h h' I n S (Proof.up p) (Proof.up p') := fun _ _ _ _ v i => (l _ _ _ i).map fun _ _ _ _ ⟨e, j⟩ => ⟨e, v, rfl, j⟩
theorem sample (l : PMF α) : Calm (G := G) h h' I n S (Proof.up (Common.sample l)) (Proof.up (Common.sample l)) :=
  up fun _ _ _ i => (Le.sample l).mono fun _ _ _ _ ⟨e, e1, e2⟩ => ⟨e, e1 ▸ e2 ▸ i⟩
theorem after {p : KS G R α} {p' : KS G R' α} {γ : Type} {f : α → KS G R γ} {f' : α → KS G R' γ} {K K' t t'}
    {J : γ × Kept G → σ → γ × Kept G → σ' → Prop} (q : Calm h h' I n S p p') (i : Level K K' ∧ I K.written n S t t')
    (k : ∀ a K₁ K₂ u u', Level K₁ K₂ ∧ I K₁.written n S u u' → Le h h' (f a K₁) u (f' a K₂) u' J) :
    Le h h' ((p >>= f) K) t ((p' >>= f') K') t' J :=
  Le.bind (q K K' t t' i.1 i.2) fun r u r' u' ⟨e, v, c, j⟩ => by
    obtain ⟨a, K₁⟩ := r; obtain ⟨a', K₂⟩ := r'; cases e; exact k a K₁ K₂ u u' ⟨v, c ▸ j⟩
end Calm
namespace Fits
variable (F : Fits h h' m m' b I)
include F
theorem ask (x) : Calm h h' I n S (ask m b x) (ask m' b x) := fun _ _ _ _ v i => by
  unfold Proof.ask; rw [v.1]; exact (F.read x _ n S _ _ i).map fun _ _ _ _ ⟨e, j⟩ => ⟨e, v, rfl, j⟩
theorem noted (x d) : Calm h h' I n S (noted m b x d) (noted m' b x d) := fun _ _ _ _ v i => by
  unfold Proof.noted; rw [v.1]; exact (F.read x _ n S _ _ i).map fun _ _ _ _ ⟨e, j⟩ => ⟨by rw [e], by rw [e]; exact v.note .., rfl, j⟩
theorem opens (g j sd) : Calm h h' I n S (opens m b g j sd) (opens m' b g j sd) := fun _ _ _ _ v i => by
  unfold Proof.opens; rw [v.1]
  exact (F.read (.commit g j sd) _ n S _ _ i).map fun _ _ _ _ ⟨e, j⟩ =>
    ⟨e, by rw [e]; dsimp only; split <;> [exact v; exact v.note ..], by dsimp only; split <;> rfl, j⟩
theorem onF (p : P α) : Calm h h' I n S (onF m p) (onF m' p) := by
  induction p with
  | ret a => exact .pure a
  | draw l k ih => exact fun K K' t t' v i => Le.draw l fun b => ih b K K' t t' v i
  | ask y k ih =>
    intro K K' t t' v i
    refine Le.bind ((F.f y K.written n S t t' i).map
      (J' := fun r u r' u' => r'.1 = r.1 ∧ Level r.2 r'.2 ∧ r.2.written = K.written ∧ I K.written n S u u')
      fun _ _ _ _ ⟨e, j⟩ => ⟨e, by rw [e]; exact v.note .., rfl, j⟩) fun ⟨a, K₁⟩ u ⟨a', K₂⟩ u' ⟨e, v', c, j⟩ => ?_
    cases e
    exact (ih a K₁ K₂ u u' v' (c ▸ j)).mono fun _ _ _ _ ⟨e, v'', c', j'⟩ => ⟨e, v'', c'.trans c, c ▸ j'⟩
theorem steer (A t mu w) : Calm h h' I n S (up (G.r.steer m.f A t mu w)) (up (G.r.steer m'.f A t mu w)) :=
  .up fun c _ _ i => by
    have one (y) {γ : Type} (g : Out → γ) u u' (j : I c n S u u') :
        Le h h' (g <$> m.f y) u (g <$> m'.f y) u' fun v u v' u' => v' = v ∧ I c n S u u' :=
      (F.f y c n S u u' j).map fun _ _ _ _ j => ⟨by rw [j.1], j.2⟩
    exact (Le.each (fun _ => one _ _) _ _ i).bind fun _ _ _ _ j => by
      rw [j.1]; exact (Le.each (fun _ => one _ _) _ _ j.2).bind fun _ _ _ _ j => .pure ⟨by rw [j.1], j.2⟩
theorem known (i lb k) : Calm h h' I n S (known m b i lb k) (known m' b i lb k) :=
  (Calm.each fun _ => .ite (.map _ (F.ask _)) (.pure _)).bind fun _ => .pure _
theorem dealing (ek) : Calm h h' I n S (dealing m b ek) (dealing m' b ek) := by
  unfold Proof.dealing
  refine Calm.bind (Calm.each fun _ => Calm.bind (Calm.sample _) fun _ => Calm.ite (Calm.bind (F.ask _) fun _ => ?_)
    (Calm.map _ (.sample _))) fun _ => Calm.bind (Calm.each fun _ => ?_) fun _ => .pure _
  · exact Calm.bind (F.ask _) fun _ => .pure _
  · exact F.ask _
end Fits

/-! ## The states of both sides -/
inductive Twin {r : Row} : ℕ → Phase r → Phase r → Prop
  | committed {n a a'} : a.n = n → a'.cm = a.cm → Twin n (.committed a) (.committed a')
  | revealed {n a a' e} : a.n = n → a'.y = a.y → Twin n (.revealed a e) (.revealed a' e)
  | flagged {n a a' e lb p f} : a'.y = a.y → Twin n (.flagged a e lb p f) (.flagged a' e lb p f)
  | spent {n : ℕ} : Twin n .spent .spent
abbrev States (G : Setting) := List (G.Party × Dig × Phase G.r)
def waits (l l' : States G) : Set (Wait G) := {w | if w.opened then
  ∃ e, l[w.a.n]? = some (w.i, w.gid, .revealed w.a e) ∧ l'[w.a.n]? = some (w.i, w.gid, .revealed w.a' e) else l[w.a.n]? = some (w.i, w.gid, .committed w.a) ∧ l'[w.a.n]? = some (w.i, w.gid, .committed w.a')}
structure Match (l l' : States G) : Prop where
  len : l'.length = l.length
  rel : ∀ n i gid p, l[n]? = some (i, gid, p) → ∃ p', l'[n]? = some (i, gid, p') ∧ Twin n p p'
variable {l l' : States G}
theorem waits_lt {w : Wait G} (hw : w ∈ waits l l') : w.a.n < l.length := by
  have (x) (e : l[w.a.n]? = some x) : w.a.n < l.length := (List.getElem?_eq_some_iff.1 e).1
  simp only [waits, Set.mem_setOf_eq] at hw
  split at hw
  · exact this _ hw.choose_spec.1
  · exact this _ hw.1
theorem Match.none (L : Match l l') {n : ℕ} (e : l[n]? = none) : l'[n]? = none := by
  rw [List.getElem?_eq_none_iff] at e ⊢; rw [L.len]; exact e
theorem Match.set (L : Match l l') {n i gid p p'} (a : Twin n p p') : Match (l.set n (i, gid, p)) (l'.set n (i, gid, p')) := by
  refine ⟨by simp [L.len], fun k j g q e => ?_⟩
  by_cases c : n = k
  · subst c
    have lt : n < l.length := by simpa using (List.getElem?_eq_some_iff.1 e).1
    rw [List.getElem?_set_self lt] at e; cases e
    exact ⟨p', List.getElem?_set_self (L.len ▸ lt), a⟩
  · rw [List.getElem?_set_ne c] at e ⊢; exact L.rel _ _ _ _ e
theorem Match.append (L : Match l l') {i gid p p'} (a : Twin l.length p p') : Match (l ++ [(i, gid, p)]) (l' ++ [(i, gid, p')]) := by
  refine ⟨by simp [L.len], fun k j g q e => ?_⟩
  rcases lt_or_ge k l.length with c | c
  · rw [List.getElem?_append_left c] at e; rw [List.getElem?_append_left (L.len ▸ c)]; exact L.rel _ _ _ _ e
  · have lt : k < l.length + 1 := by simpa using (List.getElem?_eq_some_iff.1 e).1
    obtain rfl : k = l.length := by omega
    rw [List.getElem?_concat_length] at e; cases e
    exact ⟨p', by rw [← L.len, List.getElem?_concat_length], a⟩
/-- A state that waits after a change at place `n` waited before, or stands at that place. -/
theorem waits_set {n x x'} {w : Wait G} (hw : w ∈ waits (l.set n x) (l'.set n x')) (c : w.a.n ≠ n) : w ∈ waits l l' := by
  simpa only [waits, Set.mem_setOf_eq, List.getElem?_set_ne c.symm] using hw
theorem waits_here (L : Match l l') {n i gid p p'} {w : Wait G} (hw : w ∈ waits (l.set n (i, gid, p)) (l'.set n (i, gid, p')))
    (c : w.a.n = n) : w.i = i ∧ w.gid = gid ∧
      (w.opened = true ∧ (∃ e, p = .revealed w.a e ∧ p' = .revealed w.a' e) ∨ p = .committed w.a) := by
  have lt : n < l.length := by simpa [c] using waits_lt hw
  simp only [waits, Set.mem_setOf_eq, c, List.getElem?_set_self lt, List.getElem?_set_self (L.len ▸ lt : n < l'.length)] at hw
  split at hw
  · obtain ⟨y, hy, hy'⟩ := hw; cases hy; cases hy'; exact ⟨rfl, rfl, .inl ⟨‹_›, y, rfl, rfl⟩⟩
  · cases hw.1; exact ⟨rfl, rfl, .inr rfl⟩
theorem waits_append (L : Match l l') {x x'} {w : Wait G} (hw : w ∈ waits (l ++ [x]) (l' ++ [x'])) :
    w ∈ waits l l' ∨ w.a.n = l.length ∧ if w.opened then ∃ e, x = (w.i, w.gid, .revealed w.a e)
      else x = (w.i, w.gid, .committed w.a) ∧ x' = (w.i, w.gid, .committed w.a') := by
  rcases lt_or_ge w.a.n l.length with c | c
  · left; simpa only [waits, Set.mem_setOf_eq, List.getElem?_append_left c, List.getElem?_append_left (L.len ▸ c : w.a.n < l'.length)] using hw
  · have lt : w.a.n < l.length + 1 := by simpa using waits_lt hw
    have e : w.a.n = l.length := by omega
    refine .inr ⟨e, ?_⟩
    simp only [waits, Set.mem_setOf_eq] at hw
    split <;> rename_i o
    · rw [if_pos o, e, List.getElem?_concat_length] at hw; obtain ⟨y, hy, -⟩ := hw; exact ⟨y, Option.some.inj hy⟩
    · rw [if_neg o, e, List.getElem?_concat_length, ← L.len, List.getElem?_concat_length] at hw
      exact ⟨Option.some.inj hw.1, Option.some.inj hw.2⟩
end AllLive.Proof.Couple
