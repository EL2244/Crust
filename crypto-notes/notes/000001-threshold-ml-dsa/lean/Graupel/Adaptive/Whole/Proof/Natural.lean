import Common.Tools.Law
import Graupel.Adaptive.Whole.Proof.WidePlan
import Graupel.Proof.UpTool
/-! # The rules on single attempts, read through a route and through a relation between two codes -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
variable {Q Q' σ σ' α β γ : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}

/-! ## Judgements on pairs of programs -/
/-- A judgement on two programs in a world w, with a condition on both results and the world after them. -/
structure Judge (R : Q → Type) (R' : Q' → Type) where
  W : Type
  J : ∀ {α β : Type}, W → Prog Q R α → Prog Q' R' β → (α → β → W → Prop) → Prop
  ret : ∀ {α β : Type} {w} {a : α} {b : β} {post : α → β → W → Prop}, post a b w → J w (pure a) (pure b) post
  bind : ∀ {α β α' β' : Type} {w} {p : Prog Q R α} {p' : Prog Q' R' β} {f : α → Prog Q R α'} {f' : β → Prog Q' R' β'} {mid post},
    J w p p' mid → (∀ a b w', mid a b w' → J w' (f a) (f' b) post) → J w (p >>= f) (p' >>= f') post
  draw : ∀ {α α' β' : Type} {w} (d : PMF α) {f : α → Prog Q R α'} {f' : α → Prog Q' R' β'} {post},
    (∀ a ∈ d.support, J w (f a) (f' a) post) → J w (.draw d f) (.draw d f') post
namespace Judge
variable (j : Judge R R')
theorem map {α' β' : Type} {w} {p : Prog Q R α} {p' : Prog Q' R' β} {f : α → α'} {f' : β → β'} {mid} {post : α' → β' → j.W → Prop}
    (h : j.J w p p' mid) (k : ∀ a b w', mid a b w' → post (f a) (f' b) w') : j.J w (f <$> p) (f' <$> p') post :=
  j.bind h fun a b w' m => j.ret (k a b w' m)
theorem mono {w} {p : Prog Q R α} {p' : Prog Q' R' β} {mid post} (h : j.J w p p' mid) (k : ∀ a b w', mid a b w' → post a b w') :
    j.J w p p' post := by simpa only [id_map] using j.map (f := id) (f' := id) h k
/-- Equal results, for the price c, on worlds that T grades. -/
def Still (T : ℕ → j.W → Prop) (c : ℕ) (p : Prog Q R α) (p' : Prog Q' R' α) : Prop :=
  ∀ k w, T (k + c) w → j.J w p p' fun a b w' => a = b ∧ T k w'
variable {j} {T : ℕ → j.W → Prop} {c c' : ℕ} (less : ∀ k k' w, k ≤ k' → T k' w → T k w)
include less
theorem Still.pure (a : α) : j.Still T c (pure a) (pure a) := fun _ _ h => j.ret ⟨rfl, less _ _ _ (Nat.le_add_right ..) h⟩
theorem Still.sample (d : PMF α) : j.Still T c (sample d) (sample d) := fun k w h => j.draw d fun a _ => Still.pure less a k w h
theorem Still.mono {p : Prog Q R α} {p'} (h : j.Still T c p p') (l : c ≤ c') : j.Still T c' p p' :=
  fun k w t => h k w (less _ _ _ (Nat.add_le_add_left l k) t)
omit less in
theorem Still.bind {p : Prog Q R α} {p'} {f : α → Prog Q R β} {f'} (h : j.Still T c p p') (h' : ∀ a, j.Still T c' (f a) (f' a)) :
    j.Still T (c' + c) (p >>= f) (p' >>= f') := fun k w t =>
  j.bind (h (k + c') w (by rwa [Nat.add_assoc])) fun a _ w' m => m.1 ▸ h' a k w' m.2
omit less in
theorem Still.map {p : Prog Q R α} {p'} (f : α → β) (h : j.Still T c p p') : j.Still T c (f <$> p) (f <$> p') :=
  fun k w t => j.map (h k w t) fun _ _ _ m => ⟨m.1 ▸ rfl, m.2⟩
theorem Still.each : ∀ {n : ℕ} {f : Fin n → Prog Q R α} {f'}, (∀ i, j.Still T c (f i) (f' i)) → j.Still T (n * c) (each n f) (each n f')
  | 0, _, _, _ => Still.pure less _
  | _ + 1, _, _, h => ((h 0).bind fun _ => (Still.each fun i => h i.succ).bind (c' := 0) fun _ => .pure less _).mono less
      (by simp [Nat.succ_mul])
omit less in
theorem Still.ite {b : Prop} [Decidable b] {p q : Prog Q R α} {p' q'} (h : j.Still T c p p') (h' : j.Still T c q q') :
    j.Still T c (if b then p else q) (if b then p' else q') := by split_ifs; exacts [h, h']
omit less in
theorem Still.elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} {p' f'} (h : j.Still T c p p') (h' : ∀ b, j.Still T c (f b) (f' b)) :
    j.Still T c (o.elim p f) (o.elim p' f') := by cases o; exacts [h, h' _]
variable {up : (z : Sign.Top) → Prog Q R (z.Ans engine)} {up' : (z : Sign.Top) → Prog Q' R' (z.Ans engine)}
  (h : ∀ z, j.Still T c (up z) (up' z))
include h
theorem Still.digest (pk m) : j.Still T (2 * c) (digest (Up.hashing up) pk m) (digest (Up.hashing up') pk m) :=
  ((h _).bind fun _ => (h _).bind (c' := 0) fun _ => .pure less _).mono less (by omega)
theorem Still.streams (tau nb) : j.Still T (16 * c) (Up.streams up tau nb) (Up.streams up' tau nb) :=
  Still.mono less (c := (nb + 1) * (c + c)) (Still.each less fun _ => (h _).bind fun _ => h _) (by have := nb.2; nlinarith)
theorem Still.steer (A mu wt) : j.Still T (32 * c) (Up.steer up A mu wt) (Up.steer up' A mu wt) := by
  have a (y) : j.Still T c (Up.hashing up y) (Up.hashing up' y) := h _
  have b (o) : j.Still T (16 * c) (Sign.balls (Up.hashing up) o) (Sign.balls (Up.hashing up') o) := Still.each less fun _ => (a _).map _
  unfold Up.steer
  exact Still.mono less (c := 16 * c + 16 * c) (Still.bind (Still.each less fun _ => a _) fun _ => (b _).map _) (by omega)
theorem Still.multipliers (τ n l) : j.Still T (5 * c) (Up.multipliers up τ n l) (Up.multipliers up' τ n l) := Still.each less fun _ => h _
theorem Still.forges (t o mus) : j.Still T (8 * c) (Up.forges t up o mus) (Up.forges t up' o mus) := by
  cases o with
  | none => exact .pure less _
  | some f =>
    have d := Still.digest less h t.pk f.1
    have a (y) : j.Still T c (Up.hashing up y) (Up.hashing up' y) := h _
    have r : j.Still T (0 + c + 2 * c) (recompute (Up.hashing up) t.pk f.1 f.2) (recompute (Up.hashing up') t.pk f.1 f.2) := by
      unfold recompute; exact d.bind fun _ => (a _).bind fun _ => .pure less _
    have v : j.Still T (0 + c + (0 + c + 2 * c)) (verify (Up.hashing up) t.pk f.1 f.2) (verify (Up.hashing up') t.pk f.1 f.2) := by
      unfold verify; exact r.bind fun ⟨_, _, _⟩ => (a _).bind fun _ => .pure less _
    exact Still.mono less (c := 0 + 2 * c + _) (v.bind fun _ => d.bind fun _ => .pure less _) (by omega)
theorem Still.start : j.Still T (3 * c) ((Two.Up.start engine).via up) ((Two.Up.start engine).via up') := by
  simp only [Two.Up.start, via_bind, via_sample, via_call, via_pure]
  have s {α : Type} (d : PMF α) : j.Still T 0 (Common.sample d) (Common.sample d) := .sample less d
  exact ((s _).bind fun _ => (s _).bind fun _ => (h _).bind fun _ => (h _).bind fun _ => (h _).bind fun _ => (s _).bind fun _ =>
    (s _).bind fun _ => (s _).bind fun _ => (s _).bind fun _ => (s _).bind (c' := 0) fun _ => .pure less _).mono less (by omega)
end Judge

namespace Wide
/-! ## Two codes under the same rules -/
/-- The part of the memory that a relation between two codes may read: the keys shown, and the lists of coins. -/
abbrev View := (Party × Party → Option Key) × List (Task × ByParty Digest)
def Memory.view (m : Memory E) : View := (m.keys, m.listed)
/-- The keys after the corruption of i. -/
def shownKeys (K₀ : Party × Party → Option Key) (i : Party) (K : Party → Key) (p : Party × Party) : Option Key :=
  if p.1 = i ∧ i ≤ p.2 then some (K p.2) else if p.2 = i ∧ p.1 ≤ i then some (K p.1) else K₀ p
/-- The prices: of an oracle below (u), of an answer to an oracle call (o), of a coin (c), of a test (t), of a step (b), of a freed
opener (f) and of a new list (g). -/
structure Rates where (u o c t b f g : ℕ)
/-- The price of a request. -/
def Rates.of (ρ : Rates) (x : Call E) : ℕ := if x.isOra then ρ.o else 128 * ρ.t + ρ.b + ρ.f + ρ.c + 32 * ρ.u + ρ.g
variable (j : Judge R R') (P : Setting E) (c : Code R E σ) (c' : Code R' E σ') (Rel : ℕ → View → σ → σ' → j.W → Prop) (ρ : Rates)
/-- Equal replies and related states, for the price n. -/
def Moves (v : View) (n : ℕ) (p : σ → Prog Q R (α × σ)) (p' : σ' → Prog Q' R' (α × σ')) : Prop :=
  ∀ k s s' w, Rel (k + n) v s s' w → j.J w (p s) (p' s') fun a b w' => a.1 = b.1 ∧ Rel k v a.2 b.2 w'
/-- The same for steps with no reply. -/
def Goes (v : View) (n : ℕ) (p : σ → Prog Q R σ) (p' : σ' → Prog Q' R' σ') : Prop :=
  ∀ k s s' w, Rel (k + n) v s s' w → j.J w (p s) (p' s') fun a b w' => Rel k v a b w'
/-- Each part of the two codes keeps the relation, within its price. -/
structure Follows : Prop where
  less : ∀ k k' v s s' w, k ≤ k' → Rel k' v s s' w → Rel k v s s' w
  low : ρ.u ≤ ρ.o
  low' : ρ.c ≤ ρ.o
  up : ∀ v s s' z, j.Still (Rel · v s s') ρ.u (c.up z) (c'.up z)
  commit : ∀ v s s' st o, j.Still (Rel · v s s') ρ.o (c.commit st o s) (c'.commit st o s')
  coin : ∀ (m : Memory E) tid L pieces, Moves j Rel m.view ρ.c (c.coin m tid L pieces) (c'.coin m tid L pieces)
  gate : ∀ v s s' d i κ a, j.Still (Rel · v s s') ρ.o (c.gate d i κ a s) (c'.gate d i κ a s')
  other : ∀ (v : View) s s' k x, v.1 (pair x) ≠ some k → j.Still (Rel · v s s') ρ.o (c.other k x) (c'.other k x)
  edge : ∀ v k x i i', Moves j Rel v ρ.o (c.edge k x i i') (c'.edge k x i i')
  value : ∀ v e, Moves j Rel v ρ.o (c.value e) (c'.value e)
  look : ∀ v s s' z, j.Still (Rel · v s s') ρ.o (c.look z) (c'.look z)
  lot : ∀ v h i s tid, Moves j Rel v ρ.b (c.lot h i s tid) (c'.lot h i s tid)
  fix : ∀ v h u, Moves j Rel v ρ.b (c.fix h u) (c'.fix h u)
  bare : ∀ v h i s tid, Moves j Rel v ρ.b (c.bare h i s tid) (c'.bare h i s tid)
  «unseal» : ∀ v h u, Moves j Rel v ρ.b (c.unseal h u) (c'.unseal h u)
  test : ∀ v st d o, Moves j Rel v ρ.t (c.test st d o) (c'.test st d o)
  settle : ∀ (m : Memory E) W a, Goes j Rel m.view ρ.b (c.settle m W a) (c'.settle m W a)
  free : ∀ v d i a o, Goes j Rel v ρ.f (c.free d i a o) (c'.free d i a o)
  emit : ∀ v i s W, Moves j Rel v ρ.b (c.emit i s W) (c'.emit i s W)
  tell : ∀ (m : Memory E) y, Moves j Rel m.view ρ.b (c.tell m y) (c'.tell m y)
  close : ∀ (m : Memory E) y v' l', Moves j Rel m.view ρ.b (c.close m y v' l') (c'.close m y v' l')
  mark : ∀ v i, Moves j Rel v ρ.b (c.mark i) (c'.mark i)
  sync : ∀ (m : Memory E) x i, Goes j Rel m.view ρ.b (c.sync m x i) (c'.sync m x i)
  finish : ∀ (v : View) i k s s' w, Rel (k + ρ.b) v s s' w → j.J w (each 128 fun a => (v.1 (min i a, max i a)).elim (c.key (min i a, max i a)) pure)
    (each 128 fun a => (v.1 (min i a, max i a)).elim (c'.key (min i a, max i a)) pure)
    fun K K' w' => K = K' ∧ Rel k (shownKeys v.1 i K, v.2) s s' w'
  grow : ∀ k (v : View) y s s' w, Rel (k + ρ.g) v s s' w → Rel k (v.1, y :: v.2) s s' w
  frees : c.frees = c'.frees
variable {j P c c' Rel ρ} (h : Follows j c c' Rel ρ)
include h
theorem Follows.tests (v stem L o) : ∀ l : List Party, Moves j Rel v (l.length * ρ.t) (c.tests stem L o l) (c'.tests stem L o l)
  | [], _, _, _, _, r => j.ret ⟨rfl, h.less _ _ _ _ _ _ (Nat.le_add_right ..) r⟩
  | _ :: l, k, s, s', w, r => j.bind (h.test v _ _ _ (k + l.length * ρ.t) s s' w (by simpa [Nat.succ_mul, Nat.add_assoc] using r))
      fun _ _ w' m => j.map (Follows.tests v stem L o l k _ _ w' m.2) fun _ _ _ m' => ⟨by rw [m.1, m'.1], m'.2⟩
theorem Follows.tests' (v stem L o) (S : Finset Party) : Moves j Rel v (128 * ρ.t) (c.tests stem L o S.sort) (c'.tests stem L o S.sort) :=
  fun k s s' w r => h.tests v stem L o _ k s s' w (h.less _ _ _ _ _ _ (by
    have : S.sort.length ≤ 128 := by rw [length_sort]; simpa using card_le_univ S
    have := Nat.mul_le_mul_right ρ.t this
    omega) r)
/-- The results of a request under both codes. -/
def After (Rel : ℕ → View → σ → σ' → j.W → Prop) (k : ℕ) (a : α × Memory E × σ) (b : α × Memory E × σ') (w : j.W) : Prop :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Rel k a.2.1.view a.2.2 b.2.2 w
theorem Follows.oracle (m : Memory E) (z : Query) (k s s' w) (r : Rel (k + ρ.o) m.view s s' w) :
    j.J w (c.oracle P m s z) (c'.oracle P m s' z) (After Rel k) := by
  have still {α β : Type} {p : Prog Q R α} {p'} (f : α → β) (u : j.Still (Rel · m.view s s') ρ.o p p') :
      j.J w ((fun y => (f y, m, s)) <$> p) ((fun y => (f y, m, s')) <$> p') (After Rel k) :=
    j.map (u k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, rfl, e.2⟩
  have up (z) : j.Still (Rel · m.view s s') ρ.o (c.up z) (c'.up z) := fun k w r => h.up m.view s s' z k w (h.less _ _ _ _ _ _ (Nat.add_le_add_left h.low k) r)
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨κ, x⟩
  any_goals first | exact still id (up _) | exact still id (h.gate _ _ _ _ _ _ _) | skip
  · exact still (fun y : _ × _ × _ => (y.1, y.2.1)) (h.commit _ _ _ _ _)
  · exact j.map (h.coin m _ _ _ k s s' w (h.less _ _ _ _ _ _ (Nat.add_le_add_left h.low' k) r)) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
  · exact still (fun y : _ × _ × _ => (y.1, y.2.2)) (h.commit _ _ _ _ _)
  · simp only [Code.oracle]
    split_ifs with e
    swap; · exact still id (h.other _ _ _ _ _ e)
    have pure {α : Type} (a : α) : j.Still (Rel · m.view s s') ρ.o (pure a) (pure a) := fun _ _ r => j.ret ⟨rfl, h.less _ _ _ _ _ _ (Nat.le_add_right ..) r⟩
    rcases x with _ | _ | ⟨i, t, u, x⟩
    · exact j.map (h.edge _ _ _ _ _ k s s' w r) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    · exact j.map (h.value _ _ k s s' w r) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
    · cases u <;> first | exact still id (h.look _ _ _ _) | exact still id ((h.look _ _ _ _).elim fun _ => pure _)
theorem Follows.note (m : Memory E) (B a H μ l') : c.note m B a H μ l' = c'.note m B a H μ l' := by simp only [Code.note, h.frees]
omit h in
theorem view_note (m : Memory E) (B a H μ l') : (c.note m B a H μ l').view = m.view := by unfold Code.note; split_ifs <;> rfl
/-- The rules keep the relation, within the price of each request. -/
theorem Follows.serve (x : Call E) (m : Memory E) (k s s' w) (r : Rel (k + ρ.of x) m.view s s' w) :
    j.J w (c.serve P x (m, s)) (c'.serve P x (m, s')) (After Rel k) := by
  have le {n : ℕ} (l : n ≤ ρ.of x) : Rel (k + n) m.view s s' w := h.less _ _ _ _ _ _ (Nat.add_le_add_left l k) r
  have no {α : Type} (a : α) : j.J w (pure (a, m, s)) (pure (a, m, s')) (After Rel k) := j.ret ⟨rfl, rfl, le (Nat.zero_le _)⟩
  have drop {n n' v s s' w} (r : Rel (k + n) v s s' w) (l : n' ≤ n) : Rel (k + n') v s s' w := h.less _ _ _ _ _ _ (by omega) r
  have ls (v s s') : ∀ k k' w, k ≤ k' → Rel k' v s s' w → Rel k v s s' w := fun _ _ _ => h.less _ _ _ _ _ _
  cases x
  case ora z => exact h.oracle m z k s s' w r
  all_goals simp only [Rates.of, Call.isOra, Bool.false_eq_true, if_false] at le; simp only [Code.serve]
  case coin =>
    split; swap; · exact no _
    split_ifs; swap; · exact no _
    exact j.map (h.lot _ _ _ _ _ k s s' w (le (by omega))) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  case reveal =>
    split; swap; · exact no _
    split; swap; · exact no _
    split_ifs; swap; · exact no _
    refine j.bind (h.tests' _ _ _ _ _ (k + ρ.g + ρ.b) s s' w (by simpa only [Nat.add_assoc] using le (by omega))) fun _ _ w' e => ?_
    exact j.bind (h.bare _ _ _ _ _ _ _ _ w' e.2) fun _ _ _ e => j.ret ⟨e.1 ▸ rfl, e.1 ▸ rfl, h.grow _ _ _ _ _ _ e.2⟩
  case toss =>
    split; swap; · exact no _
    split_ifs; swap; · exact no _
    refine j.bind (h.tests' _ _ _ _ _ (k + 16 * ρ.u + ρ.c) s s' w (by simpa only [Nat.add_assoc] using le (by omega))) ?_
    rintro ⟨a, t⟩ ⟨_, t'⟩ w' ⟨rfl, e⟩
    split_ifs; swap; · exact j.ret ⟨rfl, rfl, ls _ _ _ _ _ _ (by omega) e⟩
    refine j.bind (h.coin m _ _ _ _ _ _ w' e) ?_
    rintro ⟨a, t⟩ ⟨_, t'⟩ w' ⟨rfl, e⟩
    refine j.bind (Judge.Still.streams (ls _ _ _) (h.up _ _ _) _ _ k w' e) ?_
    rintro a _ w' ⟨rfl, e⟩
    exact j.ret ⟨rfl, rfl, e⟩
  case bind i t =>
    refine j.ret ⟨rfl, rfl, ?_⟩
    have (o : Option (Fixed E)) (f : Fixed E → Memory E) (e : ∀ B, (f B).view = m.view) : (o.elim m f).view = m.view := by
      cases o; exacts [rfl, e _]
    rw [this _ _ fun B => by split_ifs <;> rfl]; exact le (Nat.zero_le _)
  case fix =>
    split; swap; · exact no _
    split_ifs; swap; · exact no _
    exact j.map (h.fix _ _ _ k s s' w (le (by omega))) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  case ask =>
    split_ifs; swap; · exact no _
    exact j.map (Judge.Still.digest (ls _ _ _) (h.up _ _ _) _ _ k w (le (by omega))) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  case settle =>
    split_ifs; swap; · exact no _
    exact j.map (h.settle m _ _ k s s' w (le (by omega))) fun _ _ _ e => ⟨rfl, rfl, e⟩
  case bare =>
    split; swap; · exact no _
    split_ifs; swap; · exact no _
    exact j.map (h.bare _ _ _ _ _ k s s' w (le (by omega))) fun _ _ _ e => ⟨rfl, e.1 ▸ rfl, e.2⟩
  case «unseal» i B a =>
    split; swap; · exact no _
    rename_i u g _ _
    by_cases e : ¬ m.opened g ∧ (i ∈ (m.settled B a).getD ∅ ∨ m.falling = some i)
    swap; · rw [if_neg e, if_neg e]; exact no _
    rw [if_pos e, if_pos e]
    refine j.bind (mid := fun a b w' => a.1 = b.1 ∧ Rel (k + ρ.f) m.view a.2 b.2 w') ?_ ?_
    · cases m.opener g
      · exact h.unseal _ _ _ _ s s' w (by simpa only [Nat.add_assoc] using le (by omega))
      · exact j.ret ⟨rfl, le (by omega)⟩
    rintro ⟨o, t⟩ ⟨_, t'⟩ w' ⟨rfl, e⟩
    refine j.bind (mid := fun a b w' => Rel k m.view a b w') ?_ fun _ _ _ e => j.ret ⟨rfl, rfl, e⟩
    cases (m.tries i B a).asked
    · exact j.ret (ls _ _ _ _ _ _ (by omega) e)
    · exact h.free _ _ _ _ _ _ _ _ w' e
  case emit =>
    split; swap; · exact no _
    split_ifs; swap; · exact no _
    exact j.map (h.emit _ _ _ _ k s s' w (le (by omega))) fun _ _ _ e => ⟨e.1 ▸ rfl, rfl, e.2⟩
  case steer =>
    split; swap; · exact no _
    rename_i u g own W _ _ _
    split_ifs; swap; · exact no _
    refine j.bind (h.tests' _ _ _ _ _ (k + 32 * ρ.u + ρ.b) s s' w (by simpa only [Nat.add_assoc] using le (by omega))) ?_
    rintro ⟨a, t⟩ ⟨_, t'⟩ w' ⟨rfl, e⟩
    split_ifs; swap; · exact j.ret ⟨rfl, rfl, ls _ _ _ _ _ _ (by omega) e⟩
    refine j.bind (mid := fun a b w' => a.1 = b.1 ∧ Rel (k + 32 * ρ.u) m.view a.2 b.2 w') ?_ ?_
    · cases m.opener g
      · exact h.unseal _ _ _ _ _ _ w' e
      · exact j.ret ⟨rfl, ls _ _ _ _ _ _ (by omega) e⟩
    rintro ⟨o, t⟩ ⟨_, t'⟩ w' ⟨rfl, e⟩
    split_ifs; swap; · exact j.ret ⟨rfl, rfl, ls _ _ _ _ _ _ (by omega) e⟩
    exact j.map (Judge.Still.steer (ls _ _ _) (h.up _ _ _) _ _ _ k w' e) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  case tell =>
    split; swap; · exact no _
    split_ifs; swap; · exact no _
    exact j.map (h.tell m _ k s s' w (le (by omega))) fun _ _ _ e => ⟨e.1 ▸ rfl, rfl, e.2⟩
  case close =>
    split; swap; · exact no _
    rename_i y l' _ _
    refine (Classical.em _).elim (fun e => ?_) fun e => by rw [if_neg e, if_neg e]; exact no _
    rw [if_pos e, if_pos e]
    refine j.map (h.close m _ _ _ k s s' w (le (by omega))) fun _ _ _ e => ⟨e.1 ▸ rfl, by simp only [h.note], ?_⟩
    dsimp only; split_ifs
    exacts [by rw [view_note]; exact e.2, e.2]
  case mark =>
    split_ifs; swap; · exact no _
    exact j.map (h.mark _ _ k s s' w (le (by omega))) fun _ _ _ e => ⟨e.1 ▸ rfl, rfl, e.2⟩
  case sync =>
    split; swap; · exact no _
    rename_i i x _ _
    refine (Classical.em _).elim (fun e => ?_) fun e => by rw [if_neg e, if_neg e]; exact no _
    rw [if_pos e, if_pos e]
    refine j.map (h.sync m _ _ k s s' w (le (by omega))) fun _ _ _ e' => ⟨rfl, by cases x <;> simp only [h.note], ?_⟩
    cases x
    case lock => dsimp only; split_ifs; exacts [by rw [view_note]; exact e', e']
    all_goals exact e'
  case finish =>
    split; swap; · exact no _
    split_ifs; swap; · exact no _
    exact j.map (h.finish m.view _ k s s' w (le (by omega))) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
omit h

/-! ## A code read through a route -/
/-- The code with each call answered by the routine r. -/
def Code.via (c : Code R E σ) (r : (x : Q) → Prog Q' R' (R x)) : Code R' E σ where
  up z := (c.up z).via r
  commit st o s := (c.commit st o s).via r
  coin m tid L p s := (c.coin m tid L p s).via r
  gate d i κ a s := (c.gate d i κ a s).via r
  other k x := (c.other k x).via r
  edge k x i j s := (c.edge k x i j s).via r
  value e s := (c.value e s).via r
  look z := (c.look z).via r
  key p := (c.key p).via r
  lot h j t d s := (c.lot h j t d s).via r
  fix h u s := (c.fix h u s).via r
  bare h j t d s := (c.bare h j t d s).via r
  «unseal» h u s := (c.unseal h u s).via r
  test st d o s := (c.test st d o s).via r
  settle m W a s := (c.settle m W a s).via r
  free d j a o s := (c.free d j a o s).via r
  emit j t W s := (c.emit j t W s).via r
  tell m y s := (c.tell m y s).via r
  close m y v l s := (c.close m y v l s).via r
  mark i s := (c.mark i s).via r
  sync m x i s := (c.sync m x i s).via r
  frees := c.frees
section
variable (r : (x : Q) → Prog Q' R' (R x)) (up : (z : Top) → Prog Q R (z.Ans engine))
theorem via_elim (o : Option β) (p : Prog Q R α) (f : β → Prog Q R α) : (o.elim p f).via r = o.elim (p.via r) fun b => (f b).via r := by
  cases o <;> rfl
theorem via_digestUp (pk m) : (digest (Up.hashing up) pk m).via r = digest (Up.hashing fun z => (up z).via r) pk m := via_digest' ..
theorem via_streams (tau nb) : (Up.streams up tau nb).via r = Up.streams (fun z => (up z).via r) tau nb := by
  simp only [Up.streams, via_each, via_bind]
theorem via_steer (A mu wt) : (Up.steer up A mu wt).via r = Up.steer (fun z => (up z).via r) A mu wt := by
  simp only [Up.steer, Sign.balls, via_each, via_bind, via_map]; rfl
theorem via_forges (t o mus) : (Up.forges t up o mus).via r = Up.forges t (fun z => (up z).via r) o mus := by
  cases o with
  | none => rfl
  | some f => simp only [Up.forges, Option.elim, via_bind, via_verify', via_digest', via_pure]; rfl
theorem Code.tests_via (c : Code R E σ) (stem L o) : ∀ l s, (c.tests stem L o l s).via r = (c.via r).tests stem L o l s
  | [], _ => rfl
  | _ :: l, s => by simp only [Code.tests, via_bind, via_map, Code.tests_via c stem L o l]; rfl
theorem Code.oracle_via (c : Code R E σ) (P m s z) : (c.oracle P m s z).via r = (c.via r).oracle P m s z := by
  rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨κ, x⟩
  any_goals exact via_map ..
  simp only [Code.oracle, via_ite, via_map]
  congr 1
  rcases x with _ | _ | ⟨i, t, u, x⟩
  any_goals exact via_map ..
  cases u <;> first | exact via_map .. | exact (via_map ..).trans (congrArg _ (via_elim ..))
/-- The rules commute with a route. -/
theorem Code.serve_via (c : Code R E σ) (P) (x : Call E) (s) : (c.serve P x s).via r = (c.via r).serve P x s := by
  obtain ⟨m, s⟩ := s
  cases x
  case ora z => exact c.oracle_via r P m s z
  all_goals simp only [Code.serve]
  case bind => rfl
  all_goals
    repeat' split
    all_goals try simp only [via_map, via_bind, via_ite, via_pure, via_elim, via_each, Code.tests_via, via_digestUp, via_streams, via_steer]
    all_goals rfl
end
end Wide

/-! ## Two judgements: simulation under two hosts, and weighted counts -/
section
open Common.Hop
open scoped ENNReal
variable {τ τ' : Type}
/-- Under the hosts H and H', each test of the left run lies below each test of the right run that dominates it. -/
def simJudge (H : (x : Q) → τ → PMF (R x × τ)) (H' : (x : Q') → τ' → PMF (R' x × τ')) : Judge R R' where
  W := τ × τ'
  J w p p' post := ∀ F F' : _ → ℝ≥0∞, (∀ a b, post a.1 b.1 (a.2, b.2) → F a ≤ F' b) → avg (lawWith H p w.1) F ≤ avg (lawWith H' p' w.2) F'
  ret h F F' l := by rw [lawWith_pure, lawWith_pure, avg_pure, avg_pure]; exact l _ _ h
  bind h k F F' l := by rw [lawWith_seq, lawWith_seq, avg_bind, avg_bind]; exact h _ _ fun a b m => k _ _ _ m F F' l
  draw d _ _ _ k F F' l := by
    rw [lawWith, lawWith, avg_bind, avg_bind]; exact avg_le_avg fun a h => k a h F F' l
/-- On each path the weights of the calls add up to at most n, and the result meets P with what is left. -/
def Spent (w : Q → ℕ) : Prog Q R α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .draw p f, n, P => ∀ b ∈ p.support, Spent w (f b) n P
  | .ask x f, n, P => w x ≤ n ∧ ∀ r, Spent w (f r) (n - w x) P
variable {w : Q → ℕ} {n : ℕ}
theorem Spent.bind {p : Prog Q R α} {f : α → Prog Q R β} {P P'} (h : Spent w p n P) (k : ∀ a m, P a m → Spent w (f a) m P') :
    Spent w (p >>= f) n P' := by
  induction p generalizing n with
  | ret a => exact k a n h
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Spent.costs {p : Prog Q R α} {P} (h : Spent w p n P) : Proof.Whole.Costs w p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spent_of {p : Prog Q R α} {c : ℕ} {P : α → ℕ → Prop} (h : Proof.Whole.Costs w p c) {L : α → Prop} (l : Leaves L p) (le : c ≤ n)
    (k : ∀ a m, L a → n ≤ m + c → P a m) : Spent w p n P := by
  induction p generalizing n c with
  | ret a => exact k a n l (Nat.le_add_right ..)
  | draw q g ih => exact fun b hb => ih b (h b hb) (l b) le k
  | ask x g ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (l r) (by omega) fun a m u v => k a m u (by have := h.1; omega)⟩
/-- The count of one program, where the world is what is left to spend. -/
def countJudge (w : Q → ℕ) : Judge R R where
  W := ℕ
  J n p _ post := Spent w p n fun a m => ∃ b, post a b m
  ret h := ⟨_, h⟩
  bind h k := h.bind fun a m ⟨b, u⟩ => k a b m u
  draw _ _ _ _ k := k
open Proof.Whole (sided)
/-- Two counts give a weighted count. -/
theorem costs_of_two {o : Q → Bool} {p : Prog Q R α} {q m a b : ℕ} (h : Law.Calls o p q) (h' : Law.Calls (!o ·) p m) :
    Proof.Whole.Costs (fun x => if o x then a else b) p (a * q + b * m) := by
  induction p generalizing q m with
  | ret _ => trivial
  | draw d f ih => exact fun y hy => ih y (h y hy) (h' y hy)
  | ask x f ih =>
    obtain ⟨u, v⟩ := h; obtain ⟨u', v'⟩ := h'
    cases e : o x <;> simp only [Proof.Whole.Costs, e, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero,
      Bool.false_eq_true, if_false, if_true] at u v u' v' ⊢
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' u'
      exact ⟨by nlinarith, fun r => (ih r (v r) (v' r)).mono (by simp [Nat.mul_add]; omega)⟩
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' u
      exact ⟨by nlinarith, fun r => (ih r (v r) (v' r)).mono (by simp [Nat.mul_add]; omega)⟩
theorem costs_aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} (h : Proof.Whole.Costs (sided w 0) p n) :
    Proof.Whole.Costs w (aside ν p) n := Proof.Whole.costs_map (Proof.Whole.costs_serve (fun
      | .inl x, _ => Proof.Whole.costs_map (Proof.Whole.costs_call x le_rfl)
      | .inr z, T => by simp only [keeps]; split <;> first | trivial | exact fun _ _ => trivial) h _)
/-- A layer whose steps keep a graded invariant: Inv k s n says that n pays for k more of the caller's weight. -/
theorem costs_run {I I' α' : Type} (L : Layer I R α I' R' α') {w' : Q' → ℕ} (Inv : ℕ → L.σ → ℕ → Prop) {A : I → Prog Q R α} {K b N : ℕ}
    (less : ∀ k k' s n, k ≤ k' → Inv k' s n → Inv k s n)
    (host : ∀ x k s n, Inv (k + w x) s n → Spent (sided w' 0) (L.host x s) n fun r m => Inv k r.2 m)
    (last : ∀ a s n, Inv b s n → Proof.Whole.Costs (sided w' 0) (L.last a s) n) (hA : ∀ i, Proof.Whole.Costs w (A i) K) (i : I')
    (first : Spent (sided w' 0) (L.first i) N fun y m => Inv (b + K) y.2 m) : Proof.Whole.Costs w' (L.run A i) N := by
  have run (p : Prog Q R α) : ∀ K s n, Proof.Whole.Costs w p K → Inv (b + K) s n → Spent (sided w' 0) (p.serve L.host s) n fun r m => Inv b r.2 m := by
    induction p with
    | ret a => exact fun K s n _ v => less _ _ _ _ (Nat.le_add_right ..) v
    | draw d f ih => exact fun K s n c v y hy => ih y K s n (c y hy) v
    | ask x f ih =>
      exact fun K s n c v => (host x (b + (K - w x)) s n (less _ _ _ _ (by have := c.1; omega) v)).bind fun r m u => ih r.1 _ r.2 m (c.2 r.1) u
  refine costs_aside _ (Spent.costs (P := fun _ _ => True) (first.bind fun y m v => (run _ K _ m (hA y.1) v).bind fun r m v => ?_))
  exact spent_of (last r.1 r.2 m v) (leaves_true _) le_rfl fun _ _ _ _ => trivial
end

/-! ## The same for whole layers -/
namespace Wide
open Common.Hop Proof.Up
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (F : Primitives E) (n N : ℕ) (rel : Bool)
  {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {code : Setting E → Dealt → Code (Two R V) E σ} {s₀ : σ} {ok : σ → Prop}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)} {code' : Setting E → Dealt → Code (Two R' V') E σ'}
  {s₀' : σ'} {ok' : σ' → Prop}
/-- No price is read in a simulation. -/
abbrev Rates.zero : Rates := ⟨0, 0, 0, 0, 0, 0, 0⟩
variable (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z) (Rel : View → σ → σ' → M.σ × M'.σ → Prop)
  (ups : ∀ v s s' z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel v s s') 0 (up z) (up' z))
  (fin : ∀ v s s' t t' (b : Bool) (p : Prop), Rel v s s' (t, t') → M.fin (b && decide (p ∧ ok s)) t ≤ M'.fin (b && decide (p ∧ ok' s')) t')
include ups fin
/-- Two layers over two boxes at fixed tables, from states with the keys κ, where the codes follow each other along Rel. -/
theorem vault_val (κ : Dealt) (follows : let P : Setting E := ⟨F, n, N, .above κ.1.table⟩
      Follows (simJudge (beside g M.host) (beside g' M'.host)) (code P κ) (code' P κ) (fun _ => Rel) .zero)
    (p) (m : Memory E) (s s' t t') (r : Rel m.view s s' (t, t')) :
    val (M.under (vault F n N rel ν up code s₀ ok) g).host (M.under (vault F n N rel ν up code s₀ ok) g).fin p ((κ, m, s), t) ≤
    val (M'.under (vault F n N rel ν' up' code' s₀' ok') g').host (M'.under (vault F n N rel ν' up' code' s₀' ok') g').fin p ((κ, m, s'), t') := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := vault F n N rel ν up code s₀ ok; let L' := vault F n N rel ν' up' code' s₀' ok'
  let Both (a : Dealt × Memory E × σ) (b : Dealt × Memory E × σ') (w : M.σ × M'.σ) : Prop :=
    ∃ m s s', a = (κ, m, s) ∧ b = (κ, m, s') ∧ Rel m.view s s' w
  have last (o a b w) (r : Both a b w) : j.J w (L.last o a) (L'.last o b) fun b b' w => M.fin b w.1 ≤ M'.fin b' w.2 := by
    obtain ⟨m, s, s', rfl, rfl, r⟩ := r
    have u := Judge.Still.forges (j := j) (T := fun _ => Rel m.view s s') (fun _ _ _ _ r => r) (ups _ _ _) κ.1.table o
      (if rel then m.freed else m.mus) 0 w r
    refine j.map u ?_
    rintro b _ ⟨t, t'⟩ ⟨rfl, r⟩
    simpa only [and_assoc] using fin _ s s' t t' b (¬ m.bad ∧ ¬ m.book.bad) r
  have host (x a b w) (r : Both a b w) : j.J w (L.host x a) (L'.host x b) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    obtain ⟨m, s, s', rfl, rfl, r⟩ := r
    exact j.map (follows.serve x m 0 s s' w r) fun a b _ r => ⟨r.1, a.2.1, a.2.2, b.2.2, rfl, by rw [r.2.1], r.2.2⟩
  exact val_le_rel (h := (M.under L g).host) (fin := (M.under L g).fin) (h' := (M'.under L' g').host) (fin' := (M'.under L' g').fin)
    (fun a b => Both a.1 b.1 (a.2, b.2)) (fun o a b r => last o a.1 b.1 _ r (fun a => M.fin a.1 a.2) (fun a => M'.fin a.1 a.2) fun _ _ l => l)
    (fun x a b G G' r l => (avg_under M L g ..).trans_le (le_of_le_of_eq (host x a.1 b.1 _ r (fun a => G (a.1.1, a.1.2, a.2))
      (fun a => G' (a.1.1, a.1.2, a.2)) fun a b r => by rw [← r.1]; exact l _ _ _ r.2) (avg_under M' L' g' ..).symm)) p _ _ ⟨m, s, s', rfl, rfl, r⟩
/-- The same from the start. -/
theorem vault_le {t₀ t₀'} (e : M.first = .pure ((), t₀)) (e' : M'.first = .pure ((), t₀'))
    (follows : ∀ P κ, Follows (simJudge (beside g M.host) (beside g' M'.host)) (code P κ) (code' P κ) (fun _ => Rel) .zero)
    (start : Rel (fun _ => none, []) s₀ s₀' (t₀, t₀')) (B) :
    (M.under (vault F n N rel ν up code s₀ ok) g).worth B ≤ (M'.under (vault F n N rel ν' up' code' s₀' ok') g').worth B := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := vault F n N rel ν up code s₀ ok; let L' := vault F n N rel ν' up' code' s₀' ok'
  have first : j.J (t₀, t₀') (L.first ()) (L'.first ()) fun a b w =>
      ∃ κ, a = (b.1, κ, .start, s₀) ∧ b.2 = (κ, .start, s₀') ∧ Rel (fun _ => none, []) s₀ s₀' w := by
    have s := Judge.Still.start (j := j) (T := fun _ => Rel (fun _ => none, []) s₀ s₀') (fun _ _ _ _ r => r) (ups _ _ _) 0 (t₀, t₀') start
    refine j.bind s ?_
    rintro κ _ w ⟨rfl, r⟩
    exact j.draw _ fun a _ => j.ret ⟨_, rfl, rfl, r⟩
  refine (first_under M L g _).trans_le (le_of_le_of_eq ?_ (first_under M' L' g' _).symm)
  rw [e, e', avg_pure, avg_pure]
  refine first _ _ ?_
  rintro ⟨_, t⟩ ⟨⟨i, _⟩, t'⟩ ⟨κ, rfl, rfl, r⟩
  exact vault_val F n N rel M M' g g' Rel ups fin κ (follows _ κ) _ .start _ _ _ _ r
omit ups fin
open Proof.Whole (sided)
/-- The weight of the calls below such a layer. Rel k v s s' n says that n pays for k more. -/
theorem vault_costs {w : Q → ℕ} (ρ : Rates) (Rel : ℕ → View → σ → σ → ℕ → Prop)
    (ups : ∀ v s s' z, (countJudge (sided w 0)).Still (Rel · v s s') ρ.u (up z) (up z))
    (follows : ∀ P κ, Follows (countJudge (sided w 0)) (code P κ) (code P κ) Rel ρ) (start : ∀ k, Rel k (fun _ => none, []) s₀ s₀ k)
    {B : Caller E} {K : ℕ} (hB : ∀ i, Proof.Whole.Costs ρ.of (B i) K) :
    Proof.Whole.Costs w ((vault F n N rel ν up code s₀ ok).run B ()) (11 * ρ.u + K) := by
  have less (κ : Dealt) (v s s') : ∀ k k' n : ℕ, k ≤ k' → Rel k' v s s' n → Rel k v s s' n :=
    fun _ _ _ => (follows ⟨F, n, N, .above κ.1.table⟩ κ).less _ _ _ _ _ _
  refine costs_run (vault F n N rel ν up code s₀ ok) (fun k s n => ∃ s', Rel k s.2.1.view s.2.2 s' n) (b := 8 * ρ.u)
    (fun _ _ s _ l ⟨s', r⟩ => ⟨s', less s.1 _ _ _ _ _ _ l r⟩) ?_ ?_ hB () ?_
  · rintro x k s n ⟨s', l⟩
    exact Spent.bind ((follows _ s.1).serve x s.2.1 k s.2.2 s' n l) fun _ _ ⟨b, v⟩ => ⟨b.2.2, v.2.2⟩
  · rintro o s n ⟨s', l⟩
    exact Proof.Whole.costs_map (Spent.costs (Judge.Still.forges (less s.1 _ _ _) (ups _ _ _) _ o _ 0 n (by simpa using l)))
  · by_cases e : Nonempty Dealt
    swap; · exact absurd ⟨((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0)⟩ e
    have := start (8 * ρ.u + K + 3 * ρ.u)
    rw [show 11 * ρ.u + K = 8 * ρ.u + K + 3 * ρ.u by omega]
    exact Spent.bind (Judge.Still.start (less e.some _ _ _) (ups _ _ _) (8 * ρ.u + K) _ this) fun _ _ ⟨_, v⟩ _ _ => ⟨s₀, v.2⟩
end Wide
end Graupel.Falls
