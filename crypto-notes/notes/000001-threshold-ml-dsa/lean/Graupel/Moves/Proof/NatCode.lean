import Graupel.Adaptive.Whole.Proof.Natural
import Graupel.Moves.Proof.WidePlan
/-! # Across resharing: the rules on single attempts, read through a relation between two codes and through a route -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
open Classical Finset Function Common Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {Q Q' Q₂ Q₂' σ σ' α β : Type} {R : Q → Type} {R' : Q' → Type} {R₂ : Q₂ → Type} {R₂' : Q₂' → Type} {E : Evaluator} {L : Line}

/-! ## Two codes under the same rules -/
/-- The part of the memory that a relation between two codes may read: the lists of coins. -/
abbrev View (L : Line) := List (Job L × ByParty Digest)
/-- The prices: of an oracle below (u), of an answer to an oracle call (o), of a coin (c), of a test (t), of a step (b), of a freed
opener (f) and of a new list (g). -/
structure Rates where (u o c t b f g : ℕ)
/-- The price of a request. -/
def Rates.of (ρ : Rates) (x : Call E L) : ℕ := if Both.isOra (.inl x) then ρ.o else 128 * ρ.t + ρ.b + ρ.f + ρ.c + 32 * ρ.u + ρ.g
variable (j : Judge R R') (P : Setting E) (c : Code R E L σ) (c' : Code R' E L σ') (Rel : ℕ → View L → σ → σ' → j.W → Prop) (ρ : Rates)
/-- Equal replies and related states, for the price n. -/
def Turns (v : View L) (n : ℕ) (p : σ → Prog Q R (α × σ)) (p' : σ' → Prog Q' R' (α × σ')) : Prop :=
  ∀ k s s' w, Rel (k + n) v s s' w → j.J w (p s) (p' s') fun a b w' => a.1 = b.1 ∧ Rel k v a.2 b.2 w'
/-- The same for steps with no reply. -/
def Goes (v : View L) (n : ℕ) (p : σ → Prog Q R σ) (p' : σ' → Prog Q' R' σ') : Prop :=
  ∀ k s s' w, Rel (k + n) v s s' w → j.J w (p s) (p' s') fun a b w' => Rel k v a b w'
/-- Each part of the two codes keeps the relation, within its price. -/
structure Follows : Prop where
  less : ∀ k k' v s s' w, k ≤ k' → Rel k' v s s' w → Rel k v s s' w
  low : ρ.u ≤ ρ.o
  low' : ρ.c ≤ ρ.o
  up : ∀ v s s' z, j.Still (Rel · v s s') ρ.u (c.up z) (c'.up z)
  commit : ∀ v s s' st o, j.Still (Rel · v s s') ρ.o (c.commit st o s) (c'.commit st o s')
  coin : ∀ (m : Memory E L) tid l pieces, Turns j Rel m.listed ρ.c (c.coin m tid l pieces) (c'.coin m tid l pieces)
  gate : ∀ v s s' d i κ a, j.Still (Rel · v s s') ρ.o (c.gate d i κ a s) (c'.gate d i κ a s')
  edge : ∀ v r k x i i', Turns j Rel v ρ.o (c.edge r k x i i') (c'.edge r k x i i')
  value : ∀ v e, Turns j Rel v ρ.o (c.value e) (c'.value e)
  look : ∀ v s s' z, j.Still (Rel · v s s') ρ.o (c.look z) (c'.look z)
  give : ∀ v r z y, Goes j Rel v ρ.b (c.give r z y) (c'.give r z y)
  enter : ∀ v e y, Goes j Rel v ρ.b (c.enter e y) (c'.enter e y)
  lot : ∀ v h i s tid, Turns j Rel v ρ.b (c.lot h i s tid) (c'.lot h i s tid)
  fix : ∀ v h u, Turns j Rel v ρ.b (c.fix h u) (c'.fix h u)
  bare : ∀ v h i s tid, Turns j Rel v ρ.b (c.bare h i s tid) (c'.bare h i s tid)
  «unseal» : ∀ v h u, Turns j Rel v ρ.b (c.unseal h u) (c'.unseal h u)
  test : ∀ v st d o, Turns j Rel v ρ.t (c.test st d o) (c'.test st d o)
  settle : ∀ (m : Memory E L) W a, Goes j Rel m.listed ρ.b (c.settle m W a) (c'.settle m W a)
  free : ∀ v d i a o, Goes j Rel v ρ.f (c.free d i a o) (c'.free d i a o)
  emit : ∀ v i s W, Turns j Rel v ρ.b (c.emit i s W) (c'.emit i s W)
  tell : ∀ (m : Memory E L) y, Turns j Rel m.listed ρ.b (c.tell m y) (c'.tell m y)
  close : ∀ (m : Memory E L) y v' l', Turns j Rel m.listed ρ.b (c.close m y v' l') (c'.close m y v' l')
  mark : ∀ v i, Turns j Rel v ρ.b (c.mark i) (c'.mark i)
  sync : ∀ (m : Memory E L) x i, Goes j Rel m.listed ρ.b (c.sync m x i) (c'.sync m x i)
  grow : ∀ k (v : View L) y s s' w, Rel (k + ρ.g) v s s' w → Rel k (y :: v) s s' w
  frees : c.frees = c'.frees
variable {j P c c' Rel ρ} (h : Follows j c c' Rel ρ)
include h
theorem Follows.tests (v stem l' o) : ∀ l : List Party, Turns j Rel v (l.length * ρ.t) (c.tests stem l' o l) (c'.tests stem l' o l)
  | [], _, _, _, _, r => j.ret ⟨rfl, h.less _ _ _ _ _ _ (Nat.le_add_right ..) r⟩
  | _ :: l, k, s, s', w, r => j.bind (h.test v _ _ _ (k + l.length * ρ.t) s s' w (by simpa [Nat.succ_mul, Nat.add_assoc] using r))
      fun _ _ w' m => j.map (Follows.tests v stem l' o l k _ _ w' m.2) fun _ _ _ m' => ⟨by rw [m.1, m'.1], m'.2⟩
theorem Follows.tests' (v stem l' o) (S : Finset Party) : Turns j Rel v (128 * ρ.t) (c.tests stem l' o S.sort) (c'.tests stem l' o S.sort) :=
  fun k s s' w r => h.tests v stem l' o _ k s s' w (h.less _ _ _ _ _ _ (by
    have : S.sort.length ≤ 128 := by rw [length_sort]; simpa using card_le_univ S
    have := Nat.mul_le_mul_right ρ.t this
    omega) r)
/-- The results of a request under both codes. -/
def Alike (Rel : ℕ → View L → σ → σ' → j.W → Prop) (k : ℕ) (a : α × Memory E L × σ) (b : α × Memory E L × σ') (w : j.W) : Prop :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Rel k a.2.1.listed a.2.2 b.2.2 w
theorem Follows.oracle (m : Memory E L) (z : Oracle) (k s s' w) (r : Rel (k + ρ.o) m.listed s s' w) :
    j.J w (c.oracle m s z) (c'.oracle m s' z) (Alike Rel k) := by
  have still {α β : Type} {p : Prog Q R α} {p'} (f : α → β) (u : j.Still (Rel · m.listed s s') ρ.o p p') :
      j.J w ((fun y => (f y, m, s)) <$> p) ((fun y => (f y, m, s')) <$> p') (Alike Rel k) :=
    j.map (u k w r) fun _ _ _ e => ⟨e.1 ▸ rfl, rfl, e.2⟩
  have up (z) : j.Still (Rel · m.listed s s') ρ.o (c.up z) (c'.up z) := fun k w r => h.up m.listed s s' z k w (h.less _ _ _ _ _ _ (Nat.add_le_add_left h.low k) r)
  cases z
  any_goals first | exact still id (up _) | exact still id (h.gate _ _ _ _ _ _ _) | skip
  · exact still (fun y : _ × _ × _ => (y.1, y.2.1)) (h.commit _ _ _ _ _)
  · exact j.map (h.coin m _ _ _ k s s' w (h.less _ _ _ _ _ _ (Nat.add_le_add_left h.low' k) r)) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
  · exact still (fun y : _ × _ × _ => (y.1, y.2.2)) (h.commit _ _ _ _ _)
theorem Follows.shown (m : Memory E L) (a x k s s' w) (r : Rel (k + ρ.o) m.listed s s' w) :
    j.J w (c.shown P m s a x) (c'.shown P m s' a x) (Alike Rel k) := by
  have pure {α : Type} (a : α) : j.Still (Rel · m.listed s s') ρ.o (pure a) (pure a) :=
    fun _ _ r => j.ret ⟨rfl, h.less _ _ _ _ _ _ (Nat.le_add_right ..) r⟩
  rcases x with _ | _ | ⟨i, t, u, x⟩
  · exact j.map (h.edge _ _ _ _ _ _ k s s' w r) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
  · exact j.map (h.value _ _ k s s' w r) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
  · cases u <;> first
      | exact j.map (h.look _ _ _ _ k w r) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
      | exact j.map (((h.look _ _ _ _).elim fun _ => pure _) k w r) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
theorem Follows.note (m : Memory E L) (B a H μ l') : c.note m B a H μ l' = c'.note m B a H μ l' := by simp only [Code.note, h.frees]
omit h in
theorem listed_note (m : Memory E L) (B a H μ l') : (c.note m B a H μ l').listed = m.listed := by unfold Code.note; split_ifs <;> rfl
/-- The rules keep the relation, within the price of each request. -/
theorem Follows.serve (x : Call E L) (m : Memory E L) (k s s' w) (r : Rel (k + ρ.of x) m.listed s s' w) :
    j.J w (c.serve P x (m, s)) (c'.serve P x (m, s')) (Alike Rel k) := by
  have le {n : ℕ} (l : n ≤ ρ.of x) : Rel (k + n) m.listed s s' w := h.less _ _ _ _ _ _ (Nat.add_le_add_left l k) r
  have no {α : Type} (a : α) : j.J w (pure (a, m, s)) (pure (a, m, s')) (Alike Rel k) := j.ret ⟨rfl, rfl, le (Nat.zero_le _)⟩
  have drop {n n' v s s' w} (r : Rel (k + n) v s s' w) (l : n' ≤ n) : Rel (k + n') v s s' w := h.less _ _ _ _ _ _ (by omega) r
  have ls (v s s') : ∀ k k' w, k ≤ k' → Rel k' v s s' w → Rel k v s s' w := fun _ _ _ => h.less _ _ _ _ _ _
  cases x
  case ora z => exact h.oracle m z k s s' w r
  case read a x => exact h.shown m a x k s s' w r
  all_goals simp only [Rates.of, Both.isOra, Bool.false_eq_true, if_false] at le; simp only [Code.serve]
  case give a x v =>
    rcases x with _ | _ | _
    · exact j.map (j.map (h.give _ _ _ _ k s s' w (le (by omega))) (post := fun a b w => a.1 = b.1 ∧ Rel k a.1.listed a.2 b.2 w)
        fun _ _ _ e => ⟨rfl, e⟩) fun _ _ _ e => ⟨rfl, e⟩
    · exact j.map (j.map (h.enter _ _ _ k s s' w (le (by omega))) (post := fun a b w => a.1 = b.1 ∧ Rel k a.1.listed a.2 b.2 w)
        fun _ _ _ e => ⟨rfl, e⟩) fun _ _ _ e => ⟨rfl, e⟩
    · exact no _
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
    have (o : Option (Fixed E L)) (f : Fixed E L → Memory E L) (e : ∀ B, (f B).listed = m.listed) : (o.elim m f).listed = m.listed := by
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
    by_cases e : ¬ m.opened g ∧ (i ∈ (m.settled B a).getD ∅ ∨ m.falling = some (B.t.c, i))
    swap; · rw [if_neg e, if_neg e]; exact no _
    rw [if_pos e, if_pos e]
    refine j.bind (mid := fun a b w' => a.1 = b.1 ∧ Rel (k + ρ.f) m.listed a.2 b.2 w') ?_ ?_
    · cases m.opener g
      · exact h.unseal _ _ _ _ s s' w (by simpa only [Nat.add_assoc] using le (by omega))
      · exact j.ret ⟨rfl, le (by omega)⟩
    rintro ⟨o, t⟩ ⟨_, t'⟩ w' ⟨rfl, e⟩
    refine j.bind (mid := fun a b w' => Rel k m.listed a b w') ?_ fun _ _ _ e => j.ret ⟨rfl, rfl, e⟩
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
    refine j.bind (mid := fun a b w' => a.1 = b.1 ∧ Rel (k + 32 * ρ.u) m.listed a.2 b.2 w') ?_ ?_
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
    exacts [by rw [listed_note]; exact e.2, e.2]
  case mark =>
    split_ifs; swap; · exact no _
    exact j.map (h.mark _ _ k s s' w (le (by omega))) fun _ _ _ e => ⟨e.1 ▸ rfl, rfl, e.2⟩
  case sync =>
    split; swap; · exact no _
    rename_i a i x _ _
    refine (Classical.em _).elim (fun e => ?_) fun e => by rw [if_neg e, if_neg e]; exact no _
    rw [if_pos e, if_pos e]
    refine j.map (h.sync m _ _ k s s' w (le (by omega))) fun _ _ _ e' => ⟨rfl, by cases x <;> simp only [h.note], ?_⟩
    cases x
    case lock => dsimp only; split_ifs; exacts [by rw [listed_note]; exact e', e']
    all_goals exact e'
  case finish =>
    refine j.ret ⟨rfl, rfl, ?_⟩
    dsimp only; split_ifs <;> exact le (Nat.zero_le _)
omit h

/-! ## A code read through a route -/
/-- The code with each call answered by the routine r. -/
def Code.via (c : Code R E L σ) (r : (x : Q) → Prog Q' R' (R x)) : Code R' E L σ where
  up z := (c.up z).via r
  commit st o s := (c.commit st o s).via r
  coin m tid l p s := (c.coin m tid l p s).via r
  gate d i κ a s := (c.gate d i κ a s).via r
  edge a k x i j s := (c.edge a k x i j s).via r
  value e s := (c.value e s).via r
  look z := (c.look z).via r
  give a z v s := (c.give a z v s).via r
  enter e v s := (c.enter e v s).via r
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
open Falls.Wide (via_elim via_digestUp via_streams via_steer)
variable (r : (x : Q) → Prog Q' R' (R x))
theorem Code.tests_via (c : Code R E L σ) (stem l' o) : ∀ l s, (c.tests stem l' o l s).via r = (c.via r).tests stem l' o l s
  | [], _ => rfl
  | _ :: l, s => by simp only [Code.tests, via_bind, via_map, Code.tests_via c stem l' o l]; rfl
theorem Code.oracle_via (c : Code R E L σ) (m s z) : (c.oracle m s z).via r = (c.via r).oracle m s z := by
  cases z <;> exact via_map ..
theorem Code.shown_via (c : Code R E L σ) (P m s a x) : (c.shown P m s a x).via r = (c.via r).shown P m s a x := by
  rcases x with _ | _ | ⟨i, t, u, x⟩
  any_goals exact via_map ..
  cases u <;> first | exact via_map .. | exact (via_map ..).trans (congrArg _ (via_elim ..))
theorem Code.given_via (c : Code R E L σ) (P m s a x v) : (c.given P m s a x v).via r = (c.via r).given P m s a x v := by
  rcases x with _ | _ | _
  exacts [via_map .., via_map .., rfl]
/-- The rules commute with a route. -/
theorem Code.serve_via (c : Code R E L σ) (P) (x : Call E L) (s) : (c.serve P x s).via r = (c.via r).serve P x s := by
  obtain ⟨m, s⟩ := s
  cases x
  case ora z => exact c.oracle_via r m s z
  case read a x => exact c.shown_via r P m s a x
  case give a x v => exact (via_map ..).trans (congrArg _ (c.given_via r P m s a x v))
  all_goals simp only [Code.serve]
  case bind => rfl
  case finish => rfl
  all_goals
    repeat' split
    all_goals try simp only [via_map, via_bind, via_ite, via_pure, via_elim, Code.tests_via, via_digestUp, via_streams, via_steer]
    all_goals rfl
end

/-- Two codes that follow each other do so through two routes, if the judgement passes through the routes. -/
theorem Follows.via {j : Judge R R'} {j' : Judge R₂ R₂'} {r : (x : Q) → Prog Q₂ R₂ (R x)} {r' : (x : Q') → Prog Q₂' R₂' (R' x)} (e : j'.W → j.W)
    (t : ∀ {α β : Type} {w} {p : Prog Q R α} {p' : Prog Q' R' β} {post}, j.J (e w) p p' post →
      j'.J w (p.via r) (p'.via r') fun a b w => post a b (e w))
    {c : Code R E L σ} {c' : Code R' E L σ'} {Rel ρ} (h : Follows j c c' Rel ρ) :
    Follows j' (c.via r) (c'.via r') (fun k v s s' w => Rel k v s s' (e w)) ρ where
  less _ _ _ _ _ _ := h.less _ _ _ _ _ _
  low := h.low
  low' := h.low'
  up v s s' z k _ u := t (h.up v s s' z k _ u)
  commit v s s' st o k _ u := t (h.commit v s s' st o k _ u)
  coin m tid l p k s s' _ u := t (h.coin m tid l p k s s' _ u)
  gate v s s' d i κ a k _ u := t (h.gate v s s' d i κ a k _ u)
  edge v a y x i i' k s s' _ u := t (h.edge v a y x i i' k s s' _ u)
  value v y k s s' _ u := t (h.value v y k s s' _ u)
  look v s s' z k _ u := t (h.look v s s' z k _ u)
  give v a z y k s s' _ u := t (h.give v a z y k s s' _ u)
  enter v z y k s s' _ u := t (h.enter v z y k s s' _ u)
  lot v g i y tid k s s' _ u := t (h.lot v g i y tid k s s' _ u)
  fix v g y k s s' _ u := t (h.fix v g y k s s' _ u)
  bare v g i y tid k s s' _ u := t (h.bare v g i y tid k s s' _ u)
  «unseal» v g y k s s' _ u := t (h.unseal v g y k s s' _ u)
  test v st d o k s s' _ u := t (h.test v st d o k s s' _ u)
  settle m W a k s s' _ u := t (h.settle m W a k s s' _ u)
  free v d i a o k s s' _ u := t (h.free v d i a o k s s' _ u)
  emit v i y W k s s' _ u := t (h.emit v i y W k s s' _ u)
  tell m y k s s' _ u := t (h.tell m y k s s' _ u)
  close m y v' l' k s s' _ u := t (h.close m y v' l' k s s' _ u)
  mark v i k s s' _ u := t (h.mark v i k s s' _ u)
  sync m x i k s s' _ u := t (h.sync m x i k s s' _ u)
  grow _ _ _ _ _ _ := h.grow _ _ _ _ _ _
  frees := h.frees
theorem Code.via_call (c : Code R E L σ) : c.via call = c := by cases c; simp only [Code.via, via_self]
end Graupel.Reshare.Moves.Wide
