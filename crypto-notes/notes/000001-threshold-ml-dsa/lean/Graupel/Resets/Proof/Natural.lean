import Graupel.Adaptive.Whole.Proof.Natural
import Graupel.Resets.Proof.WidePlan
/-! # Graupel under copies: the rules, read through a route and through a relation between two codes -/
noncomputable section
namespace Graupel.Resets.Wide
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law via_elim via_digestUp via_streams via_steer via_forges)
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof Graupel.Falls
variable {Q Q' σ σ' α β γ : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator}

/-! ## Two codes under the same rules -/
/-- The part of the memory that a relation between two codes may read: the lists on which a coin was first opened. -/
abbrev View := List (Task × ByParty Digest)
def Memory.view (m : Memory E) : View := m.listed
/-- The prices: of an oracle below (u), of an answer to an oracle call (o), of a coin (c), of a test (t), of a step (b), of a freed
opener (f), of a new list (g) and of a call of the gate's oracle (a). -/
structure Rates where (u o c t b f g a : ℕ)
/-- The price of a request. -/
def Rates.of (ρ : Rates) (x : Call E) : ℕ :=
  if x.isOra then ρ.o else 128 * ρ.t + ρ.b + ρ.f + ρ.c + 32 * ρ.u + ρ.g + 56 * ρ.a
/-- No price is read in a simulation. -/
abbrev Rates.zero : Rates := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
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
  low'' : ρ.a ≤ ρ.o
  up : ∀ v s s' z, j.Still (Rel · v s s') ρ.u (c.up z) (c'.up z)
  commit : ∀ v s s' st o, j.Still (Rel · v s s') ρ.o (c.commit st o s) (c'.commit st o s')
  coin : ∀ (m : Memory E) tid L pieces, Moves j Rel m.view ρ.c (c.coin m tid L pieces) (c'.coin m tid L pieces)
  gate : ∀ v s s' d i κ a, j.Still (Rel · v s s') ρ.a (c.gate d i κ a s) (c'.gate d i κ a s')
  lot : ∀ v h x tid, Moves j Rel v ρ.b (c.lot h x tid) (c'.lot h x tid)
  fix : ∀ v h u, Moves j Rel v ρ.b (c.fix h u) (c'.fix h u)
  bare : ∀ v h x tid, Moves j Rel v ρ.b (c.bare h x tid) (c'.bare h x tid)
  «unseal» : ∀ v h u, Moves j Rel v ρ.b (c.unseal h u) (c'.unseal h u)
  test : ∀ v st d o, Moves j Rel v ρ.t (c.test st d o) (c'.test st d o)
  settle : ∀ (m : Memory E) W a, Goes j Rel m.view ρ.b (c.settle m W a) (c'.settle m W a)
  free : ∀ v d i a o, Goes j Rel v ρ.f (c.free d i a o) (c'.free d i a o)
  emit : ∀ v i s W, Moves j Rel v ρ.b (c.emit i s W) (c'.emit i s W)
  tell : ∀ (m : Memory E) y, Moves j Rel m.view ρ.b (c.tell m y) (c'.tell m y)
  close : ∀ (m : Memory E) y v' l', Moves j Rel m.view ρ.b (c.close m y v' l') (c'.close m y v' l')
  grow : ∀ k (v : View) y s s' w, Rel (k + ρ.g) v s s' w → Rel k (y :: v) s s' w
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
theorem Follows.oracle (m : Memory E) (z : Oracle) : Moves j Rel m.view ρ.o (c.oracle m · z) (c'.oracle m · z) := fun k s s' w r => by
  have still {α β : Type} {p : Prog Q R α} {p'} {n} (f : α → β) (u : j.Still (Rel · m.view s s') n p p') (l : n ≤ ρ.o) :
      j.J w ((fun y => (f y, s)) <$> p) ((fun y => (f y, s')) <$> p') fun a b w' => a.1 = b.1 ∧ Rel k m.view a.2 b.2 w' :=
    j.map (u k w (h.less _ _ _ _ _ _ (Nat.add_le_add_left l k) r)) fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩
  rcases z with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  any_goals first | exact still id (h.up _ _ _ _) h.low | exact still id (h.gate _ _ _ _ _ _ _) h.low'' | skip
  · exact still (fun y : _ × _ × _ => (y.1, y.2.1)) (h.commit _ _ _ _ _) le_rfl
  · exact h.coin m _ _ _ k s s' w (h.less _ _ _ _ _ _ (Nat.add_le_add_left h.low' k) r)
  · exact still (fun y : _ × _ × _ => (y.1, y.2.2)) (h.commit _ _ _ _ _) le_rfl
theorem Follows.alone (m : Memory E) (i W v s s') : j.Still (Rel · v s s') (56 * ρ.a) (c.alone P m i W s) (c'.alone P m i W s') :=
  have ls : ∀ k k' w, k ≤ k' → Rel k' v s s' w → Rel k v s s' w := fun _ _ _ => h.less _ _ _ _ _ _
  Judge.Still.each ls fun _ => .ite ((h.gate _ _ _ _ _ _ _).map _) (.pure ls _)
theorem Follows.note (m : Memory E) (z l') : c.note P m z l' = c'.note P m z l' := by simp only [Code.note, h.frees]
omit h in
theorem view_note (m : Memory E) (z l') : (c.note P m z l').view = m.view := by unfold Code.note; split_ifs <;> rfl
/-- The results of a request under both codes. -/
def After (Rel : ℕ → View → σ → σ' → j.W → Prop) (k : ℕ) (a : α × Memory E × σ) (b : α × Memory E × σ') (w : j.W) : Prop :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Rel k a.2.1.view a.2.2 b.2.2 w
attribute [local irreducible] Code.alone in
/-- The rules keep the relation, within the price of each request. -/
theorem Follows.serve (x : Call E) (m : Memory E) (k s s' w) (r : Rel (k + ρ.of x) m.view s s' w) :
    j.J w (c.serve P x (m, s)) (c'.serve P x (m, s')) (After Rel k) := by
  have le {n : ℕ} (l : n ≤ ρ.of x) : Rel (k + n) m.view s s' w := h.less _ _ _ _ _ _ (Nat.add_le_add_left l k) r
  have z : Rel k m.view s s' w := le (Nat.zero_le _)
  have ls (v s s') : ∀ k k' w, k ≤ k' → Rel k' v s s' w → Rel k v s s' w := fun _ _ _ => h.less _ _ _ _ _ _
  cases x
  case ora y => exact j.map (h.oracle m y k s s' w r) fun _ _ _ e => ⟨e.1, rfl, e.2⟩
  all_goals simp only [Rates.of, Call.isOra, Bool.false_eq_true, if_false] at le; simp only [Code.serve]
  case coin =>
    split_ifs
    any_goals exact j.ret ⟨rfl, rfl, z⟩
    all_goals split
    any_goals exact j.ret ⟨rfl, rfl, z⟩
    exact j.map (h.lot _ _ _ _ k s s' w (le (by omega))) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  case reveal =>
    split; swap; · exact j.ret ⟨rfl, rfl, z⟩
    split_ifs
    any_goals exact j.ret ⟨rfl, rfl, z⟩
    refine j.bind (h.tests' _ _ _ _ _ (k + ρ.g + ρ.b) s s' w (by simpa only [Nat.add_assoc] using le (by omega))) fun _ _ w' e => ?_
    exact j.bind (h.bare _ _ _ _ _ _ _ w' e.2) fun _ _ _ e => j.ret ⟨e.1 ▸ rfl, e.1 ▸ rfl, h.grow _ _ _ _ _ _ e.2⟩
  case toss =>
    split; swap; · exact j.ret ⟨rfl, rfl, z⟩
    refine j.bind (h.tests' _ _ _ _ _ (k + 16 * ρ.u + ρ.c) s s' w (by simpa only [Nat.add_assoc] using le (by omega))) ?_
    rintro ⟨a, t⟩ ⟨_, t'⟩ w' ⟨rfl, e⟩
    split_ifs; swap; · exact j.ret ⟨rfl, rfl, ls _ _ _ _ _ _ (by omega) e⟩
    refine j.bind (h.coin m _ _ _ _ _ _ w' e) ?_
    rintro ⟨a, t⟩ ⟨_, t'⟩ w' ⟨rfl, e⟩
    refine j.bind (Judge.Still.streams (ls _ _ _) (h.up _ _ _) _ _ k w' e) ?_
    rintro a _ w' ⟨rfl, e⟩
    refine j.ret ?_
    dsimp only; split_ifs <;> exact ⟨rfl, rfl, e⟩
  case fix =>
    split
    any_goals exact j.ret ⟨rfl, rfl, z⟩
    exact j.map (h.fix _ _ _ k s s' w (le (by omega))) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  case ask =>
    split_ifs; swap; · exact j.ret ⟨rfl, rfl, z⟩
    refine j.map (Judge.Still.digest (ls _ _ _) (h.up _ _ _) _ _ k w (le (by omega))) ?_
    rintro a _ w' ⟨rfl, e⟩
    split_ifs <;> exact ⟨rfl, rfl, e⟩
  case settle =>
    split_ifs
    any_goals exact j.ret ⟨rfl, rfl, z⟩
    exact j.map (h.settle m _ _ k s s' w (le (by omega))) fun _ _ _ e => ⟨rfl, rfl, e⟩
  case «unseal» =>
    split; swap; · exact j.ret ⟨rfl, rfl, z⟩
    rename_i u g _ _
    split_ifs; swap; · exact j.ret ⟨rfl, rfl, z⟩
    refine j.bind (mid := fun a b w' => a.1 = b.1 ∧ Rel (k + ρ.f) m.view a.2 b.2 w') ?_ ?_
    · cases m.opener g
      · exact h.unseal _ _ _ _ s s' w (by simpa only [Nat.add_assoc] using le (by omega))
      · exact j.ret ⟨rfl, le (by omega)⟩
    rintro ⟨o, t⟩ ⟨_, t'⟩ w' ⟨rfl, e⟩
    exact j.map (h.free _ _ _ _ _ _ _ _ w' e) fun _ _ _ e => ⟨rfl, rfl, e⟩
  case emit =>
    split
    any_goals exact j.ret ⟨rfl, rfl, z⟩
    refine (Classical.em _).elim (fun e => ?_) fun e => by rw [if_neg e, if_neg e]; exact j.ret ⟨rfl, rfl, z⟩
    rw [if_pos e, if_pos e]
    refine j.map (mid := fun a b w' => a.1 = b.1 ∧ Rel k m.view a.2 b.2 w') ?_ fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
    split_ifs
    · exact h.emit _ _ _ _ k s s' w (le (by omega))
    · exact j.map (h.alone m _ _ _ s s' k w (le (by omega))) fun _ _ _ e => ⟨e.1 ▸ rfl, e.2⟩
  case steer =>
    split
    any_goals exact j.ret ⟨rfl, rfl, z⟩
    rename_i u g _ _ _
    split_ifs; swap; · exact j.ret ⟨rfl, rfl, z⟩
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
    split
    any_goals exact j.ret ⟨rfl, rfl, z⟩
    split_ifs; · exact j.ret ⟨rfl, rfl, z⟩
    exact j.map (h.tell m _ k s s' w (le (by omega))) fun _ _ _ e => ⟨e.1 ▸ rfl, e.1 ▸ rfl, e.2⟩
  case close =>
    split
    any_goals exact j.ret ⟨rfl, rfl, z⟩
    refine (Classical.em _).elim (fun e => ?_) fun e => by rw [if_neg e, if_neg e]; exact j.ret ⟨rfl, rfl, z⟩
    rw [if_pos e, if_pos e]
    refine (Classical.em _).elim (fun e => by rw [if_pos e, if_pos e]; exact j.ret ⟨rfl, rfl, z⟩) fun e => ?_
    rw [if_neg e, if_neg e]
    refine j.map (h.close m _ _ _ k s s' w (le (by omega))) ?_
    rintro ⟨a, t⟩ ⟨_, t'⟩ w' ⟨rfl, e⟩
    refine ⟨rfl, by simp only [h.note], ?_⟩
    dsimp only; split_ifs
    exacts [by rw [view_note]; exact e, e]
omit h

/-! ## A code read through a route -/
/-- The code with each call answered by the routine r. -/
def Code.via (c : Code R E σ) (r : (x : Q) → Prog Q' R' (R x)) : Code R' E σ where
  up z := (c.up z).via r
  commit st o s := (c.commit st o s).via r
  coin m tid L p s := (c.coin m tid L p s).via r
  gate d i κ a s := (c.gate d i κ a s).via r
  lot h x d s := (c.lot h x d s).via r
  fix h u s := (c.fix h u s).via r
  bare h x d s := (c.bare h x d s).via r
  «unseal» h u s := (c.unseal h u s).via r
  test st d o s := (c.test st d o s).via r
  settle m W a s := (c.settle m W a s).via r
  free d j a o s := (c.free d j a o s).via r
  emit j t W s := (c.emit j t W s).via r
  tell m y s := (c.tell m y s).via r
  close m y v l s := (c.close m y v l s).via r
  frees := c.frees
section
variable (r : (x : Q) → Prog Q' R' (R x))
theorem Code.tests_via (c : Code R E σ) (stem L o) : ∀ l s, (c.tests stem L o l s).via r = (c.via r).tests stem L o l s
  | [], _ => rfl
  | _ :: l, s => by simp only [Code.tests, via_bind, via_map, Code.tests_via c stem L o l]; rfl
theorem Code.oracle_via (c : Code R E σ) (m s z) : (c.oracle m s z).via r = (c.via r).oracle m s z := by
  cases z <;> first | exact via_map .. | rfl
theorem Code.alone_via (c : Code R E σ) (P m i W s) : (c.alone P m i W s).via r = (c.via r).alone P m i W s := by
  simp only [Code.alone, via_each, via_ite, via_map, via_pure]; rfl
/-- The rules commute with a route. -/
theorem Code.serve_via (c : Code R E σ) (P) (x : Call E) (s) : (c.serve P x s).via r = (c.via r).serve P x s := by
  obtain ⟨m, s⟩ := s
  cases x
  case ora z => exact (via_map ..).trans (congrArg _ (c.oracle_via r m s z))
  all_goals simp only [Code.serve]
  all_goals
    repeat' split
    all_goals try simp only [via_map, via_bind, via_ite, via_pure, via_elim, Code.tests_via, Code.alone_via, via_digestUp,
      via_streams, via_steer]
    all_goals rfl
end

/-! ## The same for whole layers -/
theorem still_dealing {T : ℕ → j.W → Prop} (less : ∀ k k' w, k ≤ k' → T k' w → T k w) {u : ℕ} (n : ℕ)
    {up : (z : Top) → Prog Q R (z.Ans engine)} {up' : (z : Top) → Prog Q' R' (z.Ans engine)} (h : ∀ z, j.Still T u (up z) (up' z)) :
    j.Still T (3 * u) (dealing n up) (dealing n up') :=
  Judge.Still.mono less (c := 0 + 3 * u) ((Judge.Still.start less h).bind fun _ => (Judge.Still.sample (c := 0) less _).bind (c' := 0)
    fun _ => (Judge.Still.sample (c := 0) less _).bind (c' := 0) fun _ => .pure less _) (by omega)
open Common.Hop Proof.Up
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool)
  {ν : (z : Z) → PMF (V z)} {up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine)} {code : Setting E → Dealt → Code (Two R V) E σ} {s₀ : σ} {ok : σ → Prop}
  {ν' : (z : Z') → PMF (V' z)} {up' : (z : Top) → Prog (Q' ⊕ Z') (Two R' V') (z.Ans engine)} {code' : Setting E → Dealt → Code (Two R' V') E σ'}
  {s₀' : σ'} {ok' : σ' → Prop}
variable (M : Fix Unit R Bool) (M' : Fix Unit R' Bool) (g : (z : Z) → V z) (g' : (z : Z') → V' z) (Rel : View → σ → σ' → M.σ × M'.σ → Prop)
  (ups : ∀ v s s' z, (simJudge (beside g M.host) (beside g' M'.host)).Still (fun _ => Rel v s s') 0 (up z) (up' z))
  (fin : ∀ v s s' t t' (b : Bool) (p : Prop), Rel v s s' (t, t') → M.fin (b && decide (p ∧ ok s)) t ≤ M'.fin (b && decide (p ∧ ok' s')) t')
include ups fin
/-- Two layers over two boxes at fixed tables, from states with the keys κ, where the codes follow each other along Rel. -/
theorem vault_val (κ : Dealt) (follows : Follows (simJudge (beside g M.host) (beside g' M'.host))
      (code (setting F n N C κ) κ) (code' (setting F n N C κ) κ) (fun _ => Rel) .zero)
    (p) (m : Memory E) (s s' t t') (r : Rel m.view s s' (t, t')) :
    val (M.under (vault F n N C rel ν up code s₀ ok) g).host (M.under (vault F n N C rel ν up code s₀ ok) g).fin p ((κ, m, s), t) ≤
    val (M'.under (vault F n N C rel ν' up' code' s₀' ok') g').host (M'.under (vault F n N C rel ν' up' code' s₀' ok') g').fin p ((κ, m, s'), t') := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := vault F n N C rel ν up code s₀ ok; let L' := vault F n N C rel ν' up' code' s₀' ok'
  let Both (a : Dealt × Memory E × σ) (b : Dealt × Memory E × σ') (w : M.σ × M'.σ) : Prop :=
    ∃ m s s', a = (κ, m, s) ∧ b = (κ, m, s') ∧ Rel m.view s s' w
  have last (o a b w) (r : Both a b w) : j.J w (L.last o a) (L'.last o b) fun b b' w => M.fin b w.1 ≤ M'.fin b' w.2 := by
    obtain ⟨m, s, s', rfl, rfl, r⟩ := r
    have u := Judge.Still.forges (j := j) (T := fun _ => Rel m.view s s') (fun _ _ _ _ r => r) (ups _ _ _) κ.keys.table o
      (if rel then m.freed else m.mus) 0 w r
    refine j.map u ?_
    rintro b _ ⟨t, t'⟩ ⟨rfl, r⟩
    have := fin _ s s' t t' b (¬ m.bad) r
    convert this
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
    (start : Rel [] s₀ s₀' (t₀, t₀')) (B) :
    (M.under (vault F n N C rel ν up code s₀ ok) g).worth B ≤ (M'.under (vault F n N C rel ν' up' code' s₀' ok') g').worth B := by
  let j := simJudge (beside g M.host) (beside g' M'.host)
  let L := vault F n N C rel ν up code s₀ ok; let L' := vault F n N C rel ν' up' code' s₀' ok'
  have first : j.J (t₀, t₀') (L.first ()) (L'.first ()) fun a b w =>
      ∃ κ, a = (b.1, κ, .start, s₀) ∧ b.2 = (κ, .start, s₀') ∧ Rel [] s₀ s₀' w := by
    refine j.map (still_dealing (j := j) (T := fun _ => Rel [] s₀ s₀') (fun _ _ _ _ r => r) n (ups _ _ _) 0 (t₀, t₀') start) ?_
    rintro κ _ w ⟨rfl, r⟩
    exact ⟨_, rfl, rfl, r⟩
  refine (first_under M L g _).trans_le (le_of_le_of_eq ?_ (first_under M' L' g' _).symm)
  rw [e, e', avg_pure, avg_pure]
  refine first _ _ ?_
  rintro ⟨_, t⟩ ⟨⟨i, _⟩, t'⟩ ⟨κ, rfl, rfl, r⟩
  exact vault_val F n N C rel M M' g g' Rel ups fin κ (follows _ κ) _ .start _ _ _ _ r
omit ups fin
open Proof.Whole (sided)
/-- Some keys. -/
def Dealt.some : Dealt := ⟨(lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0, 0⟩
/-- The weight of the calls below such a layer. Rel k v s s' n says that n pays for k more. -/
theorem vault_costs {w : Q → ℕ} (ρ : Rates) (Rel : ℕ → View → σ → σ → ℕ → Prop)
    (ups : ∀ v s s' z, (countJudge (sided w 0)).Still (Rel · v s s') ρ.u (up z) (up z))
    (follows : ∀ P κ, Follows (countJudge (sided w 0)) (code P κ) (code P κ) Rel ρ) (start : ∀ k, Rel k [] s₀ s₀ k)
    {B : Caller E} {K : ℕ} (hB : ∀ i, Proof.Whole.Costs ρ.of (B i) K) :
    Proof.Whole.Costs w ((vault F n N C rel ν up code s₀ ok).run B ()) (11 * ρ.u + K) := by
  have less (v s s') : ∀ k k' n : ℕ, k ≤ k' → Rel k' v s s' n → Rel k v s s' n :=
    fun _ _ _ => (follows (setting F n N C .some) .some).less _ _ _ _ _ _
  refine costs_run (vault F n N C rel ν up code s₀ ok) (fun k s n => ∃ s', Rel k s.2.1.view s.2.2 s' n) (b := 8 * ρ.u)
    (fun _ _ s _ l ⟨s', r⟩ => ⟨s', less _ _ _ _ _ _ l r⟩) ?_ ?_ hB () ?_
  · rintro x k s n ⟨s', l⟩
    exact Spent.bind ((follows _ s.1).serve x s.2.1 k s.2.2 s' n l) fun _ _ ⟨b, v⟩ => ⟨b.2.2, v.2.2⟩
  · rintro o s n ⟨s', l⟩
    exact Proof.Whole.costs_map (Spent.costs (Judge.Still.forges (less _ _ _) (ups _ _ _) _ o _ 0 n (by simpa using l)))
  · have := start (8 * ρ.u + K + 3 * ρ.u)
    rw [show 11 * ρ.u + K = 8 * ρ.u + K + 3 * ρ.u by omega]
    exact Spent.bind (still_dealing (less _ _ _) n (ups _ _ _) (8 * ρ.u + K) _ this) fun _ _ ⟨_, v⟩ => ⟨s₀, v.2⟩
end Graupel.Resets.Wide
