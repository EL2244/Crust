import Pingo.Statement.Completes
import Common.Tools.OracleTable

/-! # Pingo, an honest run: what a program can return

`Can H p s a t` says that the program `p` can return `a` and take the state from `s` to `t`, when the relation `H` answers its calls and each
draw lies in its support. `Gives` is the case of one value and no change of state. -/
noncomputable section
namespace Pingo.Honest
open Classical Function Common
variable {Q Q' α β σ τ ι : Type} {R : Q → Type} {R' : Q' → Type}

abbrev Rel (Q : Type) (R : Q → Type) (σ : Type) := (x : Q) → σ → R x → σ → Prop
def Can (H : Rel Q R σ) : Prog Q R α → σ → α → σ → Prop
  | .ret a, s, b, t => b = a ∧ t = s
  | .draw p k, s, b, t => ∃ c ∈ p.support, Can H (k c) s b t
  | .ask x k, s, b, t => ∃ r u, H x s r u ∧ Can H (k r) u b t
variable {H : Rel Q R σ} {s t : σ}
theorem can_pure {a b : α} : Can H (pure a) s b t ↔ b = a ∧ t = s := Iff.rfl
theorem can_bind {p : Prog Q R α} {f : α → Prog Q R β} {b : β} :
    Can H (p >>= f) s b t ↔ ∃ a u, Can H p s a u ∧ Can H (f a) u b t := by
  induction p generalizing s with
  | ret a => exact ⟨fun h => ⟨a, s, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨e, e'⟩, h⟩ => e ▸ e' ▸ h⟩
  | draw p k ih =>
    exact ⟨fun ⟨c, hc, h⟩ => let ⟨a, u, h, h'⟩ := (ih c).1 h; ⟨a, u, ⟨c, hc, h⟩, h'⟩,
      fun ⟨a, u, ⟨c, hc, h⟩, h'⟩ => ⟨c, hc, (ih c).2 ⟨a, u, h, h'⟩⟩⟩
  | ask x k ih =>
    exact ⟨fun ⟨r, v, hc, h⟩ => let ⟨a, u, h, h'⟩ := (ih r).1 h; ⟨a, u, ⟨r, v, hc, h⟩, h'⟩,
      fun ⟨a, u, ⟨r, v, hc, h⟩, h'⟩ => ⟨r, v, hc, (ih r).2 ⟨a, u, h, h'⟩⟩⟩
theorem can_map {p : Prog Q R α} {f : α → β} {b : β} : Can H (f <$> p) s b t ↔ ∃ a, Can H p s a t ∧ b = f a := by
  rw [← bind_pure_comp, can_bind]
  exact ⟨fun ⟨a, _, h, e, e'⟩ => ⟨a, e' ▸ h, e⟩, fun ⟨a, h, e⟩ => ⟨a, t, h, e, rfl⟩⟩
theorem can_sample {p : PMF α} {a : α} : Can H (sample p) s a t ↔ a ∈ p.support ∧ t = s :=
  ⟨fun ⟨_, h, e, e'⟩ => ⟨e ▸ h, e'⟩, fun ⟨h, e⟩ => ⟨a, h, rfl, e⟩⟩
theorem can_draw {p : PMF α} {f : α → Prog Q R β} {b : β} : Can H (sample p >>= f) s b t ↔ ∃ a ∈ p.support, Can H (f a) s b t :=
  Iff.rfl
theorem can_call {x : Q} {r : R x} : Can H (call x) s r t ↔ H x s r t :=
  ⟨fun ⟨_, _, h, e, e'⟩ => e ▸ e' ▸ h, fun h => ⟨r, t, h, rfl, rfl⟩⟩
theorem can_via {H' : Rel Q' R' σ} {h : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R α} {a : α} :
    Can H' (p.via h) s a t ↔ Can (fun x s r t => Can H' (h x) s r t) p s a t := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact exists_congr fun c => and_congr_right fun _ => ih c
  | ask x k ih => exact can_bind.trans (exists₂_congr fun r u => and_congr_right fun _ => ih r)
theorem can_serve {H' : Rel Q' R' τ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {a : α} {u v : τ} :
    Can H' (p.serve h s) u (a, t) v ↔
      Can (fun x (y : σ × τ) r z => Can H' (h x y.1) y.2 (r, z.1) z.2) p (s, u) a (t, v) := by
  induction p generalizing s u with
  | ret a => simp only [Prog.serve, Can, Prod.mk.injEq, and_assoc]
  | draw p k ih => exact exists_congr fun c => and_congr_right fun _ => ih c
  | ask x k ih =>
    exact can_bind.trans ⟨fun ⟨r, w, h, h'⟩ => ⟨r.1, (r.2, w), h, (ih _).1 h'⟩,
      fun ⟨r, w, h, h'⟩ => ⟨(r, w.1), w.2, h, (ih _).2 h'⟩⟩
/-- A host that follows another along a relation on states. -/
theorem Can.follow {H' : Rel Q R τ} {S : σ → τ → Prop} (h : ∀ x s r t u, S s u → H x s r t → ∃ v, H' x u r v ∧ S t v)
    {p : Prog Q R α} {a : α} {u : τ} (c : Can H p s a t) (e : S s u) : ∃ v, Can H' p u a v ∧ S t v := by
  induction p generalizing s u with
  | ret a => exact ⟨u, ⟨c.1, rfl⟩, c.2 ▸ e⟩
  | draw p k ih => obtain ⟨b, hb, c⟩ := c; obtain ⟨v, c, e⟩ := ih b c e; exact ⟨v, ⟨b, hb, c⟩, e⟩
  | ask x k ih =>
    obtain ⟨r, w, hw, c⟩ := c; obtain ⟨w', hw', e⟩ := h _ _ _ _ _ e hw
    obtain ⟨v, c, e⟩ := ih r c e; exact ⟨v, ⟨r, w', hw', c⟩, e⟩
theorem Can.mono {H' : Rel Q R σ} (h : ∀ x s r t, H x s r t → H' x s r t) {p : Prog Q R α} {a : α} (c : Can H p s a t) :
    Can H' p s a t := by
  obtain ⟨v, c, rfl⟩ := c.follow (S := Eq) (fun x s r t u e k => ⟨t, e ▸ h x s r t k, rfl⟩) rfl; exact c
theorem Can.keeps {I : σ → Prop} (h : ∀ x s r t, I s → H x s r t → I t) {p : Prog Q R α} {a : α} (c : Can H p s a t) (e : I s) :
    I t := by
  obtain ⟨_, -, e⟩ := c.follow (H' := fun _ _ _ _ => True) (S := fun s (_ : Unit) => I s)
    (fun x s r t _ e k => ⟨(), trivial, h x s r t e k⟩) (u := ()) e; exact e
theorem mem_lawWith {h : (x : Q) → σ → PMF (R x × σ)} {p : Prog Q R α} {a : α} :
    (a, t) ∈ (lawWith h p s).support ↔ Can (fun x s r t => (r, t) ∈ (h x s).support) p s a t := by
  induction p generalizing s with
  | ret a => simp [lawWith, Can]
  | draw p k ih => exact (PMF.mem_support_bind_iff ..).trans (exists_congr fun c => and_congr_right fun _ => ih c)
  | ask x k ih =>
    exact (PMF.mem_support_bind_iff ..).trans ⟨fun ⟨r, h, h'⟩ => ⟨r.1, r.2, h, (ih _).1 h'⟩,
      fun ⟨r, u, h, h'⟩ => ⟨(r, u), h, (ih _).2 h'⟩⟩
/-- Fixed functions as a relation. -/
def fix (g : (x : Q) → R x) : Rel Q R Unit := fun x _ r _ => r = g x
theorem mem_fixed {g : (x : Q) → R x} {p : Prog Q R α} {a : α} : a ∈ (fixed g p).support ↔ Can (fix g) p () a () := by
  induction p with
  | ret a => simp [fixed, Can]
  | draw p k ih => exact (PMF.mem_support_bind_iff ..).trans (exists_congr fun c => and_congr_right fun _ => ih c)
  | ask x k ih => exact (ih _).trans ⟨fun h => ⟨_, (), rfl, h⟩, fun ⟨_, _, e, h⟩ => by cases e; exact h⟩

/-! ## One value -/
theorem eq_pure {p : PMF α} {v : α} (h : ∀ a ∈ p.support, a = v) : p = pure v := by
  have e : p.support = {v} := Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨p.support_nonempty, h⟩
  ext a
  by_cases k : a = v
  · subst k; rw [(PMF.apply_eq_one_iff _ _).2 e]; exact (PMF.pure_apply_self _).symm
  · rw [(PMF.apply_eq_zero_iff _ _).2 (by rw [e]; exact k)]; exact (PMF.pure_apply_of_ne _ _ k).symm
def Gives (H : Rel Q R σ) (p : Prog Q R α) (s : σ) (v : α) : Prop := ∀ a t, Can H p s a t ↔ a = v ∧ t = s
namespace Gives
variable {p : Prog Q R α} {v : α}
theorem pure (a : α) : Gives H (pure a) s a := fun _ _ => can_pure
theorem seq (h : Gives H p s v) {f : α → Prog Q R β} {b : β} : Can H (p >>= f) s b t ↔ Can H (f v) s b t :=
  can_bind.trans ⟨fun ⟨_, _, c, c'⟩ => by obtain ⟨rfl, rfl⟩ := (h _ _).1 c; exact c', fun c => ⟨v, s, (h _ _).2 ⟨rfl, rfl⟩, c⟩⟩
theorem bind (h : Gives H p s v) {f : α → Prog Q R β} {w : β} (h' : Gives H (f v) s w) : Gives H (p >>= f) s w :=
  fun _ _ => h.seq.trans (h' _ _)
theorem map (h : Gives H p s v) (f : α → β) : Gives H (f <$> p) s (f v) := by
  rw [← bind_pure_comp]; exact h.bind (pure _)
theorem as (h : Gives H p s v) {w : α} (e : v = w) : Gives H p s w := e ▸ h
theorem ite {c : Prop} [Decidable c] {p' : Prog Q R α} {v' : α} (h : c → Gives H p s v) (h' : ¬ c → Gives H p' s v') :
    Gives H (if c then p else p') s (if c then v else v') := by
  split_ifs with e; exacts [h e, h' e]
theorem each {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} (h : ∀ i, Gives H (f i) s (v i)) : Gives H (each n f) s v := by
  induction n with
  | zero => exact (pure _).as (Subsingleton.elim _ _)
  | succ n ih => exact (h 0).bind ((ih fun i => h i.succ).bind ((pure _).as (Fin.cons_self_tail v)))
theorem every [Fintype ι] {f : ι → Prog Q R α} {v : ι → α} (h : ∀ i, Gives H (f i) s (v i)) : Gives H (every f) s v :=
  ((each fun n => h _).map _).as (funext fun i => by simp)
theorem below {n : Serial} {z : α} {f : Serial → Prog Q R α} {v : Serial → α} (h : ∀ k < n, Gives H (f k) s (v k)) :
    Gives H (below n z f) s fun k => if k < n then v k else z :=
  ((each fun k : Fin n.val => h (k.castLE n.2.le) k.2).map _).as (funext fun k => by
    by_cases e : k < n
    · rw [if_pos e, dif_pos (show k.val < n.val from e)]; rfl
    · rw [if_neg e, dif_neg (show ¬ k.val < n.val from e)])
/-- A program on fixed functions, under a host that gives their values. -/
theorem via {H' : Rel Q' R' σ} {h : (x : Q) → Prog Q' R' (R x)} {g : (x : Q) → R x} (hg : ∀ x, Gives H' (h x) s (g x))
    (hp : Gives (fix g) p () v) : Gives H' (p.via h) s v := by
  have key : ∀ (p : Prog Q R α) a t, Can H' (p.via h) s a t ↔ Can (fix g) p () a () ∧ t = s := fun p a t => by
    induction p with
    | ret a => exact ⟨fun h => ⟨⟨h.1, rfl⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    | draw p k ih =>
      exact ⟨fun ⟨c, hc, h⟩ => ⟨⟨c, hc, ((ih c).1 h).1⟩, ((ih c).1 h).2⟩, fun ⟨⟨c, hc, h⟩, e⟩ => ⟨c, hc, (ih c).2 ⟨h, e⟩⟩⟩
    | ask x k ih =>
      exact ((hg x).seq.trans (ih _)).trans (and_congr_left' ⟨fun h => ⟨_, (), rfl, h⟩, fun ⟨_, _, e, h⟩ => by cases e; exact h⟩)
  intro a t; rw [key, hp]; simp
theorem call {g : (x : Q) → R x} (x : Q) : Gives (fix g) (call x) () (g x) := fun _ _ => can_call.trans (by simp [fix])
theorem fixed {g : (x : Q) → R x} (h : Gives (fix g) p () v) : fixed g p = Pure.pure v :=
  eq_pure fun _ m => ((h _ _).1 (mem_fixed.1 m)).1
theorem of_fixed {g : (x : Q) → R x} (h : Common.fixed g p = Pure.pure v) : Gives (fix g) p () v :=
  fun a _ => mem_fixed.symm.trans (by rw [h]; simp [Pure.pure])
theorem mapM {f : α → Prog Q R β} {l : List α} {w : β} (h : ∀ a ∈ l, Gives H (f a) s w) : Gives H (l.mapM f) s (l.map fun _ => w) := by
  induction l with
  | nil => exact pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a List.mem_cons_self).bind ((ih fun b hb => h b (List.mem_cons_of_mem _ hb)).bind (pure _))
end Gives

/-! ## Rows of actions that leave each other alone -/
theorem Can.each {n : ℕ} {f : Fin n → Prog Q R α} {Pre : Fin n → σ → Prop} {Post : Fin n → α → σ → Prop} {L : σ → σ → Prop}
    (refl : ∀ s, L s s) (trans : ∀ s t u, L s t → L t u → L s u)
    (h : ∀ i s a t, Pre i s → Can H (f i) s a t →
      Post i a t ∧ L s t ∧ ∀ j, j ≠ i → (Pre j s → Pre j t) ∧ ∀ b, Post j b s → Post j b t)
    {v : Fin n → α} (c : Can H (each n f) s v t) (pre : ∀ i, Pre i s) : (∀ i, Post i (v i) t) ∧ L s t := by
  suffices k : ∀ K : σ → Prop, (∀ i s a t, Pre i s → Can H (f i) s a t → K s → K t) → K s → K t ∧ (∀ i, Post i (v i) t) ∧ L s t from
    (k (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) trivial).2
  induction n generalizing s with
  | zero => intro K _ k; obtain ⟨-, rfl⟩ := c; exact ⟨k, fun i => i.elim0, refl _⟩
  | succ n ih =>
    intro K hK k
    obtain ⟨a, u, c₀, c'⟩ := can_bind.1 c
    obtain ⟨w, _, c', rfl, rfl⟩ := can_bind.1 c'
    obtain ⟨p0, l0, o⟩ := h 0 _ _ _ (pre 0) c₀
    obtain ⟨⟨k', p0'⟩, ps, l⟩ := ih (Pre := fun i => Pre i.succ) (Post := fun i => Post i.succ)
      (fun i s a t p c => let ⟨x, y, z⟩ := h _ s a t p c; ⟨x, y, fun j e => z _ fun e' => e (Fin.succ_injective _ e')⟩) c'
      (fun i => (o _ (Fin.succ_ne_zero i)).1 (pre _)) (fun s => K s ∧ Post 0 a s)
      (fun i s b t p c k => ⟨hK _ s b t p c k.1, ((h _ s b t p c).2.2 0 (Fin.succ_ne_zero i).symm).2 _ k.2⟩)
      ⟨hK _ _ _ _ (pre 0) c₀ k, p0⟩
    exact ⟨k', fun i => Fin.cases p0' ps i, trans _ _ _ l0 l⟩
theorem Can.every [Fintype ι] {f : ι → Prog Q R α} {Pre : ι → σ → Prop} {Post : ι → α → σ → Prop} {L : σ → σ → Prop}
    (refl : ∀ s, L s s) (trans : ∀ s t u, L s t → L t u → L s u)
    (h : ∀ i s a t, Pre i s → Can H (f i) s a t →
      Post i a t ∧ L s t ∧ ∀ j, j ≠ i → (Pre j s → Pre j t) ∧ ∀ b, Post j b s → Post j b t)
    {v : ι → α} (c : Can H (every f) s v t) (pre : ∀ i, Pre i s) : (∀ i, Post i (v i) t) ∧ L s t := by
  obtain ⟨w, c₀, rfl⟩ := can_map.1 c
  obtain ⟨p, l⟩ := c₀.each (Pre := fun n => Pre ((Fintype.equivFin ι).symm n)) (Post := fun n => Post ((Fintype.equivFin ι).symm n))
    refl trans (fun i s a t p c => let ⟨x, y, z⟩ := h _ s a t p c
      ⟨x, y, fun j e => z _ fun e' => e ((Fintype.equivFin ι).symm.injective e')⟩) fun _ => pre _
  exact ⟨fun i => by simpa using p (Fintype.equivFin ι i), l⟩
theorem Can.below {n : Serial} {z : α} {f : Serial → Prog Q R α} {Pre : Serial → σ → Prop} {Post : Serial → α → σ → Prop} {L : σ → σ → Prop}
    (refl : ∀ s, L s s) (trans : ∀ s t u, L s t → L t u → L s u)
    (h : ∀ i < n, ∀ s a t, Pre i s → Can H (f i) s a t →
      Post i a t ∧ L s t ∧ ∀ j, j ≠ i → (Pre j s → Pre j t) ∧ ∀ b, Post j b s → Post j b t)
    {v : Serial → α} (c : Can H (below n z f) s v t) (pre : ∀ i < n, Pre i s) :
    (∀ i < n, Post i (v i) t) ∧ (∀ i, ¬ i < n → v i = z) ∧ L s t := by
  obtain ⟨w, c₀, rfl⟩ := can_map.1 c
  obtain ⟨p, l⟩ := c₀.each (Pre := fun k => Pre (k.castLE n.2.le)) (Post := fun k => Post (k.castLE n.2.le))
    refl trans (fun i s a t p c => let ⟨x, y, z⟩ := h _ i.2 s a t p c
      ⟨x, y, fun j e => z _ fun e' => e (Fin.castLE_injective _ e')⟩) fun k => pre _ k.2
  exact ⟨fun i e => by
    dsimp only; rw [dif_pos (show i.val < n.val from e)]; exact p ⟨i, e⟩,
    fun i e => dif_neg (show ¬ i.val < n.val from e), l⟩

/-! ## Random oracles and tables -/
theorem of_random {ν : (x : Q) → PMF (R x)} {g : (x : Q) → R x} {p : Prog Q R α} {a : α} {T T' : Tab R}
    (c : (a, T') ∈ (lawWith (ro ν) p T).support) (e : ∀ z v, T' z = some v → g z = v) : a ∈ (fixed g p).support := by
  rw [mem_lawWith] at c; rw [mem_fixed]
  induction p generalizing T with
  | ret a => exact ⟨c.1, rfl⟩
  | draw p k ih => obtain ⟨b, hb, c⟩ := c; exact ⟨b, hb, ih b c⟩
  | ask x k ih =>
    obtain ⟨r, u, hr, c⟩ := c
    refine ⟨r, (), (e x r (c.keeps (I := fun T => T x = some r) (fun y s v t k m => ?_) ?_)).symm, ih r c⟩
    · obtain ⟨m, m'⟩ := mem_ro ν m
      dsimp only at m m'; subst m
      by_cases q : x = y
      · subst q; rw [update_self, m' _ k]
      · rw [update_of_ne q, k]
    · rw [show u = _ from (mem_ro ν hr).1, update_self]
theorem tables : Tables := fun _ _ _ _ _ c e => of_random c e
/-- A run at a table whose values can be drawn is a run on random oracles. -/
theorem to_random {ν : (x : Q) → PMF (R x)} {g : (x : Q) → R x} (hg : ∀ x, g x ∈ (ν x).support) {p : Prog Q R α} {a : α}
    (c : a ∈ (fixed g p).support) : a ∈ ((Env.random ν).law p).support := by
  obtain ⟨T, c, -⟩ := (mem_fixed.1 c).follow (H' := fun x s r t => (r, t) ∈ (ro ν x s).support)
    (S := fun _ T => ∀ z v, T z = some v → g z = v) (u := fun _ => none) (fun x _ r _ T e k => by
      cases k
      rcases h : T x with _ | v
      · refine ⟨update T x (some (g x)), by rw [ro_none ν h]; exact (PMF.mem_support_map_iff ..).2 ⟨_, hg x, rfl⟩, fun z v => ?_⟩
        by_cases q : z = x
        · subst q; simp
        · rw [update_of_ne q]; exact e z v
      · exact ⟨T, by rw [ro_some ν h, e x v h]; simp, e⟩) (by simp)
  exact (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl,
    (PMF.mem_support_map_iff ..).2 ⟨(a, T), mem_lawWith.2 c, rfl⟩⟩
attribute [irreducible] Can
end Pingo.Honest
