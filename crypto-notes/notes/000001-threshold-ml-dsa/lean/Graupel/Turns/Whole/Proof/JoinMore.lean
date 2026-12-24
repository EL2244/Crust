import Graupel.Turns.Whole.Proof.JoinAdd
/-! Graupel with tokens, from ideal pads to stored shares: general steps of the invariant. -/
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens.Ground
open Classical Finset Function Graupel.Proof.Games Graupel.Proof.Two.Up.Tokens
open Graupel.Proof.Sign (Caps Name)
open Graupel.Proof.Two.Sign (Engine)
variable {E : Engine} {S : Setup E} {C : Caps} {G : Ground C S} {s s' s'' : Memory S} {w w' w'' : World C S} {r n : ℕ} {i : Fin 56}
  {B : Fixed S} {W W' : Content S} {a : At S} {x y : Input S} {j k : Graupel.Party} {u v : Pads} {h₀ : Option (Commit.Handle (seals C E))}

theorem send_sent (y k) : (w.send x a u v).sent y k = if y = x ∧ k = a.party then some (a.run, u) else w.sent y k := by
  by_cases e : y = x <;> by_cases e' : k = a.party <;> simp [World.send, Late.note, e, e']
theorem send_memo (y k) : (w.send x a u v).memo y k =
    if y = x ∧ k = a.party then some (u - v) else w.memo y k := by
  by_cases e : y = x <;> by_cases e' : k = a.party <;> simp [World.send, e, e']
theorem send_keeps (n : w.sent x a.party = none) (y k z) (e : w.sent y k = some z) :
    (w.send x a u v).sent y k = some z ∧ (w.send x a u v).memo y k = w.memo y k := by
  have : ¬ (y = x ∧ k = a.party) := fun o => by simp [o.1, o.2, n] at e
  rw [send_sent, send_memo, if_neg this, if_neg this]; exact ⟨e, rfl⟩
theorem send_other {y k} (e : ¬ (y = x ∧ k = a.party)) :
    (w.send x a u v).sent y k = w.sent y k ∧ (w.send x a u v).memo y k = w.memo y k :=
  ⟨(send_sent ..).trans (if_neg e), (send_memo ..).trans (if_neg e)⟩
theorem grow_send (m : Later s s') (n : w.sent x a.party = none) (t l) :
    G.Grow none s s' w { w.send x a u v with t := t, read := l } :=
  ⟨m, .refl, List.subset_cons_self .., List.Subset.refl _, send_keeps n, fun _ _ _ _ => id,
    fun _ _ _ e _ => ⟨e, rfl, rfl⟩, fun _ _ _ => id⟩
theorem Grow.trans (g : G.Grow none s s' w w') (g' : G.Grow none s' s'' w' w'') (q : w''.lots = w.lots) : G.Grow none s s'' w w'' :=
  ⟨⟨fun _ _ _ e => g'.holds _ _ _ (g.holds _ _ _ e), fun _ _ => (g.rank ..).trans (g'.rank ..), List.Subset.trans g.log g'.log,
    fun _ _ e => g'.tasks _ _ (g.tasks _ _ e)⟩, q ▸ .refl,
    List.Subset.trans g.asked g'.asked, List.Subset.trans g.shown g'.shown, fun _ _ _ e => let a := g.sent _ _ _ e; let b := g'.sent _ _ _ a.1
      ⟨b.1, b.2.trans a.2⟩, fun _ _ _ _ e => g'.content _ _ _ _ (g.content _ _ _ _ e), fun _ _ _ e n =>
      let a := g.still _ _ _ e n; let b := g'.still _ _ _ a.1 n; ⟨b.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩,
    fun _ _ _ e => g'.has _ _ _ (g.has _ _ _ e)⟩
theorem Grow.pad (g : G.Grow h₀ s s' w w') (z : G.Padded s w)
    (a : ∀ y k, (w'.sent y k = w.sent y k ∧ w'.memo y k = w.memo y k) ∨ ∃ r u, w'.sent y k = Option.some (r, u) ∧ G.Sent s' w' y k r u)
    (b : ∀ B i k W, w'.content B i k = Option.some W → w.content B i k = Option.some W ∨ (w'.sent (.w B i) k).isSome ∧ W.toFixed = B ∧
      (k, W) ∈ s'.log ∧ ∃ h c y, (W.reply i).2 k = Option.some c ∧ w'.lots.stage h = .opened (.w (B.rid G.N) i k) (c, y)) :
    G.Padded s' w' :=
  ⟨fun y k e => (a y k).elim (fun o => o.2 ▸ z.memo y k (o.1 ▸ e)) fun ⟨_, _, o, _⟩ => by simp [o] at e,
    fun y k r u e => (a y k).elim (fun o => g.sends (o.1 ▸ e) (z.sent y k r u (o.1 ▸ e))) fun ⟨_, _, o, p⟩ => by
      cases o.symm.trans e; exact p, fun B i k W e => (b B i k W e).elim (g.contents z) id⟩
theorem all_sent (e : ∀ k ∈ y.hon G.R, ((w.send x a u v).sent y k).isSome) :
    (∀ k ∈ y.hon G.R, (w.sent y k).isSome) ∨ y = x ∧ w.Last G.R x a.party := by
  by_cases o : y = x
  · subst o; exact .inr ⟨rfl, fun k m => by simpa [send_sent, ne_of_mem_erase m] using e k (mem_of_mem_erase m)⟩
  · exact .inl fun k m => by simpa [send_sent, o] using e k m
theorem cells_nodup {M : Moment} (o : Use) (h : ∀ k ∈ M.set \ G.R.bad r, s.Holds (M.who k) k B) :
    (cells (G.R.at r) M o).Nodup :=
  List.nodup_reverse.2 (List.nodup_ofFn.2 fun b b' e => (orderEmbOfFin _ rfl).injective
    (holds_same (h _ (orderEmbOfFin_mem _ rfl b)) ((congrArg (s.Holds ·.1 _ B) e).mpr (h _ (orderEmbOfFin_mem _ rfl b')))).1)
theorem Grow.more (g : G.Grow h₀ s s' w w') (z : G.Drawn s w) {l : List Draws} (e : w'.read = l ++ w.read) (d : l.Nodup)
    (m : ∀ c ∈ l, ¬ G.Read s w c ∧ G.Read s' w' c) : G.Drawn s' w' :=
  ⟨e ▸ List.nodup_append.2 ⟨d, z.once, fun c u _ v t => (m c u).1 (t ▸ z.read _ v)⟩,
    fun c u => (List.mem_append.1 (e ▸ u)).elim (fun u => (m c u).2) fun u => g.reads (z.read c u)⟩
theorem Grow.noise (g : G.Grow h₀ s s' w w') {st m} (h : s.Holds r k B) (o : ¬ s.All G.R B i (Up.Tokens.Use.noise st m).rank)
    (o' : s'.All G.R B i (Up.Tokens.Use.noise st m).rank) : ¬ G.Read s w (r, i, .noise st m) ∧ G.Read s' w' (r, i, .noise st m) :=
  ⟨fun ⟨_, _, a, b⟩ => o ((holds_same h a).2 ▸ b), k, B, g.holds _ _ _ h, o'⟩
theorem Grow.draws (g : G.Grow h₀ s s' w w') (z : G.Drawn s w) {M : Moment} {st m}
    (e : w'.read = cells (G.R.at r) M (.noise st m) ++ w.read) (h : ∀ k ∈ M.set \ G.R.bad r, s.Holds (M.who k) k B) (t : M.τ.2 = i)
    (o : ¬ s.All G.R B i (Up.Tokens.Use.noise st m).rank) (o' : s'.All G.R B i (Up.Tokens.Use.noise st m).rank) : G.Drawn s' w' :=
  g.more z e (cells_nodup _ h) fun c u => by obtain ⟨k, u', rfl⟩ := mem_cells u; exact t ▸ g.noise (h k u') o o'
theorem Inv.all (z : G.Inv s w) (m : Later s s') (l : w.Last G.R x j) (e : s.Holds r j x.batch) (o : x.rank ≤ (s'.tries r x.i).rank) :
    s'.All G.R x.batch x.i x.rank := fun k u => by
  by_cases t : k = j
  · exact ⟨r, t ▸ m.holds _ _ _ e, o⟩
  · obtain ⟨⟨r', y⟩, v⟩ := Option.isSome_iff_exists.1 (l k (mem_erase.2 ⟨t, u⟩))
    obtain ⟨-, -, h1, h2, -⟩ := z.padded.sent _ _ _ _ v
    exact ⟨r', m.holds _ _ _ h1, h2.trans (m.rank ..)⟩
theorem Inv.full (nm : Names) (z : G.Inv s w) (f : G.Full w W i) (f' : G.Full w W' i) (n : (W.hon G.R).Nonempty) (n' : (W'.hon G.R).Nonempty)
    (e : W.rid G.N = W'.rid G.N) : W = W' := by
  have asked {W : Content S} (f : G.Full w W i) (n : (W.hon G.R).Nonempty) : .w W.toFixed i ∈ w.asked := by
    obtain ⟨k, m⟩ := n
    obtain ⟨⟨r, y⟩, v⟩ := Option.isSome_iff_exists.1 (z.padded.content _ _ _ _ (f k m)).1
    exact (z.padded.sent _ _ _ _ v).1
  rcases nm E S G.N (.w W.toFixed i) (.w W'.toFixed i) (by simp only [Input.name, e]) with t | t
  · obtain ⟨k, m⟩ := n
    have t := (Input.w.inj t).1
    exact Option.some.inj ((f k m).symm.trans (t ▸ f' k (t ▸ m)))
  · exact (z.alive.1 _ (asked f n) _ (asked f' n') t).elim
theorem Inv.moved (nm : Names) (z : G.Inv s w) (g : G.Grow none s s' w w') (f : G.Full w W i) (n : (W.hon G.R).Nonempty) {y}
    (e : w'.t.stage = update w.t.stage (W.rid G.N, i) y) (eu : w'.t.used = w.t.used) (em : w'.t.mus = w.t.mus)
    (ec : w'.t.crew = w.t.crew) (cl : ∀ τ, τ ≠ (W.rid G.N, i) → w'.t.cleared τ = w.t.cleared τ)
    (ts : ∀ τ k, (τ, k) ∈ w'.t.tested → (τ, k) ∈ w.t.tested ∨
      τ = (W.rid G.N, i) ∧ ∃ r, s'.Holds r k W.toFixed ∧ 7 ≤ (s'.tries r i).rank)
    (e1 : w'.content = w.content) (e2 : w'.base = w.base) (p : G.Staged s' w' W i y) (p' : G.Crewed w' W i)
    (o : ∀ W' ρ i' ct, (∀ k ∈ W'.hon G.R, (w'.sent (.l W' ρ i' ct) k).isSome) →
      (∀ k ∈ W'.hon G.R, (w.sent (.l W' ρ i' ct) k).isSome) ∨ W' = W ∧ i' = i)
    (o' : ∀ (a : At S) W' ρ o ls k, (w'.sent (a.onZ G.T W' ρ o ls) k).isSome →
      (w.sent (a.onZ G.T W' ρ o ls) k).isSome ∨ W' = W ∧ a.i = i) : G.Boxed s' w' := by
  have old : w.t.stage (W.rid G.N, i) ≠ .new := fun t => by have := z.boxed.staged W i n f; rw [t] at this; exact this
  have new (τ) : w'.t.stage τ ≠ .new ↔ w.t.stage τ ≠ .new := by
    rw [e]; by_cases t : τ = (W.rid G.N, i)
    · subst t; simp only [update_self]; exact iff_of_true (fun t => by rw [t] at p; exact p) old
    · simp only [update_of_ne t]
  have split {W' i'} (n' : (W'.hon G.R).Nonempty) (f' : G.Full w' W' i') :
      G.Full w W' i' ∧ ((W' = W ∧ i' = i) ∨ (W'.rid G.N, i') ≠ (W.rid G.N, i)) := by
    have f'' : G.Full w W' i' := by simpa only [Full, e1] using f'
    refine ⟨f'', or_iff_not_imp_right.2 fun t => ?_⟩
    obtain ⟨t', rfl⟩ := Prod.mk.inj (not_not.1 t)
    exact ⟨z.full nm f'' f n' n t', rfl⟩
  refine ⟨fun W' i' n' f' => ?_, fun τ t => g.begins z.boxed ((new τ).1 t), fun _ m => g.uses z.boxed (fun _ _ _ => e2 ▸ rfl) (eu ▸ m),
    eu ▸ g.counts z.boxed, fun mu m => g.signed (z.boxed.mus mu (em ▸ m)), fun W' i' n' f' => ?_, fun τ k m => ?_⟩
  · obtain ⟨f'', ⟨rfl, rfl⟩ | t⟩ := split n' f' <;> rw [e]
    · simpa using p
    · simp only [update_of_ne t]
      exact g.staged (z.boxed.staged W' i' n' f'') fun ρ ct u => (o _ _ _ _ u).resolve_right fun v => t (by rw [v.1, v.2])
  · obtain ⟨f'', ⟨rfl, rfl⟩ | t⟩ := split n' f'
    · exact p'
    · have c := z.boxed.crewed W' i' n' f''
      exact ⟨g.crew c (ec ▸ rfl), fun k a ρ o ls u l v => cl _ t ▸ c.2 k a ρ o ls u l
        ((o' _ _ _ _ _ _ v).resolve_right fun v => t (by rw [v.1, ← u, v.2]))⟩
  · rcases ts τ k m with m | ⟨rfl, r, a, b⟩
    exacts [g.tests z.boxed m, ⟨W, r, rfl, g.full f, a, b⟩]
theorem Inv.moves (nm : Names) (z : G.Inv s w) (g : G.Grow none s s' w w') (f : G.Full w W i) (n : (W.hon G.R).Nonempty) {y}
    (e : w'.t = w.t.set (W.rid G.N, i) y) (e1 : w'.content = w.content) (e2 : w'.base = w.base) (p : G.Staged s' w' W i y)
    (o : ∀ W' ρ i' ct, (∀ k ∈ W'.hon G.R, (w'.sent (.l W' ρ i' ct) k).isSome) →
      (∀ k ∈ W'.hon G.R, (w.sent (.l W' ρ i' ct) k).isSome) ∨ W' = W ∧ i' = i)
    (o' : ∀ x k, x.rank = 7 → (w'.sent x k).isSome → (w.sent x k).isSome) : G.Boxed s' w' :=
  z.moved nm g f n (e ▸ rfl) (e ▸ rfl) (e ▸ rfl) (e ▸ rfl) (fun _ _ => e ▸ rfl) (fun _ _ m => .inl (by rwa [e] at m)) e1 e2 p
    (g.crewed (z.boxed.crewed W i n f) (e ▸ rfl) (e ▸ rfl) fun _ _ _ _ _ _ => o' _ _ onZ_rank) o fun _ _ _ _ _ _ v => .inl (o' _ _ onZ_rank v)
theorem send_low (l : x.rank < 7) (y k) (e : y.rank = 7) (h : ((w.send x a u v).sent y k).isSome) : (w.sent y k).isSome := by
  rwa [(send_other fun t => by rw [t.1] at e; omega).1] at h
end Graupel.Proof.Two.Whole.Wide.Tokens.Ground
