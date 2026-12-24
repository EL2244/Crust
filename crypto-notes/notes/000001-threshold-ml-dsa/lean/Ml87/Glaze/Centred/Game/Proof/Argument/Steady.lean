import Ml87.Glaze.Centred.Game.Proof.Argument.StepsBase
-- A copy of `Glaze.Centred.Game.Proof.Argument.Steady` at the constants of ML-DSA-87.
/-! # With no unlucky draw the board agrees -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
variable {Γ : Setting} {α β : Type} {C : Finset (Party Γ.ρ)}

/-! ## The board -/
theorem binds_bound_ne {z : Ideal Γ} {r r' : Root Γ} (c e) (h : r' ≠ r) : (binds z r c e).bound r' = z.bound r' := update_of_ne h _ _
theorem binds_bound (z : Ideal Γ) (r : Root Γ) (c e) : (binds z r c e).bound r = (z.bound r).or (some (some (c, e))) := update_self ..
theorem binds_keeps {z : Ideal Γ} {r' : Root Γ} {y} (r c e) (h : z.bound r' = some y) : (binds z r c e).bound r' = some y := by
  by_cases k : r' = r
  · subst k; rw [binds_bound, h]; rfl
  · rw [binds_bound_ne c e k, h]
theorem notes_bound (z : Ideal Γ) (c r s radius) : (notes C z c r s radius).bound = z.bound := by unfold notes; split <;> rfl
theorem notes_keeps {z : Ideal Γ} {y} (c r s radius) (h : z.proved y ≠ none) : (notes C z c r s radius).proved y ≠ none := by
  unfold notes; split
  · show update z.proved _ _ y ≠ none
    rw [update_apply]; split <;> simp [h]
  · exact h
theorem notes_takes {z : Ideal Γ} {c r s radius} (h : Takes C z c r s radius) : (notes C z c r s radius).proved (r, s.shown) ≠ none := by
  rw [notes, if_pos h]; simp

/-- The root is that of an honest pool. -/
def Rooted (g : Ghost Γ) (r : Root Γ) : Prop := ∃ m e, g.faked (r.1, r.2.1) = some (m, e) ∧ m.tree.top = r.2.2
variable (C) in
/-- The invariant of the game. -/
structure Holds (n : Noted Γ) (g : Ghost Γ) (s : Lab Γ) : Prop where
  tidy : Tidy C s
  agrees : ¬ g.differs
  pools : ∀ id i m e, g.faked (id, i) = some (m, e) → i ∉ C ∧ (id, i) ∈ n.committed ∧ n.size id = some m.B ∧ Stands s id i m ∧
    g.board.bound (id, i, m.tree.top) = some (some (some i, upTo m.B.size e)) ∧
    ∀ b x, s.done (id, i, b) = some x → g.board.proved ((id, i, m.tree.top), x.1) ≠ none
  done : ∀ b x, s.done b = some x → b ∈ n.proved ∧ (b.1, b.2.1) ∈ n.committed
  seen : ∀ r y, g.board.bound r = some y → narrow r.2.2 ∈ s.known ∧ (Rooted g r ∨ ∃ e, g.found r = some e ∧ y = some (none, e))
  found : ∀ r e, g.found r = some e → (∃ y, g.board.bound r = some y) ∧ ∃ B, n.size r.1 = some B ∧ (r.2.1 ∈ C → e = pulled s r B)
  accepted : ∀ r ∈ n.accepted, ∃ e, g.found r = some e

theorem size_keeps {f : B32 → Option Shape} {id id' : B32} {B B' : Shape} (h : ∀ B' ∈ f id, B' = B) (k : f id' = some B') :
    update f id (some B) id' = some B' := by
  by_cases e : id' = id
  · subst e; rw [update_self, h B' k]
  · rw [update_of_ne e, k]

variable {n : Noted Γ} {g : Ghost Γ} {s s' : Lab Γ} {cap : ℕ}
/-- The invariant stays when only the tables grow. -/
theorem Holds.grow (hY : Stays) (h : Holds C n g s) (t : Tidy C s') (e : Extends C s s') (d : s'.done = s.done) : Holds C n g s' where
  tidy := t
  agrees := h.agrees
  pools id i m v k := by
    obtain ⟨a, b, c, u, w, x⟩ := h.pools id i m v k
    exact ⟨a, b, c, e.stands u, w, d ▸ x⟩
  done := d ▸ h.done
  seen r y k := ⟨e.known (h.seen r y k).1, (h.seen r y k).2⟩
  found r v k := by
    obtain ⟨⟨y, a⟩, B, b, c⟩ := h.found r v k
    exact ⟨⟨y, a⟩, B, b, fun u => (c u).trans (hY Γ C s s' r B h.tidy e u (h.seen r y a).1).symm⟩
  accepted := h.accepted

theorem Holds.commit (hY : Stays) (hP : Pools) (h : Holds C n g s) {id i B e} (a : n.Allows C cap (.commit id i B e))
    {y : Dig × Ghost Γ} (go : Goes s (runLow C n (.commit id i B e) g) y s') : Holds C (n.after (.commit id i B e)) y.2 s' := by
  replace go := goes_map.1 go; obtain ⟨m, go, rfl⟩ := go
  obtain ⟨honest, new, pos, K, -, -, size, -⟩ := a
  obtain ⟨t, ex, d, hB, st, fresh, shown⟩ := hP Γ C s s' id i B m (by omega) h.tidy honest pos go
  have h' := h.grow hY t ex d
  have free : g.board.bound (id, i, m.tree.top) = none := by
    rcases k : g.board.bound (id, i, m.tree.top) with _ | y
    · rfl
    · exact absurd (h.seen _ y k).1 fresh
  refine ⟨t, h.agrees, fun id' i' m' e' k => ?_, fun b x k => ⟨(h'.done b x k).1, .inr (h'.done b x k).2⟩, fun r y k => ?_, fun r v k => ?_,
    h.accepted⟩
  · by_cases same : (id', i') = (id, i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      obtain ⟨rfl, rfl⟩ : m = m' ∧ e = e' := by simpa using k
      refine ⟨honest, .inl rfl, hB ▸ update_self .., st, ?_, fun b x k => absurd (h'.done _ x k).2 new⟩
      show (binds _ _ _ _).bound _ = _
      rw [binds_bound, free, hB]; rfl
    · obtain ⟨a, b, c, u, w, x⟩ := h'.pools id' i' m' e' ((update_of_ne same _ _).symm.trans k)
      exact ⟨a, .inr b, size_keeps size c, u, binds_keeps _ _ _ w, x⟩
  · by_cases same : r = (id, i, m.tree.top)
    · subst same; exact ⟨shown, .inl ⟨m, e, update_self .., rfl⟩⟩
    · obtain ⟨a, b⟩ := h'.seen r y ((binds_bound_ne _ _ same).symm.trans k)
      refine ⟨a, b.imp_left fun ⟨m', e', u, w⟩ => ⟨m', e', (update_of_ne ?_ _ _).trans u, w⟩⟩
      exact fun c => new (c ▸ (h.pools _ _ _ _ u).2.1)
  · obtain ⟨⟨y, a⟩, B', b, c⟩ := h'.found r v k
    exact ⟨⟨y, binds_keeps _ _ _ a⟩, B', size_keeps size b, c⟩

theorem Holds.accept (hY : Stays) (hS : Steps) (hL : Looks) (h : Holds C n g s) {r B} (a : n.Allows C cap (.accept r B))
    {y : Unit × Ghost Γ} (go : Goes s (runLow C n (.accept r B) g) y s') : Holds C (n.after (.accept r B)) y.2 s' := by
  replace go := goes_map.1 go; obtain ⟨e, go, rfl⟩ := go
  have key : Holds C n g s' ∧ narrow r.2.2 ∈ s'.known ∧ (r.2.1 ∈ C → e = pulled s' r B) ∧ ∀ e' ∈ g.found r, e' = e := by
    rcases k : g.found r with _ | e'
    · rw [k] at go
      obtain ⟨t, ex⟩ := hS Γ C s s' (.look r B) e h.tidy trivial go
      obtain ⟨u, w⟩ := hL Γ C s s' r B e h.tidy go
      exact ⟨h.grow hY t ex (u ▸ rfl), u ▸ mem_insert_self _ _, fun _ => u ▸ w, by simp⟩
    · rw [k] at go
      obtain ⟨rfl, rfl, -⟩ := goes_pure.1 go
      obtain ⟨⟨y, u⟩, B', b, c⟩ := h.found r e k
      exact ⟨h, (h.seen r y u).1, a.2.2 B' b ▸ c, by simp⟩
  obtain ⟨h', shown, pull, old⟩ := key
  have stay (r' e') (k : g.found r' = some e') : update g.found r (some e) r' = some e' := by
    by_cases same : r' = r
    · subst same; rw [update_self, old e' k]
    · rw [update_of_ne same, k]
  refine ⟨h'.tidy, h.agrees, fun id i m v k => ?_, h'.done, fun r' y k => ?_, fun r' v k => ?_, fun r' k => ?_⟩
  · obtain ⟨a₁, b, c, u, w, x⟩ := h'.pools id i m v k
    exact ⟨a₁, b, size_keeps a.2.2 c, u, binds_keeps _ _ _ w, x⟩
  · rcases u : g.board.bound r' with _ | y'
    · have same : r' = r := by_contra fun c => by simpa using u.symm.trans ((binds_bound_ne _ _ c).symm.trans k)
      subst same
      refine ⟨shown, .inr ⟨e, update_self .., ?_⟩⟩
      have := (binds_bound _ _ _ _).symm.trans k
      rw [u] at this; exact (Option.some.inj this).symm
    · obtain rfl : y' = y := Option.some.inj ((binds_keeps _ _ _ u).symm.trans k)
      exact ⟨(h'.seen r' _ u).1, (h'.seen r' _ u).2.imp_right fun ⟨e', a, b⟩ => ⟨e', stay _ _ a, b⟩⟩
  · by_cases same : r' = r
    · subst same
      obtain rfl : e = v := Option.some.inj ((update_self r' (some e) g.found).symm.trans k)
      refine ⟨?_, B, update_self .., pull⟩
      show ∃ y, (binds _ _ _ _).bound _ = _
      rw [binds_bound]; cases g.board.bound r' <;> exact ⟨_, rfl⟩
    · obtain ⟨⟨y, u⟩, B', b, c⟩ := h'.found r' v ((update_of_ne same _ _).symm.trans k)
      exact ⟨⟨y, binds_keeps _ _ _ u⟩, B', size_keeps a.2.2 b, c⟩
  · rcases k with rfl | k
    · exact ⟨e, update_self ..⟩
    · obtain ⟨e', u⟩ := h.accepted r' k; exact ⟨e', stay _ _ u⟩

theorem Holds.prove (hY : Stays) (hO : Opens) (hF : Lifts) (row : Γ.Δ.OnRows) (h : Holds C n g s) {id i c r}
    (a : n.Allows C cap (.prove id i c r)) {y : Option Opening × Ghost Γ} (go : Goes s (runLow C n (.prove id i c r) g) y s') :
    Holds C (n.after (.prove id i c r)) y.2 s' := by
  obtain ⟨made, new, tame, small⟩ := a
  simp only [runLow] at go
  rcases k : g.faked (id, i) with _ | ⟨m, e⟩
  · rw [k] at go
    obtain ⟨rfl, rfl, -⟩ := goes_pure.1 go
    exact ⟨h.tidy, h.agrees, h.pools, fun b x u => ⟨.inr (h.done b x u).1, (h.done b x u).2⟩, h.seen, h.found, h.accepted⟩
  rw [k] at go
  replace go := goes_map.1 go; obtain ⟨o, go, rfl⟩ := go
  obtain ⟨honest, -, size, -, bound, -⟩ := h.pools id i m e k
  rw [size, Option.getD_some] at new
  have same : Takes C g.board (some i) (id, i, m.tree.top) c r ↔ Able m.B (e c.n) c r := by
    simp only [Takes, bound, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left', reduceCtorEq, false_and, or_false, upTo, Able]
    constructor
    · rintro ⟨x, u, w⟩
      split at u
      · obtain rfl : e c.n = x := by simpa using u
        exact ⟨‹_›, w, (hF Γ c (row _) tame small).2 _ r w⟩
      · simp at u
    · exact fun ⟨u, w, _⟩ => ⟨_, if_pos u, w⟩
  have grown : Tidy C s' ∧ Extends C s s' ∧ ∀ b x, s'.done b = some x → s.done b = some x ∨
      b = (id, i, c.n / m.B.K) ∧ x.1 = c.shown ∧ Able m.B (e c.n) c r := by
    split at go
    · obtain ⟨t, ex, d⟩ := hO Γ C s s' id i m c.shown o h.tidy honest (by
        rcases u : s.done (id, i, c.shown.1 / m.B.K) with _ | x
        · rfl
        · exact absurd (h.done _ x u).1 new) go
      exact ⟨t, ex, fun b x u => (d b x u).imp_right fun w => ⟨w.1, w.2, ‹_›⟩⟩
    · obtain ⟨-, rfl, -⟩ := goes_pure.1 go
      exact ⟨h.tidy, .refl _, fun _ _ => .inl⟩
  obtain ⟨t, ex, d⟩ := grown
  refine ⟨t, fun u => u.elim h.agrees fun w => w same, fun id' i' m' e' u => ?_, fun b x u => ?_, fun r' y u => ?_, fun r' v u => ?_,
    h.accepted⟩
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.pools id' i' m' e' u
    refine ⟨a₁, a₂, a₃, ex.stands a₄, (congrFun (notes_bound ..) _).trans a₅, fun b x w => ?_⟩
    rcases d _ x w with w | ⟨w, v, able⟩
    · exact notes_keeps _ _ _ _ (a₆ b x w)
    · obtain ⟨rfl, rfl, -⟩ : id' = id ∧ i' = i ∧ _ := by simpa using w
      obtain ⟨rfl, rfl⟩ : m = m' ∧ e = e' := by simpa using k.symm.trans u
      rw [v]; exact notes_takes (same.2 able)
  · rcases d b x u with w | ⟨rfl, -⟩
    · exact ⟨.inr (h.done b x w).1, (h.done b x w).2⟩
    · exact ⟨.inl (by rw [size]; rfl), made⟩
  · have := h.seen r' y ((congrFun (notes_bound ..) _).symm.trans u)
    exact ⟨ex.known this.1, this.2⟩
  · obtain ⟨⟨y, a₁⟩, B, b, w⟩ := h.found r' v u
    exact ⟨⟨y, (congrFun (notes_bound ..) _).trans a₁⟩, B, b, fun z => (w z).trans (hY Γ C s s' r' B h.tidy ex z (h.seen r' y a₁).1).symm⟩

theorem Holds.verify (hY : Stays) (hR : Reads) (hS : Sound) (hO : Owns) (row : Γ.Δ.OnRows) (h : Holds C n g s) {r c o}
    (a : n.Allows C cap (.verify r c o)) {y : Bool × Ghost Γ} (go : Goes s (runLow C n (.verify r c o) g) y s') :
    Holds C (n.after (.verify r c o)) y.2 s' := by
  replace go := goes_map.1 go; obtain ⟨ok, go, rfl⟩ := go
  obtain ⟨t, ex, d, run, -⟩ := hR Γ C _ _ s s' ok h.tidy go
  have h' := h.grow hY t ex d
  split
  swap; · exact h'
  rename_i good
  obtain ⟨e, found⟩ := h'.accepted r a.1
  obtain ⟨⟨y, bound⟩, B, size, pull⟩ := h'.found r e found
  rw [size] at run
  refine ⟨t, fun u => u.elim h.agrees ?_, fun id i m v k => ?_, h'.done, fun r' y k => h'.seen r' y ((congrFun (notes_bound ..) _).symm.trans k),
    fun r' v k => ?_, h'.accepted⟩
  · rcases (h'.seen r y bound).2 with ⟨m, v, made, top⟩ | ⟨e', found', rfl⟩
    · obtain ⟨id, i, root⟩ := r
      obtain ⟨-, -, size', st, -, proved⟩ := h'.pools id i m v made
      obtain rfl : m.B = B := Option.some.inj (size'.symm.trans size)
      obtain rfl : m.tree.top = root := top
      obtain ⟨P, u⟩ := hO Γ C s' id i m c.shown o ok t st run good
      exact notes_keeps _ _ _ _ (proved _ _ u)
    · obtain rfl : e = e' := Option.some.inj (found.symm.trans found')
      refine notes_takes ⟨e, bound, ?_⟩
      by_cases bad : r.2.1 ∈ C
      · obtain ⟨x, u, radius, w⟩ := hS Γ C s' r B c o ok (row _) t bad a.2 run good
        have ex : ∃ radius, ∃ x ∈ e c.n, x.Proves c radius := ⟨radius, x, pull bad ▸ u, w⟩
        rw [found, Option.getD_some, radiusFor, anyOf, dif_pos ex]
        exact .inl ex.choose_spec
      · exact .inr ⟨rfl, bad⟩
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h'.pools id i m v k
    exact ⟨a₁, a₂, a₃, a₄, (congrFun (notes_bound ..) _).trans a₅, fun b x w => notes_keeps _ _ _ _ (a₆ b x w)⟩
  · obtain ⟨⟨y, a₁⟩, w⟩ := h'.found r' v k
    exact ⟨⟨y, (congrFun (notes_bound ..) _).trans a₁⟩, w⟩

theorem Holds.start : Holds C ({} : Noted Γ) {} {} := by
  refine ⟨⟨id, ?_, ?_, ⟨mem_singleton_self _, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, id, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

theorem steady_of (hF : Lifts) (hS : Steps) (hR : Reads) (hY : Stays) (hL : Looks) (hU : Sound) (hO : Owns) (hP : Pools) (hQ : Opens) :
    Steady := by
  intro Γ C cap D sized
  have all : ∀ (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) Prop) n g s, Holds C n g s → ∀ r s',
      Goes s (D.serve (serving C cap readLow (runLow C)) (n, g)) r s' → Holds C r.2.1 r.2.2 s' := by
    intro D
    induction D using Prog.induction_do with
    | hp a => intro n g s h r s' go; obtain ⟨rfl, rfl, -⟩ := goes_pure.1 go; exact h
    | hs β l k ih =>
      intro n g s h r s' go
      rw [serve_seq, serve_sample, bind_map_left] at go
      replace go := goes_bind.1 go; obtain ⟨a, t, u, go⟩ := go
      obtain ⟨-, rfl, -⟩ := goes_sample.1 u
      exact ih a n g _ h r s' go
    | hc x k ih =>
      intro n g s h r s' go
      rw [serve_seq, serve_call] at go
      obtain ⟨a, t, u, go⟩ := goes_bind.1 go
      refine ih a.1 a.2.1 a.2.2 t ?_ r s' go
      rcases x with z | x
      · replace u := goes_map.1 u; obtain ⟨y, u, rfl⟩ := u
        replace u := goes_map.1 u; obtain ⟨v, u, rfl⟩ := u
        obtain ⟨a₁, a₂, a₃, -⟩ := hR Γ C _ (ora₃ z) s t v h.tidy (by rwa [reads, ora₃, via_call])
        exact h.grow hY a₁ a₂ a₃
      · simp only [serving] at u
        split at u
        · rename_i ok
          replace u := goes_map.1 u; obtain ⟨y, u, rfl⟩ := u
          cases x with
          | commit => exact h.commit hY hP ok u
          | accept => exact h.accept hY hS hL ok u
          | prove => exact h.prove hY hQ hF sized ok u
          | verify => exact h.verify hY hR hU hO sized ok u
        · obtain ⟨rfl, rfl, -⟩ := goes_pure.1 u; exact h
  intro r hr good
  have := all D _ _ _ Holds.start r.1 r.2 ⟨hr, good⟩
  exact ⟨this.agrees, this.tidy.top⟩

end Glaze.Game.Argument
