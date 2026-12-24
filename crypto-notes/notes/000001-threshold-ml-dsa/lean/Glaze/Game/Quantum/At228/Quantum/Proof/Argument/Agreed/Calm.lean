import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Uses
import Glaze.Game.Quantum.At228.Proof.Argument.Steady
/-! # With no unlucky challenge the board agrees -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds binds_bound binds_bound_ne binds_keeps notes notes_bound notes_keeps notes_takes size_keeps upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (bound own)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument
export Glaze.Game.Quantum.Argument (Ghost)
end Glaze.Game.At228.Quantum.Argument
namespace Glaze.Game.At228.Quantum.Argument.Agree
export Glaze.Game.Quantum.Argument.Agree (Moves Walks moves_bind moves_map moves_pure)
end Glaze.Game.At228.Quantum.Argument.Agree
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
open At228.Argument (binds_bound_ne binds_bound binds_keeps notes_bound notes_keeps notes_takes size_keeps)
variable {Γ : Setting} {V : Trail Γ} {C : Finset (Party Γ.ρ)} {W W' : Dig → Dig → Dig → Prop}

theorem Stands.mono (e : ∀ l r z, W l r z → W' l r z) {id i m} (h : Stands V W id i m) : Stands V W' id i m := fun b hb => by
  obtain ⟨y, hy, a, ha, u, v, w⟩ := h b hb
  exact ⟨y, hy, a, ha, u, v, w.mono fun _ _ _ k => k.imp_right (e _ _ _)⟩
theorem Spine.grow {seen seen' : Finset Dig} {g g' : Bench Γ} (h : Spine V C W seen g) (e : seen ⊆ seen') (p : g'.path = g.path) :
    Spine V C W seen' g' :=
  ⟨p ▸ h.path, fun l r z k => ⟨(h.ours l r z k).1, e (h.ours l r z k).2.1, (h.ours l r z k).2.2⟩, h.single⟩
/-- The root is that of an honest pool. -/
def Rooted (g : Bench Γ) (r : Root Γ) : Prop := ∃ m, g.faked (r.1, r.2.1) = some m ∧ m.tree.top = r.2.2
variable (V C W) in
/-- The invariant of the game. -/
structure Holds (n : Noted Γ) (g : Bench Γ) (s : Ghost Γ) (seen : Finset Dig) : Prop where
  agrees : ¬ s.2.2
  spine : Spine V C W seen g
  clear : Clear C g
  shut : Shut V g
  pools : ∀ id i m, g.faked (id, i) = some m → i ∉ C ∧ (id, i) ∈ n.committed ∧ n.size id = some m.B ∧ Stands V W id i m ∧
    s.2.1.bound (id, i, m.tree.top) = some (some (some i, upTo (m.B * Γ.ρ.K) (s.1 (id, i)))) ∧
    ∀ b, ∀ w ∈ g.toil (id, i, b), s.2.1.proved ((id, i, m.tree.top), w.1.2.1) ≠ none
  done : ∀ b, g.toil b ≠ none → b ∈ n.proved ∧ (b.1, b.2.1) ∈ n.committed
  shown : ∀ r y, s.2.1.bound r = some y → r.2.2 ∈ seen ∧ (Rooted g r ∨ ∃ e, g.found r = some e ∧ y = some (none, e))
  found : ∀ r e, g.found r = some e → (∃ y, s.2.1.bound r = some y) ∧
    ∃ B, n.size r.1 = some B ∧ B * Γ.ρ.K < 2 ^ 16 ∧ (r.2.1 ∈ C → Walks V.deep (pull r B) e)
  accepted : ∀ r ∈ n.accepted, ∃ e, g.found r = some e
variable {n : Noted Γ} {g : Bench Γ} {s : Ghost Γ} {seen seen' : Finset Dig} {cap : ℕ}

theorem Holds.commit (hM : Makes) (row : Γ.ρ ∈ rows) (h : Holds V C W n g s seen) {id i B e} (a : n.Allows C cap (.commit id i B e))
    {y} (go : Moves V.step (runAhead C n (.commit id i B e) (g, s)) seen y seen') :
    ∃ W', Holds V C W' (n.after (.commit id i B e)) y.2.1 y.2.2 seen' := by
  simp only [runAhead, moves_bind, moves_pure] at go
  obtain ⟨root, _, u, g', _, go, rfl, rfl⟩ := go
  obtain ⟨lab, fresh, rfl⟩ := (moves_node _).1 u
  obtain ⟨honest, new, pos, small, -, size, -⟩ := a
  obtain ⟨W', m, more, sub, spine, hg, rfl, rfl, st⟩ := hM Γ C V W g g' seen seen' id i root B row h.spine honest pos small (.inr lab) fresh go
  have free : s.2.1.bound (id, i, m.tree.top) = none := by
    rcases k : s.2.1.bound (id, i, m.tree.top) with _ | y
    · rfl
    · exact absurd (h.shown _ y k).1 fresh
  have toil : g'.toil = g.toil := by rw [hg]
  have leaf : g'.leaf = g.leaf := by rw [hg]
  have entries : g'.entries = g.entries := by rw [hg]
  have found : g'.found = g.found := by rw [hg]
  have faked : g'.faked = update g.faked (id, i) (some m) := by rw [hg]
  refine ⟨W', h.agrees, spine, ?_, ?_, fun id' i' m' k => ?_, fun b k => ?_, fun r y k => ?_, fun r v k => ?_, found ▸ h.accepted⟩
  · unfold Clear; rw [toil, leaf, entries]; exact h.clear
  · unfold Shut; rw [toil, leaf]; exact h.shut
  · rw [faked] at k; rw [toil]
    by_cases same : (id', i') = (id, i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      obtain rfl : m = m' := by simpa using k
      refine ⟨honest, .inl rfl, update_self .., st, ?_, fun b w k => absurd (h.done (id', i', b) (by simp [Option.mem_def.1 k])).2 new⟩
      show (binds _ _ _ _).bound _ = some (some (_, upTo _ (update s.1 _ e _)))
      rw [binds_bound, free, update_self]; rfl
    · obtain ⟨a₁, b, c, u, w, x⟩ := h.pools id' i' m' ((update_of_ne same _ _).symm.trans k)
      refine ⟨a₁, .inr b, size_keeps size c, u.mono more, binds_keeps _ _ _ ?_, x⟩
      show _ = some (some (_, upTo _ (update s.1 _ e _)))
      rw [update_of_ne same, w]
  · exact ⟨(h.done b (toil ▸ k)).1, .inr (h.done b (toil ▸ k)).2⟩
  · by_cases same : r = (id, i, m.tree.top)
    · subst same; exact ⟨sub (mem_insert_self ..), .inl ⟨m, faked ▸ update_self .., rfl⟩⟩
    · obtain ⟨a₁, b⟩ := h.shown r y ((binds_bound_ne _ _ same).symm.trans k)
      refine ⟨sub (mem_insert_of_mem a₁), b.imp (fun ⟨m', u, w⟩ => ⟨m', faked ▸ (update_of_ne ?_ _ _).trans u, w⟩) (found ▸ _root_.id)⟩
      exact fun c => new (c ▸ (h.pools _ _ _ u).2.1)
  · obtain ⟨⟨y, a₁⟩, B', b, c⟩ := h.found r v (found ▸ k)
    exact ⟨⟨y, binds_keeps _ _ _ a₁⟩, B', size_keeps size b, c⟩

theorem Holds.accept (h : Holds V C W n g s seen) {r B} (a : n.Allows C cap (.accept r B))
    {y} (go : Moves V.step (runAhead C n (.accept r B) (g, s)) seen y seen') : Holds V C W (n.after (.accept r B)) y.2.1 y.2.2 seen' := by
  simp only [runAhead, moves_bind, moves_up] at go
  obtain ⟨_, _, noted, run, rfl⟩ := go
  obtain rfl := (moves_note _ _).1 noted
  obtain ⟨e, g', rfl, how⟩ := walks_accept run
  have key : g' = { g with found := update g.found r (some e) } ∧ (r.2.1 ∈ C → Walks V.deep (pull r B) e) ∧ ∀ e' ∈ g.found r, e' = e := by
    rcases how with ⟨k, rfl⟩ | ⟨k, rfl, u⟩
    · obtain ⟨-, B', b, -, c⟩ := h.found r e k
      exact ⟨by rw [← k, update_eq_self], a.2 B' b ▸ c, by simp [k]⟩
    · exact ⟨rfl, u, by simp [k]⟩
  obtain ⟨rfl, pull, old⟩ := key
  clear how run noted
  have stay (r' e') (k : g.found r' = some e') : update g.found r (some e) r' = some e' := by
    by_cases same : r' = r
    · subst same; rw [update_self, old e' k]
    · rw [update_of_ne same, k]
  refine ⟨h.agrees, h.spine.grow (subset_insert ..) rfl, h.clear, h.shut, fun id i m k => ?_, h.done, fun r' y k => ?_, fun r' v k => ?_,
    fun r' k => ?_⟩
  · obtain ⟨a₁, b, c, u, w, x⟩ := h.pools id i m k
    exact ⟨a₁, b, size_keeps a.2 c, u, binds_keeps _ _ _ w, x⟩
  · rcases u : s.2.1.bound r' with _ | y'
    · have same : r' = r := by_contra fun c => by simpa using u.symm.trans ((binds_bound_ne _ _ c).symm.trans k)
      subst same
      refine ⟨mem_insert_self .., .inr ⟨e, update_self .., ?_⟩⟩
      have := (binds_bound _ _ _ _).symm.trans k
      rw [u] at this; exact (Option.some.inj this).symm
    · obtain rfl : y' = y := Option.some.inj ((binds_keeps _ _ _ u).symm.trans k)
      exact ⟨mem_insert_of_mem (h.shown r' _ u).1, (h.shown r' _ u).2.imp_right fun ⟨e', a, b⟩ => ⟨e', stay _ _ a, b⟩⟩
  · by_cases same : r' = r
    · subst same
      obtain rfl : e = v := Option.some.inj ((update_self r' (some e) g.found).symm.trans k)
      refine ⟨?_, B, update_self .., a.1, pull⟩
      show ∃ y, (binds _ _ _ _).bound _ = _
      rw [binds_bound]; cases s.2.1.bound r' <;> exact ⟨_, rfl⟩
    · obtain ⟨⟨y, u⟩, B', b, c⟩ := h.found r' v ((update_of_ne same _ _).symm.trans k)
      exact ⟨⟨y, binds_keeps _ _ _ u⟩, B', size_keeps a.2 b, c⟩
  · rcases k with rfl | k
    · exact ⟨e, update_self ..⟩
    · obtain ⟨e', u⟩ := h.accepted r' k; exact ⟨e', stay _ _ u⟩

theorem Holds.prove (hO : Opens) (hF : Lifts) (row : Γ.ρ ∈ rows) (h : Holds V C W n g s seen) {id i c r}
    (a : n.Allows C cap (.prove id i c r)) {y} (go : Moves V.step (runAhead C n (.prove id i c r) (g, s)) seen y seen') :
    Holds V C W (n.after (.prove id i c r)) y.2.1 y.2.2 seen' := by
  obtain ⟨made, new, tame, small⟩ := a
  replace go := (moves_up ..).1 go
  obtain ⟨run, rfl⟩ := go
  obtain ⟨o, g', v, z, f⟩ := y
  obtain ⟨-, k⟩ | ⟨m, k, rfl, rfl, flag, go⟩ := walks_prove run
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
    exact ⟨h.agrees, h.spine, h.clear, h.shut, h.pools, fun b u => ⟨.inr (h.done b u).1, (h.done b u).2⟩, h.shown, h.found, h.accepted⟩
  obtain ⟨honest, -, -, -, bound, -⟩ := h.pools id i m k
  have same : Takes C s.2.1 (some i) (id, i, m.tree.top) c r ↔ Able m.B (s.1 (id, i) c.n) c r := by
    simp only [Takes, bound, Option.some.injEq, Prod.mk.injEq, true_and, exists_eq_left', reduceCtorEq, false_and, or_false, upTo, Able]
    constructor
    · rintro ⟨x, u, w⟩
      split at u
      · obtain rfl : s.1 (id, i) c.n = x := by simpa using u
        exact ⟨‹_›, w, (hF Γ c row tame small).2 _ r w⟩
      · simp at u
    · exact fun ⟨u, w, _⟩ => ⟨_, if_pos u, w⟩
  have calm : ¬ f := fun u => (flag u).elim h.agrees fun w => w same
  have idle : g.toil (id, i, c.n / Γ.ρ.K) = none := by_contra fun u => new (h.done _ u).1
  have grown : g'.path = g.path ∧ g'.faked = g.faked ∧ g'.found = g.found ∧ Clear C g' ∧ Shut V g' ∧ ∀ b, ∀ w ∈ g'.toil b, w ∈ g.toil b ∨
      b = (id, i, c.n / Γ.ρ.K) ∧ w.1.2.1 = c.shown ∧ Able m.B (s.1 (id, i) c.n) c r := by
    rcases go with ⟨able, go⟩ | rfl
    · obtain ⟨p₁, p₂, p₃, toil, own, leaf, entries⟩ := hO Γ V g g' m id i c.shown o idle go
      refine ⟨p₁, p₂, p₃, fun b hb => ?_, fun b p u => ?_, fun b w u => ?_⟩
      · have ne : b ≠ (id, i, c.n / Γ.ρ.K) := fun e => honest (by subst e; exact hb)
        exact ⟨(toil b ne).trans (h.clear b hb).1, fun p => by_contra fun u => (leaf b p u).elim (· ((h.clear b hb).2.1 p)) fun w => ne w.1,
          fun p => by_contra fun u => (entries b p u).elim (· ((h.clear b hb).2.2 p)) ne⟩
      · rcases leaf b p u with w | ⟨rfl, w⟩
        · obtain ⟨w₁, w₂⟩ := h.shut b p w
          exact ⟨(toil b fun e => w₁ (e ▸ idle)).symm ▸ w₁, w₂⟩
        · exact w
      · by_cases e : b = (id, i, c.n / Γ.ρ.K)
        · subst e; exact .inr ⟨rfl, own w u, able⟩
        · exact .inl (toil b e ▸ u)
    · exact ⟨rfl, rfl, rfl, h.clear, h.shut, fun _ _ => .inl⟩
  obtain ⟨path, faked, found, clear, shut, d⟩ := grown
  refine ⟨calm, h.spine.grow (Subset.refl _) path, clear, shut, fun id' i' m' u => ?_, fun b u => ?_, fun r' y u => ?_, fun r' v u => ?_,
    found ▸ h.accepted⟩
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.pools id' i' m' (faked ▸ u)
    refine ⟨a₁, a₂, a₃, a₄, (congrFun (notes_bound ..) _).trans a₅, fun b x w => ?_⟩
    rcases d _ x w with w | ⟨w, v, able⟩
    · exact notes_keeps _ _ _ _ (a₆ b x w)
    · obtain ⟨rfl, rfl, -⟩ : id' = id ∧ i' = i ∧ _ := by simpa using w
      obtain rfl : m = m' := Option.some.inj (k.symm.trans (faked ▸ u))
      rw [v]; exact notes_takes (same.2 able)
  · obtain ⟨w, u⟩ := Option.ne_none_iff_exists'.1 u
    rcases d b w u with w | ⟨rfl, -⟩
    · have := h.done b (by simp [Option.mem_def.1 w]); exact ⟨.inr this.1, this.2⟩
    · exact ⟨.inl rfl, made⟩
  · have := h.shown r' y ((congrFun (notes_bound ..) _).symm.trans u)
    exact ⟨this.1, this.2.imp (fun ⟨m', a, b⟩ => ⟨m', faked ▸ a, b⟩) (found ▸ _root_.id)⟩
  · obtain ⟨⟨y, a₁⟩, w⟩ := h.found r' v (found ▸ u)
    exact ⟨⟨y, (congrFun (notes_bound ..) _).trans a₁⟩, w⟩

theorem Holds.verify (hS : Sounds) (hO : Owns) (row : Γ.ρ ∈ rows) {D γ} (fit : V.Fits D γ) (luck : ¬ ∃ z, V.Struck z)
    (h : Holds V C W n g s seen) {r c o} (a : n.Allows C cap (.verify r c o))
    {y} (go : Moves V.step (runAhead C n (.verify r c o) (g, s)) seen y seen') : Holds V C W (n.after (.verify r c o)) y.2.1 y.2.2 seen' := by
  replace go := (moves_up ..).1 go
  obtain ⟨go, rfl⟩ := go
  obtain ⟨ok, run, k | ⟨good, f, k, flag⟩⟩ := walks_verify go <;> rw [k]
  · exact h
  obtain ⟨e, found⟩ := h.accepted r a.1
  obtain ⟨⟨y, bound⟩, B, size, small, pull⟩ := h.found r e found
  rw [size] at run
  refine ⟨fun u => (flag u).elim h.agrees ?_, h.spine, h.clear, h.shut, fun id i m k => ?_, h.done,
    fun r' y k => h.shown r' y ((congrFun (notes_bound ..) _).symm.trans k), fun r' v k => ?_, h.accepted⟩
  · rcases (h.shown r y bound).2 with ⟨m, made, top⟩ | ⟨e', found', rfl⟩
    · obtain ⟨id, i, root⟩ := r
      obtain ⟨-, -, size', st, -, proved⟩ := h.pools id i m made
      obtain rfl : m.B = B := Option.some.inj (size'.symm.trans size)
      obtain rfl : m.tree.top = root := top
      obtain ⟨w, u, e⟩ := (hO Γ C V D γ W _ g id i m c.shown o ok fit h.spine h.shut st run good).resolve_right luck
      exact notes_keeps _ _ _ _ (e ▸ proved _ _ u)
    · obtain rfl : e = e' := Option.some.inj (found.symm.trans found')
      refine notes_takes ⟨e, bound, ?_⟩
      by_cases bad : r.2.1 ∈ C
      · obtain ⟨x, u, radius, w⟩ := (hS Γ C V D γ W _ g r B c o e ok row fit h.spine h.clear bad small a.2 (pull bad) run good).resolve_right luck
        have ex : ∃ radius, ∃ x ∈ e c.n, x.Proves c radius := ⟨radius, x, u, w⟩
        rw [found, Option.getD_some, radiusFor, anyOf, dif_pos ex]
        exact .inl ex.choose_spec
      · exact .inr ⟨rfl, bad⟩
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.pools id i m k
    exact ⟨a₁, a₂, a₃, a₄, (congrFun (notes_bound ..) _).trans a₅, fun b x w => notes_keeps _ _ _ _ (a₆ b x w)⟩
  · obtain ⟨⟨y, a₁⟩, w⟩ := h.found r' v k
    exact ⟨⟨y, (congrFun (notes_bound ..) _).trans a₁⟩, w⟩

theorem Holds.start (v) : Holds V C (fun _ _ _ => False) ({} : Noted Γ) {} (v, {}, False) ∅ := by
  refine ⟨_root_.id, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Single, Clear, Shut]

theorem calm_of (hF : Lifts) (hM : Makes) (hQ : Opens) (hS : Sounds) (hO : Owns) : Calm := by
  intro Γ C cap D V D₀ γ₀ flag s row fit go raised
  by_contra luck
  have all : ∀ (D : Plays Γ) W n g s seen, Holds V C W n g s seen → ∀ r seen',
      Moves V.step (D.serve (ahead C cap).host (n, g, s)) seen r seen' → ¬ r.2.2.2.2.2 := by
    intro D
    induction D using Prog.induction_do with
    | hp a => intro W n g s seen h r seen' go; obtain ⟨rfl, -⟩ := (moves_pure ..).1 go; exact h.agrees
    | hs β l k ih =>
      intro W n g s seen h r seen' go
      obtain ⟨a, -, go⟩ := go
      exact ih a W n g s seen h r seen' go
    | hc x k ih =>
      intro W n g s seen h r seen' go
      replace go := (moves_bind ((ahead C cap).host x (n, g, s)) ..).1 go
      obtain ⟨a, t, u, go⟩ := go
      suffices ∃ W', Holds V C W' a.2.1 a.2.2.1 a.2.2.2 t from this.elim fun W' h' => ih a.1 W' _ _ _ t h' r seen' go
      rcases x with z | x
      · simp only [ahead, serving] at u
        replace u := (moves_map ..).1 u; obtain ⟨_, u, rfl⟩ := u
        replace u := (moves_map ..).1 u; obtain ⟨_, u, rfl⟩ := u
        obtain rfl := ((moves_up ..).1 u).2
        exact ⟨W, h⟩
      · simp only [ahead, serving] at u
        split at u
        · rename_i ok
          replace u := (moves_map ..).1 u; obtain ⟨y, u, rfl⟩ := u
          cases x with
          | commit => exact h.commit hM row ok u
          | accept => exact ⟨W, h.accept ok u⟩
          | prove => exact ⟨W, h.prove hQ hF row ok u⟩
          | verify => exact ⟨W, h.verify hS hO row fit luck ok u⟩
        · obtain ⟨rfl, rfl⟩ := (moves_pure ..).1 u; exact ⟨W, h⟩
  obtain ⟨r, t, run, rfl, -⟩ := (moves_bind ..).1 go
  exact all D _ _ _ _ _ (Holds.start _) r t run raised

end Glaze.Game.At228.Quantum.Argument.Agree
