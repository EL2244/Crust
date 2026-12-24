import Block.Proof.First.Grow
/-! # A fetch stays in step -/
noncomputable section
namespace Block.Middle
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {Q : Caps} {bad : ℕ → Prop} {u u' : Secrets} {b : Prep} {i sid : ℕ} {m : Machine} {B : Board rounds} {t : Task}
  {new : Bool} {f : ℕ → Fetched} {N : Named}

theorem may_some (h : b.may bad i sid t new = some N) : b.named sid = some (t, N) ∧ (i, sid, new) ∉ b.fetched ∧
    (if new then ∃ c ∈ t.receivers, i ∈ c.parties else i ∈ t.S) := by
  obtain ⟨⟨t', N'⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  by_cases c : t' = t ∧ ¬ bad i ∧ (i, sid, new) ∉ b.fetched ∧ (if new then ∃ c ∈ t.receivers, i ∈ c.parties else i ∈ t.S)
  · cases (if_pos c).symm.trans h; obtain rfl := c.1; exact ⟨e, c.2.2⟩
  · cases (if_neg c).symm.trans h
/-- The secrets after a draw for `sid`, or the same secrets if `sid` was drawn. -/
structure Drawn (bad : ℕ → Prop) (b : Prep) (u u' : Secrets) (sid : ℕ) (t : Task) (f : ℕ → Fetched) : Prop where
  old : ∀ f', b.drawn sid = some f' → f' = f ∧ u' = u
  other : ∀ s ≠ sid, u'.keying s = u.keying s ∧ u'.batch s = u.batch s ∧ u'.y s = u.y s
  s : u'.s = u.s
  reads : ∀ o ∈ t.old, (b.drawn o).isSome
  y : ∀ o h S k, t = .batch o h S k → ∀ j, u'.y sid j = (IdealSigner.Attempt.make kit.size ((u'.batch sid).tries j).x 0 0
      (-(f (t.lead bad)).nonce (t.first (t.lead bad)) j) ((u'.batch sid).tries j).e).y
def fetched (m : Machine) (sid : ℕ) (new : Bool) (x : Fetched) : Machine := { m with got := update m.got sid (update (m.got sid) new x) }
theorem fetched_got (s n x) : (fetched m sid new x).got s n = if s = sid ∧ n = new then x else m.got s n := by
  by_cases e : s = sid
  · subst e
    by_cases e' : n = new
    · subst e'; simp [fetched]
    · simp [fetched, e']
  · simp [fetched, e]
namespace Drawn
variable (D : Drawn bad b u u' sid t f)
include D
theorem grows : Grows b u (b.give i sid new f) u' := by
  refine ⟨fun _ _ => id, fun s f' d => ?_, D.s, Set.subset_insert _ _⟩
  by_cases e : s = sid
  · subst e; obtain ⟨rfl, rfl⟩ := D.old _ d; exact ⟨update_self .., rfl, rfl, rfl⟩
  · exact ⟨(update_of_ne e ..).trans d, D.other s e⟩
variable (P : PrepFacts bad u b) (n : b.named sid = some (t, N))
include P n
theorem prep : PrepFacts bad u' (b.give i sid new f) := by
  have G := D.grows (i := i) (new := new)
  refine ⟨P.fit, fun j s n' h => ?_, fun s f' d => ?_⟩
  · rcases h with h | h
    · cases h; exact Option.isSome_iff_exists.2 ⟨f, update_self ..⟩
    · exact G.some (P.fetched _ _ _ h)
  · by_cases e : s = sid
    · subst e; cases (update_self ..).symm.trans d
      exact ⟨t, N, n, fun o h => G.some (D.reads o h), D.y⟩
    · obtain ⟨t', N', n', r, y⟩ := P.drawn s f' ((update_of_ne e ..).symm.trans d)
      obtain ⟨-, x, z⟩ := D.other s e
      exact ⟨t', N', n', fun o h => G.some (r o h), by rw [x, z]; exact y⟩
theorem up : (((upPrep bad u b).give i sid new fun j => lift bad u' t sid j (f j), u.s), upBoard g bad u b B) =
    Middle.up g bad u' (b.give i sid new f) B ↔ upBoard g bad u b B = upBoard g bad u' (b.give i sid new f) B := by
  have G := D.grows (i := i) (new := new)
  have : (upPrep bad u b).give i sid new (fun j => lift bad u' t sid j (f j)) = upPrep bad u' (b.give i sid new f) := by
    simp only [upPrep, Prep.give, Prep.mk.injEq, true_and, and_true]
    funext s
    by_cases e : s = sid
    · subst e; rw [update_self, update_self, Option.map_some]; exact congrArg (fun t => some fun j => lift bad u' t s j (f j)) (taskOf_eq n).symm
    · rw [update_of_ne e, update_of_ne e]
      cases d : b.drawn s with
      | none => rfl
      | some f' => exact congrArg (fun l : ℕ → Fetched → Fetched => some fun j => l j (f' j)) (G.lift P (d ▸ rfl)).symm
  simp only [Middle.up, this, D.s, Prod.mk.injEq, true_and]
variable (fresh : (i, sid, new) ∉ b.fetched)
theorem machine : fetched (upMachine bad u b i m) sid new (lift bad u' t sid i (f i)) =
    upMachine bad u' (b.give i sid new f) i (fetched m sid new (f i)) := by
  have G := D.grows (i := i) (new := new)
  have : (fetched (upMachine bad u b i m) sid new (lift bad u' t sid i (f i))).got =
      (upMachine bad u' (b.give i sid new f) i (fetched m sid new (f i))).got := by
    funext s n'
    rw [fetched_got]; simp only [upMachine, fetched_got]
    by_cases e : s = sid ∧ n' = new
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos ⟨rfl, rfl⟩, if_pos (show (i, s, n') ∈ (b.give i s n' f).fetched from Set.mem_insert ..), if_pos ⟨rfl, rfl⟩]; exact congrArg (lift bad u' · s i _) (taskOf_eq n).symm
    · rw [if_neg e, if_neg e]
      by_cases h : (i, s, n') ∈ b.fetched
      · rw [if_pos h, if_pos (G.fetched h), G.lift P (P.fetched _ _ _ h)]
      · rw [if_neg h, if_neg fun h' => h'.elim (fun h' => e (by cases h'; exact ⟨rfl, rfl⟩)) h]
  exact congrArg (fun x => ({ m with got := x } : Machine)) this
omit n in
include fresh in
theorem facts (M : Facts g b i m) : Facts g (b.give i sid new f) i (fetched m sid new (f i)) := by
  have G := D.grows (i := i) (new := new)
  have keep {s n'} (h : (i, s, n') ∈ b.fetched) : (fetched m sid new (f i)).got s n' = m.got s n' := by
    rw [fetched_got, if_neg fun e : s = sid ∧ n' = new => fresh (e.1 ▸ e.2 ▸ h)]
  refine ⟨fun s n' f' h d => ?_, fun o x e => G.has (M.stored o x e), fun s l e => ⟨G.part (M.loaded s l e).1, (M.loaded s l e).2⟩,
    fun n r e => ?_⟩
  · rcases h with h | h
    · cases h; cases (update_self ..).symm.trans d; rw [fetched_got, if_pos ⟨rfl, rfl⟩]
    · obtain ⟨f₀, d₀⟩ := Option.isSome_iff_exists.1 (P.fetched _ _ _ h)
      cases d.symm.trans (G.drawn _ _ d₀).1
      rw [keep h]; exact M.got _ _ _ h d₀
  · have := G.runOk P (M.runs n r e)
    cases r with
    | online => exact ⟨this.1, by unfold Picked; rw [keep (M.runs n _ e).1]; exact this.2⟩
    | _ => exact this
end Drawn

/-- The two draws of a new session. -/
theorem draw_up (fit : t.Fit bad) (none : b.drawn sid = none) (reads : ∀ o ∈ t.old, (b.drawn o).isSome) :
    fixed g (realDraw bad sid t N u.s) = (fixed g (draw bad sid t N u)).map (fun r => (fun j => lift bad r.2 t sid j (r.1 j), u.s)) ∧
      ∀ r ∈ (fixed g (draw bad sid t N u)).support, Drawn bad b u r.2 sid t r.1 := by
  have ne (o) (h : o ∈ t.old) : o ≠ sid := fun e => by have := reads o h; rw [e, none] at this; cases this
  have core {X : Type} (law : PMF X) (φ : X → Totals) (upd : (ℕ → Fetched) → X → Secrets) (e : totals u.s t = φ <$> law)
      (h1 : ∀ f x, tot (upd f x) t sid = φ x) (h2 : ∀ f x, oldOf (upd f x) t = oldOf u t) :
      fixed g (realDraw bad sid t N u.s) = (Extra.law.bind fun v => law.bind fun x =>
        .pure (deliver bad t N ⟨0, 0, 0, 0⟩ v, upd (deliver bad t N ⟨0, 0, 0, 0⟩ v) x)).map
          fun r => (fun j => lift bad r.2 t sid j (r.1 j), u.s) := by
    have : fixed g (realDraw bad sid t N u.s) = (totals u.s t).bind fun x => (Extra.law.map (deliver bad t N x)).map (·, u.s) := by
      simp only [PMF.map_comp]; rfl
    rw [this, e, PMF.monad_map_eq_map, PMF.bind_map, PMF.bind_comm, PMF.map_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [comp_apply, draw_raise (mv := moves bad u t) (fit_card fit), PMF.map_comp, PMF.map_bind]
    refine congrArg _ (funext fun v => ?_)
    simp only [PMF.pure_map, lift, h1]; unfold moves; rw [h2]; rfl
  cases t with
  | batch o h S k =>
    refine ⟨core (Batch.law k) _ (fun f x => { u with batch := update u.batch sid x, y := update u.y sid fun j =>
      (IdealSigner.Attempt.make kit.size (x.tries j).x 0 0 (-(f _).nonce _ j) (x.tries j).e).y }) rfl (fun f x => ?_) fun _ _ => rfl, fun r hr => ?_⟩
    · simp only [tot, update_self]
    · obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨x, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      refine ⟨fun _ d => (nomatch none.symm.trans d), fun s e => ⟨rfl, update_of_ne e .., update_of_ne e ..⟩, rfl, reads, fun _ _ _ _ e j => ?_⟩
      cases e; simp only [update_self]
  | keygen c =>
    refine ⟨core (Keying.law (authOf u.s <$> unif F)) _ (fun f x => { u with keying := update u.keying sid x }) rfl (fun f x => ?_)
      fun _ _ => rfl, fun r hr => ?_⟩
    · simp only [tot, update_self]
    · obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨x, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      exact ⟨fun _ d => (nomatch none.symm.trans d), fun s e => ⟨update_of_ne e .., rfl, rfl⟩, rfl, reads, nofun⟩
  | reshare o h S c =>
    refine ⟨core (Keying.law (unif Auth)) _ (fun f x => { u with keying := update u.keying sid x }) rfl (fun f x => ?_)
      fun _ _ => update_of_ne (ne o rfl) .., fun r hr => ?_⟩
    · simp only [tot, update_self]
    · obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨x, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      exact ⟨fun _ d => (nomatch none.symm.trans d), fun s e => ⟨update_of_ne e .., rfl, rfl⟩, rfl, reads, nofun⟩
end Block.Middle
