import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Box.EndLeaves
open Moulin Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

theorem onBox_lasts {O : Table} {I : List KeyState → Prop}
    (h : ∀ x l, I l → ∀ r ∈ (fixed O (Proof.Box.answer G.caps (step G.caps) x l)).support, I r.2) (p : Boxed α) :
    ∀ l, I l → ∀ r ∈ (onBox G O p l).support, I r.2 := by
  induction p with
  | ret a => intro l i b hb; rw [(PMF.mem_support_pure_iff ..).1 hb]; exact i
  | draw q k ih => intro l i b hb; obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih c l i b hc
  | ask x k ih =>
    intro l i b hb
    rw [show Prog.ask x k = call x >>= k from rfl, onBox_bind, onBox_call] at hb
    obtain ⟨c, hc, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
    exact ih _ _ (h x l i c hc) b hb
theorem step_lasts (C : Caps) (x : Step) {k : KeyState} (h : k.shown.isSome) :
    Yields (fun o => ∀ r ∈ o, r.2.shown = k.shown ∧ r.2.live = k.live) (step C x k) := by
  cases x <;> simp only [step]
  · split_ifs
    · exact .any fun _ => .pure (on_some ⟨rfl, rfl⟩)
    · exact .pure nofun
  · split
    · exact .map (.all fun _ => on_some ⟨rfl, rfl⟩)
    · exact .pure nofun
  · split
    · exact .any fun _ => .any fun _ => .pure (on_some ⟨rfl, rfl⟩)
    · exact .pure nofun
  · split
    · next e => rw [e] at h; cases h
    · exact .pure nofun
  · split
    · exact .map (.all fun o _ e => by cases o <;> cases e; exact ⟨rfl, rfl⟩)
    · exact .pure nofun
theorem answer_lasts (C : Caps) (x : Proof.Box.Call) {l : List KeyState} {of : ℕ} {k : KeyState} (e : l[of]? = some k)
    (h : k.shown.isSome) : Yields (fun r => ∃ k' ∈ r.2[of]?, k'.shown = k.shown ∧ k'.live = k.live)
      (Proof.Box.answer C (step C) x l) := by
  have lt := (List.getElem?_eq_some_iff.1 e).1
  cases x <;> simp only [Proof.Box.answer]
  · exact .map (.all fun _ => ⟨k, e, rfl, rfl⟩)
  · split_ifs
    · exact .map (.all fun _ => ⟨k, (List.getElem?_append_left lt).trans e, rfl, rfl⟩)
    · exact .pure ⟨k, e, rfl, rfl⟩
  · next κ x =>
    split
    · next k' e' =>
      by_cases hk : κ = of
      · subst hk
        cases e.symm.trans e'
        refine .map ((step_lasts C x h).mono fun o y => ?_)
        cases o with
        | none => exact ⟨k, e, rfl, rfl⟩
        | some r => exact ⟨r.2, List.getElem?_set_self lt, y r rfl⟩
      · refine .map (.all fun o => ?_)
        cases o with
        | none => exact ⟨k, e, rfl, rfl⟩
        | some r => exact ⟨k, (List.getElem?_set_ne hk).trans e, rfl, rfl⟩
    · exact .pure ⟨k, e, rfl, rfl⟩
theorem found_lasts (ok : ℕ → Auth Fp → Prop) (x : Call G) (m : Sim G) :
    Yields (fun r => m.found ⊆ r.2.found) (Sim.judged ok x m) := by
  have play (m' : Sim G) (x) (h : m.found ⊆ m'.found) : Yields (fun r => m.found ⊆ r.2.found) (m'.play x) :=
    .play (.all fun _ => h)
  have same := List.Subset.refl m.found
  cases x <;> simp only [Sim.judged]
  any_goals exact play _ _ same
  · unfold Sim.make; split
    · exact .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ => .pure same
    · exact .pure same
  · unfold Sim.batch; split
    · exact .any fun _ => .any fun _ => .any fun _ => .any fun _ => .any fun _ => .pure same
    · exact .pure same
  · unfold Sim.reshare; split
    · exact .any fun _ => .any fun _ => .any fun _ => .pure same
    · exact .pure same
  · next r j x =>
    refine Yields.bind (P := fun m' => m.found ⊆ m'.found) ?_ fun m' h => play m' _ h
    unfold Sim.before
    cases m.s.runs[r]? with
    | none => exact .pure same
    | some u =>
      simp only [Option.elim]
      split
      · split
        · exact .pure (List.subset_cons_self ..)
        · exact .pure (List.subset_cons_self ..)
        · split_ifs
          · exact .pure same
          · exact .map (.all fun _ => same)
        · exact .pure same
      · exact .pure same
  · split
    · exact .map (.all fun _ => same)
    · exact play _ _ same
  · split
    · split_ifs
      · refine Yields.bind (P := fun m' => m.found ⊆ m'.found) ?_ fun m' h => play m' _ h
        unfold Sim.aim
        dsimp only
        split
        · exact .map (.all fun _ => same)
        · exact .map (.all fun _ => same)
        · exact .map (.all fun _ => same)
        · exact .pure same
      · exact .pure same
    · exact play _ _ same
theorem staysFound : StaysFound := by
  rintro G O D x ⟨g, hg, k, hk, hs, y⟩ r hr
  rw [bothSim, fixed_under, PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  obtain ⟨k', hk', e, e'⟩ := onBox_lasts (I := fun l => ∃ k' ∈ l[g.1]?, k'.shown = k.shown ∧ k'.live = k.live)
    (fun x l ⟨k', hk', e, e'⟩ r hr => let ⟨k₂, h₂, e₂, e₂'⟩ := (answer_lasts _ x hk' (e ▸ hs)).fixed O r hr
      ⟨k₂, h₂, e₂.trans e, e₂'.trans e'⟩) _ _ ⟨k, hk, rfl, rfl⟩ r hr
  exact ⟨g, (found_lasts _ x D.1).onBox O _ r hr hg, k', hk', e ▸ hs, e' ▸ y⟩

variable {O : Table} {D : Duo G} {r : ℕ} {j : Party G} {u : Run G}
theorem Duo.Facts.found (F : D.Facts O) (shifts : Shifts) (reads : Reads) (n : ¬ (u matches .keygen ..))
    (e : D.1.s.runs[r]? = some u) (l : lead u.parties = some j) {key : StoredShare} (x : D.Has O key) (of : u.of = key.of) {d dw a}
    (s : (D.1.s.place r j).seen.getLast? = some (.sums d dw a)) : D.Found ∨ (D.Valid r d ↔ d = (D.1.told r).d) := by
  by_cases hd : d = (D.1.told r).d
  · refine .inr ⟨fun _ => hd, fun _ => ⟨u, e, by rw [hd, sub_self]; rfl, ?_⟩⟩
    rw [hd, sub_self]
    funext b
    show (0 : Fin 3 → Fp) = coords (elem 0 * _)
    rw [map_zero, zero_mul, map_zero]
  by_cases v : D.Valid r d
  swap
  · exact .inr ⟨fun y => absurd y v, fun y => absurd y hd⟩
  rw [D.valid_eq e, of] at v
  obtain ⟨⟨c, hc⟩, img, -⟩ := F.keys _ (List.mem_of_getElem? (Duo.holder_at x.lt))
  have rng : InRange (D.holder key.of).s := hc ▸ reads.2.1 c
  have ratio := (shifts _ _).2.1 0 (sub_ne_zero.2 hd) v.1 ((valid_iff v.1 0).1 v)
  refine .inl ⟨_, of ▸ F.guessed r j d dw a u e l n s, _, Duo.holder_at x.lt, x.shown, _, x.live, ?_⟩
  have g : guess (d - (D.1.told r).d) = (D.holder key.of).s := by
    rw [guess, ratio, Box.plain, (reads.1 _ _).1]; exact reads.2.2 _ rng
  show Finds _ _ (guess _)
  rw [g]
  exact ⟨rng, img _ x.live⟩
theorem «until» (shifts : Shifts) (reads : Reads) : Until := by
  intro G O D _ F x
  cases x
  any_goals exact .inr rfl
  next r j x =>
  suffices h : D.Found ∨ D.1.before D.Valid r j x = D.1.before (fun r d => d = (D.1.told r).d) r j x from
    h.imp_right fun e => by simp only [both, bothSim, Sim.answer, Sim.judged, e]
  unfold Sim.before
  cases e : D.1.s.runs[r]? with
  | none => exact .inr rfl
  | some u =>
    simp only [Option.elim]
    split
    swap
    · exact .inr rfl
    next l =>
    suffices h : D.Found ∨ ((D.1.told r).Holds (D.Valid r) u (D.1.s.place r j).seen ↔
        (D.1.told r).Holds (· = (D.1.told r).d) u (D.1.s.place r j).seen) from h.imp_right fun e => by simp only [e]
    have ran := F.runs r u e
    have key {k d dw a} (x : D.Has O k) (of : u.of = k.of) (n) := F.found shifts reads n e l x of (d := d) (dw := dw) (a := a)
    generalize (D.1.s.place r j).seen = L at key
    unfold Told.Holds
    split
    · exact key (ran.batch _ _ rfl) rfl nofun rfl
    · exact .inr Iff.rfl
    · exact (key (ran.hand _ _ _ _ rfl).1 rfl nofun rfl).imp_right (and_congr_right' ·)
    all_goals exact .inr Iff.rfl
end MoulinUnaided.Box
