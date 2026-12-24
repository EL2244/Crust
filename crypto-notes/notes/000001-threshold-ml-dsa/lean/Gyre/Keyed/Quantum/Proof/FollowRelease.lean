import Gyre.Keyed.Quantum.Proof.FollowReleaseRun
/-! # The move release of Follows -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
variable (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
variable {T : Table p π} {z : Seeds p.N π} {ω : Late.Draws (kinds p π)} {u : Mem p π × Log p π} {v : Mem p π × Late.State (kinds p π)}

theorem sim_release_idle {m : Mem p π} {n} (t) (h : ∀ x b V, m.state.procs[n]? = some x → x.batch = some b → x.halted = false → x.seen = some V →
    (∃ v note k, (place Γ H E x).1 = .show v note k) ∨ (∃ v k, (place Γ H E x).1 = .tell v k) → False) :
    sim T ω mat Γ H E (mimic z enc mat Γ H E (.release n) m) t = pure (({}, m), t) := by
  cases hp : m.state.procs[n]? with
  | none =>
    have g : Gives (cut T t) z 0 True m m.book (do drive enc mat Γ H E z.public (← sieve Γ H E m (.release n)) m.state) ({}, m.state) ∅ := by
      rw [sieve_other Γ H E m trivial, pure_bind]
      exact gives_release_idle enc mat Γ H E _ fun _ x _ _ _ e => by cases hp.symm.trans e
    cases hr : m.state.record <;> simp only [mimic, Move.proc, hp, hr] <;> exact (sim_gives T z ω mat Γ H E g _).trans rfl
  | some x =>
    simp only [mimic, Move.proc, hp]
    split
    · rename_i V b c locked hh hs hb e
      have e₁ : (place Γ H E x).1 = c := congrArg Prod.fst e
      rw [if_neg]; · rfl
      cases c <;> simp only [Bool.false_eq_true, not_false_eq_true]
      exacts [(h x b V hp hb hh hs (.inl ⟨_, _, _, e₁⟩)).elim, (h x b V hp hb hh hs (.inr ⟨_, _, e₁⟩)).elim]
    · rfl
theorem tell_shape {c c' : Plan Fq} (h : c.map (fun _ => PUnit.unit) = c'.map fun _ => PUnit.unit) {v k} (e : c = .tell v k) :
    ∃ v' k', c' = .tell v' k' := by
  subst e
  cases c' <;> simp only [Plan.map, reduceCtorEq] at h
  exact ⟨_, _, rfl⟩
theorem job'_inj (c : Digest) {a b : Typed.Job} (h : job' (p := p) (π := π) c a = job' c b) : a = b := by
  cases a <;> cases b <;> simp_all [job']
/-- A new first opening in game 3 and in the late game. -/
theorem Rel.mark (R : Rel T z ω u v) {n : ℕ} {x y b V W} (hx : u.1.state.procs[n]? = some x) (hy : v.2.procs[n]? = some y) (hb : x.batch = some b)
    (hW : W.V = V.V) (k : ℕ) : Rel T z ω ({ u.1 with state := { u.1.state with first := firsts Γ H E u.1.state x b V k } }, u.2)
      (v.1, { v.2 with first := lfirsts Γ H E v.2 y b.sid W k }) := by
  obtain ⟨y', hy', tw⟩ := R.procs n x hx
  cases hy.symm.trans hy'
  refine { R with state := R.state, procs := fun n x hx => ?_, first := ?_ }
  · obtain ⟨y, hy, tw⟩ := R.procs n x hx; exact ⟨y, hy, tw.disk rfl (List.Subset.refl _)⟩
  · have e : (∃ k, (y.job, b.sid, W.V, k) ∈ v.2.first) ↔ ∃ k, (x.job, b.sid, V.V, k) ∈ u.1.state.first := by
      rw [R.first, tw.job, hW]
      refine exists_congr fun k => ⟨fun h => ?_, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
      obtain ⟨⟨j, a⟩, h, e⟩ := List.mem_map.1 h
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
      cases job'_inj _ e₁; exact h
    show lfirsts Γ H E v.2 y b.sid W k = (firsts Γ H E u.1.state x b V k).map fun a => (job' u.1.context a.1, a.2)
    unfold lfirsts firsts
    rw [place_twin Γ H E tw fun _ => by rw [hb]; rfl]
    by_cases c : (place Γ H E x).2 ∧ ¬ ∃ k, (x.job, b.sid, V.V, k) ∈ u.1.state.first
    · rw [if_pos c, if_pos ⟨c.1, mt e.1 c.2⟩, List.map_cons, ← R.first, tw.job, hW]
    · rw [if_neg c, if_neg fun a => c ⟨a.1, mt e.2 a.2⟩, R.first]
theorem twins_saying {c : Digest} {l l' : Log p π} {s : Late.State (kinds p π)} {x : Proc p π} {y : Late.Proc (kinds p π)} (tw : Twins c l s x y)
    (sub : l ⊆ l') {b : Batch p π} {W : Late.Seen (kinds p π)} (hb : x.batch = some b) (hys : y.seen = some W) {w k d}
    (h₁ : (.statement k b.sid W.V (T.hash (.body w)), d) ∈ l') (h₂ : (.body w, T.hash (.body w)) ∈ l') (ps ll) :
    Twins c l' { s with procs := ps, log := ll } (saying x d) (lsaying T y W w) := by
  refine { tw.mono sub with key := tw.key, said := .cons ⟨b, hb, k, w, h₁, h₂⟩ (tw.mono sub).said, views := fun a ha => ?_ }
  rcases List.mem_cons.1 ha with rfl | ha
  · show W.rest <+: y.seen.elim [] (·.rest); rw [hys]; exact List.prefix_refl _
  · exact tw.views a ha
theorem tagsV_cut (s) (m m' : Mem p π) (ν ν') (x : Proc p π) (a b c sid d) :
    tagsV (cut T s) z ν True m' { x with s1 := a, mine := b, points := c } sid d = tagsV T z ν' True m x sid d := by
  funext l; unfold tagsV; congr 1; funext k; exact tagV_cut s m m' ν ν' ..
theorem step_release : Step.Release := by
  intro p π T z ω enc mat Γ G H E hp hT hr he hν n u v hc S R
  refine mirrors_of T z ω enc mat Γ H E (.release n) hc ?_
  rw [moveAt_plain _ trivial]
  by_cases act : ∃ x b V, u.1.state.procs[n]? = some x ∧ x.batch = some b ∧ x.halted = false ∧ x.seen = some V ∧
    ((∃ v note k, (place Γ H E x).1 = .show v note k) ∨ ∃ v k, (place Γ H E x).1 = .tell v k)
  swap
  · obtain ⟨l₁, e₁, s₁, -⟩ := gives_release_idle (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := u.1) (bk := u.1.book) enc mat Γ H E z.public
      (n := n) (s := u.1.state) (fun _ x b V _ h₁ h₂ h₃ h₄ h₅ => act ⟨x, b, V, h₁, h₂, h₃, h₄, h₅⟩) u.2
    rw [e₁, sim_release_idle enc mat Γ H E v.2 fun x' b V h₁ h₂ h₃ h₄ h₅ => ?_]
    · exact Cp.pure fun _ => ⟨rfl, R.mono_log s₁.subset⟩
    obtain ⟨x, hx⟩ : ∃ x, u.1.state.procs[n]? = some x :=
      ⟨_, List.getElem?_eq_getElem (R.shadows.length_eq ▸ (List.getElem?_eq_some_iff.1 h₁).1)⟩
    obtain ⟨a, bb, cc, hx'⟩ := R.shadow hx
    cases h₁.symm.trans hx'
    have sh := (place_shadow G H E x a bb cc).2
    exact act ⟨x, b, V, hx, h₂, h₃, h₄, h₅.imp (fun ⟨_, _, _, e⟩ => let ⟨_, _, e', _⟩ := show_shape sh e; ⟨_, _, _, e'⟩) fun ⟨_, _, e⟩ => tell_shape sh e⟩
  obtain ⟨x, b, V, hx, hb, hh, hs, hk⟩ := act
  obtain ⟨a, bb, cc, hx'⟩ := R.shadow hx
  have sh := (place_shadow G H E x a bb cc).2.symm
  have hxm := List.mem_of_getElem? hx
  obtain ⟨c, hrc, -⟩ := S.record (List.ne_nil_of_mem hxm)
  obtain ⟨y, hy, tw⟩ := R.procs n x hx
  have hsee := tw.seen
  rw [hs] at hsee
  obtain ⟨W, hys, eV⟩ := Option.map_eq_some_iff.1 hsee
  have hW : W.V = V.V := (Prod.mk.inj (Prod.mk.inj eV).2).2
  have hpl : Late.place Γ H E v.2 y = place Γ H E x := place_twin Γ H E tw fun _ => by rw [hb]; rfl
  have hyb : y.batch = some (b.sid, b.M) := by rw [tw.batch, hb]; rfl
  have hn : n < v.2.procs.length := (List.getElem?_eq_some_iff.1 hy).1
  have eW : (⟨W.D, W.rest, W.V⟩ : Seen p) = V := by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj eV; obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₂
    rw [e₁, e₂, e₃]
  rcases hk with ⟨w, note, k, hk⟩ | ⟨w, k, hk⟩
  · obtain ⟨l₁, e₁, s₁, a₁, -⟩ := gives_release_show (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := u.1) (bk := u.1.book) enc mat Γ H E
      z.public hrc hx hb hh hs hk u.2
    obtain ⟨ll, e₂⟩ := sim_release (z := z) enc mat Γ H E ω hx' hb hh hs true (let ⟨_, _, e', _⟩ := show_shape sh hk; ⟨_, _, _, e'⟩)
      (lq_release_show (T := T) mat Γ H E ω hy hyb (tw.halted.trans hh) hys (hpl ▸ hk)) (List.getElem?_set_self hn)
    rw [e₁, e₂, shareNode_shadow H E G, if_pos rfl, tagsV_cut _ u.1 v.1 0 (nth ω.2)]
    refine Cp.pure fun _ => ⟨rfl, ?_⟩
    have K := R.mark Γ H E hx hy hb hW note.length
    obtain ⟨y', hy', tw'⟩ := K.procs n x hx
    cases hy.symm.trans hy'
    have := K.advance (x₁ := saying x (T.hash (shareNode Γ H E T x b V w))) hx hx' hy s₁.subset rfl rfl rfl rfl rfl rfl
      (twins_saying tw' s₁.subset hb hys (by rw [hW]; exact a₁ _ (.inr rfl)) (a₁ _ (.inl rfl)) _ ll)
      (fun b' hb' _ i hi => K.pads n x y hx hy b' hb' (by rw [hs]; rfl) i hi) fun V' hV' msg hm => R.backed x hxm V' hV' msg hm
    have e : (lsaying T y W w).seen.map (fun W => (⟨W.D, W.rest, W.V⟩ : Seen p)) = x.seen := by
      show y.seen.map _ = _; rw [hys, hs, Option.map_some, eW]
    rw [e]; exact this
  · obtain ⟨l₁, e₁, s₁, a₁, -⟩ := gives_release_tell (T := T) (z := z) (ν := nth ω.2) (inlaid := True) (m := u.1) (bk := u.1.book) enc mat Γ H E
      z.public hrc hx hb hh hs hk u.2
    obtain ⟨ll, e₂⟩ := sim_release (z := z) enc mat Γ H E ω hx' hb hh hs false (tell_shape sh hk)
      (lq_release_tell (T := T) mat Γ H E ω hy hyb (tw.halted.trans hh) hys (hpl ▸ hk)) (List.getElem?_set_self hn)
    rw [e₁, e₂, shareNode_shadow H E G, if_neg Bool.false_ne_true]
    refine Cp.pure fun _ => ⟨rfl, ?_⟩
    have K := R.mark Γ H E hx hy hb hW 0
    obtain ⟨y', hy', tw'⟩ := K.procs n x hx
    cases hy.symm.trans hy'
    have := K.advance (x₁ := went T (saying x (T.hash (shareNode Γ H E T x b V w))) V .told) hx hx' hy s₁.subset rfl rfl rfl rfl rfl rfl
      (twins_went (twins_saying tw' s₁.subset hb hys (by rw [hW]; exact a₁ _ (.inr rfl)) (a₁ _ (.inl rfl)) v.2.procs ll) (List.Subset.refl _) hs hys .told _ ll)
      (fun b' hb' _ i hi => K.pads n x y hx hy b' hb' (by rw [hs]; rfl) i hi) fun V' hV' msg hm => by
        cases hV'; exact R.backed x hxm V hs msg (by simpa using hm)
    subst eW; exact this
end Gyre.Keyed.Typed.Lifted
