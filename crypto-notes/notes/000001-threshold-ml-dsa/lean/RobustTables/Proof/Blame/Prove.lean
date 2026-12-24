import RobustTables.Proof.Blame.ProveHost
import RobustTables.Proof.Sworn.OnProve

/-! # Steps 1 to 3 of an account in the simulated run -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Proving
variable {C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns Y C} {u u' : Sim Y C} {j : p.Party} {c : X.Fore ⊕ X.Aft}

/-- A signature that fails is noted. -/
theorem step_failed {x r} (h : Step C' Q key g x u r u') (f : Fails u.book u'.book x r) : u'.failed := by
  obtain ⟨v, -, h⟩ := mem_fixed_bind.1 h
  obtain ⟨a, -, h⟩ := mem_fixed_bind.1 h
  cases mem_fixed_pure.1 h
  exact .inr f
variable (C' key g) in
/-- A new account of an honest party on values that it has sent. -/
structure New (u : Sim Y C) (j : p.Party) (c : X.Fore ⊕ X.Aft) (r : Option ((Y.accounting C).Talk × Option Y.Γ.Sig)) (u' : Sim Y C) : Prop where
  honest : j ∉ C
  told : Sworn.Told u.state j c
  own : u'.up.1 = (u.up.1.1, Sworn.Proving.given u.oath j c r)
  said : u'.log.said = u.log.said
  state : u'.state = u.state
  note : u.note ⊆ u'.note
  book : u'.book.key = u.book.key ∧ u'.book.shown = u.book.shown ∧ u.book.signed ⊆ u'.book.signed
  table : Held g u'.chains
  vals : u'.chains.2 = update u.chains.2 (j, c) (u.chains.2 (j, c) <|> some (trueVal C' key g u (j, c)))
  ends : (∃ d t, Leads u'.chains.1 (j, c) (more g (.name j c)) d t ∧
    Checks.Stops (G := (Y.accounting C).toChecks) (statementOf Y (low g) u.state.1 j c) t) ∨ u'.failed ∨
      ∃ t σ, r = some (t, some σ) ∧ Given g u' j c t σ

/-- The call changes nothing, or gives a new account. -/
theorem mem_step (up : Upheld C' key g u) {r} (h : Step C' Q key g (.inr (.prove j c)) u r u') :
    (u'.up = u.up ∧ u'.chains = u.chains ∧ (u.oath.fixed ≠ none → j ∉ C → (∀ r₀, u.oath.proved j c = some r₀ → r = r₀) ∧
      (u.oath.proved j c = none → ¬ Sworn.Told u.state j c ∧ r = none))) ∨ New C' key g u j c r u' := by
  have failed := step_failed h
  obtain ⟨y, hy, rfl, e₁, e₂⟩ := mem_watch C' Q key g _ (gives_value C' key g u j c) h
  obtain ⟨n, R, _, ⟨w, fix, done⟩, L, b, N, s⟩ := u
  obtain ⟨n', R', _, up'⟩ := u'
  dsimp only at e₁ e₂
  subst e₁ e₂
  have kept := up.kept; have tracks := up.tracks; have table : Held g R := up.table
  dsimp only [Sim.state, Sim.book, Sim.log, Sim.note, Sim.oath] at hy kept tracks failed ⊢
  generalize hv : trueVal C' key g _ (j, c) = v at hy
  obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 (show y ∈ (lawWith _ ((fun r => (r.1, w, r.2)) <$>
    deed C' (falsePorts w.1) w.1 ⟨fix, done⟩ True (.prove j c)) _).support from hy)
  clear hy
  simp only [deed, proving] at ha
  cases fix with
  | none => cases mem_lawWith_pure.1 ha; exact .inl ⟨rfl, rfl, fun e => (e rfl).elim⟩
  | some k =>
  cases old : done j c with
  | some r =>
    rw [old] at ha
    cases mem_lawWith_pure.1 ha
    exact .inl ⟨rfl, rfl, fun _ _ => ⟨fun _ e => Option.some.inj e, nofun⟩⟩
  | none =>
  simp only [old, Option.elim_some, Option.elim_none] at ha
  by_cases hj : j ∈ C
  · rw [if_pos hj] at ha; cases mem_lawWith_pure.1 ha; exact .inl ⟨rfl, rfl, fun _ e => (e hj).elim⟩
  rw [if_neg hj, tower_port_seq _ _ _ _ _ (kept_pure v (safe_told ..) R (false_told C' Q key g N kept hj w.1 c))] at ha
  by_cases told : Sworn.Told s j c
  swap
  · rw [if_neg told] at ha; cases mem_lawWith_pure.1 ha; exact .inl ⟨rfl, rfl, fun _ _ => ⟨nofun, fun _ => ⟨told, rfl⟩⟩⟩
  rw [if_pos told, tower_port_seq _ _ _ _ _ (kept_pure v (safe_world ..) R (false_world C' Q key g N s w.1 _ _)),
    tower_port_seq _ _ _ _ _ (kept_pure v (safe_statement ..) R (false_statement C' Q key g N s tracks.1 j c)),
    tower_port_seq (x := (falsePorts w.1).extra (.inl (.name j c))) _ _ _ _ _ (kept_name C' Q key g v N s R j c)] at ha
  obtain ⟨m, hm, ha⟩ := mem_lawWith_seq.1 ha
  obtain ⟨R', d', t', a₁, a₂, a₃, a₄, a₅, a₆⟩ := mem_prove C' Q key g v (R := onName g v R j c) (update_true table (.name (j, c)) _)
    (update_full table (.name (j, c))) m hm
  have sub := subset_noted (.name j c) (more g (.name j c)) N
  rw [a₁] at ha
  refine .inr ?_
  subst hv
  cases e : m.1 with
  | none =>
    simp only [e, Option.elim_none, pure_bind] at ha
    cases mem_lawWith_pure.1 ha
    exact ⟨hj, told, rfl, rfl, rfl, sub, ⟨rfl, rfl, List.Subset.refl _⟩, a₃, a₂, .inl ⟨d', t', a₄, a₅ e⟩⟩
  | some t =>
    obtain ⟨rfl, b₂, b₃⟩ := a₆ t e
    simp only [e, Option.elim_some, LawfulMonad.bind_assoc] at ha
    rw [tower_port_seq _ _ _ _ _ (kept_pure _ (c := (falsePorts w.1).extra (.inl (.summary _))) ⟨id, fun _ => trivial⟩ R'
      (false_more w.1 (z := .summary _) (fun _ _ _ => nofun) _ s)), lawWith_seq, lawWith_map, tower_sign] at ha
    simp only [PMF.map_comp, PMF.bind_map, PMF.mem_support_bind_iff, comp_apply, lawWith_pure, PMF.mem_support_pure_iff] at ha
    obtain ⟨o, ho, rfl⟩ := ha
    refine ⟨hj, told, rfl, rfl, rfl, List.Subset.trans sub (List.subset_cons_self ..), ⟨rfl, rfl, List.subset_cons_self ..⟩, a₃, a₂,
      .inr (or_iff_not_imp_right.2 fun no => failed ⟨_, rfl, fun ⟨t₀, σ, x, good⟩ => no ?_⟩)⟩
    cases x
    exact ⟨t, σ, rfl, ⟨d', a₄.mono a₃⟩, b₂, b₃, good, .inr List.mem_cons_self⟩

/-- A row on values that were sent masks positions of its list alone. -/
theorem proper {s : X.State} (k : Kept C C' key (low g) s) (told : Sworn.Told s j c) : Proper' c := by
  rcases c with _ | _ | ⟨d, mine, ψ⟩
  · trivial
  · trivial
  · obtain ⟨b, -⟩ := k.whole.1.told j _ told
    exact ⟨b.total, b.short⟩
theorem Given.grows {i c t σ} (h : Given g u i c t σ) (e : u'.state = u.state) (a : u'.book.key = u.book.key) (b : u'.book.shown = u.book.shown)
    (d : u.book.signed ⊆ u'.book.signed) : Given g u' i c t σ :=
  ⟨h.leads, e ▸ h.goes, e ▸ h.length, by rw [e]; exact ⟨a ▸ h.passes.1, h.passes.2.imp (b ▸ id) fun x => d x⟩⟩
variable {r : Option ((Y.accounting C).Talk × Option Y.Γ.Sig)}
theorem New.fixed (h : New C' key g u j c r u') : u'.oath.fixed = u.oath.fixed := congrArg (·.2.fixed) h.own
theorem New.front (h : New C' key g u j c r u') : u'.up.1.1 = u.up.1.1 := congrArg (·.1) h.own
theorem New.value (h : New C' key g u j c r u') (x) : trueVal C' key g u' x = trueVal C' key g u x := by
  simp only [trueVal, streams, h.fixed, h.state]
/-- A stop and a failed signature are bad events. -/
theorem New.bad (fine : X.Fine C C' ε) (ok : Y.Ok C) (up : Upheld C' key g u) (h : New C' key g u j c r u') :
    u'.Bad ∨ ∃ t σ, r = some (t, some σ) ∧ Given g u' j c t σ := by
  rcases h.ends with ⟨d, t, a, b⟩ | f | w
  on_goal 2 => exact .inl (.inr (.inr f))
  on_goal 2 => exact .inr w
  have e : u'.chains.2 (j, c) = some (trueVal C' key g u (j, c)) := by
    rw [h.vals, update_self]
    cases x : u.chains.2 (j, c) with
    | none => rfl
    | some v => rw [(up.vals _ v x).2 (proper up.kept h.told)]; rfl
  exact .inl (.inr (.inl ⟨_, _, _, d, t, a, e, fun s => (s (shapes p X Y C C' ε (low g) u.state.1 j c fine ok).1).2 h.honest b⟩))
theorem New.upheld (fine : X.Fine C C' ε) (ok : Y.Ok C) (up : Upheld C' key g u) (h : New C' key g u j c r u')
    (w : ∃ t σ, r = some (t, some σ) ∧ Given g u' j c t σ) : Upheld C' key g u' := by
  have named := ((truth_of (rowsExact_of rowKey rowWide) p X Y C C' ε key (low g) (keysIn g) u.state j fine ok up.kept).1 c h.told).1
  have front : u'.front = u.front := congrArg Prod.fst h.front
  refine ⟨h.state ▸ up.kept, h.state ▸ up.sane, by rw [h.front, h.state]; exact up.tracks, by rw [front, h.fixed]; exact up.first, h.table, fun x v e => ?_,
    h.book.1 ▸ up.keys, fun i c' r' e => ?_, fun i sm l e => ?_⟩
  · rw [h.state, h.value]
    rw [h.vals] at e
    by_cases a : x = (j, c)
    · subst a
      rw [update_self] at e
      cases x : u.chains.2 (j, c) with
      | none => rw [x] at e; cases e; exact ⟨named, fun _ => rfl⟩
      | some v' => rw [x] at e; cases e; exact up.vals _ _ x
    · rw [update_of_ne a] at e; exact up.vals x v e
  · have o : u'.oath = Sworn.Proving.given u.oath j c r := congrArg Prod.snd h.own
    rw [o] at e
    rw [h.state]
    by_cases a : i = j ∧ c' = c
    · obtain ⟨rfl, rfl⟩ := a
      simp only [Sworn.Proving.given, update_self, Option.some.injEq] at e
      exact ⟨h.honest, h.told, e ▸ w⟩
    · have e' : u.oath.proved i c' = some r' := by
        by_cases b : i = j
        · subst b
          simpa only [Sworn.Proving.given, update_self, update_of_ne fun x : c' = c => a ⟨rfl, x⟩] using e
        · simpa only [Sworn.Proving.given, update_of_ne b] using e
      obtain ⟨a₁, a₂, t, σ, a₃, a₄⟩ := up.proved i c' r' e'
      exact ⟨a₁, a₂, t, σ, a₃, Given.grows a₄ h.state h.book.1 h.book.2.1 h.book.2.2⟩
  · rw [h.said] at e ⊢
    obtain ⟨z, a₁, a₂, a₃, a₄, a₅⟩ := up.said i sm l e
    refine ⟨z, a₁, h.note a₂, a₃, h.state ▸ a₄, ?_⟩
    simpa only [pointsOf, streams, h.fixed, front] using a₅
theorem same (up : Upheld C' key g u) (a : u'.up = u.up) (b : u'.chains = u.chains) : Upheld C' key g u' := by
  obtain ⟨n, R, _, w⟩ := u
  obtain ⟨n', R', _, w'⟩ := u'
  cases a; cases b
  exact ⟨up.kept, up.sane, up.tracks, up.first, up.table, up.vals, up.keys,
    fun j c r e => let ⟨a, b, t, σ, d, f⟩ := up.proved j c r e; ⟨a, b, t, σ, d, f.leads, f.goes, f.length, f.passes⟩, up.said⟩
end Proving
open Proving

theorem keepsProve_of (recorded : Recorded) : KeepsProve := by
  rintro p X Y C C' Q ε key g fine ok _ u r u' ⟨j, c, rfl⟩ up - h
  obtain ⟨n, -, t, v, -⟩ := recorded p X Y C C' Q ε key g fine ok _ u r u' h
  have count : u.count ≤ u'.count := n ▸ le_self_add
  have refl := Grows.refl u
  rcases mem_step up h with ⟨a, b, -⟩ | a
  · refine ⟨?_, .inr (same up a b)⟩
    obtain ⟨n, R, _, w⟩ := u
    obtain ⟨n', R', _, w'⟩ := u'
    cases a
    exact ⟨count, refl.later, refl.told, refl.note, t, v, rfl, refl.signed, refl.shown, refl.fixed, refl.said⟩
  · exact ⟨⟨count, a.state ▸ refl.later, a.state ▸ refl.told, a.note, t, v, a.book.1, a.book.2.2, a.book.2.1 ▸ refl.shown, a.fixed ▸ refl.fixed, a.said ▸ refl.said⟩,
      (a.bad fine ok up).imp_right (a.upheld fine ok up)⟩

theorem onProve : OnProve := by
  intro p X Y C C' Q ε key g fine ok u u' j c r up hj fix h
  rcases mem_step up h with ⟨a, b, e⟩ | a
  · obtain ⟨e₁, e₂⟩ := e fix hj
    refine ⟨by rw [a], congrArg (·.2.2.2.2) a, congrArg (·.2.1.said) a, .inr ?_⟩
    cases x : u.oath.proved j c with
    | none => rw [if_neg (e₂ x).1]; exact (e₂ x).2
    | some r₀ =>
      obtain ⟨-, told, t, σ, y, z⟩ := up.proved j c r₀ x
      have book : u'.book = u.book := congrArg (·.2.2.1) a
      rw [if_pos told]
      exact ⟨t, σ, (e₁ _ x).trans y, Given.grows z (congrArg (·.2.2.2.2) a) (by rw [book]) (by rw [book]) (by rewrite [book]; exact List.Subset.refl _)⟩
  · exact ⟨a.front, a.state, a.said, by rw [if_pos a.told]; exact a.bad fine ok up⟩

end RobustTables.Blame
