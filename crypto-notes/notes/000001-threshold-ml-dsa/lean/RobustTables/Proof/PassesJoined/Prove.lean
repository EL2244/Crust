import RobustTables.Proof.PassesJoined.ProveHost
import RobustTables.Proof.Joined.Game.OnProve
import RobustTables.Proof.Joined.RowsShape
import RobustTables.Proof.Sworn.OnProve

/-! # Steps 1 to 3 of an account in the simulated run -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open RobustTables.Knitting (statedOf subset_noted tower_port_seq tower_sign)
open RobustTables.Knitting.Proving (given)
set_option linter.unusedSectionVars false
namespace Proving
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {u u' : Sim J C} {j : p.Party} {c : J.Matter}

/-- A signature that fails is noted. -/
theorem step_failed {x r} (h : Step U w Q key g x u r u') (f : Fails u.book u'.book x r) : u'.failed := by
  obtain ⟨v, -, h⟩ := mem_fixed_bind.1 h
  obtain ⟨a, -, h⟩ := mem_fixed_bind.1 h
  cases mem_fixed_pure.1 h
  exact .inr f
theorem stated_some {a : All X} {s : J.Inside C} {K S} (h : statedOf a s K j c = some S) : S = claimOf a s.1.1.1 j c ∧ Said s.1.1 j c ∧ ∀ y, c = .inr y → K j y.1 = some y.2 := by
  rcases c with c | y <;> simp only [statedOf] at h <;> split_ifs at h with e <;> cases h
  exacts [⟨rfl, e, nofun⟩, ⟨rfl, trivial, by rintro _ ⟨⟩; exact e⟩]
/-- The statements of claims are admitted. -/
theorem admitted (fine : X.Fine C U.1 ε) (ok : J.Ok C) (a : All X) (F : X.Front) (c : X.Fore ⊕ X.Aft) : Allowed (J := J.toJoint) C (claimOf a F j (.inl c)) :=
  let h := Sworn.shapes p X J.Y C U.1 ε a F j c fine ok.ledger
  RobustTables.Knots.allowed_lone (Rowing.admitted_wider h.1 h.2.1 h.2.2.1 fun r => by rw [(h.2.2.2 r).1]; exact Nat.zero_le _)
/-- A matter that is owed has an admitted statement. -/
theorem stated_owes (fine : X.Fine C U.1 ε) (ok : J.Ok C) (h : Owes u j c) :
    (statedOf (low g) u.inside u.board.records j c).filter (fun S => decide (Allowed C S)) ≠ none := by
  rcases c with c | y
  · simp only [statedOf, if_pos (show Sworn.Told u.inside.1.1 j c from h), Option.filter_some, decide_eq_true (admitted fine ok (low g) u.inside.1.1.1 c)]
    exact fun e => nomatch (if_pos (decide_eq_true (admitted fine ok (low g) u.inside.1.1.1 c))).symm.trans e
  · simp only [statedOf, if_pos h.1, Option.filter_some]
    exact fun e => nomatch (if_pos (decide_eq_true h.2)).symm.trans e
variable (U g) in
/-- A new account of an honest party on values that it has sent. -/
structure New (u : Sim J C) (j : p.Party) (c : J.Matter) (r : Option ((J.accounting C).Talk × Option J.Y.Γ.Sig)) (u' : Sim J C) : Prop where
  honest : j ∉ C
  told : Said u.state j c
  held : ∀ y, c = .inr y → u.board.records j y.1 = some y.2
  known : u.board.known ≠ none
  caps : Allowed C (claimOf (low g) u.state.1 j c)
  own : u'.up.1 = (u.up.1.1, given u.oath j c r)
  said : u'.log.said = u.log.said
  state : u'.low = u.low
  note : u.note ⊆ u'.note
  book : u'.book.key = u.book.key ∧ u'.book.shown = u.book.shown ∧ u.book.signed ⊆ u'.book.signed
  table : Held g u'.chains
  vals : u'.chains.2 = update u.chains.2 (j, c) (u.chains.2 (j, c) <|> some (trueVal U g u (j, c)))
  ends : (∃ d t, Leads u'.chains.1 (j, c) (more g (.name j c)) d t ∧
    Checks.Stops (G := (J.accounting C).toChecks) (flat C (claimOf (low g) u.state.1 j c)) t) ∨ u'.failed ∨
      ∃ t σ, r = some (t, some σ) ∧ Given g u' j c t σ

/-- The call changes nothing, or gives a new account. -/
theorem mem_step (up : Upheld U w key g u) {r} (h : Step U w Q key g (.inr (.prove j c)) u r u') :
    (u'.up = u.up ∧ u'.chains = u.chains ∧ (u.oath.fixed ≠ none → u.board.known ≠ none → j ∉ C → (∀ r₀, u.oath.proved j c = some r₀ → r = r₀) ∧
      (u.oath.proved j c = none → (statedOf (low g) u.inside u.board.records j c).filter (fun S => decide (Allowed C S)) = none ∧ r = none))) ∨ New U g u j c r u' := by
  have failed := step_failed h
  obtain ⟨y, hy, rfl, e₁, e₂⟩ := mem_watch U w Q key g _ (gives_value U g u j c) h
  obtain ⟨n, T, _, ⟨b₀, fix, done⟩, L, b, N, s⟩ := u
  obtain ⟨n', T', _, up'⟩ := u'
  dsimp only at e₁ e₂
  subst e₁ e₂
  have kept := up.kept; have tracks := up.tracks; have table : Held g T := up.table
  dsimp only [Sim.state, Sim.book, Sim.log, Sim.note, Sim.oath, Sim.low, Sim.inside, Sim.board] at hy kept tracks failed ⊢
  generalize hv : trueVal U g _ (j, c) = v at hy
  obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 (show y ∈ (lawWith _ ((fun r => (r.1, b₀, r.2)) <$>
    deed U (falsePorts b₀.1) b₀.1 ⟨fix, done⟩ True (.prove j c)) _).support from hy)
  clear hy
  simp only [deed, proving] at ha
  cases fix with
  | none => cases mem_lawWith_pure.1 ha; exact .inl ⟨rfl, rfl, fun e => (e rfl).elim⟩
  | some k =>
  cases old : done j c with
  | some r =>
    rw [old] at ha
    cases mem_lawWith_pure.1 ha
    exact .inl ⟨rfl, rfl, fun _ _ _ => ⟨fun _ e => Option.some.inj e, nofun⟩⟩
  | none =>
  simp only [old, Option.elim_some, Option.elim_none] at ha
  by_cases no : j ∈ C ∨ b₀.1.known = none
  · rw [if_pos no] at ha; cases mem_lawWith_pure.1 ha; exact .inl ⟨rfl, rfl, fun _ e e' => (no.elim e' e).elim⟩
  obtain ⟨hj, known⟩ := not_or.1 no
  rw [if_neg no, tower_port_seq _ _ _ _ _ (kept_pure v (safe_stated ..) T (false_stated U w Q key g N kept hj tracks.1.1 c))] at ha
  cases hS : (statedOf (low g) s.1 b₀.1.records j c).filter fun S => decide (Allowed C S) with
  | none => rw [hS] at ha; cases mem_lawWith_pure.1 ha; exact .inl ⟨rfl, rfl, fun _ _ _ => ⟨nofun, fun _ => ⟨rfl, rfl⟩⟩⟩
  | some S =>
  obtain ⟨st, caps⟩ := Option.filter_eq_some_iff.1 hS
  replace caps : Allowed C S := of_decide_eq_true caps
  obtain ⟨rfl, told, held⟩ := stated_some st
  rw [hS, Option.elim_some, tower_port_seq _ _ _ _ _ (kept_pure v (safe_world ..) T (false_world U w Q key g N s b₀.1 _ _ _)),
    tower_port_seq (x := (falsePorts b₀.1).extra (.inl (.name j c))) _ _ _ _ _ (kept_name U w Q key g v N s T j c)] at ha
  obtain ⟨m, hm, ha⟩ := mem_lawWith_seq.1 ha
  obtain ⟨T', d', t', a₁, a₂, a₃, a₄, a₅, a₆⟩ := mem_prove U w Q key g v (T := onName g v T j c) (update_true table (.name (j, c)) _)
    (update_full table (.name (j, c))) m hm
  have sub := subset_noted (.name j c) (more g (.name j c)) N
  rw [a₁] at ha
  refine .inr ?_
  subst hv
  cases e : m.1 with
  | none =>
    simp only [e, Option.elim_none, pure_bind] at ha
    cases mem_lawWith_pure.1 ha
    exact ⟨hj, told, held, known, caps, rfl, rfl, rfl, sub, ⟨rfl, rfl, List.Subset.refl _⟩, a₃, a₂, .inl ⟨d', t', a₄, a₅ e⟩⟩
  | some t =>
    obtain ⟨rfl, b₂, b₃⟩ := a₆ t e
    simp only [e, Option.elim_some, LawfulMonad.bind_assoc] at ha
    rw [tower_port_seq _ _ _ _ _ (kept_pure _ (c := (falsePorts b₀.1).extra (.inl (.summary _))) ⟨id, fun _ => trivial⟩ T'
      (false_more U w Q key g _ s b₀.1 (z := .summary _) (fun _ _ _ => nofun))), lawWith_seq, lawWith_map, tower_sign] at ha
    simp only [PMF.map_comp, PMF.bind_map, PMF.mem_support_bind_iff, comp_apply, lawWith_pure, PMF.mem_support_pure_iff] at ha
    obtain ⟨o, ho, rfl⟩ := ha
    refine ⟨hj, told, held, known, caps, rfl, rfl, rfl, List.Subset.trans sub (List.subset_cons_self ..), ⟨rfl, rfl, List.subset_cons_self ..⟩, a₃, a₂,
      .inr (or_iff_not_imp_right.2 fun no => failed ⟨_, rfl, fun ⟨t₀, σ, x, good⟩ => no ?_⟩)⟩
    cases x
    exact ⟨t, σ, rfl, ⟨d', a₄.mono a₃⟩, b₂, b₃, good, .inr List.mem_cons_self⟩

/-- A row on values that were sent masks positions of its list alone. -/
theorem proper {a : All X} {s : X.State} (k : Sworn.Kept C U.1 key a s) (told : Said s j c) : Proper' c := by
  rcases c with (_ | _ | ⟨d, mine, ψ⟩) | _
  · trivial
  · trivial
  · obtain ⟨b, -⟩ := k.whole.1.told j _ told
    exact ⟨b.total, b.short⟩
  · trivial
theorem given_grows {i c t σ} (h : Given g u i c t σ) (e : u'.state = u.state) (a : u'.book.key = u.book.key) (b : u'.book.shown = u.book.shown)
    (d : u.book.signed ⊆ u'.book.signed) : Given g u' i c t σ :=
  ⟨h.leads, e ▸ h.goes, e ▸ h.length, by rw [e]; exact ⟨a ▸ h.passes.1, h.passes.2.imp (b ▸ id) fun x => d x⟩⟩
variable {r : Option ((J.accounting C).Talk × Option J.Y.Γ.Sig)}
theorem New.fixed (h : New U g u j c r u') : u'.oath.fixed = u.oath.fixed := congrArg (·.2.fixed) h.own
theorem New.front (h : New U g u j c r u') : u'.up.1.1 = u.up.1.1 := congrArg (·.1) h.own
theorem New.board (h : New U g u j c r u') : u'.board = u.board := congrArg (·.1.1) h.own
theorem New.inside (h : New U g u j c r u') : u'.inside = u.inside := congrArg (·.1) h.state
theorem New.held' (h : New U g u j c r u') : u'.state = u.state := congrArg (·.1.1.1) h.state
theorem New.world (h : New U g u j c r u') : worldAt g u' = worldAt g u := by
  funext a b; simp only [worldAt, streams, h.fixed, h.board]
theorem New.value (h : New U g u j c r u') (x) : trueVal U g u' x = trueVal U g u x := by
  simp only [trueVal, streams, h.fixed, h.world, show u'.front = u.front from congrArg (·.front) h.board]
/-- A stop and a failed signature are bad events. -/
theorem New.bad (up : Upheld U w key g u) (h : New U g u j c r u') : u'.Bad ∨ ∃ t σ, r = some (t, some σ) ∧ Given g u' j c t σ := by
  rcases h.ends with ⟨d, t, a, b⟩ | f | y
  on_goal 2 => exact .inl (.inr (.inr (.inl f)))
  on_goal 2 => exact .inr y
  have e : u'.chains.2 (j, c) = some (trueVal U g u (j, c)) := by
    rw [h.vals, update_self]
    cases x : u.chains.2 (j, c) with
    | none => rfl
    | some v => rw [(up.vals _ v x).2 (proper up.kept h.told)]; rfl
  have same : claimOf (low g) u.front j c = claimOf (low g) u.state.1 j c := claimOf_congr _ up.tracks.1.1 j c
  exact .inl (.inr (.inl ⟨_, _, _, d, t, a, e, fun s => (s (show Groups.Valid (G := (J.accounting C).toChecks) (claimOf (low g) u.front j c) from same ▸ h.caps.1)).2
    h.honest (show Checks.Stops (G := (J.accounting C).toChecks) (flat C (claimOf (low g) u.front j c)) t from same ▸ b)⟩))
/-- The values of the matter stand. -/
theorem New.named (fine : X.Fine C U.1 ε) (ok : J.Ok C) (up : Upheld U w key g u) (h : New U g u j c r u') : Named u.inside (sourcesOf c).1 (sourcesOf c).2 := by
  have known : u.inside.1.2.1.known ≠ none := up.tracks.2.1 ▸ h.known
  rcases c with c | ⟨b, y⟩
  · exact ⟨((Sworn.truth_of (Sworn.rowsExact_of Sworn.rowKey Sworn.rowWide) p X J.Y C U.1 ε key (low g) (keysIn g) u.state j fine ok.ledger up.kept).1 c h.told).1,
      known, nofun⟩
  obtain ⟨-, first, -, G, ground, -⟩ := up.runs.records j b y (h.held _ rfl)
  obtain ⟨k, -, ground⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 ground)
  obtain ⟨o, ho, -⟩ := Option.map_eq_some_iff.1 ground
  have stands : u.inside.1.2.1.offers b ≠ none := ho.trans_ne nofun
  refine ⟨⟨first, fun y hy => ?_⟩, known, fun b' hb => List.mem_singleton.1 hb ▸ stands⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hy
  exact (up.runs.offers b stands).2 n hn
theorem New.upheld (fine : X.Fine C U.1 ε) (ok : J.Ok C) (up : Upheld U w key g u) (h : New U g u j c r u')
    (y : ∃ t σ, r = some (t, some σ) ∧ Given g u' j c t σ) : Upheld U w key g u' := by
  have named := h.named fine ok up
  have front : u'.front = u.front := congrArg (·.front) h.board
  refine ⟨h.held' ▸ up.kept, h.held' ▸ up.sane, by rw [h.state, h.board]; exact up.runs, by rw [h.front, h.inside]; exact up.tracks,
    by rw [front, h.fixed, h.board]; exact up.first, h.table, fun x v e => ?_, h.book.1 ▸ up.keys, fun i c' r' e => ?_, fun i sm l e => ?_⟩
  · rw [h.inside, h.value]
    rw [h.vals] at e
    by_cases a : x = (j, c)
    · subst a
      rw [update_self] at e
      cases x : u.chains.2 (j, c) with
      | none => rw [x] at e; cases e; exact ⟨named, fun _ => rfl⟩
      | some v' => rw [x] at e; cases e; exact up.vals _ _ x
    · rw [update_of_ne a] at e; exact up.vals x v e
  · have o : u'.oath = given u.oath j c r := congrArg Prod.snd h.own
    rw [o] at e
    rw [h.held']
    by_cases a : i = j ∧ c' = c
    · obtain ⟨rfl, rfl⟩ := a
      simp only [Knitting.Proving.given, update_self, Option.some.injEq] at e
      exact ⟨h.honest, h.told, e ▸ y⟩
    · have e' : u.oath.proved i c' = some r' := by
        by_cases b : i = j
        · subst b
          simpa only [Knitting.Proving.given, update_self, update_of_ne fun x : c' = c => a ⟨rfl, x⟩] using e
        · simpa only [Knitting.Proving.given, update_of_ne b] using e
      obtain ⟨a₁, a₂, t, σ, a₃, a₄⟩ := up.proved i c' r' e'
      exact ⟨a₁, a₂, t, σ, a₃, given_grows a₄ h.held' h.book.1 h.book.2.1 h.book.2.2⟩
  · rw [h.said] at e ⊢
    obtain ⟨z, a₁, a₂, a₃, a₄, a₅⟩ := up.said i sm l e
    refine ⟨z, a₁, h.note a₂, a₃, h.inside ▸ a₄, ?_⟩
    simpa only [pointsOf, streams, h.fixed, h.world] using a₅
theorem same (up : Upheld U w key g u) (a : u'.up = u.up) (b : u'.chains = u.chains) : Upheld U w key g u' := by
  obtain ⟨n, T, _, y⟩ := u
  obtain ⟨n', T', _, y'⟩ := u'
  cases a; cases b
  exact ⟨up.kept, up.sane, up.runs, up.tracks, up.first, up.table, up.vals, up.keys,
    fun j c r e => let ⟨a, b, t, σ, d, f⟩ := up.proved j c r e; ⟨a, b, t, σ, d, f.leads, f.goes, f.length, f.passes⟩, up.said⟩
theorem grows (count : u.count ≤ u'.count) (s : u'.low = u.low) (n : u.note ⊆ u'.note) (t : ∀ z a, u.chains.1 z = some a → u'.chains.1 z = some a)
    (v : ∀ x a, u.chains.2 x = some a → u'.chains.2 x = some a) (b : u'.book.key = u.book.key ∧ u'.book.shown = u.book.shown ∧ u.book.signed ⊆ u'.book.signed)
    (f : u'.oath.fixed = u.oath.fixed) (l : u'.log.said = u.log.said) : Grows u u' := by
  have a : u'.state = u.state := congrArg (·.1.1.1) s
  have c : u'.track = u.track := congrArg (·.1.1.2.1) s
  have d : u'.trail = u.trail := congrArg (·.2) s
  exact ⟨count, a ▸ ⟨fun _ => id, subset_rfl, fun _ _ => id, fun _ _ => rfl, fun _ _ => id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => id,
    fun _ => subset_rfl, fun _ _ o h => ⟨o, h, rfl, List.prefix_refl _⟩⟩, a ▸ fun _ _ => id, n, t, v, b.1, b.2.2, b.2.1 ▸ subset_rfl, f ▸ fun _ => id,
    l ▸ fun _ _ _ _ => id, c ▸ fun _ => id, c ▸ fun _ _ => id, d ▸ fun _ _ => id⟩
end Proving
open Proving

theorem keepsProve_of (recorded : Recorded) : KeepsProve := by
  rintro p X J _ _ _ C U w Q ε key g fine ok _ u r u' ⟨j, c, rfl⟩ up - h
  obtain ⟨n, -, t, v, -⟩ := recorded p X J C U w Q ε key g fine ok _ u r u' h
  have count : u.count ≤ u'.count := n ▸ le_self_add
  rcases mem_step up h with ⟨a, b, -⟩ | a
  · refine ⟨?_, .inr (same up a b)⟩
    obtain ⟨n, T, _, y⟩ := u
    obtain ⟨n', T', _, y'⟩ := u'
    cases a
    exact grows count rfl (List.Subset.refl _) t v ⟨rfl, rfl, List.Subset.refl _⟩ rfl rfl
  · exact ⟨grows count a.state a.note t v a.book a.fixed a.said, (a.bad up).imp_right (a.upheld fine ok up)⟩

theorem onProve : OnProve := by
  intro p X J _ _ _ C U w Q ε key g fine ok u u' j c r up hj named h
  rcases mem_step up h with ⟨a, b, e⟩ | a
  · obtain ⟨e₁, e₂⟩ := e (up.first named).1 (up.first named).2 hj
    refine ⟨by rw [a], congrArg (·.2.2.2.2) a, congrArg (·.2.1.said) a, .inr ?_⟩
    cases x : u.oath.proved j c with
    | none => exact ⟨fun o => (stated_owes fine ok o (e₂ x).1).elim, fun _ => (e₂ x).2⟩
    | some r₀ =>
      obtain ⟨-, told, t, σ, y, z⟩ := up.proved j c r₀ x
      have book : u'.book = u.book := congrArg (·.2.2.1) a
      exact ⟨fun _ => ⟨t, σ, (e₁ _ x).trans y, given_grows z (congrArg (·.2.2.2.2.1.1.1) a) (by rw [book]) (by rw [book]) (by rewrite [book]; exact List.Subset.refl _)⟩,
        fun n => (n told).elim⟩
  · exact ⟨a.front, a.state, a.said, (a.bad up).imp_right fun y => ⟨fun _ => y, fun n => (n a.told).elim⟩⟩

end RobustTables.Passes.Onward
