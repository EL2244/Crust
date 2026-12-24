import RobustTables.Proof.PassesJoined.SettleClose

/-! # The run for `u` ends with a pass of all honest preparers, or with an event on a cheater -/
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
open RobustTables.Blame (coupled_supp)
set_option linter.unusedSectionVars false
namespace Settling
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {ε : ℝ} {key : Key} {g : Fns J C} {u₀ u u' : Sim J C} {t : X.Asked × Ideal X} {D : ℤ} {n : Name} {K : Finset Name}
  {Z : J.Cheats C} {N : J.Net Z.σ} {E : Set Name}

/-! ## Accounts leave batches and runs as they are -/
abbrev Hushed {α : Type} (c : J.Player C α) : Prop := Safely Quiet (fun _ => True) c
theorem tell_quiet (k : Kit U ε J C) (x) (N : J.Net Z.σ) : Hushed (Knit.tell Z x N) :=
  (k.tells p X J C Z x N ({}, {}, {}) fun _ => False).mono (fun _ h => quiet_of_peeping h.2) fun _ _ => trivial
theorem gather_quiet {β : Type} {S} {h : p.Party → J.Player C (Option β)} {f} (a : ∀ j, Hushed (h j)) (b : ∀ x, Hushed (f x)) : Hushed (gather Z S h f) := by
  unfold gather
  refine Safely.bind (P := fun _ => True) (Safely.each fun j => ?_) fun x _ => (b x).bind fun _ _ => trivial
  exact .ite (fun _ => a j) fun _ => trivial
theorem does_quiet {x : J.Deed C} (h : Quiet (.inr x)) : Hushed (Knit.does x) := ⟨h, fun _ => trivial⟩
theorem talk_quiet (S : J.toJoint.Statement) (m : List (J.accounting C).Part) (i d l) : Hushed (Checks.talk (G := (J.accounting C).toChecks) S
    (fun r g e => Knit.does (.ask (.step r g e))) (fun t => pure (m.getD t.length 0)) i d l) := by
  induction i generalizing d l with
  | zero => trivial
  | succ i ih => exact ⟨trivial, fun _ => Safely.ite (fun _ => trivial) fun _ => ih _ _⟩
theorem accounts_quiet (k : Kit U ε J C) (S) (c : p.Party → Name × J.Record) (N : J.Net Z.σ) : Hushed (accounts Z S (fun j => .inr (c j)) N) := by
  refine (gather_quiet (fun j => (does_quiet (x := .prove j (.inr (c j))) trivial).map fun _ _ => trivial) fun _ => tell_quiet k _ _).bind fun m _ =>
    Safely.foldlM (P := fun _ => True) (fun s _ j _ => ?_) trivial
  cases m.1 j with
  | none => trivial
  | some a =>
    refine Safely.map (P := fun _ => True) (Safely.ite (fun _ => trivial) fun _ => ⟨trivial, fun st => (talk_quiet _ _ _ _ _).bind fun l _ => ?_⟩) fun _ _ => trivial
    cases l with
    | none => trivial
    | some l =>
      exact ⟨trivial, fun _ => ⟨trivial, fun _ => Safely.ite (fun _ => (gather_quiet (fun i => does_quiet (x := .answer i _ _) trivial) fun _ => tell_quiet k _ _).bind fun _ _ => trivial)
        fun _ => trivial⟩⟩

/-! ## The parts of a run -/
theorem honest_some (k : Kit U ε J C) (n : Name) : X.crew n \ C ≠ ∅ := fun e => by
  have a := card_le_card (sdiff_eq_empty_iff_subset.1 e)
  have b := (card_le_card k.fine.sub).trans k.fine.card.le
  have c := k.fine.ok.crews n
  have d := k.fine.ok.holders.2.1
  omega
theorem ready_later (r : Ready u) (h : Grows u u') (f : u'.front = u.front) : Ready u' := by
  obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 r.key
  exact ⟨by rw [h.later.key a e]; nofun, f ▸ r.named, fun j hj => h.shown (r.shown j hj)⟩
theorem closes (k : Kit U ε J C) (ready : Ready u₀) (staged : Staged (C := C) n .ready u₀.state) (new : u₀.state.1.chosen n = none) (room : J.Roomy C n)
    (sub : K ⊆ (X.attempts n).toFinset) (h : Link U w key g D u₀ u t.2) (filed : Filed N u) (calm : ¬ N.stalled) (begun : n ∈ N.begun) (fresh : Fresh (insert n E) u)
    {y : J.Dossier C} (at' : AtList (mid g).links n K y u) :
    In U w Q key g N.fixed u₀ (closing Z n y N) u t fun r u' t' => Ends U w key g D E n K u₀ u N r u' t'.2 := by
  have fr := calm_front h.calm
  unfold closing
  refine (lists k at' (fun j hj => fr ▸ staged j hj) (fr ▸ new) sub h.front (calm_opened h.calm) _ ∅ (nodup_toList _)
    (fun j hj => ⟨mem_toList.1 hj, notMem_empty j⟩) ⟨h.up, .refl u, rfl, fresh, rfl, by simp [after], fun _ _ => ⟨rfl, rfl⟩⟩).bind k ?_
  rintro _ u₁ t₁ ⟨e₁, go⟩
  subst t₁
  have st := go.state
  rw [empty_union, toList_toFinset] at st
  split_ifs with ok
  · rw [if_pos ok, after, if_neg (honest_some k n)] at st
    refine .pure ⟨go.up, go.grows, go.front.trans h.front, go.fresh, ⟨rfl, rfl, rfl, filed.off, calm⟩, by rw [st]; exact (calm_opened h.calm :), h.ideal,
      near_later h.near go.grows.count ?_⟩
    rw [st]
    exact congrArg (passing n K (X.crew n \ C)) h.near.state
  rw [if_neg ok] at st
  have h₁ : Link U w key g D u₀ u₁ t.2 := ⟨go.up, near_later h.near go.grows.count (st ▸ h.near.state), st ▸ h.calm, go.front.trans h.front, h.grows.trans go.grows⟩
  have f₀ : N.front = u₀.front := filed.front.trans h.front
  have f₁ : Filed N u₁ := ⟨f₀.trans h₁.front.symm, go.front ▸ filed.named, fun c hc => offers_stay h.up go.up go.grows (filed.begun c hc), filed.off⟩
  have safe := k.accounts p X J C Z (X.crew n) (fun j => .inr (n, y.record j)) N u₀.state (fun _ => False) nofun (filed.front ▸ filed.named)
  rw [f₀] at safe
  refine (h₁.fits k safe (h.front ▸ filed.named) f₁.begun).bind k ?_
  rintro ⟨r, N'⟩ u₂ t₂ ⟨⟨⟨o, T, S, rfl⟩, h₂, gr⟩, acts⟩
  have adm (j) : Allowed C (J.account n j (y.record j)) := room j _ (by rw [← at'.lengths]; exact List.map_map ..)
  have stands (j) : N.Stands (.inr (n, y.record j)) := by
    have offer : u.track.offers n ≠ none := fun e => filed.begun n begun ((congrFun h.up.tracks.2.2 n).trans (congrArg (Option.map (·.1)) e))
    refine ⟨⟨f₀ ▸ ready.named, fun i hi => ?_, Nat.zero_le _⟩, fun c hc => List.mem_singleton.1 hc ▸ begun⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
    rw [filed.front, show u.front.names = u.state.1.names from h.up.tracks.1.1]
    exact (h.up.runs.offers n offer).2 a ha
  have owes (j) (hj : j ∈ X.crew n \ C) : Owes u₁ j (.inr (n, y.record j)) := ⟨go.records ▸ (at'.held j hj).2.1, adm j⟩
  refine In.mono (R := fun a u t => a = _ ∧ u = u₂ ∧ t = t₂) (.pure ⟨rfl, rfl, rfl⟩) ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  obtain bad | ⟨off, -, good, clear, -⟩ := k.verdicts p X J C U w Q ε key g k.fine k.ok Z (X.crew n) (fun j => .inr (n, y.record j)) N _ u₁ _ r go.up (ready_later ready h₁.grows h₁.front) f₁
    (fun j _ => ⟨trivial, adm j, fun _ _ => stands j⟩) (fun j hj _ => owes j hj) acts
  · exact .inl bad
  have ne : (⟨{j ∈ X.crew n | ∃ t ∈ r j, ¬ t}, {j ∈ X.crew n | r j = none}⟩ : Event p).all ≠ ∅ := fun e => by
    simp only [Event.all, union_eq_empty, filter_eq_empty_iff] at e
    refine ok (k.summed p X J C U w Q ε key g k.fine k.ok u₁ n K y go.up sub at'.formed (fun j hj => (owes j hj).1) fun j hj => ?_)
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (e.2 (mem_inter.1 hj).1)
    exact clear j hj a ha (by_contra fun c => e.1 (mem_inter.1 hj).1 ⟨a, ha, c⟩)
  refine .inr (ends_event h₂ (go.grows.trans gr) ((quiet_path k (accounts_quiet k _ (fun j => (n, y.record j)) N) acts).fresh go.fresh) (nonempty_iff_ne_empty.2 ne) (fun j hj => ?_)
    ⟨rfl, rfl, rfl, off, fun c => c.elim calm ne⟩)
  simp only [Event.all, mem_union, mem_filter] at hj
  have hj' : j ∈ X.crew n := hj.elim (·.1) (·.1)
  refine mem_inter.2 ⟨hj', by_contra fun c => ?_⟩
  have := (good j (mem_sdiff.2 ⟨hj', c⟩)).1 (owes j (mem_sdiff.2 ⟨hj', c⟩))
  rw [this] at hj
  rcases hj with ⟨-, a, e, f⟩ | ⟨-, e⟩
  · exact f (Option.some.inj e ▸ trivial)
  · cases e
theorem In.bad (k : Kit U ε J C) {α : Type} {M} {c : J.Player C α} {R} (h : u.Bad) : In U w Q key g M u₀ c u t R :=
  Blame.coupled_left _ fun y hy _ => .inl (lawWith_inv k.stays c h y hy)
/-- The whole run. -/
theorem runs (k : Kit U ε J C) (ready : Ready u₀) (staged : Staged (C := C) n .ready u₀.state) (room : J.Roomy C n) (sub : K ⊆ (X.attempts n).toFinset)
    (h : Link U w key g D u₀ u₀ t.2) (filed : Filed N u₀) (calm : ¬ N.stalled) (out : n ∉ E) (fresh : Fresh E u₀) :
    In U w Q key g N.fixed u₀ (Knit.run Z n K N) u₀ t fun r u' t' => ∃ u₁, Ends U w key g D E n K u₀ u₁ { N with begun := insert n N.begun } r u' t'.2 ∧ Grows u₀ u₁ ∧
      u₀.count.2.2 + 1 ≤ u₁.count.2.2 ∧ Upheld U w key g u₁ ∧ ∀ c ∈ insert n N.begun, u₁.board.offers c ≠ none := by
  unfold Knit.run
  have safe := (k.tells p X J C Z (.offer n) N u₀.state fun _ => False).mono (ok' := Fitting N.fixed N.begun u₀.state u₀.front fun _ => False)
    (fun _ h => filed.front ▸ h.1) fun _ => id
  refine (h.fits k safe filed.named filed.begun).bind k ?_
  rintro ⟨o, _⟩ u₁ t₁ ⟨⟨⟨a, T, rfl⟩, h₁, g₁⟩, acts⟩
  have f₁ := (quiet_path k (tell_quiet k _ N) acts).fresh fresh
  refine (h₁.fits k (O := ∅) (post := fun _ => True) (c := turn (.offer n o.1)) ⟨trivial, fun _ => trivial⟩ filed.named nofun).bind k ?_
  rintro r u₂ t₂ ⟨⟨-, h₂, g₂⟩, acts⟩
  have s : Step U w Q key g (.inr (.move (.inr (.offer n o.1)))) u₁ r u₂ := (path_call (R := Two (fun _ => Out) Knit.Deed.Reply) (x := Sum.inr _)).1 acts
  have cnt : u₂.count = u₁.count + (0, 0, 1) := (k.recorded p X J C U w Q ε key g k.fine k.ok (.inr (.move (.inr (.offer n o.1)))) u₁ r u₂ s).1
  obtain ⟨j₀, hj₀⟩ := nonempty_iff_ne_empty.2 (honest_some k n)
  have st₁ := calm_front h₁.calm
  have names := h₁.up.sane.stage j₀ n (by rw [st₁, staged j₀ hj₀]; simp)
  have known : u₁.track.known ≠ none := (show u₁.board.known = u₁.track.known from h₁.up.tracks.2.1) ▸ (h₁.up.first (h₁.front ▸ ready.named)).2
  obtain ⟨b₁, b₂, b₃, μ, b₄⟩ := offer_step k h₁.up s known (f₁ n out).2.2.1 fun a ha => names.2 _ (by
    obtain ⟨i, hi, e⟩ := List.mem_filterMap.1 ha
    cases i <;> cases e
    exact hi)
  have offer : u₂.track.offers n ≠ none := by rw [b₄, update_self]; nofun
  have f₂ : Fresh (insert n E) u₂ := fun c hc => by
    have ne : c ≠ n := fun e => hc (e ▸ Set.mem_insert ..)
    rw [b₁, b₂, b₃, b₄, update_of_ne ne]
    exact f₁ c fun e => hc (Set.mem_insert_of_mem _ e)
  have begun : ∀ c ∈ insert n N.begun, u₂.board.offers c ≠ none := by
    rintro c (rfl | hc)
    · rw [show u₂.board.offers c = _ from congrFun h₂.up.tracks.2.2 c]
      exact fun e => offer (Option.map_eq_none_iff.1 e)
    · exact offers_stay h.up h₂.up h₂.grows (filed.begun c hc)
  have more : u₀.count.2.2 + 1 ≤ u₂.count.2.2 := by rw [cnt]; exact Nat.add_le_add_right g₁.count.2.2 1
  let N₂ : J.Net Z.σ := { N with own := a, asked := T, begun := insert n N.begun }
  have fl : Filed N₂ u₂ := ⟨filed.front.trans h₂.front.symm, h₂.front ▸ filed.named, begun, filed.off⟩
  have safe := (k.fits p X J C Z n K o.2 N₂ u₀.state (fun _ => False) staged).mono (ok' := Fitting N.fixed (insert n N.begun) u₀.state u₀.front fun _ => False)
    (fun _ h => filed.front ▸ h) fun _ => id
  refine (h₂.fits k safe filed.named begun).bind k ?_
  rintro ⟨r, _⟩ u₃ t₃ ⟨⟨⟨a', T', rfl⟩, h₃, g₃⟩, acts⟩
  have key' := k.opening p X J C U w Q ε key g k.fine k.ok Z n K o.2 N₂ _ E u₂ u₃ r h₂.up fl f₂ (fun j hj => calm_front h₂.calm ▸ staged j hj) sub offer
    (b₂ ▸ (f₁ n out).2.2.2.1) (b₃ ▸ (f₁ n out).2.2.2.2) acts
  rcases key' with bad | ⟨f₃, e⟩
  · exact In.bad k bad
  cases r with
  | inl x => exact .pure ⟨u₂, ends_event h₃ g₃ f₃ e.1 e.2 ⟨rfl, rfl, rfl, filed.off, calm⟩, h₂.grows, more, h₂.up, begun⟩
  | inr y =>
    refine (closes (N := { N₂ with own := a', asked := T' }) k ready staged (fresh n out).2.1 room sub h₃
      ⟨filed.front.trans h₃.front.symm, h₃.front ▸ filed.named, fun c hc => offers_stay h₂.up h₃.up g₃ (begun c hc), filed.off⟩ calm (Set.mem_insert ..) f₃ e).mono
      fun r u' t' x => .inr ⟨u₂, ⟨x.up, g₃.trans x.grows, x.front, x.fresh, x.net, x.values, x.ideal, x.near⟩, h₂.grows, more, h₂.up, begun⟩
end Settling
open Settling

theorem settle_of (inside : Inside) (listed : TakesList) (tells : Tells) (owns : Owns) (keeps : Keeps) (recorded : Recorded) (turn : OnTurn) (quiet : Quietly)
    (fits : OpeningFits) (opening : Opening) (lists : Lists) (accounts : AccountsFit) (verdicts : Verdicts) (summed : Summed) : Settle := by
  rintro p X J _ _ _ C U w Q ε key g fine ok Z b n K D out room sub ⟨N, u⟩ ⟨N', v⟩ ⟨tied, fresh, staged, live⟩
  have k : Kit U ε J C := ⟨fine, ok, inside, listed, tells, keeps, recorded, turn, quiet, fits, opening, lists, accounts, verdicts, summed⟩
  have held : N'.own = (N, heldOf u, opened u.state) := tied.held
  have fixed' : N'.fixed = N.fixed := tied.own.fixed.trans (by rw [held])
  have front : N.front = u.front := tied.front
  have one := runs (t := (N'.asked, v)) (Q := Q) k tied.ready staged room sub ⟨tied.inv, tied.near, .refl _, rfl, .refl u⟩ ⟨front, tied.named, tied.begun, tied.off.1⟩ tied.off.2 out fresh
  suffices c : Coupled (fun (r : (Option (p.Party × Bool) × J.Net Z.σ) × Sim J C) (r' : (Option (p.Party × Bool) × X.Net (cheats U w Z (extras g) b).σ) × Ideal X) =>
      r.2.Bad ∨ r.1.1 = r'.1.1 ∧ (Own U w g Z b r'.1.2 → Fresh (insert n D) r.2 ∧
        r.1.1.elim (Poised U w key g Z b n K (r.1.2, r.2) (r'.1.2, r'.2)) fun _ => Tied U w key g Z b none 0 (r.1.2, r.2) (r'.1.2, r'.2))) 1 0
      (lawWith (onDeed U w Q key g) (Knit.run Z n K N) u) (lawWith (onMove U Q key g) (Firm.network C (cheats U w Z (extras g) b) (.inr (.settle n (some K))) N') v) by
    rw [order, lawWith_call, lawWith_call]
    refine Coupled.map ((coupled_supp c).mono (fun r r' a => a.1.imp_right fun x => ⟨x.1, x.2 ?_⟩) le_rfl le_rfl)
    exact owns p X J C U w Q ε key g fine ok Z b (.inr (.settle n (some K))) (N', v) tied.own (r'.1.1, r'.1.2, r'.2) ((PMF.mem_support_map_iff ..).2 ⟨r', a.2.2, rfl⟩)
  rw [Firm.network]
  rw [lawWith_seq, Firm.tell, lawWith_map, lawWith_serve, PMF.map_comp, PMF.bind_map]
  simp only [held, fixed', front, lawWith_map, PMF.bind_map]
  refine coupled_then one ?_
  rintro ⟨⟨r, M⟩, u'⟩ ⟨⟨_, _⟩, T, v'⟩ (bad | ⟨⟨rfl, rfl⟩, u₁, e, g₁, more, up₁, begun⟩) y hy
  · exact .inl bad
  have gr := g₁.trans e.grows
  have cnt : u.count.2.2 + 1 ≤ u'.count.2.2 := more.trans e.grows.count.2.2
  have tie {M' : X.Net (cheats U w Z (extras g) b).σ} (o : Own U w g Z b M') (h : M'.own = (M, heldOf u', opened u.state)) {x : Ideal X}
      (near : Near (2 * u'.count.2.2 - (0 : ℕ)) u' x) : Tied U w key g Z b none 0 (M, u') (M', x) :=
    ⟨e.up, ready_later tied.ready gr e.front, near, o, by rw [h, e.values], (e.net.1.trans front).trans e.front.symm,
      fun i hi => e.net.2.1 ▸ tied.named i (e.front ▸ hi), e.net.2.2.2, fun c hc => offers_stay up₁ e.up e.grows (begun c ((show M.begun = insert n N.begun from e.net.2.2.1) ▸ hc)), nofun⟩
  have near := e.near
  cases r with
  | none =>
    simp only [comp_apply, Option.not_mem_none, false_and, exists_false, if_false] at hy
    obtain rfl := mem_lawWith_pure.1 hy
    have ideal : v'.2.1 = u.state.1 := e.ideal
    refine .inr ⟨rfl, fun o => ⟨e.fresh, tie o rfl ⟨near.state, near.hash, near.tries, near.others.trans (by dsimp only; omega)⟩, fun j hj => ideal ▸ staged j hj,
      ideal ▸ (fresh n out).2.1, sub⟩⟩
  | some x =>
    simp only [comp_apply] at hy
    rw [if_pos ⟨x, rfl, near.1⟩, Firm.play, lawWith_call_seq] at hy
    obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain rfl := mem_lawWith_pure.1 hy
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    have ideal : v'.2.1 = u.state.1 := e.ideal
    have : c.2 = v'.2 := by
      have : c = ((), v'.2.1.note ∅ (.spoil n), v'.2.2) := (PMF.mem_support_pure_iff ..).1 hc
      rw [this, Front.note, if_pos (ideal ▸ live)]
    refine .inr ⟨rfl, fun o => ⟨e.fresh, tie o rfl ⟨this ▸ near.2.state, near.2.hash, near.2.tries, ?_⟩⟩⟩
    have := near.2.others
    show ((v'.1.2.2 + 1 : ℕ) : ℤ) ≤ _
    dsimp only at this ⊢
    omega

end RobustTables.Passes.Onward
