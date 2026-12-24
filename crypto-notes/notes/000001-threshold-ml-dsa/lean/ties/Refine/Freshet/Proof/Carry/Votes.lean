import Refine.Freshet.Proof.Carry.Votes.Keep
/-! # The votes -/
noncomputable section
namespace Refine.Freshet.Whole.Votes
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label)
open Refine.RangeKeys.Spec (Vals cut zeros pack lagrange points addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point)
variable [Lock] {Y : Setting}
open Refine.Freshet.Whole.Frame

variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y} {c : Ask} {grp : prepare.shape.Group}
  {s : State Y} {t : Kept Y} {m : Dealing.State Y.G} {R : Fresh Y} {p' : Proc} {r : Told} {τ : Table} {z x : Holding}
/-- A plain vote sets the same mark in both holdings. -/
theorem pass_cases (V : VoterRel T a κ l t m τ z x) (final : Bool) (view : ℕ) :
    let pass (h : Holding) := if final then h.passFinal τ view else h.pass τ view
    (∃ e, pass x = .error e ∧ pass z = .error e) ∨ ∃ x' z', pass x = .ok x' ∧ pass z = .ok z' ∧ VoterRel T a κ l t m τ z' x' := by
  have ⟨_, _, h3, h4, h5, h6, _⟩ := V.same
  have hx : x.on τ = .ok () := if_pos h4
  have hz : z.on τ = .ok () := if_pos h3
  cases final <;> simp only [Holding.pass, Holding.passFinal, hx, hz, h5, h6, Bind.bind, Except.bind, if_true, Bool.false_eq_true, if_false] <;>
    rcases τ.terms.place view with _ | p
  · exact .inr ⟨x, z, rfl, rfl, V⟩
  · dsimp only
    rcases e : mark x.first p plain with e' | f
    · exact .inl ⟨e', rfl, rfl⟩
    · exact .inr ⟨_, _, rfl, by rw [← h6]; rfl, remark_first V (mark_length e)⟩
  · exact .inr ⟨x, z, rfl, rfl, V⟩
  · dsimp only
    rcases e : mark x.second p plain with e' | f
    · exact .inl ⟨e', rfl, rfl⟩
    · exact .inr ⟨_, _, rfl, by rw [← h5]; rfl, remark_second V (mark_length e)⟩
theorem first_front (B R u) (d : Dig) :
    let chk : Fin 32 → Fin 256 := T (.g (.check d l (Dealing.mix (G := Y.G) (T (.g (.mult d))) fun c => column B u c 0)))
    (firstVote T l B R u x d).take 32 = .ofFn chk ∧ fix 32 (firstVote T l B R u x d) = chk := by
  simp only [firstVote, ballotBytes, List.append_assoc]
  exact ⟨List.take_left' List.length_ofFn, Code.fix_front ..⟩
theorem mix_add (α : Fin 2 → F) (u v : Fin 4 → F → F) : ((fun y => Dealing.mix (G := Y.G) α fun c => u c y) +
    fun y => Dealing.mix (G := Y.G) α fun c => v c y) = fun y => Dealing.mix (G := Y.G) α fun c => (u c + v c) y :=
  funext fun y => by simp only [Dealing.mix, Pi.add_apply]; ring
theorem notarized (h : Call T a k s t m grp κ l c R p' r) (hp : (s.hall.proc κ l).read = .voter τ x) (V : VoterRel T a κ l t m τ z x) (M : Bytes)
    (st : (p'.read, r) = next (.voter τ x) (x.notarize (voting a T κ (t.notes κ l).sid (cut x.bytes 65 32)) τ M) fun y =>
      (.voter τ y.2, [y.1], stringOf (groupOf Y a grp) (l + 1) (statement τ.tab (y.1.take 32) M)))
    (adds : ∀ y, r = some (.ok y) → Adds s (closed (groupOf Y a grp) T a s κ l c R (s.hall.proc κ l) p' r).2 [(κ, l, false, M)] [] False) :
    ∀ v ∈ (below T a k (notarizes (groupOf Y a grp) κ l t τ z M) m).support, h.Ends v := by
  have ok := h.rel.ok
  have ⟨_, me, _, tab, marks, _, seed, _⟩ := V.same
  have same : ballotBytes (Y := Y) z = ballotBytes x := by funext; rw [ballotBytes, ballotBytes, seed]
  rw [notarizes]
  rcases e : τ.placeOf M with e' | p
  · rw [notarize_refused tab e] at st; exact h.refused hp V st
  obtain ⟨view, lt, -⟩ := view_eq ok V.table.2.2.2.1 e
  obtain ⟨π, ρ, hold, -, table, -, base, rows, kept⟩ := V.plan
  have B : Based τ π.deal.base := ⟨ok, V.table.1, V.table.2.1, V.table.2.2.1, base⟩
  have keeps : Keeps x τ p (fun c => Locks.evalRow (ρ ⟨p, lt⟩ c) + t.rows κ l p c) fun b => (m.proc κ l).pt b ⟨p, lt⟩ := (kept ⟨p, lt⟩).1
  obtain ⟨d, hd⟩ : ∃ d : Dig, d = T (.g (.digest (τ.tab ++ M))) := ⟨_, rfl⟩
  have free := B.notarize (T := T) (a := a) (κ := κ) (sid := (t.notes κ l).sid)
    (y := { x with first := .replicate Y.G.V (zeros 64), second := [] }) me tab e keeps hd
  rw [mark_free lt] at free
  rw [B.notarize me tab e keeps hd] at st
  obtain ⟨front, fixed⟩ := first_front (T := T) (l := l) (x := x) π.deal.base (fun c => Locks.evalRow (ρ ⟨p, lt⟩ c) + t.rows κ l p c)
    (fun b => (m.proc κ l).pt b ⟨p, lt⟩) d
  refine fetch_then (by simp [Callable]) fun T1 H1 => ?_
  dsimp only
  rw [H1 _ (.inl List.mem_cons_self), ← hd]
  refine fetch_then (by simp [Callable]) fun T2 H2 => ?_
  rw [H2 _ (.inl List.mem_cons_self), Whole.cast]
  simp only [Bool.false_eq_true, if_false, marks]
  rcases hm : mark x.first p (.ofFn d) with e' | f <;> rw [hm] at st
  · exact h.refused hp V st
  obtain ⟨hp', rfl⟩ := Prod.mk.inj st
  have V' := remark_first V (mark_length hm)
  have A := adds _ rfl
  have fair := fun c => (A.2.2 c).elim h.rel.fair id
  have ne := place_ne_nil e
  have old := firstIs V ⟨p, lt⟩
  rcases sent : t.sent κ l false p with _ | u <;> rw [sent] at old <;> dsimp only
  · rw [below_map, (?_ : below T a k (viewAt p _) m = PMF.pure (some (firstVote T l π.deal.base
      (fun c => Locks.evalRow (ρ ⟨p, lt⟩ c) + t.rows κ l p c) (fun b => (m.proc κ l).pt b ⟨p, lt⟩) x d),
      m.put κ l { m.proc κ l with v1 := update (m.proc κ l).v1 ⟨p, lt⟩ (some (M, d, _)) })), PMF.pure_map]
    rotate_right
    · rw [viewAt, dif_pos lt, below_map, below_ask T a k κ h.honest, act_notarize (dig := d) hold table (by
        obtain ⟨n, hn⟩ := entry_eq e lt; exact hn ▸ rfl) view old rows (by rwa [ofFn_fix _ _ V.table.2.2.1]), PMF.pure_map, same]
      exact congrArg (fun w => PMF.pure (some (ballotBytes x false _ _ w _), _))
        (mix_add _ (fun c => Locks.evalRow (ρ ⟨p, lt⟩ c)) fun c => t.rows κ l p c)
    intro v hv
    rw [(PMF.mem_support_pure_iff ..).1 hv]
    refine h.voted hp hp' V' (fun v u c => ?_) (fun v => ?_) (fun v => ?_) (fun _ _ => .inl) (fun b hb => ?_)
      ⟨h.tally.grow A (keep_update (by rw [sent]; nofun)) (fun _ _ c => ?_) nofun fun v _ _ _ c => ?_, fair⟩
    · rw [update_of_ne (by rintro rfl; cases old.symm.trans c), c]
    · rw [update_self]
      by_cases c : v = ⟨p, lt⟩
      · subst c
        rw [update_self, update_self]
        exact .inr ⟨e, congrArg List.ofFn hd, by dsimp only; rw [fix_ofFn]; exact congrArg (fun y => some (M, d, y)) fixed.symm, _, free⟩
      · rw [update_of_ne c, update_of_ne fun q => c (Fin.ext q)]; exact firstIs V' v
    · rw [update_of_ne (by decide)]; exact secondIs V' v
    · exact ⟨⟨p, lt⟩, M, d, _, update_self .., view, hd, by rw [← front]; exact (Option.some.inj hb).symm⟩
    · cases List.mem_singleton.1 c
      exact ⟨ne, _, by rw [view, update_self, update_self]; rfl, rfl⟩
    · by_cases q : v = ⟨p, lt⟩
      · subst q; rw [update_self] at c; cases c; exact .inr List.mem_cons_self
      · exact .inl ((update_of_ne q ..).symm.trans c)
  · split
    swap
    · exact ends_pure (.inl (.inr trivial))
    next same =>
    obtain ⟨rfl, s2⟩ := Prod.mk.inj same
    obtain ⟨-, -, voted, h', again⟩ := old.resolve_left fun c => ne (congrArg (·.1) c.1)
    have := (Prod.mk.inj (Except.ok.inj (again.symm.trans free))).1
    rw [this, s2, fix_ofFn] at voted
    rw [this]
    refine ends_pure (h.quiet (.inr ⟨_, _, hp⟩) (hp' ▸ ⟨rfl, V'⟩) (fun b hb _ => ?_) ⟨h.tally.grow A (fun _ _ _ => id)
      (fun _ _ c => by cases List.mem_singleton.1 c; exact ⟨ne, u, by rw [view]; exact sent, rfl⟩) nofun fun _ _ _ _ => .inl, fair⟩)
    have e : (τ.tab ++ τ.terms.bytes).take 64 = τ.tab := List.take_left' V.table.2.2.1
    exact .inr (.inr ⟨κ, ⟨p, lt⟩, _, d, _, _, V.table.2.2.2.2, rfl, rfl, voted.trans (congrArg (fun y => some (u.1, d, y)) fixed), view,
      by rw [e]; exact hd, by rw [e, ← front]; exact (Option.some.inj hb).symm⟩)
omit [Lock] in
theorem share_sum {n n' : ℕ} (hn : n' = n) {xn xk zn zk : Vec n' Fq} {y u w : Vec n Fq} (c : Fin 256 → ℤ)
    (h1 : List.ofFn xn = addVals (.ofFn y) (.ofFn zn)) (h2 : List.ofFn xk = addVals (.ofFn u) (.ofFn zk)) :
    addVals (.ofFn (y + scale c u + w)) (.ofFn (zn + scale c zk)) = addVals (.ofFn w) (.ofFn (xn + scale c xk)) := by
  subst hn
  rw [addVals_ofFn] at h1 h2
  rw [List.ofFn_injective h1, List.ofFn_injective h2, addVals_ofFn, addVals_ofFn, scale_add]
  exact congrArg _ (by abel)
omit [Lock] in
theorem formatted_eq (σ : Core.Salt) (M : Bytes) : Nilas.formatted [] (.ofFn σ ++ M) = Core.formatted σ M := rfl
theorem voting_h (sid own y : Bytes) : (voting a T κ sid own).h y = T (.h y) := rfl
theorem finalized (h : Call T a k s t m grp κ l c R p' r) (hp : (s.hall.proc κ l).read = .voter τ x) (V : VoterRel T a κ l t m τ z x) (M b : Bytes)
    (st : let O := voting a T κ (t.notes κ l).sid (cut x.bytes 65 32)
      (p'.read, r) = next (.voter τ x) (checkClaim O Y.s (groupOf Y a grp).m M b >>= x.finalize O τ M) fun y => (.voter τ y.2, [y.1], none))
    (final : ∀ y, r = some (.ok y) → (l, τ.terms.keyFor (Y.view M), M) ∈
      (closed (groupOf Y a grp) T a s κ l c R (s.hall.proc κ l) p' r).2.finals)
    (adds : ∀ y, r = some (.ok y) → Adds s (closed (groupOf Y a grp) T a s κ l c R (s.hall.proc κ l) p' r).2 [(κ, l, true, M)] [] (s.Few κ false M)) :
    ∀ v ∈ (below T a k (finalizes (groupOf Y a grp) κ l t τ z M b) m).support, h.Ends v := by
  have ok := h.rel.ok
  have ⟨_, me, _, tab, _, marks, seed, _⟩ := V.same
  dsimp only at st
  rw [finalizes]
  refine fetch_then (by simp [Callable]) fun T1 H1 => ?_
  obtain ⟨d, hd⟩ : ∃ d : Dig, d = T (.g (.digest (b.take 64 ++ M))) := ⟨_, rfl⟩
  have h1 := H1 _ (.inl List.mem_cons_self)
  dsimp only
  rw [h1, ← hd]
  generalize hψ : (fun e : Fin (Y.s.f + 1) => ((readElems (b.take Y.s.claimLen) 64 (Y.s.f + 1)).toOption.getD [])[e.val]!) = ψ
  refine fetch_then (by simp [Callable]) fun T2 H2 => ?_
  by_cases read : ∃ φ who, readElems (b.take Y.s.claimLen) 64 (Y.s.f + 1) = .ok φ ∧ signers Y.s Y.s.t (b.drop Y.s.claimLen) = some who
  swap
  · rw [checkClaim_bad _ _ _ _ read] at st ⊢; exact h.refused hp V st
  obtain ⟨φ, who, r1, r2⟩ := read
  rw [r2, Option.getD_some]
  rw [r1] at hψ
  have hchk (j : Party Y) := H2 (.g (.check d j _)) (.inl (List.mem_cons_of_mem _ ((List.mem_ofFn' ..).2 ⟨j, rfl⟩)))
  obtain ⟨σ, eσ⟩ : ∃ σ : Core.Salt, σ = T2 (.g (.salt d ψ)) := ⟨_, rfl⟩
  have hσ := eσ.trans (H2 _ (.inl List.mem_cons_self))
  rw [checkClaim_read (T := T) ok _ M r1 r2 hd hψ hchk hσ] at st
  rw [show checkClaim (tabled _ T2 κ [] [] 0 fun _ _ => none) _ _ _ _ = _ from checkClaim_read (T := T2) ok _ M r1 r2
    (hd.trans (H2 _ (.inr h1)).symm) hψ (fun _ => rfl) eσ]
  split_ifs at st ⊢ with good
  swap
  · exact h.refused hp V st
  dsimp only
  split
  · exact ends_pure (.inl (.inl rfl))
  next fresh =>
  refine fetch_then (by simp [Callable]) fun T3 H3 => ?_
  have h3 := H3 _ (.inl List.mem_cons_self)
  rw [h3]
  refine fetch_then (by simp [Callable]) fun T4 H4 => ?_
  have h4 := H4 _ (.inl List.mem_cons_self)
  rw [h4]
  refine fetch_then (by simp [Callable]) fun T5 H5 => ?_
  have h5 := H5 _ (.inl List.mem_cons_self)
  rw [h5]
  refine fetch_then (by simp [Callable]) fun T6 H6 => ?_
  rw [challenge_congr (O := voting a T κ (t.notes κ l).sid (cut x.bytes 65 32)) fun p e => by
    rw [← (view_eq ok V.table.2.2.2.1 e).1]
    exact ⟨H6 _ (.inr (H5 _ (.inr (H4 _ (.inr h3))))), H6 _ (.inr (H5 _ (.inr h4))), H6 _ (.inr h5), H6 _ (.inl List.mem_cons_self)⟩]
  obtain ⟨o, ho⟩ : ∃ o : Spec.Opened, o = ⟨b.take 64, .ofFn d, .ofFn σ, M⟩ := ⟨_, rfl⟩
  rw [← ho] at st ⊢
  obtain rfl : o.message = M := by rw [ho]
  replace st : (p'.read, r) = next (.voter τ x) (x.finalize _ τ o.message o) _ := st
  rcases hch : o.challenge (voting a T κ (t.notes κ l).sid (cut x.bytes 65 32)) τ with e' | ch
  · rw [finalize_refused tab hch] at st; exact h.refused hp V st
  obtain ⟨same, e, hmu, hc⟩ := challenge_ok hch
  obtain ⟨view, lt, noted⟩ := view_eq ok V.table.2.2.2.1 e
  obtain ⟨π, ρ, hold, plan, table, keys, base, rows, kept⟩ := V.plan
  have B : Based τ π.deal.base := ⟨ok, V.table.1, V.table.2.1, V.table.2.2.1, base⟩
  have keeps : Keeps x τ ch.place (fun c => Locks.evalRow (ρ ⟨_, lt⟩ c) + t.rows κ l ch.place c) fun b => (m.proc κ l).pt b ⟨_, lt⟩ :=
    (kept ⟨_, lt⟩).1
  have dig : o.dig = .ofFn d := by rw [ho]
  have salted : o.salt = .ofFn σ := by rw [ho]
  have head : b.take 64 = τ.tab := by rw [← same, ho]
  rw [head] at hd good fresh
  have free (o' : Spec.Opened) (m' : o'.message = o.message) (d' : o'.dig = .ofFn d) {ch'}
      (c' : o'.challenge (voting a T κ (t.notes κ l).sid (cut x.bytes 65 32)) τ = .ok ch') (mu : ch'.mu = ch.mu) :
      ∃ h', { x with first := [], second := .replicate Y.G.V (zeros 64) }.finalize (voting a T κ (t.notes κ l).sid (cut x.bytes 65 32)) τ
        o.message o' = .ok (secondVote T l π.deal.base (fun c => Locks.evalRow (ρ ⟨_, lt⟩ c) + t.rows κ l ch.place c)
          (fun b => (m.proc κ l).pt b ⟨_, lt⟩) x d (.ofFn (x.nonceShare τ ch.place + scale ch.c (x.keyShare τ ch.place))), h') := by
    obtain ⟨-, e', -, hc'⟩ := challenge_ok c'
    have place : ch'.place = ch.place := Except.ok.inj (e'.symm.trans (m' ▸ e))
    have := B.finalize (y := { x with first := [], second := .replicate Y.G.V (zeros 64) }) me tab c'
      ((congrArg (Keeps x τ · _ _) place).mpr keeps) d'
    rw [place, mark_free lt, m', hc', mu, place, ← hc] at this
    exact ⟨_, this⟩
  rw [B.finalize me tab hch keeps dig] at st
  dsimp only
  rw [view, Whole.cast]
  simp only [if_true, marks]
  rcases hm : mark x.second ch.place ch.mu with e' | f <;> rw [hm] at st
  · exact h.refused hp V st
  obtain ⟨hp', rfl⟩ := Prod.mk.inj st
  have V' := remark_second V (mark_length hm)
  have A := adds _ rfl
  have fair := fun c => (A.2.2 c).elim h.rel.fair (enough ok (listed_card (signers_some r2).1 (signers_some r2).2.1) fun j hj hc => by
    have hj := (Finset.mem_filter.1 hj).2
    have := forgedIn_none fresh hc hj (by rw [partyAt_succ]; exact good j hj)
    rw [partyAt_succ] at this
    exact ((facts h.rel h.group κ).votes j).2.2 _ _ _ _ (vote_of_statement h.rel h.group V noted (v := ⟨_, lt⟩) view this))
  have ne := place_ne_nil e
  have old := secondIs V ⟨_, lt⟩
  rcases sent : t.sent κ l true ch.place with _ | u <;> rw [sent] at old <;> dsimp only
  · obtain ⟨n, hn⟩ := entry_eq e lt
    obtain ⟨⟨rise, inside⟩, count, -⟩ := signers_some r2
    have key := keyFor_eq ok V.table.2.2.2.1 ⟨_, lt⟩
    have alike : ballotBytes (Y := Y) z = ballotBytes x := by funext; rw [ballotBytes, ballotBytes, seed]
    rw [below_map, (?_ : below T a k (viewAt ch.place _) m = PMF.pure (some (secondVote T l π.deal.base
      (fun c => Locks.evalRow (ρ ⟨_, lt⟩ c) + t.rows κ l ch.place c) (fun b => (m.proc κ l).pt b ⟨_, lt⟩) x d
        (.ofFn (x.nonceShare τ ch.place + scale ch.c (x.keyShare τ ch.place)))),
      m.put κ l { m.proc κ l with v3 := update (m.proc κ l).v3 ⟨_, lt⟩ (some o.message) })), PMF.pure_map]
    swap
    · rw [viewAt, dif_pos lt, below_map, below_ask T a k κ h.honest, act_finalize (c := ch.c) hold table plan (keys _) hn view old rows
        (by rwa [ofFn_fix _ _ V.table.2.2.1]) (listed_card ⟨rise, inside⟩ count) hchk (fun j hj hc => ?_) (by
          rw [hc, hmu, key, salted, formatted_eq, hσ]; simp only [voting_h]), PMF.pure_map, alike]
      · have sum := share_sum (w := T (.g (.pad d l (column π.deal.base (fun b => (m.proc κ l).pt b ⟨_, lt⟩) 3 0))))
          (congrArg Spec.Setting.groups V.table.2.1) ch.c ((kept ⟨_, lt⟩).2.2 _ hn) (kept ⟨_, lt⟩).2.1
        dsimp only [Option.map] at sum ⊢
        rw [secondVote, ← show _ = addVals (.ofFn (T (.g (.pad d l _)) : Vec Y.s.groups Fq)) _ from sum]
        rfl
      have hj := (Finset.mem_filter.1 hj).2
      have := forgedIn_none fresh hc hj (by rw [partyAt_succ]; exact good j hj)
      rw [partyAt_succ] at this
      exact (vote_of_statement h.rel h.group V noted view this).trans (by rw [← hd])
    intro v hv
    rw [(PMF.mem_support_pure_iff ..).1 hv]
    refine h.voted hp hp' V' (fun _ _ => id) (fun v => ?_) (fun v => ?_) (fun v M c => ?_) (fun _ hb => nomatch hb)
      ⟨h.tally.grow A (keep_update (by rw [sent]; nofun)) (fun _ _ c => by
        cases List.mem_singleton.1 c; exact ⟨ne, _, by rw [view, update_self, update_self]; rfl, rfl⟩) nofun fun _ _ _ _ => .inl, fair⟩
    · rw [update_of_ne (by decide)]; exact firstIs V' v
    · rw [update_self]
      by_cases c : v = ⟨_, lt⟩
      · subst c
        rw [update_self, update_self]
        exact .inr ⟨e, rfl, fun o' m' d' ⟨_, c', mu⟩ => free o' m' (d'.trans ((digest_eq ok ..).trans (congrArg List.ofFn hd.symm))) c' mu⟩
      · rw [update_of_ne c, update_of_ne fun q => c (Fin.ext q)]; exact secondIs V' v
    · by_cases q : v = ⟨_, lt⟩
      · subst q
        rw [update_self] at c
        cases c
        have := final _ rfl
        rw [view, key] at this
        exact .inr this
      · exact .inl ((update_of_ne q ..).symm.trans c)
  · split
    swap
    · exact ends_pure (.inl (.inr trivial))
    next twice =>
    obtain ⟨s1, s2⟩ := Prod.mk.inj twice
    obtain ⟨h', again⟩ := (old.resolve_left fun c => ne (s1.symm.trans (congrArg (·.1) c.1))).2.2 o s1.symm (by rw [s1, dig, digest_eq ok, hd]) ⟨ch, hch, s2.symm⟩
    obtain ⟨h'', once⟩ := free o rfl dig hch rfl
    rw [s1] at again
    rw [(Prod.mk.inj (Except.ok.inj (again.symm.trans once))).1]
    exact ends_pure (h.quiet (.inr ⟨_, _, hp⟩) (hp' ▸ ⟨rfl, V'⟩) (fun _ hb => nomatch hb) ⟨h.tally.grow A (fun _ _ _ => id)
      (fun _ _ c => by cases List.mem_singleton.1 c; exact ⟨ne, u, by rw [view]; exact sent, s1⟩) nofun fun _ _ _ _ => .inl, fair⟩)
/-- A plain vote that passes. -/
theorem passed (h : Call T a k s t m grp κ l c R p' r) {x₀} (hp : (s.hall.proc κ l).read = .voter τ x₀) (hp' : p'.read = .voter τ x)
    (V : VoterRel T a κ l t m τ z x) {final view} (hr : r = some (.ok ([], none)))
    (A : Adds s (closed (groupOf Y a grp) T a s κ l c R (s.hall.proc κ l) p' r).2 [] ((τ.terms.place view).toOption.toList.map (κ, l, final, ·)) False) :
    h.Ends (passes κ l t τ final view (.voter τ z, r), m) := by
  have fair := fun c => (A.2.2 c).elim h.rel.fair id
  have none : ∀ b ∈ signedOf r, False := by rw [hr]; nofun
  unfold passes
  rcases e : τ.terms.place view with _ | p <;> rw [e] at A
  · exact h.quiet (.inr ⟨_, _, hp⟩) (hp' ▸ ⟨rfl, V⟩) (fun b hb => (none b hb).elim)
      ⟨h.tally.grow A (fun _ _ _ => id) nofun nofun fun _ _ _ _ => .inl, fair⟩
  subst hr
  dsimp only
  split
  swap
  · exact .inl (.inr trivial)
  next c =>
  have same : m.put κ l { m.proc κ l with v1 := (m.proc κ l).v1, v3 := (m.proc κ l).v3 } = m := by
    simp only [Dealing.State.put, update_eq_self]
  have key := h.voted hp hp' V (v1 := (m.proc κ l).v1) (v3 := (m.proc κ l).v3)
    (sent := update (t.sent κ l) final (update (t.sent κ l final) p (some ([], plain, [])))) (fun _ _ => id) (fun v => ?_) (fun v => ?_)
    (fun _ _ => .inl) (fun b hb => (none b hb).elim) ⟨h.tally.grow A (keep_update c) nofun (fun _ _ c => by
      cases List.mem_singleton.1 c; rw [update_self, update_self]) fun _ _ _ _ => .inl, fair⟩
  · rwa [same] at key
  · have old := firstIs V v
    cases final
    · rw [update_self]
      by_cases q : v.val = p
      · subst q
        rw [update_self]
        rcases w : t.sent κ l false v with _ | u <;> rw [w] at old
        · exact .inl ⟨rfl, old⟩
        · rwa [c u w] at old
      · rwa [update_of_ne q]
    · rwa [update_of_ne (by decide)]
  · have old := secondIs V v
    cases final
    · rwa [update_of_ne (by decide)]
    · rw [update_self]
      by_cases q : v.val = p
      · subst q
        rw [update_self]
        rcases w : t.sent κ l true v with _ | u <;> rw [w] at old
        · exact .inl ⟨rfl, old⟩
        · rwa [c u w] at old
      · rwa [update_of_ne q]

end Refine.Freshet.Whole.Votes

namespace Refine.Freshet.Whole
open Aeneas.Std Common Rust Spec Votes
variable [Lock] {Y : Setting} {T : Y.Table} {a : Rho × Mat} {k : Pairs Y} {κ : Fin Y.U} {l : Party Y}
theorem follows_notarize (M) : Follows T a k (.ask κ l (.notarize M)) :=
  follows_vote trivial fun _ _ _ _ _ _ _ _ _ _ h hp V st => notarized h hp V _ st fun _ e => e ▸ adds_first hp
theorem follows_finalize (M b) : Follows T a k (.ask κ l (.finalize M b)) :=
  follows_vote trivial fun _ _ _ _ _ _ _ _ _ _ h hp V st => finalized h hp V _ _ st (fun _ e => e ▸ closed_final hp) fun _ e => e ▸ adds_second hp
theorem follows_pass (final view) : Follows T a k (.ask κ l (.pass final view)) :=
  follows_vote trivial fun s t m grp R p' r τ z x h hp V st => by
    show ∀ v ∈ (below T a k (pure (passes κ l t τ final view.val (under _ κ l R Y.O (.voter τ z) (.pass final view)))) m).support, _
    rw [under, step] at st ⊢
    obtain ⟨e, e1, e2⟩ | ⟨x', z', e1, e2, V'⟩ := pass_cases V final view.val <;> dsimp only at e1 e2 <;> rw [e1] at st <;> rw [e2]
    · rw [show passes κ l t τ final view.val (next (.voter τ z) (.error e) _) = plainly (.voter τ z, some (.error e)) t by
        unfold passes; split <;> first | rfl | (rename_i c; cases c)]
      exact h.refused hp V st
    · obtain ⟨hp', rfl⟩ := Prod.mk.inj st
      exact ends_pure (passed h hp hp' V' rfl (adds_plain hp))

end Refine.Freshet.Whole
