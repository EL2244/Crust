import Ml87.Glaze.Groups.Proof.Runs.DrivenTurns
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.DrivenRounds` for keys on small groups.
/-! # The honest run over a driven session, under a table and along one path -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {Z : Type} {T : Teller Γ Z} {g : Table₂ Γ} {R : Rig Γ Unit} {τ : Testing} {J : Job Γ} {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32}
  {last i : Party Γ.ρ} {Qa Qs : ℕ} {os : Proofs Γ} (D : Rigged J τ R)

theorem toss_to {L : Low Γ Z} {id tr} {p : Round Γ} {z z' : Z} {lines} (h : p.step = 1) (own : lines i = p.own) (len : ∀ l ∈ p.set, (lines l).nodes.length = p.order.blocks)
    (accept : ∀ l ∈ p.set, L (.inr (.inr (.accept id l (lines l)))) z = .pure ((), z)) (sealed : L (.inr (.inl (.seal id (onSet p.set lines)))) z = .pure ((), z')) :
    lawWith L (p.next tr i (.toss id lines)) z = .pure (some (.secret p.secret, { p with step := 2, lines }), z') := by
  rw [Round.next, if_pos ⟨h, own, len⟩, lawWith_seq, reads_members (reads_still L z) (v := fun _ => ()) (f := fun l => post₂ (.accept id l (lines l)))
    fun l hl => (low_post _).trans (accept l hl), PMF.pure_bind, lawWith_seq, low_run, sealed, PMF.pure_bind, lawWith_pure]
theorem link_mem {L : Low Γ Z} [Tabled g L] {id tr} {p : Round Γ} {z y z' : Z} {secrets seed q key} (hq : q = linked g i p secrets seed) (hk : p.own.key = key) (h : p.step = 2)
    (opens : ∀ l ∈ p.set, g.G (.tossCommit id l (secrets l)) = (p.lines l).commit) (hs : seedOf₂ g tr id p secrets = seed)
    (proved : (true, y) ∈ (L (.inr (.inr (.proveKey (id, i, key) ⟨seed, g.G (.tie seed i), q.tie⟩))) z).support)
    (opened : L (.inr (.inl (.open id (onSet p.set secrets) (g.G (.link seed))))) y = .pure ((), z')) :
    (some (.links ((List.range q.order.quartets).map q.link) q.tie, q), z') ∈ (lawWith L (p.next tr i (.link id secrets)) z).support := by
  subst hs hq hk
  simp only [Round.next]
  rw [lawWith_seq, reads_members (reads_still L z) (f := fun l => ora₂ (.tossCommit id l (secrets l))) (v := fun l => g.G (.tossCommit id l (secrets l))) fun _ _ => low_ora _,
    PMF.pure_bind, if_pos ⟨h, fun l hl => (if_pos hl).trans (opens l hl)⟩]
  simp only [lawWith_seq, low_ora, PMF.pure_bind, low_post]
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, proved, ?_⟩
  rw [if_pos rfl, lawWith_seq, low_run]
  erw [opened, PMF.pure_bind]
  exact (PMF.mem_support_pure_iff ..).2 rfl
variable (g k d K) in
/-- What List says and leaves at member `i`, with the shares `u` and the entries `e`. -/
def AtList (u : ℕ → Quartet) (e : Fin J.B.size → Item) (i : Party Γ.ρ) (y : Said₃ Γ) (s : State₂ Γ × Kept) : Prop := ∃ a : Draw J, a.1 = e ∧
  let p := first g J (u + padsAt g J K i) (padsAt g J K i) i a
  y.1 = .listed p.own ∧ Has J k d K i e p s.1 ∧ Holding D i (p.κ, p.ν) (leavesOf J p.coins e) p.own s.2 ()
theorem list_mem (fits : J.Fits Qa Qs) (some' : 0 < J.B.blocks) (hi : i ∈ J.S) {s : State₂ Γ × Kept} (h : Approved J k d K i s.1.1) (fresh : s.1.1.2.1.pools J.id = none) (u) {e}
    (he : e ∈ (each _ fun _ => listed (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))).support) : ∃ r : Said₃ Γ × State₂ Γ × Kept, AtList g k d K D u e i r.1 r.2 ∧
      ∀ z z', (some u, z') ∈ (T.own i (.take J.id J.S J.B.bare) z).support → (r, z', ()) ∈ (move₃ T g R os (.inr (.list J.id J.S J.B)) i s (z, ())).support := by
  obtain ⟨⟨m, _⟩, hm⟩ := (R (.commit J.id i J.B.K J.B.blocks (kappaOf J e, 0) (leavesOf J (u + padsAt g J K i) e)) ()).support_nonempty
  obtain ⟨onn, len, -⟩ := D.commit _ _ _ _ _ hm
  have nodes : List.ofFn (fun b : Fin J.B.blocks => m.listed.1.getD b 0) = m.listed.1 :=
    List.ext_getElem (by simpa using len.symm) fun n _ lt => by simp [List.getElem?_eq_getElem lt]
  let p : Round Γ := { first g J (u + padsAt g J K i) (padsAt g J K i) i (e, 0, 0, 0) with own := ⟨m.listed.1, m.listed.2, g.G (.tossCommit J.id i 0)⟩ }
  refine ⟨((.listed p.own, none), ((seated g J 0 0 i s.1 (e, 0)).2.1, update s.1.2 J.id (some p)), update s.2.1 J.id J.B.K, update s.2.2 J.id (some m)),
    ⟨rooted J (e, 0, m, 0), rfl, ?_⟩, fun z z' take => move_toward (u := u) (z' := z') ?_⟩
  · simp only [first, rooted, lineOf, nodes]
    exact ⟨rfl, ⟨⟨h.pub, h.approved, h.key, h.pair⟩, update_self .., fun n => if_pos rfl, update_self ..⟩, update_self .., m, update_self .., onn, rfl⟩
  rw [move₃, move_list (L := low₃ (T.toward u z') g R os) (U := .pure ()) (u := fun _ => u) (z' := fun _ => (((update s.2.1 J.id J.B.K, s.2.2), none), z', ())) fits some'
    (by rw [low₃_take, Teller.toward, PMF.pure_map]; exact (congrArg _ (if_pos take)).trans ((PMF.pure_map ..).trans (by rw [if_neg nofun]; rfl))) hi h fresh, PMF.pure_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_bind_iff ..).2 ⟨e, he, (PMF.mem_support_bind_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_bind_iff ..).2 ⟨(m.listed, ((update s.2.1 J.id J.B.K, update s.2.2 J.id (some m)), none), z', ()), ?_,
      (PMF.mem_support_map_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩⟩⟩⟩, rfl⟩
  rw [low₃_commit, show (update s.2.1 J.id J.B.K, s.2.2).1 J.id = J.B.K from update_self ..]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, hm, rfl⟩
variable (T g R) in
/-- The host of the run, where `close` runs on the session before the last step of the pool. -/
def driven (close : Z → PMF (Unit × Z)) (S : Finset (Party Γ.ρ)) : (x : Acts Γ) → Stand Γ Z Unit → PMF (x.Ans × Stand Γ Z Unit)
  | .round (.inr (.ready id)), s => (close s.2.2.1).bind fun r => upper T S g R (.round (.inr (.ready id))) (s.1, s.2.1, r.2, s.2.2.2)
  | x, s => upper T S g R x s
theorem driven_blocks {close} (pub s) : lawWith (driven T g R close J.S) ((inTurn J pub).run.via boarded) s = lawWith (overBoard realTest (upper T J.S g R)) (inTurn J pub).run s := by
  rw [lawWith_via]
  refine Cpl.eq ((cpl_run (Rel := Eq) (ok := fun x => ∀ s, lawWith (driven T g R close J.S) (boarded x) s = overBoard realTest (upper T J.S g R) x s)
    (fun x s _ e h => h ▸ e s ▸ (Cpl.self _).imp fun _ _ e => e.1 ▸ ⟨rfl, rfl⟩) _ (only_blocks fun b _ => only_block ?_ (fun x hx s => ?_) (fun _ _ => rfl) pub) rfl).imp fun _ _ e => Prod.ext e.1 e.2)
  · rintro (y | y) s <;> rfl
  · cases x <;> first | rfl | exact hx.elim
/-- **The run can sign** along a path of the session, for the values `x` and the entries `e`. -/
theorem lead_mem (calm : ¬ D.Bad ()) (free : D.toMarks.Fresh J ()) (row : Γ.OnLines) (hdl : Groups.Dealt d) (fits : J.Fits Qa Qs) (some' : 0 < J.B.blocks) (tame : ∀ s i b, Tame (g.G (.turn s i b)).rounded)
    (short : ∀ i ∈ J.S, Short (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))) {close} {x : Values J} {u : Party Γ.ρ → ℕ → Quartet} {z₀ z₁ z₂ : Z}
    (made : ((), z₁) ∈ (T.net (J.id, J.S, J.B.bare, last, 0) z₀).support) (sum : ∀ q, ∑ i ∈ J.S, u i q = padWith 0 x q) :
    let all (y : Run Γ) := InTurn (fun i z z' => (said (u i) y, z') ∈ (T.own i y z).support) (inOrder J.S)
    all (.take J.id J.S J.B.bare) z₁ z₂ → (∀ lines secrets lam ties, ∃ z₃ z₄ z₅ z₆, all (.seal J.id lines) z₂ z₃ ∧ all (.open J.id secrets lam) z₃ z₄ ∧
      all (.vouch J.id ⟨lines, secrets, lam, (List.range J.B.quartets).map fun q => linkOf lam (padWith 0 x q).1 (padWith 0 x q).2, ties⟩) z₄ z₅ ∧
      ((), z₆) ∈ (close z₅).support ∧ ∀ i ∈ J.S, (some (u i), z₆) ∈ (T.own i (.passed J.id) z₆).support) →
    ∀ e ∈ (entries J d).support, ∀ σ, (∀ t, σ ∈ (tail (lower g) J k d (fun _ => τ) e (spinsAt J g t) (coinAt J x ·)).support) →
    ∃ s, (σ, s) ∈ (lawWith (driven T g R close J.S) (J.lead₂ (k, (0 : Pair)) last).run (fun _ => none, seats k d K, z₀, ())).support := by
  intro all took rest e he σ signs
  have size : 0 < J.B.size := Nat.mul_pos some' (lines_signers _ (row.2 _)).2.2
  rw [entries, PMF.mem_support_iff, pi_apply, prod_ne_zero_iff] at he
  rw [Job.lead₂]
  dsimp only
  -- Approval and the session
  refine round_mem (cpl_back (upper_still (bad := T) (fun i y s => y = .inner .done ∧ Approved J k d K i s.1 ∧ s.1.2.1.pools J.id = none) fun i =>
    ⟨_, _, move_sign rfl, rfl, ⟨rfl, by simp, rfl, rfl⟩, rfl⟩) ((PMF.mem_support_pure_iff ..).2 rfl)) ?_ ?_
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, ⟨rfl, -⟩, -⟩ := hs i
    cases read_eq hy no
  rintro r ⟨os, st, z⟩ _ ⟨hs, (rfl : z = _)⟩ -
  suffices h : ∃ s, (σ, s) ∈ (lawWith _ _ (os, st, z₁, ())).support from h.imp fun s h => by
    rw [run_bind]
    exact mem_lawWith_seq.2 ⟨(some (), os, st, z₁, ()), (PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, made, rfl⟩, (PMF.mem_support_pure_iff ..).2 rfl⟩, h⟩
  -- List
  refine round_mem (upper_turns (fun i => AtList g k d K D (u i) (e i) i) (fun i => let ⟨_, _, h, _⟩ := hs i; list_mem D fits some' i.2 h.2.1 h.2.2 (u i) (he i (mem_univ _))) took) ?_ ?_
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, a, -, (rfl : y = _), -⟩ := hs i
    cases read_eq hy no
  clear hs os
  rintro r ⟨os, st, z⟩ lines ⟨hs, (rfl : z = _)⟩ said
  choose _ hy a ha e' has held using hs
  obtain rfl : (fun i => (a i).1) = e := funext ha
  dsimp only at hy e' has held
  replace said (i : J.S) : lineOf J g i (a i) = lines i := Option.some.inj (e' i ▸ read_eq (hy i) (said i) :)
  have fair (i : J.S) (n) : ((a i).1 n).1.κ = Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i) ∧ ((a i).1 n).1.d = 1 := by
    have := he i (mem_univ _)
    rw [← pi_eq_each, pi_apply, prod_ne_zero_iff] at this
    exact listed_spec (this n (mem_univ _))
  obtain ⟨coins, hc⟩ : ∃ coins : Party Γ.ρ → ℕ → Quartet, ∀ i, u i + padsAt g J K i = coins i := ⟨_, fun _ => rfl⟩
  have sums (q) : ∑ i ∈ J.S, coins i q = padWith 0 x q := by
    simp only [← hc, Pi.add_apply, sum_add_distrib, sum, add_eq_left, padsOf, padWith]
    split_ifs
    exacts [sum_pairs J.S fun a b => g.G (.pads (K a b) J.id a b q), sum_const_zero]
  obtain ⟨p, hp⟩ : ∃ p : J.S → Round Γ, ∀ i, p i = first g J (coins i) (padsAt g J K i) i (a i) := ⟨_, fun _ => rfl⟩
  have κ (i : J.S) : (p i).κ = Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i) := by simp only [hp, first, numbered, dif_pos size, Option.map_some, Option.elim_some, fair]
  have own (i : J.S) : (p i).own = lines i := by rw [hp, ← said]; rfl
  have set (i : J.S) : (p i).set = J.S ∧ (p i).order = J.B ∧ (p i).step = 1 ∧ (p i).late = false ∧ (p i).coins = coins i ∧ (p i).secret = (a i).2.2.2 := by
    rw [hp]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [hc, ← hp, own] at has held
  obtain ⟨kp, hkp⟩ : ∃ kp : Party Γ.ρ → Kept, ∀ i, (st i).2 = kp i := ⟨_, fun _ => rfl⟩
  simp only [hkp] at held
  obtain ⟨t, ht⟩ : ∃ t, seedAt J k g a = t := ⟨_, rfl⟩
  obtain ⟨z₃, z₄, z₅, z₆, sealed, opened, vouched, closed, passed⟩ := rest (onSet J.S lines) (fun l => if h : l ∈ J.S then some (a ⟨l, h⟩).2.2.2 else none) (g.G (.link t))
    fun l => if h : l ∈ J.S then some ((p ⟨l, h⟩).ν + (g.G (.tie t l) : Tie) *ᵥ hat (p ⟨l, h⟩).κ) else none
  clear hy e' hp hc ha he rest took made
  -- Toss
  refine round_mem (upper_pure (u := u) (fun i y s => y = .secret (a i).2.2.2 ∧ Has J k d K i (a i).1 { p i with step := 2, lines } s) (fun i =>
    ⟨_, _, ⟨congrArg _ (set i).2.2.2.2.2, (has i).next _⟩, fun z z' h => by
      rw [move_middle (id := J.id) (by rfl) (has i).2.2.2, toss_to (set i).2.2.1 (own i).symm (fun l hl => by rw [(set i).2.1, ← said ⟨l, (set i).1 ▸ hl⟩]; exact List.length_ofFn)
        (fun _ _ => low₃_accept ..) (low_toward (by trivial) ((set i).1.symm ▸ h)), PMF.pure_map]; rfl⟩) sealed) ?_ ?_
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, ⟨rfl, -⟩, -⟩ := hs i
    cases read_eq hy no
  clear has os
  rintro r ⟨os, st', _⟩ secrets ⟨hs, ⟨⟩⟩ hsec
  choose _ e has kept using hs
  replace hsec (i : J.S) : (a i).2.2.2 = secrets i := Option.some.inj ((has i).1 ▸ read_eq (e i) (hsec i) :)
  have seed (i : J.S) : seedOf₂ g (trOf g k) J.id { p i with step := 2, lines } secrets = t := by
    rw [← ht, seedOf₂, seedAt, (set i).1, (set i).2.1, onSet_dite fun i => (said i).symm, onSet_dite fun i => (hsec i).symm]
  rw [← onSet_dite fun i => (hsec i).symm] at opened vouched
  obtain ⟨q, hq⟩ : ∃ q : J.S → Round Γ, ∀ i, q i = linked g i { p i with step := 2, lines } secrets t := ⟨_, fun _ => rfl⟩
  replace kept (i : J.S) : (st' i).2 = kp i := (kept i).trans (hkp i)
  clear e hkp
  -- Link
  refine round_mem (upper_turns (fun i y s => y.1 = .links ((List.range J.B.quartets).map (q i).link) (q i).tie ∧ Has J k d K i (a i).1 (q i) s.1 ∧ s.2 = kp i ∧
      ∃ π, y.2 = some (.inr π) ∧ D.Good (.key π (J.id, i, (lines i).key) ⟨t, g.G (.tie t i), (q i).tie⟩) ()) (fun i => ?_) opened) ?_ ?_
  · obtain ⟨-, m, hm, onn, listed⟩ := held i
    obtain ⟨⟨o, _⟩, ho⟩ := (R (.proveKey m i (J.id, i, m.listed.2) ⟨t, g.G (.tie t i), (q i).tie⟩) ()).support_nonempty
    obtain ⟨⟨π, ⟨⟩, fine⟩, -⟩ := D.proveKey i _ _ m _ _ onn (free i i.2).1 ⟨κ i ▸ short i i.2, by rw [hq]; rfl⟩ _ ho
    refine ⟨((_, some (.inr π)), ((st' i).1.1, update (st' i).1.2 J.id (some (q i))), kp i), ⟨rfl, (has i).2.next _, rfl, π, rfl, by rwa [listed] at fine⟩,
      fun z z' h => move_toward (u := u i) (z' := z') ?_⟩
    have next := link_mem (L := low₃ (T.toward (u i) z') g R os i) (i := i) (z := ((kp i, none), z, ())) (y := ((kp i, some (.inr π)), z, ())) (p := { p i with step := 2, lines })
      (key := m.listed.2) (q := q i) (by rw [hq]) (by rw [listed, ← own]) rfl
      (fun l hl => by rw [← hsec ⟨l, (set i).1 ▸ hl⟩]; exact congrArg (·.commit) (said ⟨l, (set i).1 ▸ hl⟩)) (seed i)
      (by rw [low₃_proveKey, hm]; exact (PMF.mem_support_map_iff ..).2 ⟨_, ho, rfl⟩) (low_toward (by trivial) ((set i).1.symm ▸ h))
    rw [show (q i).order = J.B by rw [hq]; exact (set i).2.1] at next
    rw [move₃, move_middle (id := J.id) (by rfl) (has i).2.2.2.2, (has i).2.1.pub, kept]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, next, rfl⟩, rfl⟩
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, rfl, -⟩ := hs i
    cases read_eq hy no
  clear has kept os
  rintro r ⟨os, st, _⟩ y ⟨hs, ⟨⟩⟩ hy
  choose _ e e' hs using hs
  dsimp only at e e' hs
  replace hy (i : J.S) : ((((List.range J.B.quartets).map (q i).link).getD · 0), (q i).tie) = y i := Option.some.inj (e' i ▸ read_eq (e i) (hy i) :)
  have link (i : J.S) (n) : (q i).link n = linkOf (g.G (.link t)) (coins i n).1 (coins i n).2 := by rw [hq, ← (set i).2.2.2.2.1]; rfl
  generalize hlk : (List.range J.B.quartets).map (∑ i ∈ J.S, (y i).1) = links
  replace hlk : links = (List.range J.B.quartets).map fun n => ∑ i ∈ J.S, linkOf (g.G (.link t)) (coins i n).1 (coins i n).2 := by
    refine hlk ▸ List.map_congr_left fun n hn => ?_
    rw [Finset.sum_apply]
    exact sum_congr rfl fun i hi => by simp [← hy ⟨i, hi⟩, List.mem_range.1 hn, link]
  generalize hti : (fun i => (y i).2) = ties
  replace hti (i : J.S) : ties i = (q i).tie := by rw [← hti]; simp only [← hy]
  have fields (i : J.S) : (q i).set = J.S ∧ (q i).order = J.B ∧ (q i).step = 3 ∧ (q i).lines = lines ∧ (q i).secrets = secrets ∧ (q i).seed = t ∧ (q i).lam = g.G (.link t) ∧ (q i).late = false := by
    rw [hq]; exact ⟨(set i).1, (set i).2.1, rfl, rfl, rfl, rfl, rfl, (set i).2.2.2.1⟩
  rw [← onSet_dite (f := ties) (f' := fun i => (p i).ν + (g.G (.tie t i) : Tie) *ᵥ hat (p i).κ) fun i => (hti i).trans (by rw [hq]; rfl), show List.map _ _ = links from (hlk.trans (by simp only [sum_link, sums])).symm] at vouched
  clear e e' hy
  -- Check
  refine round_mem (upper_pure (u := u) (fun i y s => y = .inner .done ∧ Has J k d K i (a i).1 { q i with step := 4, links, ties } s) (fun i =>
    ⟨_, _, ⟨rfl, (hs i).1.next _⟩, fun z z' h => ?_⟩) vouched) ?_ ?_
  · obtain ⟨S, B, three, li, se, sd, la, -⟩ := fields i
    rw [move_middle (id := J.id) (by rfl) (hs i).1.2.2.2, next_check three (hti i) (by simp [hlk, B]) (fun l hl => ?_) (low_toward (by trivial) (by rwa [S, li, se, la])), PMF.pure_map]
    · rfl
    have hl : l ∈ J.S := S ▸ (mem_filter.1 hl).1
    obtain ⟨π, hπ, fine⟩ := (hs ⟨l, hl⟩).2.2
    rw [low₃_verifyKey, li, sd, hti ⟨l, hl⟩]
    erw [show heard os (.inr (.check J.id links ties fun _ => false)) (J.id, l, (lines l).key).2.1 = some (.inr π) from hπ, Option.bind_some, Sum.getRight?_inr, Option.elim_some,
      (D.check _ _ fine).resolve_left calm, PMF.pure_map, decide_true]
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, ⟨rfl, -⟩, -⟩ := hs i
    cases read_eq hy no
  rintro r ⟨os, st', _⟩ _ ⟨hs', ⟨⟩⟩ -
  choose _ _ has kept using hs'
  -- Ready
  refine round_mem ((upper_pure (u := u) (os := os) (st := st') (step := fun _ z z' => z = z₆ ∧ z' = z₆)
    (fun i y s => y = .inner .done ∧ Seated J k d K t i (a i).1 s.1 ∧ s.2 J.id = some { q i with step := 5, links, ties }) (fun i => ⟨_, _, ?_, fun z z' h => by
      have e := move_ready (L := low₃ (T.toward (u i) z₆) g R os) (has i).2.2.2.2 rfl (fields i).2.2.2.2.2.2.2 (has i).2.2.1
        (low_toward (kp := ((st' i).2, none)) (by trivial) (passed i i.2))
      rw [if_neg nofun] at e
      rw [h.1, h.2]; exact e⟩) (inTurn_same fun _ _ => ⟨rfl, rfl⟩)).imp
      fun r h => ⟨(PMF.mem_support_bind_iff ..).2 ⟨_, closed, h.1⟩, h.2⟩) ?_ ?_
  · have := (has i).2
    exact ⟨rfl, ⟨⟨this.1.pub, this.1.approved, this.1.key, this.1.pair⟩, (update_self ..).trans (by rw [(fields i).2.2.2.2.2.1]), this.2.2.1⟩, update_self ..⟩
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, ⟨rfl, -⟩, -⟩ := hs i
    cases read_eq hy no
  rintro r ⟨os, st'', _⟩ _ ⟨hs', ⟨⟩⟩ -
  choose _ _ seats kept' using hs'
  -- Blocks
  obtain ⟨r, hr, e⟩ := cpl_back (blocks_ready D (T := T) (os := os) (z := z₆) row hdl fits tame short fair κ (fun i => ⟨(set i).2.1, (set i).2.2.2.1, (set i).2.2.2.2.1⟩) hq hlk hti
    (fun i => (seats i).2) fun i => ⟨((kept' i).trans ((kept i).trans (hs i).2.1)).symm ▸ held i, (free i i.2).2⟩) (b := σ) (by
      convert signs t using 4
      rw [← Finset.sum_apply, ← Prod.fst_sum, sums]; rfl)
  exact ⟨r.2, (e.resolve_left calm) ▸ (driven_blocks ..).symm ▸ hr⟩

end Glaze.Game.Joined.Run
