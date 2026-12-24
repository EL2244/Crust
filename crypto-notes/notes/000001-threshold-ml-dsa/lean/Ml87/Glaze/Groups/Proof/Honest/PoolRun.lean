import Ml87.Glaze.Groups.Proof.Honest.PoolRounds
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.PoolRun` for keys on small groups.
/-! # The honest run over session and board has the distribution of the plain experiment -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {α β : Type} {g : Table₂ Γ} {τ : Testing} {bad : Party Γ.ρ → Prop} {δ : Party Γ.ρ → Score} {trust : Bool} {step : Stepping Γ} {J : Job Γ}
  {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32} {last : Party Γ.ρ} {Qa Qs : ℕ}

theorem Has.next {i e p s} (h : Has J k d K i e p s) (p' : Round Γ) : Has J k d K i e p' (s.1, update s.2 J.id (some p')) := ⟨h.1, h.2.1, h.2.2.1, update_self ..⟩
theorem draws_spec {i a} (h : a ∈ (draws J d i).support) (n) : (a.1 n).1.κ = Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i) ∧ (a.1 n).1.d = 1 := by
  simp only [draws, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨e, he, _, -, _, -, _, -, rfl⟩ := h
  rw [← pi_eq_each, PMF.mem_support_iff, pi_apply, prod_ne_zero_iff] at he
  exact listed_spec (he n (mem_univ _))
theorem onSet_dite {S : Finset (Party Γ.ρ)} {f : Party Γ.ρ → α} {f' : S → α} (h : ∀ i : S, f i = f' i) : onSet S f = fun l => if h : l ∈ S then some (f' ⟨l, h⟩) else none :=
  funext fun l => by rw [onSet]; split_ifs with m; exacts [congrArg _ (h ⟨l, m⟩), rfl]
theorem direct_still {x} {st : Party Γ.ρ → State₂ Γ} {z : Ideal (early Γ)} (Post : J.S → Said₂ Γ → State₂ Γ → Prop)
    (one : ∀ i : J.S, Cpl (fun r _ => Post i r.1.1 r.1.2 ∧ r.2 = z) (move (low g τ bad δ trust) x i (st i) z) (.pure ())) :
    Cpl (fun r _ => (∀ i : J.S, ∃ y, r.1 i = some y ∧ Post i y (r.2.1 i)) ∧ r.2.2 = z) (direct g bad (adds τ δ trust step) J.S (.round x) (st, z)) (.pure ()) :=
  cpl_eq (direct_round ..) (stepBy_still (w := (st, z)) one)
theorem direct_all {x} {st : Party Γ.ρ → State₂ Γ} {z : Ideal (early Γ)} (Pre : J.S → State₂ Γ → Ideal (early Γ) → Prop) (Post : J.S → Said₂ Γ → State₂ Γ → Ideal (early Γ) → Prop)
    (I : Ideal (early Γ) → Prop) (Le : J.S → Ideal (early Γ) → Ideal (early Γ) → Prop)
    (one : ∀ (i : J.S) s z, I z → Pre i s z → ∃ r, move (low g τ bad δ trust) x i s z = .pure r ∧ Post i r.1.1 r.1.2 r.2 ∧ I r.2 ∧ Le i z r.2)
    (keep : ∀ i j s z z', i ≠ j → Le i z z' → (Pre j s z → Pre j s z') ∧ ∀ y, Post j y s z → Post j y s z') (hI : I z) (hP : ∀ i : J.S, Pre i (st i) z) :
    Cpl (fun r _ => (∀ i : J.S, ∃ y, r.1 i = some y ∧ Post i y (r.2.1 i) r.2.2) ∧ I r.2.2) (direct g bad (adds τ δ trust step) J.S (.round x) (st, z)) (.pure ()) :=
  cpl_eq (direct_round ..) (stepBy_all Pre Post I Le one keep (w := (st, z)) hI hP)
/-- **The run at a table.** -/
theorem lead₂_cpl (row : Γ.OnLines) (hdl : Groups.Dealt d) (fits : J.Fits Qa Qs) (some' : 0 < J.B.blocks) (hl : last ∈ J.S) (good : ¬ bad last) :
    Cpl (fun r o => r.1 = o) (lawWith (direct g bad (adds τ δ trust step) J.S) (J.lead₂ (k, (0 : Pair)) last).run (fun i => (dealt k d K i, fun _ => none), fun _ => none, {}))
      ((each _ fun _ => J.B.line.quartet).bind fun x => (pi fun i : J.S => draws J d i).bind (afterDraws J k d (tests τ bad) trust (∑ i ∈ J.S, δ i) g x)) := by
  have size : 0 < J.B.size := Nat.mul_pos some' (lines_signers _ (row.2 _)).2.2
  rw [Job.lead₂]
  dsimp only
  -- Approval and the session
  refine round_skip (direct_still (fun i y s => y = .inner .done ∧ Approved J k d K i s.1 ∧ s.1.2.1.pools J.id = none) fun i => by
    rw [move_sign rfl]; exact Coupled.pure ⟨⟨rfl, ⟨rfl, by simp, rfl, rfl⟩, rfl⟩, rfl⟩) ?_ ?_
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, rfl, -⟩ := hs i
    cases read_eq hy no
  rintro r ⟨st, z⟩ _ ⟨hs, (rfl : z = _)⟩ -
  rw [run_bind, lawWith_seq, run_act (a := ()) (s' := (st, update (fun _ => none) J.id (some (sessionOf J last ∅ none fun _ => none)), {})) (by
    change PMF.map _ (PMF.bind (ideal₂ ..) PMF.pure) = _
    simp only [ideal₂, PMF.bind_pure, true_and, if_pos (show Makes bad J.S J.B.bare last from ⟨fits.1, fits.2.1, hl, good⟩)]
    erw [PMF.pure_map, PMF.pure_map]; rfl), PMF.pure_bind, Option.elim_some,
    show ∀ F : Values J → (J.S → Draw J) → PMF (Option Sig), ((each _ fun _ => J.B.line.quartet).bind fun x => (pi fun i : J.S => draws J d i).bind (F x)) =
      ((each _ fun _ => J.B.line.quartet).bind fun x => (pi fun i : J.S => draws J d i).map (x, ·)).bind fun a => F a.1 a.2 from fun F => by
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]]
  -- List
  refine round_cpl (cpl_eq (direct_round ..) (round_list fits some' hl (fun i hi => let ⟨_, _, _, h⟩ := hs ⟨i, hi⟩; h) (by simp) rfl)) ?_ ?_
  · rintro r w a i ⟨hs, -⟩ no
    obtain ⟨y, hy, rfl, -⟩ := hs i
    cases read_eq hy no
  clear hs
  rintro r ⟨st, z⟩ ⟨x, a⟩ lines ⟨hs, tk, hc⟩ said
  choose _ e e' has filed fair using hs
  dsimp only at e e' has filed fair hc ⊢
  replace said (i : J.S) : lineOf J g i (a i) = lines i := Option.some.inj (e' i ▸ read_eq (e i) (said i) :)
  replace fair (i : J.S) := draws_spec (fair i)
  have sums := sum_coinsOf (g := g) (K := K) (δ := δ) hl (padWith 0 x)
  generalize coinsOf g J K δ last (padWith 0 x) = coins at has filed sums
  obtain ⟨p, hp⟩ : ∃ p : J.S → Round Γ, ∀ i, p i = first g J (coins i) (padsAt g J K i) i (a i) := ⟨_, fun _ => rfl⟩
  have κ (i : J.S) : (p i).κ = Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i) := by simp only [hp, first, numbered, dif_pos size, Option.map_some, Option.elim_some, fair]
  have own (i : J.S) : (p i).own = lines i := by rw [hp, ← said]; rfl
  have set (i : J.S) : (p i).set = J.S ∧ (p i).order = J.B ∧ (p i).step = 1 ∧ (p i).late = false ∧ (p i).coins = coins i ∧ (p i).secret = (a i).2.2.2 := by
    rw [hp]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [← hp] at has filed
  clear e e' hp
  -- Toss
  refine round_skip (direct_still (fun i y s => y = .secret (a i).2.2.2 ∧ Has J k d K i (a i).1 { p i with step := 2, lines } s) fun i => by
    rw [move_middle (id := J.id) (by rfl) (has i).2.2.2, next_toss (set i).2.2.1 (own i).symm (fun l hl => by rw [(set i).2.1, ← said ⟨l, (set i).1 ▸ hl⟩]; exact List.length_ofFn)
      (fun l hl => own ⟨l, (set i).1 ▸ hl⟩ ▸ low_accept (filed _)) (fun _ => PMF.pure_map ..), PMF.pure_map]
    exact Coupled.pure ⟨⟨congrArg _ (set i).2.2.2.2.2, (has i).next _⟩, rfl⟩) ?_ ?_
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, rfl, -⟩ := hs i
    cases read_eq hy no
  clear has
  rintro r ⟨st, z'⟩ secrets ⟨hs, (rfl : z' = z)⟩ hsec
  choose _ e e' has using hs
  replace hsec (i : J.S) : (a i).2.2.2 = secrets i := Option.some.inj (e' i ▸ read_eq (e i) (hsec i) :)
  rw [afterDraws]
  generalize ht : seedAt J k g a = t
  have seed (i : J.S) : seedOf₂ g (trOf g k) J.id { p i with step := 2, lines } secrets = t := by
    rw [← ht, seedOf₂, seedAt, (set i).1, (set i).2.1, onSet_dite fun i => (said i).symm, onSet_dite fun i => (hsec i).symm]
  obtain ⟨q, hq⟩ : ∃ q : J.S → Round Γ, ∀ i, q i = linked g i { p i with step := 2, lines } secrets t := ⟨_, fun _ => rfl⟩
  clear e e'
  -- Link
  refine round_skip (direct_all (fun i s _ => Has J k d K i (a i).1 { p i with step := 2, lines } s)
    (fun i y s z => if Short (p i).κ then y = .links ((List.range J.B.quartets).map (q i).link) (q i).tie ∧ Has J k d K i (a i).1 (q i) s ∧
      ((J.id, i.1, (lines i).key), ⟨t, g.G (.tie t i), (q i).tie⟩) ∈ z.2.tied else y = .inner .refused)
    (fun z => z.1 = z'.1 ∧ ∀ i : J.S, Filed J i (a i).1 (p i) z.2) (fun _ z z' => z.2.tied ⊆ z'.2.tied) (fun i s z hz has => ?_)
    (fun i j s z z' _ le => ⟨id, fun y h => by split_ifs at h ⊢; exacts [⟨h.1, h.2.1, le h.2.2⟩, h]⟩) ⟨rfl, filed⟩ has) ?_ ?_
  · have key := low_proveKey (g := g) (τ := τ) (bad := bad) (δ := δ) (trust := trust) (c := ⟨t, g.G (.tie t i), (q i).tie⟩) (hz.2 i).2
    simp only [show KeyClaim.Holds ⟨t, g.G (.tie t i), (q i).tie⟩ ((p i).κ, (p i).ν) ↔ Short (p i).κ from and_iff_left (by rw [hq]; rfl)] at key
    have next := next_link (p := { p i with step := 2, lines }) rfl (fun l hl => by rw [← hsec ⟨l, (set i).1 ▸ hl⟩]; exact congrArg (·.commit) (said ⟨l, (set i).1 ▸ hl⟩)) (seed i)
      (by rw [← hq]; exact key) fun _ _ => PMF.pure_map ..
    simp only [← hq, show (q i).order = J.B by rw [hq]; exact (set i).2.1] at next
    rw [move_middle (id := J.id) (by rfl) has.2.2.2, has.1.pub, next, PMF.pure_map]
    refine ⟨_, rfl, ?_⟩
    by_cases c : Short (p i).κ
    · simp only [c, decide_true, if_true, own]
      exact ⟨⟨rfl, has.next _, Set.mem_insert ..⟩, hz, Set.subset_insert ..⟩
    · simp only [c, decide_false, if_false, Bool.false_eq_true]
      exact ⟨rfl, hz, subset_rfl⟩
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, h⟩ := hs i
    rw [lastLaw, if_neg fun c => ?_]
    · exact Coupled.pure rfl
    rw [if_pos (κ i ▸ c.1 i i.2)] at h
    cases h.1 ▸ read_eq hy no
  clear has filed
  rintro r ⟨st, z⟩ y ⟨hs, hz, filed⟩ hy
  choose _ e hs using hs
  have short (i : J.S) : Short (p i).κ := not_not.1 fun no => by have := read_eq (e i) (hy i); rw [(if_neg no).mp (hs i)] at this; cases this
  simp only [short, if_true] at hs
  replace hy (i : J.S) : ((((List.range J.B.quartets).map (q i).link).getD · 0), (q i).tie) = y i := Option.some.inj ((hs i).1 ▸ read_eq (e i) (hy i) :)
  replace hc : z.1 J.id = _ := (congrFun hz _).trans hc
  generalize hlam : g.G (.link t) = lam
  have link (i : J.S) (n) : (q i).link n = linkOf lam (coins i n).1 (coins i n).2 := by rw [hq, ← hlam, ← (set i).2.2.2.2.1]; rfl
  generalize hlk : (List.range J.B.quartets).map (∑ i ∈ J.S, (y i).1) = links
  replace hlk : links = (List.range J.B.quartets).map fun n => ∑ i ∈ J.S, linkOf lam (coins i n).1 (coins i n).2 := by
    refine hlk ▸ List.map_congr_left fun n hn => ?_
    rw [Finset.sum_apply]
    exact sum_congr rfl fun i hi => by simp [← hy ⟨i, hi⟩, List.mem_range.1 hn, link]
  generalize hti : (fun i => (y i).2) = ties
  replace hti (i : J.S) : ties i = (q i).tie := by rw [← hti]; simp only [← hy]
  have fields (i : J.S) : (q i).set = J.S ∧ (q i).order = J.B ∧ (q i).step = 3 ∧ (q i).lines = lines ∧ (q i).secrets = secrets ∧ (q i).seed = t ∧ (q i).lam = lam ∧ (q i).late = false := by
    rw [hq]; exact ⟨(set i).1, (set i).2.1, rfl, rfl, rfl, rfl, hlam, (set i).2.2.2.1⟩
  let v : Transcript Γ := ⟨onSet J.S lines, onSet J.S secrets, lam, links, onSet J.S ties⟩
  clear e hy hz
  -- Check
  refine round_skip (direct_all (fun i s z => Has J k d K i (a i).1 (q i) s ∧ (z.1 J.id).bind (·.vouched i) = none)
    (fun i y s z => y = .inner .done ∧ Has J k d K i (a i).1 { q i with step := 4, links, ties } s ∧ (z.1 J.id).bind (·.vouched i) = some v)
    (fun z' => z'.2 = z.2 ∧ ∃ vo, z'.1 J.id = some (sessionOf J last tk (some (padWith 0 x)) vo))
    (fun i z z' => ∀ j, j ≠ i.1 → (z'.1 J.id).bind (·.vouched j) = (z.1 J.id).bind (·.vouched j)) (fun i s z' ⟨hz, vo, hv⟩ has => ?_)
    (fun i j s z z' ne le => have := le j fun e => ne (Subtype.ext e.symm); ⟨fun h => ⟨h.1, this ▸ h.2⟩, fun _ h => ⟨h.1, h.2.1, this ▸ h.2.2⟩⟩)
    ⟨rfl, _, hc⟩ fun i => ⟨(hs i).2.1, by rw [hc]; rfl⟩) ?_ ?_
  · obtain ⟨S, B, three, li, se, sd, la, -⟩ := fields i
    have new : vo i = none := by have := has.2; rwa [hv] at this
    rw [move_middle (id := J.id) (by rfl) has.1.2.2.2, next_check (z' := (update z'.1 J.id (some (sessionOf J last tk (some (padWith 0 x)) (update vo i (some v)))), z'.2)) three (hti i)
      (by simp [hlk, B]) (fun l hl => ?_) ?_, PMF.pure_map]
    · exact ⟨_, rfl, ⟨rfl, has.1.next _, by simp [sessionOf]⟩, ⟨hz, _, update_self ..⟩, fun j ne => by simp [hv, sessionOf, ne]⟩
    · refine (PMF.pure_map ..).trans ?_
      simp only [hv, S, li, se, la, sessionOf, Option.map_some, new, Option.none_or, v]
    · have hl : l ∈ J.S := S ▸ (mem_filter.1 hl).1
      refine (PMF.pure_map ..).trans (congrArg (fun v => PMF.pure (v, _)) (decide_eq_true ?_))
      rw [hz, li, sd, hti ⟨l, hl⟩]
      exact (hs ⟨l, hl⟩).2.2
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, rfl, -⟩ := hs i
    cases read_eq hy no
  clear hs hc
  rintro r ⟨st, z'⟩ _ ⟨hs, hz, vo, hc⟩ -
  choose _ _ _ has vouched using hs
  dsimp only at hz hc has vouched filed
  replace vouched (l) (hl : l ∈ J.S) : vo l = some v := by have := vouched ⟨l, hl⟩; rwa [hc] at this
  -- Ready
  let pass : Prop := trust ∨ (∑ i ∈ J.S, δ i) • ∑ p, lam p = 0
  refine round_skip (direct_still (fun i y s => if pass then y = .inner .done ∧ Seated J k d K t i (a i).1 s.1 ∧
    s.2 J.id = some { q i with step := 5, links, ties } else y = .inner .refused) fun i => ?_) ?_ ?_
  · obtain ⟨o, ho, iff⟩ := low_passed (g := g) (τ := τ) (bad := bad) (δ := δ) (trust := trust) (D := ∑ i ∈ J.S, δ i) hc i.2 vouched (quartet_lt size |>.trans_le' (Nat.zero_le _))
      (hlk.trans (by simp only [sum_link, sums, v]))
    rw [move_ready (has i).2.2.2 rfl (fields i).2.2.2.2.2.2.2 (has i).2.1 ho]
    refine Coupled.pure ⟨?_, rfl⟩
    by_cases c : pass
    · rw [if_pos c, if_neg (iff.not.2 (not_not.2 c))]
      exact ⟨rfl, ⟨⟨(has i).1.pub, (has i).1.approved, (has i).1.key, (has i).1.pair⟩, (update_self ..).trans (by rw [(fields i).2.2.2.2.2.1]), (has i).2.2.1⟩, update_self ..⟩
    · rw [if_neg c, if_pos (iff.2 c)]
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, h⟩ := hs i
    rw [lastLaw, if_neg fun c => ?_]
    · exact Coupled.pure rfl
    rw [if_pos c.2] at h
    cases h.1 ▸ read_eq hy no
  clear has
  rintro r ⟨st, z⟩ _ ⟨hs, (rfl : z = z')⟩ yes
  choose _ e hs using hs
  have ok : pass := not_not.1 fun no => by have := read_eq (e ⟨last, hl⟩) (yes _); rw [(if_neg no).mp (hs _)] at this; cases this
  simp only [ok, if_true] at hs
  -- Blocks
  let f (i) : Round Γ := if h : i ∈ J.S then { q ⟨i, h⟩ with step := 5, links, ties } else { set := ∅, order := J.B, coins := 0 }
  have hf (i) (h : i ∈ J.S) : f i = { q ⟨i, h⟩ with step := 5, links, ties } := dif_pos h
  have coin (i : J.S) : (q i).coins = coins i := by rw [hq]; exact (set i).2.2.2.2.1
  rw [lastLaw, if_pos ⟨fun i hi => κ ⟨i, hi⟩ ▸ short _, ok⟩, show (fun n : Fin J.B.size => coinAt J x n + ∑ i ∈ J.S, δ i) =
    fun n : Fin J.B.size => ∑ j ∈ J.S, (coins j (n / 4)).1 (Fin.ofNat _ n) from funext fun n => by rw [← Finset.sum_apply, ← Prod.fst_sum, sums]; rfl,
    ← blocksLaw_tail (lower g) J k d _ K t _ _ _ fun n i => (f i).link n]
  generalize hP : planOf J k d K t (tests τ bad) (fun i => (a i).1) (spinsAt J g t) (fun n j => (coins j (n / 4)).1 (Fin.ofNat _ n)) (fun n i => (f i).link n) = P
  have entry (i : J.S) (n) (hn : n < J.B.size) : P.e i n = (a i).1 ⟨n, hn⟩ := by simp only [← hP, planOf, padWith, dif_pos i.2, dif_pos hn]
  have ready (i) (hi : i ∈ J.S) : Ready g J P f i := by
    obtain ⟨S, B, -, li, se, sd, la, early⟩ := fields ⟨i, hi⟩
    refine ⟨?_, ?_, fun b hb => ?_, fun n hn => ?_, fun _ => hP ▸ rfl, fun n hn => ?_, fun j hj => ?_, ?_, ?_, fun n hn => ?_⟩ <;> rw [hf i hi]
    · exact B
    · exact early
    · simp only [← hP, planOf, padWith, dif_pos hb, spinsAt]
      rw [sd]
    · simp only [← hP, planOf, padWith, dif_pos hn, coin]
    · simp only [hlk, List.getElem?_map, List.getElem?_range hn, Option.map_some]
      exact congrArg _ (sum_congr rfl fun j hj => by rw [hf j hj]; exact (link ⟨j, hj⟩ n).symm)
    · obtain ⟨-, -, -, li', -, sd', la', -⟩ := fields ⟨j, hj⟩
      rw [hf j hj]
      exact ⟨sd.trans sd'.symm, la.trans la'.symm, li.trans li'.symm, rfl⟩
    · exact (hti ⟨i, hi⟩).trans (by rw [hq]; rfl)
    · rw [hq]; exact short _
    · rw [entry ⟨i, hi⟩ n hn, (fair ..).1, hq]; exact (κ ⟨i, hi⟩).symm
  have binds (i) (hi : i ∈ J.S) : Binds J P i (f i) ((f i).lines i).nodes z.2 := by
    rw [hf i hi, hz]
    dsimp only
    rw [(fields ⟨i, hi⟩).2.2.2.1, ← own ⟨i, hi⟩, hq]
    refine ⟨_, fun b hb => (filed ⟨i, hi⟩).1 b _ ?_, rfl, rfl, fun n hn => ?_⟩
    · have : b < (p ⟨i, hi⟩).own.nodes.length := by rw [own, ← said]; simpa [lineOf] using hb
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
    · simp only [leavesOf, numbered, dif_pos hn, Option.map_some, entry ⟨i, hi⟩ n hn, ← (fair ⟨i, hi⟩ ⟨n, hn⟩).2]
      rfl
  have seats (i) (hi : i ∈ J.S) : At J P i 0 .fresh (st i).1 := let h := (hs ⟨i, hi⟩).2.1
    ⟨⟨hP ▸ h.1.pub, h.1.approved, hP ▸ h.1.key, hP ▸ h.1.pair, fun n hn => (h.2.2 n).trans (by rw [entry ⟨i, hi⟩ n hn]; exact dif_pos hn)⟩, _, hP ▸ h.2.1, rfl, fun _ _ => rfl⟩
  have := (onBoard (τ := τ) (bad := bad) (δ := δ) (trust := trust) (step := step) ready (fun _ _ => hP ▸ rfl) (hP ▸ trivial)).blocks row (hP ▸ hdl) fits.1 (s := (st, z))
    ⟨parted (st, z), rfl, fun i hi => ⟨⟨(f i).trial, (hs ⟨i, hi⟩).2.2.trans (congrArg _ (hf i hi).symm)⟩, binds i hi⟩, fun i hi => ⟨seats i hi, trivial⟩⟩
  rw [show P.k = k from hP ▸ rfl] at this
  exact cpl_eq (lawWith_via ..) (this.imp fun _ _ e => e.resolve_left id)

/-! ## The caps -/
variable (J) in
/-- The inputs that the coordinator sends. -/
def Sent₂ : Command (types Γ) ⊕ In₂ Γ → Prop
  | .inr (.list id _ B) => id = J.id ∧ B = J.B | .inr (.answer id b ..) => id = J.id ∧ b < J.B.blocks | _ => True
theorem allowed₂ (fits : J.Fits Qa Qs) {x} (hx : Sent₂ J x) {w} (tr : Trace (𝒮 := stepped τ (step₂ false)) bad (Sent₂ J) J.S w) (i) : (model₂ Γ τ (early Γ) Qa Qs).allows w i 0 x := by
  rcases x with _ | x; · trivial
  cases x <;> try trivial
  · obtain ⟨rfl, rfl⟩ := hx
    refine ⟨le_trans (sum_le_sum_of_subset (t := {(J.id, J.B)}) (insert_subset (mem_singleton_self _) fun p hp => ?_)) (by simpa using fits.2.2.1), fun p hp _ => ?_⟩
    · obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
      split at hp <;> cases hp
      obtain ⟨rfl, rfl⟩ := (tr _ _ _ _ _ he).2.2
      exact mem_singleton_self _
    · obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 hp
      split at hp <;> cases hp
      obtain ⟨rfl, rfl⟩ := (tr _ _ _ _ _ he).2.2
      rfl
  · obtain ⟨rfl, lt⟩ := hx
    refine le_trans (card_le_card (t := (range J.B.blocks).image (J.id, ·)) (insert_subset (mem_image_of_mem _ (mem_range.2 lt)) fun p hp => ?_))
      (card_image_le.trans (by simpa using fits.2.2.2.1))
    obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
    split at hp <;> cases hp
    obtain ⟨rfl, lt⟩ := (tr _ _ _ _ _ he).2.2
    exact mem_image_of_mem _ (mem_range.2 lt)
theorem led_lead₂ (pub) : Led (𝒮 := stepped τ step) (Sent₂ J) (J.lead₂ pub last).run := by
  refine .inr ⟨.inl (.sign ⟨holding pub.1, J.S, J.M, ()⟩), _, rfl, trivial, fun y => ?_⟩
  change Only _ (OptionT.run (m := Prog _ _) (ite _ _ _ >>= _))
  refine only_seq (by split_ifs <;> trivial) fun _ => only_seq ⟨trivial, fun _ => trivial⟩ fun _ => only_seq (only_round ⟨⟨rfl, rfl⟩, rfl⟩) fun _ => only_seq (only_round ⟨trivial, rfl⟩) fun _ =>
    only_seq (only_round ⟨trivial, rfl⟩) fun _ => only_seq (only_round ⟨trivial, rfl⟩) fun _ => only_seq (only_round ⟨trivial, rfl⟩) fun _ =>
    only_via (only_blocks (ok := fun | .round x => ∃ y, x = .inr y ∧ Sent₂ J (.inr y.outer) | _ => True) fun b m => only_block (fun _ => trivial)
      (fun x e => ⟨x, rfl, by cases x <;> first | trivial | exact e.elim⟩) (fun _ => ⟨_, rfl, rfl, List.mem_range.1 m⟩) pub) ?_
  rintro ((x | x) | x | x) h
  iterate 2 exact ⟨trivial, fun _ => trivial⟩
  · trivial
  · obtain ⟨y, rfl, h⟩ := h
    exact ⟨⟨h, rfl⟩, fun _ => trivial⟩
/-- **The game at a table**, where a corrupt member `i` adds `δ i` to its share of each coin. -/
theorem play_pool (g : Table₂ Γ) (row : Γ.OnLines) (fits : J.Fits Qa Qs) (some' : 0 < J.B.blocks) (hl : last ∈ J.S) {C : Finset (Party Γ.ρ)} (good : last ∉ C)
    {M : Model (stepped τ step)} (free : ∀ x, Sent₂ J x → ∀ w, Trace (𝒮 := stepped τ step) (· ∈ C) (Sent₂ J) J.S w → ∀ i, M.allows w i 0 x) {code : Codes (stepped τ step)}
    (same : ∀ i, adds τ δ trust step i = if i ∈ C then code i else (stepped τ step).step i 0) :
    fixed g ((fun r => (r.2.log.pub.1, r.1)) <$> M.play C (carrying J.S (fun pub => (J.lead₂ pub last).run) code)) =
      runWith J fun k d => afterDraws J k d (testedBy τ C) trust (∑ i ∈ J.S, δ i) g := by
  rw [fixed_map, Cpl.map_eq (f' := fun x => (x.1.1, x.2)) ((play_cpl g M C same (ok := fun _ => Sent₂ J) (fun _ => free) _ led_lead₂).imp fun _ _ e => by rw [e.1, e.2.1]),
    show testedBy τ C = tests τ (· ∈ C) from funext fun i => by rw [testedBy, tests]; congr]
  change PMF.map _ (PMF.bind (PMF.bind _ fun a => PMF.bind _ fun d => PMF.bind _ fun K => PMF.bind (PMF.pure _) _) _) = _
  simp only [runWith, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.map_bind]
  refine congrArg _ (funext fun a => (PMF.map_bind ..).trans (bind_on _ fun d hd => (PMF.map_bind ..).trans ?_))
  rw [← PMF.bind_const (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)) (PMF.map _ _)]
  exact congrArg _ (funext fun K => (congrArg _ (PMF.pure_bind ..)).trans <| (PMF.map_comp ..).trans (Cpl.map_eq ((lead₂_cpl (K := K) row (dealt_of hd) fits some' hl good).imp fun _ _ e => congrArg (Prod.mk _) e)))
theorem adds_single (j : Party Γ.ρ) (D : Score) (i) : adds τ (Pi.single j D) trust (stepOf trust) i =
    if i ∈ ({j} : Finset _) then (stepped τ fun i run x s => adding D (stepOf trust i run x s)).step i 0 else (stepped τ (stepOf trust)).step i 0 := by
  by_cases e : i = j
  · subst e; rw [if_pos (mem_singleton_self _)]; simp only [adds, Pi.single_eq_same]
  · rw [if_neg (by simpa using e)]; simp only [adds, Pi.single_eq_of_ne e, adding_zero]
theorem shorts {R} (sound : Γ.Sound R) (fits : J.Fits Qa Qs) {d} (hd : d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support) (i) (hi : i ∈ J.S) : Short (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i)) :=
  (sound.check d (given_passes (fun e => by simpa [e] using sound.rate) hd) _ _ fits.1 fits.2.2.2.2 i hi).1

theorem runs₂ : Runs₂ := fun Γ τ Qa Qs C J last R row sound fits some' hl good =>
  law_passing J _ false 0 (fun _ hd _ => ⟨shorts sound fits hd, .inr (by simp)⟩) _ fun g =>
    (play_pool (δ := 0) (trust := false) (step := step₂ false) (code := ((stepped τ (step₂ false)).step · 0)) g row fits some' hl good (fun _ hx _ tr => allowed₂ fits hx tr)
      fun i => by rw [ite_self]; simp only [adds, Pi.zero_apply, adding_zero]; rfl).trans (by simp only [Pi.zero_apply, sum_const_zero, Int.cast_zero])
theorem falseTotal : FalseTotal := fun Γ τ J last j δ R row sound fits some' hl hj ne =>
  law_passing J _ true δ (fun _ hd _ => ⟨shorts sound fits hd, .inl rfl⟩) _ fun g =>
    (play_pool (δ := Pi.single j (δ : Score)) (trust := true) (step := trusting) g row fits some' hl (by simpa using ne) (fun _ _ _ _ _ => trivial) (adds_single j δ)).trans
      (by simp only [sum_pi_single', hj, if_true])

end Glaze.Game.Joined.Run
