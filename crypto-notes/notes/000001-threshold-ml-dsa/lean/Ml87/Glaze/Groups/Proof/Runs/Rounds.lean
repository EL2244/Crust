import Ml87.Glaze.Groups.Proof.Honest.PoolRun
import Ml87.Glaze.Groups.Proof.Runs.Listed
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Rounds` for keys on small groups.
/-! # The honest run over the argument, under a table and a host -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
variable {Γ : Setting} {X : Type} {g : Table₂ Γ} {R : Rig Γ X} {τ : Testing} {bad : Party Γ.ρ → Prop} {J : Job Γ} {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32}
  {last : Party Γ.ρ} {Qa Qs : ℕ} (D : Rigged J τ R)

/-- **The blocks**, once the pool is ready at all members. -/
theorem blocks_ready {V : Type} {T : Teller Γ V} (row : Γ.OnLines) (hdl : Groups.Dealt d) (fits : J.Fits Qa Qs) (tame : ∀ s i b, Tame (g.G (.turn s i b)).rounded)
    (short : ∀ i ∈ J.S, Short (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))) {a : J.S → Draw J} {coins : Party Γ.ρ → ℕ → Quartet} {p q : J.S → Round Γ} {lines secrets t links ties}
    (fair : ∀ (i : J.S) n, ((a i).1 n).1.κ = Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i) ∧ ((a i).1 n).1.d = 1) (κ : ∀ i : J.S, (p i).κ = Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))
    (set : ∀ i : J.S, (p i).order = J.B ∧ (p i).late = false ∧ (p i).coins = coins i) (hq : ∀ i, q i = linked g i { p i with step := 2, lines } secrets t)
    (hlk : links = (List.range J.B.quartets).map fun n => ∑ i ∈ J.S, linkOf (g.G (.link t)) (coins i n).1 (coins i n).2) (hti : ∀ i : J.S, ties i = (q i).tie) {os} {st : Seats Γ} {z x}
    (hs : ∀ i : J.S, Seated J k d K t i (a i).1 (st i).1.1 ∧ (st i).1.2 J.id = some { q i with step := 5, links, ties })
    (held : ∀ i : J.S, Holding D i ((p i).κ, (p i).ν) (leavesOf J (p i).coins (a i).1) (lines i) (st i).2 x ∧ ∀ b < J.B.blocks, D.Free (.block, J.id, i, b) x) :
    Cpl (fun r o => D.Bad r.2.2.2.2 ∨ r.1 = o) (lawWith (overBoard realTest (upper T J.S g R)) (inTurn J (k, (0 : Pair))).run (os, st, z, x))
      (tail (lower g) J k d (fun _ => τ) (fun i => (a i).1) (spinsAt J g t) fun n => ∑ j ∈ J.S, (coins j (n / 4)).1 (Fin.ofNat _ n)) := by
  let f (i) : Round Γ := if h : i ∈ J.S then { q ⟨i, h⟩ with step := 5, links, ties } else { set := ∅, order := J.B, coins := 0 }
  have hf (i) (h : i ∈ J.S) : f i = { q ⟨i, h⟩ with step := 5, links, ties } := dif_pos h
  let e (i) : ℕ → Option Leaf := if h : i ∈ J.S then leavesOf J (p ⟨i, h⟩).coins (a ⟨i, h⟩).1 else fun _ => none
  have he (i) (h : i ∈ J.S) : e i = leavesOf J (p ⟨i, h⟩).coins (a ⟨i, h⟩).1 := dif_pos h
  rw [← blocksLaw_tail (lower g) J k d _ K t _ _ _ fun n i => (f i).link n]
  generalize hP : planOf J k d K t (fun _ => τ) (fun i => (a i).1) (spinsAt J g t) (fun n j => (coins j (n / 4)).1 (Fin.ofNat _ n)) (fun n i => (f i).link n) = P
  have entry (i : J.S) (n) (hn : n < J.B.size) : P.e i n = (a i).1 ⟨n, hn⟩ := by simp only [← hP, planOf, padWith, dif_pos i.2, dif_pos hn]
  have ready (i) (hi : i ∈ J.S) : Ready g J P f i := by
    obtain ⟨B, early, coin⟩ := set ⟨i, hi⟩
    refine ⟨?_, ?_, fun b hb => ?_, fun n hn => ?_, fun _ => hP ▸ rfl, fun n hn => ?_, fun j hj => ?_, ?_, ?_, fun n hn => ?_⟩ <;> rw [hf i hi, hq]
    · exact B
    · exact early
    · simp only [← hP, planOf, padWith, dif_pos hb, spinsAt, linked]
    · simp only [← hP, planOf, padWith, dif_pos hn, coin, linked]
    · simp only [hlk, List.getElem?_map, List.getElem?_range hn, Option.map_some]
      exact congrArg _ (sum_congr rfl fun j hj => by rw [hf j hj, hq, ← (set ⟨j, hj⟩).2.2]; rfl)
    · rw [hf j hj, hq]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact (hti ⟨i, hi⟩).trans (by rw [hq]; rfl)
    · exact κ ⟨i, hi⟩ ▸ short i hi
    · rw [entry ⟨i, hi⟩ n hn, (fair ..).1]; exact (κ ⟨i, hi⟩).symm
  have holds (i) (hi : i ∈ J.S) : Holding D i ((f i).κ, (f i).ν) (e i) ((f i).lines i) (st i).2 x := by
    rw [hf i hi, he i hi, hq]
    exact (held ⟨i, hi⟩).1
  have leaf (i) (hi : i ∈ J.S) (n) (hn : n < J.B.size) : (sheetOf ((f i).κ, (f i).ν) (e i)).leaf n = some ⟨(P.e i n).1, ((f i).coins (n / 4)).1, ((f i).coins (n / 4)).2⟩ := by
    rw [hf i hi, he i hi, hq]
    simp only [sheetOf, leavesOf, numbered, dif_pos hn, Option.map_some, entry ⟨i, hi⟩ n hn, ← (fair ⟨i, hi⟩ ⟨n, hn⟩).2]
    rfl
  have seats (i) (hi : i ∈ J.S) : At J P i 0 .fresh (st i).1.1 := let h := (hs ⟨i, hi⟩).1
    ⟨⟨hP ▸ h.1.pub, h.1.approved, hP ▸ h.1.key, hP ▸ h.1.pair, fun n hn => (h.2.2 n).trans (by rw [entry ⟨i, hi⟩ n hn]; exact dif_pos hn)⟩, _, hP ▸ h.2.1, rfl, fun _ _ => rfl⟩
  have := (onRig (bad := T) D row tame ready leaf (fun _ _ => hP ▸ rfl) (hP ▸ trivial)).blocks row (hP ▸ hdl) fits.1 (s := (os, st, z, x))
    ⟨parted₃ (st, z, x) os, ⟨os, rfl, fun _ => .inr rfl⟩, fun i hi => ⟨⟨(f i).trial, (hs ⟨i, hi⟩).2.trans (congrArg _ (hf i hi).symm)⟩, holds i hi⟩,
      fun i hi => ⟨seats i hi, fun b _ => (held ⟨i, hi⟩).2 b⟩⟩
  rwa [show P.k = k from hP ▸ rfl] at this
/-- **The run at a table** gives the result of the pool with no parties, until the host is bad. -/
theorem lead₃_cpl (row : Γ.OnLines) (hdl : Groups.Dealt d) (fits : J.Fits Qa Qs) (some' : 0 < J.B.blocks) (hl : last ∈ J.S) (good : ¬ bad last) (tame : ∀ s i b, Tame (g.G (.turn s i b)).rounded)
    (short : ∀ i ∈ J.S, Short (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))) {x₀} (free : D.toMarks.Fresh J x₀) :
    Cpl (fun r o => D.Bad r.2.2.2.2 ∨ r.1 = o) (lawWith (upper (tell bad) J.S g R) (J.lead₂ (k, (0 : Pair)) last).run (fun _ => none, seats k d K, fun _ => none, x₀))
      ((each _ fun _ => J.B.line.quartet).bind fun x : Values J => (drawAll R J d (coins₃ g J K last (padWith 0 x)) x₀).bind fun a =>
        afterDraws J k d (fun _ => τ) false 0 g x fun i => rooted J (a i)) := by
  have size : 0 < J.B.size := Nat.mul_pos some' (lines_signers _ (row.2 _)).2.2
  rw [Job.lead₂]
  dsimp only
  -- Approval and the session
  refine round_skip (upper_still (fun i y s => y = .inner .done ∧ Approved J k d K i s.1 ∧ s.1.2.1.pools J.id = none) fun i =>
    ⟨_, _, move_sign rfl, rfl, ⟨rfl, by simp, rfl, rfl⟩, rfl⟩) ?_ ?_
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, ⟨rfl, -⟩, -⟩ := hs i
    cases read_eq hy no
  rintro r ⟨os, st, z⟩ _ ⟨hs, (rfl : z = _)⟩ -
  rw [run_bind, lawWith_seq, run_act (a := ()) (s' := (os, st, update (fun _ => none) J.id (some (sessionOf J last ∅ none fun _ => none)), x₀)) (by
    simp only [upper, true_and, if_pos (show Makes bad J.S J.B.bare last from ⟨fits.1, fits.2.1, hl, good⟩)]
    exact PMF.pure_map ..), PMF.pure_bind, Option.elim_some,
    show ∀ (F : Values J → (J.S → Draw₃ J) → PMF (Option Sig)) (A : Values J → PMF (J.S → Draw₃ J)), ((each _ fun _ => J.B.line.quartet).bind fun x => (A x).bind (F x)) =
      ((each _ fun _ => J.B.line.quartet).bind fun x => (A x).map (x, ·)).bind fun a => F a.1 a.2 from fun F A => by
        simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]]
  -- List
  refine round_cpl (round_list₃ D fits some' hl (fun i hi => let ⟨_, _, h, _⟩ := hs ⟨i, hi⟩; h.2) (by simp) free) ?_ ?_
  · rintro r w a i ⟨hs, -⟩ no
    cases read_eq (hs i).1 no
  clear hs free os
  rintro r ⟨os, st, z, x₀⟩ ⟨x, a₃⟩ lines ⟨hs, ⟨tk, hc⟩, free⟩ said
  dsimp only at hs hc free ⊢
  obtain ⟨a, ha⟩ : ∃ a : J.S → Draw J, ∀ i, rooted J (a₃ i) = a i := ⟨_, fun _ => rfl⟩
  simp only [show ∀ i, (a₃ i).1 = (a i).1 from fun i => ha i ▸ rfl, ha] at hs ⊢
  replace said (i : J.S) : lineOf J g i (a i) = lines i := Option.some.inj (read_eq (hs i).1 (said i) :)
  have fair (i : J.S) := (hs i).2.2.2
  have sums := sum_coins₃ (g := g) (K := K) hl (padWith 0 x)
  generalize coins₃ g J K last (padWith 0 x) = coins at hs sums
  obtain ⟨p, hp⟩ : ∃ p : J.S → Round Γ, ∀ i, p i = first g J (coins i) (padsAt g J K i) i (a i) := ⟨_, fun _ => rfl⟩
  have κ (i : J.S) : (p i).κ = Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i) := by simp only [hp, first, numbered, dif_pos size, Option.map_some, Option.elim_some, fair]
  have own (i : J.S) : (p i).own = lines i := by rw [hp, ← said]; rfl
  have set (i : J.S) : (p i).set = J.S ∧ (p i).order = J.B ∧ (p i).step = 1 ∧ (p i).late = false ∧ (p i).coins = coins i ∧ (p i).secret = (a i).2.2.2 := by
    rw [hp]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [← hp] at hs
  have has (i : J.S) := (hs i).2.1
  obtain ⟨kp, hkp⟩ : ∃ kp : Party Γ.ρ → Kept, ∀ i, (st i).2 = kp i := ⟨_, fun _ => rfl⟩
  have held (i : J.S) : Holding D i ((p i).κ, (p i).ν) (leavesOf J (p i).coins (a i).1) (lines i) (kp i) x₀ := own i ▸ hkp i ▸ (hs i).2.2.1
  clear hs hp ha a₃
  -- Toss
  refine round_skip (upper_still (fun i y s => y = .secret (a i).2.2.2 ∧ Has J k d K i (a i).1 { p i with step := 2, lines } s) fun i => ⟨_, _, by
    rw [move_middle (id := J.id) (by rfl) (has i).2.2.2, next_toss (set i).2.2.1 (own i).symm (fun l hl => by rw [(set i).2.1, ← said ⟨l, (set i).1 ▸ hl⟩]; exact List.length_ofFn)
      (fun _ _ => low₃_accept ..) (fun _ => (low₃_run _ (by trivial) _).trans (PMF.pure_map ..)), PMF.pure_map]; rfl, congrArg _ (set i).2.2.2.2.2, (has i).next _⟩) ?_ ?_
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, ⟨rfl, -⟩, -⟩ := hs i
    cases read_eq hy no
  clear has os
  rintro r ⟨os, st', _⟩ secrets ⟨hs, ⟨⟩⟩ hsec
  choose _ e has kept using hs
  replace hsec (i : J.S) : (a i).2.2.2 = secrets i := Option.some.inj ((has i).1 ▸ read_eq (e i) (hsec i) :)
  rw [afterDraws]
  generalize ht : seedAt J k g a = t
  have seed (i : J.S) : seedOf₂ g (trOf g k) J.id { p i with step := 2, lines } secrets = t := by
    rw [← ht, seedOf₂, seedAt, (set i).1, (set i).2.1, onSet_dite fun i => (said i).symm, onSet_dite fun i => (hsec i).symm]
  obtain ⟨q, hq⟩ : ∃ q : J.S → Round Γ, ∀ i, q i = linked g i { p i with step := 2, lines } secrets t := ⟨_, fun _ => rfl⟩
  clear e
  -- Link
  refine round_skip (upper_any (fun (i : J.S) s z => Has J k d K i (a i).1 { p i with step := 2, lines } s.1 ∧ s.2 = kp i ∧ D.Free (.key, J.id, i, 0) z.2)
    (fun (i : J.S) y s z => y.1 = .links ((List.range J.B.quartets).map (q i).link) (q i).tie ∧ Has J k d K i (a i).1 (q i) s.1 ∧ s.2 = kp i ∧
      ∃ π, y.2 = some (.inr π) ∧ D.Good (.key π (J.id, i, (lines i).key) ⟨t, g.G (.tie t i), (q i).tie⟩) z.2)
    (fun z' => z'.1 = z ∧ ∀ i : J.S, Holding D i ((p i).κ, (p i).ν) (leavesOf J (p i).coins (a i).1) (lines i) (kp i) z'.2 ∧ ∀ b < J.B.blocks, D.Free (.block, J.id, i, b) z'.2)
    (fun i z z' => D.toMarks.Keeps (some (.key, J.id, i, 0)) z.2 z'.2) ?_
    (fun i j s z z' ne le => ⟨fun h => ⟨h.1, h.2.1, le.2.2 _ (fun e => ne (Subtype.ext (congrArg (·.2.2.1) (Option.some.inj e)).symm)) h.2.2⟩,
      fun y h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.imp fun _ h => ⟨h.1, le.2.1 _ h.2⟩⟩⟩)
    ⟨rfl, fun i => ⟨held i, (free i i.2).2⟩⟩ fun i => ⟨(has i).2, (kept i).trans (hkp i), (free i i.2).1⟩) ?_ ?_
  · rintro i ⟨s, _⟩ ⟨z, x⟩ ⟨rfl, hz⟩ ⟨has, rfl, new⟩ r hr
    obtain ⟨-, m, hm, onn, listed⟩ := (hz i).1
    have next := next_link₃ (L := low₃ (tell bad) g R os i) (i := i) (z := ((kp i, none), z, x)) (p := { p i with step := 2, lines }) (key := m.listed.2) (q := q i) (by rw [hq]) (by rw [listed, ← own]) rfl
      (fun l hl => by rw [← hsec ⟨l, (set i).1 ▸ hl⟩]; exact congrArg (·.commit) (said ⟨l, (set i).1 ▸ hl⟩)) (seed i) fun _ _ _ => (low₃_run _ (by trivial) _).trans (PMF.pure_map ..)
    rw [show (q i).order = J.B by rw [hq]; exact (set i).2.1, low₃_proveKey, hm, Option.elim_some] at next
    rw [move₃, move_middle (id := J.id) (by rfl) has.2.2.2, has.1.pub] at hr
    erw [next, PMF.map_comp, PMF.map_comp, PMF.map_comp] at hr
    obtain ⟨⟨o, x'⟩, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨⟨π, ⟨⟩, fine⟩, keeps⟩ := D.proveKey i _ _ m x _ onn new ⟨κ i ▸ short i i.2, by rw [hq]; rfl⟩ _ ho
    exact ⟨⟨rfl, has.next _, rfl, π, rfl, (congrArg (·.2) listed :) ▸ fine⟩, ⟨rfl, fun j => ⟨(hz j).1.keep D keeps, fun b hb => keeps.2.2 _ nofun ((hz j).2 b hb)⟩⟩, keeps⟩
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, rfl, -⟩ := hs i
    cases read_eq hy no
  clear has held kept free os hkp
  rintro r ⟨os, st, z, x₁⟩ y ⟨hs, (rfl : z = _), held⟩ hy
  choose _ e e' hs using hs
  dsimp only at e e' hs held
  replace hy (i : J.S) : ((((List.range J.B.quartets).map (q i).link).getD · 0), (q i).tie) = y i := Option.some.inj (e' i ▸ read_eq (e i) (hy i) :)
  by_cases calm : D.Bad x₁
  · exact Cpl.of_left fun r hr _ => .inl (lawWith_inv (Inv := fun s : Stand Γ (Sess Γ) X => D.Bad s.2.2.2) (upper_stays D J.S) _ calm r hr)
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
  clear e e' hy
  -- Check
  refine round_skip (upper_any (V := Sess Γ) (fun (i : J.S) s z => Has J k d K i (a i).1 (q i) s.1 ∧ s.2 = kp i ∧ (z.1 J.id).bind (·.vouched i) = none)
    (fun (i : J.S) y s z => y.1 = .inner .done ∧ Has J k d K i (a i).1 { q i with step := 4, links, ties } s.1 ∧ s.2 = kp i ∧ (z.1 J.id).bind (·.vouched i) = some v)
    (fun z' => z'.2 = x₁ ∧ ∃ vo, z'.1 J.id = some (sessionOf J last tk (some (padWith 0 x)) vo))
    (fun i z z' => ∀ j, j ≠ i.1 → (z'.1 J.id).bind (·.vouched j) = (z.1 J.id).bind (·.vouched j)) ?_
    (fun i j s z z' ne le => have := le j fun e => ne (Subtype.ext e.symm); ⟨fun h => ⟨h.1, h.2.1, this ▸ h.2.2⟩, fun _ h => ⟨h.1, h.2.1, h.2.2.1, this ▸ h.2.2.2⟩⟩)
    ⟨rfl, _, hc⟩ fun i => ⟨(hs i).1, (hs i).2.1, by dsimp only; rw [hc]; rfl⟩) ?_ ?_
  · rintro i ⟨s, _⟩ ⟨z', x₁⟩ ⟨rfl, vo, hv⟩ ⟨has, rfl, new⟩ r hr
    obtain ⟨S, B, three, li, se, sd, la, -⟩ := fields i
    dsimp only at hv new has
    replace new : vo i = none := by rwa [hv] at new
    rw [move₃, move_middle (id := J.id) (by rfl) has.2.2.2, next_check (z' := ((kp i, none), update z' J.id (some (sessionOf J last tk (some (padWith 0 x)) (update vo i (some v)))), x₁))
      three (hti i) (by simp [hlk, B]) (fun l hl => ?_) ?_, PMF.pure_map, PMF.pure_map] at hr
    · cases (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨⟨rfl, has.next _, rfl, by simp [sessionOf]⟩, ⟨rfl, _, update_self ..⟩, fun j ne => by simp [hv, sessionOf, ne]⟩
    · refine (low₃_run _ (by trivial) _).trans ((PMF.pure_map ..).trans ?_)
      simp only [hv, S, li, se, la, sessionOf, Option.map_some, new, Option.none_or, v]
    · have hl : l ∈ J.S := S ▸ (mem_filter.1 hl).1
      obtain ⟨π, hπ, fine⟩ := (hs ⟨l, hl⟩).2.2
      rw [low₃_verifyKey, li, sd, hti ⟨l, hl⟩]
      erw [show heard os (.inr (.check J.id links ties fun _ => false)) (J.id, l, (lines l).key).2.1 = some (.inr π) from hπ, Option.bind_some, Sum.getRight?_inr, Option.elim_some, (D.check _ _ fine).resolve_left calm, PMF.pure_map, decide_true]
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, rfl, -⟩ := hs i
    cases read_eq hy no
  clear hs hc os
  rintro r ⟨os, st, z', x₁⟩ _ ⟨hs, (rfl : x₁ = _), vo, hc⟩ -
  choose _ _ _ has kept vouched using hs
  dsimp only at hc has vouched kept
  replace vouched (l) (hl : l ∈ J.S) : vo l = some v := by have := vouched ⟨l, hl⟩; rwa [hc] at this
  -- Ready
  refine round_skip (upper_still (fun i y s => y = .inner .done ∧ Seated J k d K t i (a i).1 s.1 ∧ s.2 J.id = some { q i with step := 5, links, ties }) fun i => ?_) ?_ ?_
  · have e := move_ready (L := low₃ (tell bad) g R os) (i := i) (z := (((st i).2, none), z', x₁)) (o := some ((sessionOf J last tk (some (padWith 0 x)) vo).share (padWith 0 x) i))
      (has i).2.2.2 rfl (fields i).2.2.2.2.2.2.2 (has i).2.1 ((low₃_run _ (by trivial) _).trans ((PMF.pure_map ..).trans (by
        simp only [hc, sessionOf, Option.bind_eq_bind, Option.bind_some, vouched i i.2]
        rw [if_pos ⟨fun l hl _ => vouched l hl, hlk.trans (by simp only [sum_link, sums, v]; rfl)⟩])))
    rw [if_neg nofun] at e
    refine ⟨_, _, e, ?_⟩
    exact ⟨rfl, ⟨⟨(has i).1.pub, (has i).1.approved, (has i).1.key, (has i).1.pair⟩, (update_self ..).trans (by rw [(fields i).2.2.2.2.2.1]), (has i).2.2.1⟩, update_self ..⟩
  · rintro r w i ⟨hs, -⟩ no
    obtain ⟨y, hy, ⟨rfl, -⟩, -⟩ := hs i
    cases read_eq hy no
  clear has
  rintro r ⟨os, st', _⟩ _ ⟨hs, ⟨⟩⟩ -
  choose _ _ hs kept' using hs
  -- Blocks
  rw [lastLaw, if_pos ⟨short, .inr (zero_smul ..)⟩, show (fun n : Fin J.B.size => coinAt J x n + 0) =
    fun n : Fin J.B.size => ∑ j ∈ J.S, (coins j (n / 4)).1 (Fin.ofNat _ n) from funext fun n => by rw [← Finset.sum_apply, ← Prod.fst_sum, sums, add_zero]; rfl]
  exact cpl_eq (lawWith_via ..) (blocks_ready D row hdl fits tame short fair κ (fun i => ⟨(set i).2.1, (set i).2.2.2.1, (set i).2.2.2.2.1⟩) hq (hlam ▸ hlk) hti (fun i => (hs i).2)
    fun i => ((kept' i).trans (kept i)).symm ▸ held i)

end Glaze.Game.Joined.Run
