import Gyre.Records.Proof.FollowTestReads
/-! # The step of the test -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t : Reshare.State p}

/-- The process has changed in its keys, objections or mark, and has no transcript. -/
theorem tied_idle (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (m : Moved g s u) {n x A W M o k v} {b : Bool} (hx : s.state.procs[n]? = some x)
    (mir : Mirrors g ω s t n x A W) (hM : x.members = some M) (h1 : x.halted = false) (h2 : x.script = none) {t₁ : Reshare.State p}
    (e : t₁ = { t with procs := t.procs.set n ⟨x.party, A, some M.1, [], b, ownIdeal x⟩ })
    (good : Good (reader g z (widthOf Γ H E) ω gf) enc { s.state with procs := s.state.procs.set n { x with objected := o, keys := k, halted := b } }
      (u.on { s.state with procs := s.state.procs.set n { x with objected := o, keys := k, halted := b } })) :
    TiedAt g z (widthOf Γ H E) ω gf enc (u.on { s.state with procs := s.state.procs.set n { x with objected := o, keys := k, halted := b } })
      (u.on { s'.state with procs := s'.state.procs.set n { x with objected := o, keys := k, halted := b, points := v, mine := x.fill } }) t₁ := by
  subst e
  refine T.put m hx rfl good ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl⟩ (bare_put T.bare n rfl) rfl rfl (fun w => ⟨A, [], ?_⟩)
    (fun _ h => h) (fun _ _ h => .inl h) T.diskW T.firstW
  have r := mir.wider (t₁ := t) w rfl (congrFun m.items n) (congrFun m.known n) (fun h => m.opened ▸ h) fun _ h => h
  exact { r with
    proc := by rw [getElem?_set' mir.proc]; simp only [ownIdeal, hM, Option.map_some]
    fresh := fun _ => rfl
    script := fun V hV => by rw [show x.script = some V from hV] at h2; cases h2
    voted := fun c => by simpa [h1] using r.voted c
    opened := fun c M' h' => by simpa [h1] using (r.opened c M' h').1 }
/-- The points of honest dealers pass on both sides, and those of corrupt dealers are equal. -/
theorem points_agree (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (m : Moved g s u) {x : Proc p π} {sid : Batch p π} {D h ks a b n₀}
    (me : s.state.dealer sid x.party = some (n₀, x)) (mine : h x.party = x.own)
    (inn : ∀ i ∈ D, ∃ k ∈ h i, (k.wires x.party).isSome ∨ i = x.party)
    (true : ∀ i ∉ p.C, ∀ k, h i = some k → ∃ y ∈ s.state.dealer sid i, y.2.own = some k ∧ ∀ w ∈ k.wires x.party, ks i = some (y.2.out x.party))
    (L : Reads g u x.party x.mine sid h ks (fun y r => sid.1.com.at (trim sid.rows (dealt ω sid.1.com y.1) r) x.party) a)
    (R : Reads g u x.party x.fill sid h ks (fun y => (u.known y.1 x.party).getD (y.2.2.elim 0 (filler sid.1.com ·.sigma x.party))) b) :
    (Passes x D h ks a ↔ Passes x D h ks b) ∧ ∀ i ∈ D, i ∉ p.C → ∃ n ∈ sid.2 i, a i = fun r => sid.1.com.at (trim sid.rows (dealt ω sid.1.com n) r) x.party := by
  have ej : x.job = sid.1 := (State.dealer_iff.1 me).2.2.2.1
  unfold Passes; rw [ej]
  have honest (i) (hi : i ∈ D) (c : i ∉ p.C) : ∃ n ∈ sid.2 i, (a i = fun r => sid.1.com.at (trim sid.rows (dealt ω sid.1.com n) r) x.party) ∧ ∀ k ∈ h i,
      ∑ e, sid.1.com.point x.party ^ e.val • k.sigma e = total k.gamma (a i) ∧ ∑ e, sid.1.com.point x.party ^ e.val • k.sigma e = total k.gamma (b i) := by
    obtain ⟨k, hk, hw⟩ := inn i hi
    by_cases ij : i = x.party
    · subst ij
      obtain ⟨d1, d2, -, d4, d5⟩ := State.dealer_iff.1 me
      obtain ⟨M, hM, eM⟩ := Option.map_eq_some_iff.1 d5
      obtain rfl : sid = (x.job, M.1) := Prod.ext d4.symm eM.symm
      obtain ⟨A, W, mir⟩ := T.procs n₀ x d2
      have own : x.own = some k := mine ▸ hk
      obtain ⟨-, f2, -, -, -, f5, -⟩ := mir.dealt M hM k own
      obtain ⟨-, o, ho, wr⟩ := (T.good.procs n₀ x d2).dealt M hM
      obtain rfl : k = o := Option.some.inj (own.symm.trans ho)
      have nw : (h x.party).bind (·.wires x.party) = none := by
        rw [Option.mem_def.1 hk, Option.bind_some]; simpa using mt (wr x.party).1.2 fun c => c.2 rfl
      have ea := ((L _).2 nw rfl).trans f5
      refine ⟨n₀, d1, ea, fun k' hk' => ?_⟩
      obtain rfl : k = k' := Option.some.inj ((Option.mem_def.1 hk).symm.trans hk')
      exact ⟨by rw [ea, f2]; exact total_at .., by rw [(R _).2 nw rfl, Proc.fill, own, Option.elim, total_filler]⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hw.resolve_right ij)
    obtain ⟨⟨n, y⟩, hy, own, key⟩ := true i c k hk
    obtain ⟨d1, d2, d3, d4, d5⟩ := State.dealer_iff.1 hy
    obtain ⟨M, hM, eM⟩ := Option.map_eq_some_iff.1 d5
    obtain rfl : sid = (y.job, M.1) := Prod.ext d4.symm eM.symm
    obtain ⟨A, W, mir⟩ := T.procs n y d2
    obtain ⟨-, f2, f3, f4, -, -, f6⟩ := mir.dealt M hM k own
    have dl : u.dealer (y.job, M.1) i = some (n, y.out, y.own) := m.dealer ▸ shadow_dealer.2 ⟨_, hy, rfl⟩
    have wire : w ∈ (h i).bind (·.wires x.party) := by rw [Option.mem_def.1 hk]; exact hw
    have ea := ((L i).1 _ (key w hw) w wire).1 _ dl rfl
    have eb := ((R i).1 _ (key w hw) w wire).1 _ dl rfl
    rw [(f3 _ w hw).1, m.items] at ea eb
    rw [trim_fill _ _ _ (trim_at ..) (f6 _)] at ea
    have pass : ∑ e, y.job.com.point x.party ^ e.val • k.sigma e = total k.gamma (a i) := by rw [ea, f2]; exact total_at ..
    refine ⟨n, d1, ea, fun k' hk' => ?_⟩
    obtain rfl : k = k' := Option.some.inj ((Option.mem_def.1 hk).symm.trans hk')
    refine ⟨pass, ?_⟩
    rw [m.known] at eb; dsimp only at eb
    cases kn : s.known n x.party with
    | some v => rw [kn, Option.getD_some, f4 _ v kn, trim_fill _ _ _ (trim_at ..) (f6 _), ← ea] at eb; rw [eb]; exact pass
    | none => rw [kn, Option.getD_none, show y.own = some k from own, Option.elim, trim_fill _ _ _ (trim_filler ..) (f6 _)] at eb; rw [eb, total_filler]
  refine ⟨forall₂_congr fun i hi => and_congr_right fun hk => ?_, fun i hi c => (honest i hi c).imp fun _ r => ⟨r.1, r.2.1⟩⟩
  by_cases c : i ∈ p.C
  · obtain ⟨k, e, hw⟩ := inn i hi
    have ij : i ≠ x.party := fun e => (T.good.procs n₀ x (State.dealer_iff.1 me).2.1).honest (e ▸ c)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hw.resolve_right ij)
    obtain ⟨k', hk⟩ := Option.isSome_iff_exists.1 (hk.resolve_right ij)
    have none : u.dealer sid i = none := by
      cases d : u.dealer sid i with
      | none => rfl
      | some y => exact absurd c ((T.shows.moved m) sid i y d).1
    have wire : w ∈ (h i).bind (·.wires x.party) := by rw [Option.mem_def.1 e]; exact hw
    rw [((L i).1 k' hk w wire).2 none, ((R i).1 k' hk w wire).2 none]
  · obtain ⟨n, -, -, r⟩ := honest i hi c
    exact ⟨fun _ k e => (r k e).2, fun _ k e => (r k e).1⟩
/-- The process accepts the dealings on all three sides. -/
theorem tied_pass (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (m : Moved g s u) (nb : ¬ u.Bad) {n x A W M D h ks a b V}
    (hx : s.state.procs[n]? = some x) (mir : Mirrors g ω s t n x A W) (hM : x.members = some M) (h1 : x.halted = false)
    (h2 : x.script = none) (hV : trView s (x.job, M.1) ⟨D, h, []⟩ = some V) (ck : Checked g x (x.job, M.1) (A, M.1) D h s ks u)
    (true : ∀ i ∉ p.C, ∀ k, h i = some k → ∃ y ∈ s.state.dealer (x.job, M.1) i, y.2.own = some k)
    (L : Reads g u x.party x.mine (x.job, M.1) h ks (fun y r => x.job.com.at (trim (Batch.rows (x.job, M.1)) (dealt ω x.job.com y.1) r) x.party) a)
    (hon : ∀ i ∈ D, i ∉ p.C → ∃ n ∈ M.1 i, a i = fun r => x.job.com.at (trim (Batch.rows (x.job, M.1)) (dealt ω x.job.com n) r) x.party)
    (pass : Passes x D h ks a)
    (good : Good (reader g z (widthOf Γ H E) ω gf) enc { s.state with procs := s.state.procs.set n { x with keys := ks, points := a, script := some ⟨D, h, []⟩ } }
      (u.on { s.state with procs := s.state.procs.set n { x with keys := ks, points := a, script := some ⟨D, h, []⟩ } })) :
    ∃ h', V = [.dealt D h'] ∧ TiedAt g z (widthOf Γ H E) ω gf enc
      (u.on { s.state with procs := s.state.procs.set n { x with keys := ks, points := a, script := some ⟨D, h, []⟩ } })
      (u.on { s'.state with procs := s'.state.procs.set n { x with keys := ks, points := b, mine := x.fill, script := some ⟨D, h, []⟩ } })
      (idealOn g ω Γ H E (.test n D h') t).2 := by
  have hV' := hV
  unfold trView at hV'; split at hV' <;> cases hV'
  rename_i all
  refine ⟨_, rfl, ?_⟩
  set h' := fun i => (h i).bind (trHead s (x.job, M.1) i) with eh
  have hj := (T.good.procs n x hx).honest
  have ec : A.com = x.job.com := trTask_com mir.task
  have one (i) (hi : i ∈ D) : ∃ k ∈ h i, ∃ k' ∈ h' i, k'.sigma = k.sigma ∧ k'.gamma = k.gamma ∧ a i = pointsOf ω (A, M.1) h' i x.party ∧
      (if i ∈ p.C then k'.points.isSome ∧ k'.gamma = (if i ∈ p.C ∩ A.com.members then gHash g ((A, M.1), .inl (i, (h' i).bind (·.points))) else 0) ∧
          A.com.cut k'.sigma = k'.sigma
        else ∃ m ∈ M.1 i, ∃ y ∈ t.procs[m]?, y.members = some M.1 ∧ y.own = some k') ∧
      (i ∈ p.C → ∃ e ∈ s.find (x.job, M.1) i k.wires, e.keys x.party = ks i) := by
    obtain ⟨li, k, hk, hw, cut, hγ⟩ := ck.inn i hi
    obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 (all i k hk)
    have e' : h' i = some k' := by rw [eh]; dsimp only; rw [Option.mem_def.1 hk]; exact hk'
    refine ⟨k, hk, k', e', ?_⟩
    unfold trHead at hk'
    split at hk' <;> rename_i c
    · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hk'
      obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 ((pass i hi).1.resolve_right fun e => hj (e ▸ c))
      obtain ⟨w, hw, lg⟩ := ck.hashed i c κ hκ
      have mem := List.mem_of_find?_eq_some (m.wider.find he)
      have key := List.find?_some he
      simp only [decide_eq_true_eq] at key
      obtain ⟨q, hq⟩ := List.getElem?_of_mem mem
      obtain ⟨-, o1, o2⟩ := m.listed q e hq
      have ew : e.wires x.party = some w := by rw [key.2.2]; simpa [Option.mem_def.1 hk] using hw
      have ek : e.keys x.party = some κ := by
        cases c' : e.keys x.party with
        | none => exact (nb (.inr (.inr ⟨e, mem, _, hj, w, ew, c', κ, key.1 ▸ key.2.1 ▸ lg⟩))).elim
        | some κ' =>
          obtain ⟨-, w', hw', lg'⟩ := o2 _ _ c'
          obtain rfl : w = w' := Option.some.inj (ew.symm.trans hw')
          by_contra ne
          exact nb (.inr (.inl ⟨_, lg', _, lg, by rw [key.1, key.2.1], fun e => ne (congrArg some e)⟩))
      have none : u.dealer (x.job, M.1) i = none := by
        cases d : u.dealer (x.job, M.1) i with
        | none => rfl
        | some y => exact absurd c ((T.shows.moved m) _ i y d).1
      refine ⟨rfl, rfl, ?_, by
        rw [if_pos c, if_pos (mem_inter.2 ⟨c, ec ▸ (((T.good.procs n x hx).listed M hM).1 i li)⟩), e', ec]; exact ⟨rfl, hγ e c he, cut⟩, fun _ => ⟨e, he, ek.trans hκ.symm⟩⟩
      rw [((L i).1 κ hκ w hw).2 none, pointsOf, e']
      simp only [Option.bind_some, o1, ek, ew]; rw [← key.1, ← key.2.1]; rfl
    · split at hk' <;> cases hk'
      obtain ⟨⟨q, y⟩, hy, own⟩ := true i c k hk
      obtain ⟨d1, d2, -, d4, d5⟩ := State.dealer_iff.1 hy
      obtain ⟨A', W', mir'⟩ := T.procs q y d2
      obtain ⟨M', hM', eM⟩ := Option.map_eq_some_iff.1 d5
      obtain ⟨q', e1, e2⟩ := hon i hi c
      refine ⟨rfl, rfl, by rw [e2, pointsOf, e', rows_eq mir.task]; dsimp only; rw [ec, Option.mem_def.1 e1]; rfl, ?_, fun c' => absurd c' c⟩
      rw [if_neg c]
      refine ⟨q, d1, _, mir'.proc, d5, ?_⟩
      simp only [ownIdeal, hM', show y.own = some k from own, Option.bind_some, Option.map_some, d4, eM]
  have pr : t.procs[n]? = some ⟨x.party, A, some M.1, [], false, ownIdeal x⟩ := by rw [mir.proc, hM, mir.fresh h2, h1]; rfl
  rw [ideal_test pr, if_pos ⟨ck.mem, ec ▸ ck.size, fun i => by
    split <;> rename_i c
    · obtain ⟨k, hk, k', hk', e1, e2, e3, e4, -⟩ := one i c
      exact ⟨(ck.inn i c).1, k', hk', e4, by rw [e1, e2, ← e3, ec]; exact (pass i c).2 k hk⟩
    · rw [eh]; dsimp only; rw [ck.out i c]; rfl⟩]
  refine T.put m hx rfl good ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h, rfl, rfl, rfl⟩ (bare_put T.bare n rfl) rfl rfl (fun w => ⟨A, [.dealt D h'], ?_⟩)
    (fun _ h => h) (fun _ _ h => .inl h) T.diskW T.firstW
  have r := mir.wider (t₁ := t) w rfl (congrFun m.items n) (congrFun m.known n) (fun h => m.opened ▸ h) fun _ h => h
  exact { r with
    proc := by rw [getElem?_set' mir.proc]; simp only [ownIdeal, hM, h1, Option.map_some]
    fresh := fun c => by cases c
    script := fun V' hV' M' hM' => by
      cases hV'; obtain rfl : M = M' := Option.some.inj (hM.symm.trans hM')
      exact ⟨w.view hV, ck.mem, h', rfl, fun i hi => let ⟨k, hk, _, _, _, _, e3, _, e5⟩ := one i hi
        ⟨e3, k, hk, fun c => let ⟨e, he, r⟩ := e5 c; ⟨e, w.find he, r⟩⟩⟩ }
theorem run_pure {α : Type} {wd} (a : α) : run z wd (pure a) = pure a := rfl
theorem trueRun_pure {α : Type} {wd} (a : α) : trueRun z wd ω gf (pure a) = pure a := rfl
theorem step_test_eq (n n') (x : Proc p π) (sid e D h σ a) (st : State p π) : step enc Γ H E n x sid e (.test n' D h σ a) st =
    if x.halted ∨ x.script.isSome then pure ({}, st) else
      (fun y => (y.1, { st with procs := st.procs.set n y.2 })) <$> test enc x sid D h σ a := by simp only [step]
theorem couples_test (hp : p.rows ≤ 2 ^ 24) (inj : Injective enc) (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (n D h σ a) :
    Couples g z keys ω gf enc Γ H E s s' t (.test n D h σ a) := by
  have sv (u : Shadow p π) : sieved u (.test n D h σ a) = .test n D h σ a := sieved_eq (by simp) (by simp) (by simp)
  have eL : lft g (driveSim z ω gf enc Γ H E (.test n D h σ a)) s = (lft g (ahead (.test n D h σ a)) s).bind fun r =>
      (lft g (trueRun z (widthOf Γ H E) ω gf (drive enc Γ H E (.test n D h σ a) s.state)) r.2).map fun y => (y.1.1, y.2.on y.1.2) := by
    unfold driveSim
    rw [lft_get, sv, lft_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [lft_bind, PMF.map]
    refine congrArg _ (funext fun y => ?_)
    simp only [Bool.false_eq_true, false_and, if_false]; rfl
  unfold Couples
  rw [host_other (by simp [Move.kind]), eL]
  simp only [mimic, ahead, rgt_get, lft_get]
  cases hx : s.state.procs[n]? with
  | none =>
    simp only [T.none' hx, lft_pure, PMF.pure_bind]
    rw [drive_none (mv := .test n D h σ a) trivial hx]
    exact (PMF.pure_map _ _).symm ▸ Coupled.pure (.inr ⟨rfl, T⟩)
  | some x =>
  obtain ⟨v, hx'⟩ := T.proc' hx
  have dL := drive_some (enc := enc) (Γ := Γ) (H := H) (E := E) (mv := .test n D h σ a) trivial hx
  have dR := drive_some (enc := enc) (Γ := Γ) (H := H) (E := E) (mv := .test n D h σ a) trivial hx'
  simp only [hx']
  cases hM : x.members with
  | none =>
    simp only [lft_pure, PMF.pure_bind, dL, hM]
    exact (PMF.pure_map _ _).symm ▸ Coupled.pure (.inr ⟨rfl, T⟩)
  | some M =>
  simp only [hM, Option.elim, step_test_eq, Move.proc] at dL dR ⊢
  rw [lft_map, PMF.bind_map, rgt_bind]
  have c := couple_blind (g := g) (ω := ω) (Γ := Γ) (H := H) (E := E) (t := t)
    (Blind.view (x.job, M.1) ⟨D, h, []⟩ s _ T.same).1 (Tri.view T.listed _ _)
  rw [← T.twin] at c
  refine coupled_bind c ?_
  rintro ⟨V, u⟩ _ ⟨rfl, ⟨m, -, eV, -⟩, sup⟩
  have T₁ : TiedAt g z (widthOf Γ H E) ω gf enc u (u.on s'.state) t := T.grown m
  have es : u.state = s.state := m.state
  have hu : u.state.procs[n]? = some x := es ▸ hx
  obtain ⟨A, W, mir⟩ := T₁.procs n x hu
  simp only [comp, shadowed, bind_assoc, rgt_get, T₁.sieved, sv, pure_bind]
  rw [show (u.on s'.state).state = s'.state from rfl, dR, dL]
  split <;> rename_i settled
  · simp only [run_pure, trueRun_pure, pure_bind, rgt_modify, rgt_get, lft_pure, PMF.pure_map, hx', rgt_pure]
    exact Coupled.pure (.inr ⟨rfl, by rw [on_self m.moved]; exact T₁⟩)
  have h1 : x.halted = false := by simpa using fun c => settled (.inl c)
  have h2 : x.script = none := by simpa using fun c => settled (.inr c)
  have eT : lft g (trueRun z (widthOf Γ H E) ω gf (drive enc Γ H E (.test n D h σ a) s.state)) u =
      (lft g (run z (widthOf Γ H E) (checks enc x (x.job, M.1) D h σ a)) u).bind fun r => (lft g (trueRun z (widthOf Γ H E) ω gf (later x (x.job, M.1) D h r.1)) r.2).map
        fun y => ((y.1.1, { s.state with procs := s.state.procs.set n y.1.2 }), y.2) := by
    rw [dL, if_neg settled, show trueRun z (widthOf Γ H E) ω gf (_ <$> _) = _ <$> trueRun z (widthOf Γ H E) ω gf _ from funext fun _ => serve_map .., lft_map, test_eq,
      trueRun_bind, lft_bind, PMF.map_bind, (calm_early ..).run]
  rw [dL, if_neg settled] at eT
  rw [eT, PMF.map_bind, run_map, test_eq, run_bind, bind_map_left, bind_assoc, rgt_bind]
  refine coupled_bind (couple_blind (run_on (checks enc x (x.job, M.1) D h σ a) u _ T₁.same) ((tri_run _ T₁.listed T₁.shows).both'
    (tri_early T₁.listed T₁.shows (A := (A, M.1)) (by simp [trSid, mir.task])))) ?_
  rintro ⟨o, u₁⟩ _ ⟨rfl, ⟨m₁, ck⟩, sup₁⟩
  have good (y) (hy : (y, u₁) ∈ (lft g (trueRun z (widthOf Γ H E) ω gf (later x (x.job, M.1) D h o)) u₁).support) : Good (reader g z (widthOf Γ H E) ω gf) enc
      { u.state with procs := u.state.procs.set n y.2 } (u₁.on { u.state with procs := u.state.procs.set n y.2 }) := by
    have run : (reader g z (widthOf Γ H E) ω gf).Runs (drive enc Γ H E (.test n D h σ a) u.state) u
        (y.1, { u.state with procs := u.state.procs.set n y.2 }) u₁ := by
      unfold Reader.Runs
      rw [← lft_trueRun, es, dL, if_neg settled, eT]
      exact (PMF.mem_support_bind_iff ..).2 ⟨_, sup₁, (PMF.mem_support_map_iff ..).2 ⟨_, hy, rfl⟩⟩
    exact good_on (drive_good inj T₁.good (by simp [Move.kind]) run).1 m₁.state
      (frame_dealer (run.leaves (drive_frame enc Γ H E _ (by simp) _)))
  have pr : t.procs[n]? = some ⟨x.party, A, some M.1, [], false, ownIdeal x⟩ := by rw [mir.proc, hM, mir.fresh h2, h1]; rfl
  have stay : t = { t with procs := t.procs.set n ⟨x.party, A, some M.1, [], x.halted, ownIdeal x⟩ } := by rw [h1, set_same pr]
  have halt : (idealOn g ω Γ H E (.test n ∅ fun _ => none) t).2 =
      { t with procs := t.procs.set n ⟨x.party, A, some M.1, [], true, ownIdeal x⟩ } := by rw [ideal_test pr, if_neg (by simp)]
  have lt := getElem?_set' hx'
  rw [← es]
  obtain ⟨j, job, sl, sp, mem, out, cn, own, mn, ob, kk, pts, sc, hl, sd⟩ := x
  dsimp only at hM h1 h2
  subst hM h1 h2
  cases o with
  | refused =>
    simp only [later, run_pure, trueRun_pure, pure_bind, rgt_modify, rgt_get, lft_pure, PMF.pure_map, lt, Bool.false_eq_true, if_false,
      rgt_pure]
    exact Coupled.pure (.inr ⟨rfl, tied_idle T₁ m₁ hu mir rfl rfl rfl stay (good _ ((PMF.mem_support_pure_iff ..).2 rfl))⟩)
  | halt =>
    simp only [later, run_pure, trueRun_pure, pure_bind, rgt_modify, rgt_get, lft_pure, PMF.pure_map, lt, if_true, rgt_map, rgt_ideal]
    exact Coupled.pure (.inr ⟨rfl, tied_idle T₁ m₁ hu mir rfl rfl rfl halt (good _ ((PMF.mem_support_pure_iff ..).2 rfl))⟩)
  | object =>
    simp only [later, run_pure, trueRun_pure, pure_bind, rgt_modify, rgt_get, lft_pure, PMF.pure_map, lt, Bool.false_eq_true, if_false,
      rgt_pure]
    exact Coupled.pure (.inr ⟨rfl, tied_idle T₁ m₁ hu mir rfl rfl rfl stay (good _ ((PMF.mem_support_pure_iff ..).2 rfl))⟩)
  | keys ks =>
    have ck := ck ks rfl
    rw [← (calm_early ..).run (ω := ω) (gf := gf), lft_trueRun] at sup₁
    have tr := early_true T₁.good hu rfl sup₁
    obtain ⟨VV, rfl⟩ := Option.isSome_iff_exists.1 (fixed_support (view_some (Dc := fun _ => True) T.listed fun i c k hk =>
      let ⟨y, a, b, _⟩ := tr i c k hk; ⟨_, shadow_dealer.2 ⟨y, es ▸ a, rfl⟩, b⟩) _ sup)
    simp only [later, run_map, bind_map_left] at good ⊢
    rw [show trueRun z (widthOf Γ H E) ω gf (_ <$> _) = _ <$> trueRun z (widthOf Γ H E) ω gf _ from funext fun _ => serve_map .., lft_map] at good ⊢
    rw [PMF.map_comp, PMF.map_comp, ← PMF.bind_pure_comp, rgt_bind, rgt_quiet (streams_right hp _), PMF.bind_map]
    refine coupled_bind (coupled_any (Rel := fun r r' => r ∈ (lft g _ u₁).support ∧ r' ∈ (lft g _ _).support) fun _ a _ b => ⟨a, b⟩) ?_
    rintro ⟨pa, ua⟩ ⟨pb, ub⟩ ⟨sa, sb⟩
    obtain ⟨ea, ra⟩ := fixed_support (streams_left (Dc := fun _ => True) hp u₁) _ sa
    obtain rfl : u₁ = ua := ea.symm
    obtain ⟨eb, rb⟩ := fixed_support (streams_right (Dc := fun _ => True) hp _) _ sb
    dsimp only at eb; subst eb
    have dl : (u₁.on s'.state).dealer = u₁.dealer := Blind.dealer_on (m₁.state ▸ T₁.same)
    obtain ⟨iff, hon⟩ := points_agree T₁ m₁ (State.dealer_iff.2 ⟨((T₁.good.procs n _ hu).dealt M rfl).1, hu, rfl, rfl, rfl⟩) ck.own (fun i hi => let ⟨_, k, a, b, _⟩ := ck.inn i hi; ⟨k, a, b⟩) tr ra
      (by simp only [Reads, dl] at rb; exact rb)
    have good := good _ ((PMF.mem_support_map_iff ..).2 ⟨_, sa, rfl⟩)
    by_cases nb : u₁.Bad
    · exact coupled_left _ fun y hy => by cases (PMF.mem_support_pure_iff ..).1 hy; exact nb
    simp only [comp, rgt_modify, rgt_get, lt, verdict] at good ⊢
    by_cases pass : Passes ⟨j, job, sl, sp, some M, out, cn, own, mn, ob, kk, pts, none, false, sd⟩ D h ks pa
    · rw [if_pos pass] at good ⊢
      rw [if_pos (iff.1 pass)]
      obtain ⟨h', rfl, T₂⟩ := tied_pass (b := pb) (Γ := Γ) (H := H) (E := E) T₁ m₁ nb hu mir rfl rfl rfl eV.symm ck
        (fun i c k hk => let ⟨y, a, b, _⟩ := tr i c k hk; ⟨y, a, b⟩) ra hon pass good
      simp only [Bool.false_eq_true, if_false, rgt_map, rgt_ideal, PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, T₂⟩)
    · rw [if_neg pass] at good ⊢
      rw [if_neg (mt iff.2 pass)]
      simp only [if_true, rgt_map, rgt_ideal, PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, tied_idle T₁ m₁ hu mir rfl rfl rfl halt good⟩)
theorem step_test (hp : p.rows ≤ 2 ^ 24) (inj : Injective enc) : Step g z keys ω gf enc Γ H E (· matches .inl (.test ..)) := by
  rintro (x | mv) s s' t hP T -
  · cases hP
  cases mv
  case test => exact couples_test hp inj T _ _ _ _ _
  all_goals cases hP
end Gyre.Records
