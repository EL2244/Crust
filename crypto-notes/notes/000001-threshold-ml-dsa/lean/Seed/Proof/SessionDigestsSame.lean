import Seed.Proof.SessionDigestsSwap
/-! # The simulator reads the digest's table at hashed inputs alone -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y]
  {c : Code w Dg} {h h' : In w Dg → Dg} {L : Finset (In w Dg)} {J : Finset Dg} {z : w.Draws Y} {σ : w.State}
  {st : Dict w Dg} {π : Pr} {s : S} {rule : w.Rule} {real : Bool} {N B : ℕ} {ε η : ℝ} {x : Call w Dg}

section
variable (ag : ∀ t ∈ L, h' t = h t) (b0 : .part none ∈ L ∧ .slice none ∈ L)
include ag
theorem pick_same {β : Type} (f : β → In w Dg) : pick h' L f = pick h L f :=
  funext fun _ => pick_congr fun b => and_congr_right fun a => by rw [ag _ a]
theorem upRun_same' : upRun h' L = upRun h L := pick_same ag _
theorem upHdr_same : upHdr c h' L = upHdr c h L := by unfold upHdr; rw [pick_same ag]
theorem dgT_same {t : w.τ.Root} (a : .run t.run ∈ L) : dgT h' t = dgT h t := by rw [dgT, dgT, ag _ a]
include b0
theorem upB_same : upB c h' L s = upB c h L s := by
  have e : upId c h' L s = upId c h L s := by
    unfold upId
    rw [pick_same ag, upRun_same' ag, upHdr_same ag, ag _ b0.1]
  have e' : upSl c h' L = upSl c h L := by unfold upSl; rw [pick_same ag]
  funext b
  cases b <;> simp only [upB, e, e', upHdr_same ag]
theorem upX_same : upX c h' L s = upX c h L s := by
  have e : Reads h' s = Reads h s := by
    funext b
    cases b with
    | spread y => cases y <;> simp only [Reads, ag _ b0.2]
    | _ => simp only [Reads, ag _ b0.1]
  unfold upX
  rw [e, upB_same ag b0]
theorem dgHdr_same {hd} (hs : Shaped c h L J s hd) : dgHdr c h' s hd = dgHdr c h s hd := by
  funext j
  unfold dgHdr
  split_ifs with hj
  · rcases hs.1 j hj with ⟨-, a⟩ | ⟨δ, -, a, -⟩
    · rw [ag _ a]
    · rw [a]; rfl
  · exact ag _ b0.1
theorem inId_same {r : w.τ.Run} {i d} (hr : .run r ∈ L) (hs : Shaped c h L J r.1 d.1) :
    inId c h' r i d = inId c h r i d := by rw [inId, inId, dgD, dgD, dgHdr_same ag b0 hs, ag _ hr]
theorem inCounted_same {u : w.τ.Counted} (hr : .run u.1 ∈ L) (hd : ∀ i, ∀ y ∈ u.2 i, y.2.2.1 0 = none ∧
    .run y.1 ∈ L ∧ Shaped c h L J y.1.1 y.2.2.1 ∧ inId c h y.1 y.2.1 y.2.2 ∈ L) : inCounted c h' u = inCounted c h u
          := by
  unfold inCounted
  rw [ag _ hr]
  refine congrArg _ (funext fun i => if_congr Iff.rfl (Option.map_congr fun y hy => ?_) rfl)
  obtain ⟨h1, h2, h3, h4⟩ := hd i y hy
  rw [dgId_neat h1, dgId_neat h1, inId_same ag b0 h2 h3, ag _ h4]
variable (lt : Lite c h z L J σ)
include lt
theorem dgId_same {i d o} (a : (σ.mem π).held i = some (d, o)) : dgId c h' (σ.run π, i, d) = dgId c h (σ.run π, i, d)
      := by
  rw [dgId_neat ((lt.neat π).held i d o a).2, dgId_neat ((lt.neat π).held i d o a).2, inId_same (r := σ.run π) ag b0
    ((lt.mem π).run (by have := lt.rank3 a; omega)).1 ((lt.mem π).held i d o a).1]
  exact ag _ ((lt.mem π).held i d o a).2
theorem counted_same (a : 2 ≤ (σ.mem π).rank) : inCounted c h' (countedCtx w.plan (w.env z π) (σ.mem π)) =
    inCounted c h (countedCtx w.plan (w.env z π) (σ.mem π)) :=
  inCounted_same ag b0 ((lt.mem π).run a).1 fun i y hy => by
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨o, ho⟩ := ((lt.inv.good π).counted i d hd).1
    exact ⟨((lt.neat π).held i d o ho).2, ((lt.mem π).run a).1, (lt.mem π).held i d o ho⟩
theorem dgCtx_same {u} (a : CtxOf z σ π u) : dgCtx c h' u = dgCtx c h u := by
  rcases a with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rfl
  · exact congrArg _ (ag _ ((lt.mem π).run a).1)
  · simp only [dgCtx, counted_same ag b0 lt (by omega : 2 ≤ (σ.mem π).rank), ag _ ((lt.mem π).counted a)]
  · have e := counted_same ag b0 lt (by omega : 2 ≤ (σ.mem π).rank)
    have e1 : h' (inCounted c h' (echoCtx w.plan (w.env z π) (σ.mem π)).1) =
      h (inCounted c h (echoCtx w.plan (w.env z π) (σ.mem π)).1) := (congrArg h' e).trans (ag _ ((lt.mem π).counted
            (by omega)))
    have e2 : inEchoed c h' (echoCtx w.plan (w.env z π) (σ.mem π)) = inEchoed c h (echoCtx w.plan (w.env z π) (σ.mem
          π)) := by
      unfold inEchoed inFile
      rw [e1]
      refine congrArg _ (funext fun j => if_congr Iff.rfl (Option.map_congr fun y hy => ?_) rfl)
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact ag _ (((lt.mem π).echoed a).2 j v hv)
    simp only [dgCtx, dgEchoed, e1, e2, ag _ ((lt.mem π).echoed a).1]
theorem dgB_same {u b} (a : (π, u, b) ∈ σ.log) : dgB c h' (w.attempt π) b = dgB c h (w.attempt π) b := by
  have := lt.inv.log π u b a
  cases b with
  | deal d =>
    obtain ⟨h1, -, rfl⟩ := this
    exact congrArg (fun t => Body.deal (t, _)) (dgHdr_same ag b0 (shaped_plain (J := J)
      (fun j hj => if_neg fun a => hj (mem_filter.1 (mem_of_mem_erase a)).1) ((lt.mem π).run h1).2))
  | state y =>
    refine congrArg Body.state (funext fun i => if_congr Iff.rfl (Option.map_congr fun t ht => ?_) rfl)
    obtain ⟨d, o, h1, h2, -⟩ := this.2.2 i t.1 t.2 ht
    rw [h2, dgId_same ag b0 lt h1]
  | spread y =>
    obtain ⟨h1, -, g, h2, rfl⟩ := this
    split_ifs with hw
    · refine congrArg (fun t => Body.spread (some (t, _))) (funext fun j => ?_)
      unfold dgSl
      split_ifs with hj
      · rw [ag _ ((lt.mem π).slices h1 g h2 hw j hj)]
      · exact ag _ b0.2
    · rfl
  | «show» t => simp only [dgB, dgT_same ag (lt.table this.2.2).2.2, ag _ ((lt.mem π).table t this.2.2)]
  | _ => rfl
theorem dgM_same : dgM c h' (w.attempt π) (σ.mem π) = dgM c h (w.attempt π) (σ.mem π) := by
  simp only [dgM, Member.mk.injEq, true_and]
  refine ⟨funext fun i => Option.map_congr fun a ha => ?_, funext fun i => Option.map_congr fun d hd => ?_,
    Option.map_congr fun t ht => dgT_same ag (lt.table ht).2.2⟩
  · rw [dgD, dgD, dgHdr_same ag b0 ((lt.mem π).held i a.1 a.2 ha).1]
  · obtain ⟨o, ho⟩ := ((lt.inv.good π).counted i d hd).1
    rw [dgD, dgD, dgHdr_same ag b0 ((lt.mem π).held i d o ho).1]
end

theorem below_mono {o n m} (a : n ≤ m) : below c h st x o n ⊆ below c h st x o m :=
  union_subset_union_right (biUnion_subset_biUnion_of_subset_left _ (range_mono a))
theorem layer_below {o n m} (a : n < m) : layer c h st x o n ⊆ below c h st x o m :=
  (subset_biUnion_of_mem _ (mem_range.2 a)).trans subset_union_right
theorem context_counted {m : Member p w.τ} {t} (a : context w.plan (w.env z π) m = .counted t ∨
    ∃ l, context w.plan (w.env z π) m = .echoed (t, l)) : t = countedCtx w.plan (w.env z π) m ∧ 5 ≤ m.rank := by
  revert a
  unfold context Member.rank
  rcases m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rintro (a | ⟨l, a⟩) <;> cases a <;>
    exact ⟨rfl, by simp [Step.rank]⟩
theorem ctxIn_same {v b y} (n : ℕ) (cs : ∀ t, (v = .counted t ∨ ∃ l, v = .echoed (t, l)) → inCounted c h' t =
      inCounted c h t)
    (ag : ∀ n' < n, ∀ t ∈ ctxIn c h n' (some (v, b, y)), h' t = h t) :
    ctxIn c h' n (some (v, b, y)) = ctxIn c h n (some (v, b, y)) := by
  cases v with
  | counted t =>
    rcases n with _ | _ | _ | n
    · exact congrArg singleton (cs t (.inl rfl))
    all_goals rfl
  | echoed t =>
    have e0 := cs t.1 (.inr ⟨t.2, rfl⟩)
    have e1 : 0 < n → h' (inCounted c h' t.1) = h (inCounted c h t.1) := fun a =>
      (congrArg h' e0).trans (ag 0 a _ (mem_singleton_self _))
    rcases n with _ | _ | _ | n
    · exact congrArg singleton e0
    · simp only [ctxIn, inFile, e1 (by omega)]
    · simp only [ctxIn, inEchoed, inFile, e1 (by omega)]
      refine congrArg _ (congrArg _ (funext fun j => ?_))
      split_ifs with hj
      · refine Option.map_congr fun a ha => ag 1 (by omega) _ (mem_biUnion.2 ⟨j, hj, ?_⟩)
        exact Option.mem_toFinset.2 (Option.map_eq_some_iff.2 ⟨a, ha, rfl⟩)
      · rfl
    · rfl
  | _ => rcases n with _ | _ | _ | n <;> rfl
/-- A layer reads the digests of the layers before it alone. -/
theorem layer_same (lt : Lite c h z st.L st.J σ) (ht : Tame c h z (σ, st)) {e : Spare w Dg Y} (he : e.hash = h)
    (hi : Inv z (hstep c rule z e x (σ, st)).1) (n : ℕ)
    (ag : ∀ t ∈ below c h st x (postOf c h st z σ x) n, h' t = h t) :
    layer c h' st x (postOf c h st z σ x) n = layer c h st x (postOf c h st z σ x) n := by
  have a0 : ∀ t ∈ st.L, h' t = h t := fun t a => ag t (le_below a)
  cases x with
  | round π u =>
    rcases n with _ | n
    · rfl
    have b0 : In.part none ∈ below c h st (.round π u) (postOf c h st z σ (.round π u)) (n + 1) ∧
        In.slice none ∈ below c h st (.round π u) (postOf c h st z σ (.round π u)) (n + 1) :=
      ⟨le_below ht.base.1, le_below ht.base.2⟩
    have hr : ∀ r, runAfter (st.R π) (postOf c h st z σ (.round π u)) = some r → .run r ∈ below c h st (.round π u)
        (postOf c h st z σ (.round π u)) (n + 1) := fun r a => layer_below (n := 0) (by omega) (run_low.2 a)
    have hp : ∀ r, (r = none ∨ ∀ t, r = some t → .run t ∈ below c h st (.round π u) (postOf c h st z σ (.round π u))
        (n + 1) ∧ t.1 = w.attempt π) → posts c h' r (upX c h' st.L (w.attempt π) u) none =
        posts c h r (upX c h st.L (w.attempt π) u) none := fun r a => by
      rcases r with _ | r
      · rfl
      obtain ⟨a1, a2⟩ := (a.resolve_left nofun) r rfl
      simp only [posts, upX_same a0 ht.base, Option.map_some, Option.getD_some]
      congr 2
      funext i
      split
      · rename_i d v e'
        obtain ⟨d', -, rfl⟩ := upX_deal e'
        simp only [inId, dgD, ag _ a1, a2]
        congr 3
        funext j
        by_cases hj : j ∈ p.committee (w.attempt π)
        · rw [dg_upHdr hj, ← upHdr_same a0, dg_upHdr hj]
        · rw [dgHdr, dgHdr, if_neg hj, if_neg hj, a0 _ ht.base.1]
      · rfl
    have hR : st.R π = _ := ht.run π
    simp only [hstep, he, lift, Option.map_some, Option.getD_some, Frame.step] at hi
    simp only [postOf] at ag b0 hr hp ⊢
    rcases ho : Frame.out z σ π (upX c h st.L (w.attempt π) u) with _ | ⟨m, v, b, y⟩
    · rw [ho] at hr hp
      rcases n with _ | n
      · refine hp _ (.inr fun t a => ⟨hr t a, ?_⟩)
        change st.R π = _ at a
        rw [hR] at a
        split_ifs at a
        cases a; rfl
      · rcases n with _ | _ | _ | n <;> rfl
    rw [ho] at ag b0 hr hp
    simp only [ho] at hi
    have mv := round_moves (out_round ho)
    have ext := (round_ext (out_round ho)).1
    have g := hi.good π
    simp only [Option.map_some, runAfter_eq hR (out_round ho)] at ag b0 hr hp
    rcases n with _ | n
    · simp only [layer, Option.map_some, runAfter_eq hR (out_round ho)]
      have := hp _ (.inr fun t a => ⟨hr t a, by split_ifs at a; cases a; rfl⟩)
      simp only [posts, union_empty] at this ⊢
      rw [this]
      cases b with
      | «show» t =>
        have sd := hi.log π v _ List.mem_cons_self
        simp only [Said, Function.update_self] at sd
        obtain ⟨g₀, W, -, e', -⟩ := g.table t (by simpa using sd.2.2)
        simp only [Function.update_self] at e'
        simp only [dgT_same ag (t := t) (e' ▸ hr _ (if_pos (le_trans (by decide) sd.1)))]
      | _ => rfl
    have hv : v = _ := mv.ctx
    have cs : 5 ≤ m.rank → inCounted c h' (countedCtx w.plan (w.env z π) m) =
        inCounted c h (countedCtx w.plan (w.env z π) m) := fun a =>
      inCounted_same (J := st.J) ag b0 (hr _ (if_pos (by omega))) fun i t hy => by
        obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hy
        obtain ⟨o, h1⟩ := (g.counted i d (by simpa using hd)).1
        simp only [Function.update_self] at h1
        rw [mv.held.resolve_right fun k => low_rank k.1 (by decide) a] at h1
        have e' : runOf w.plan (w.env z π) m = σ.run π :=
          congrArg (Prod.mk _) (ext.joins (by have := lt.rank3 h1; omega))
        exact ⟨((lt.neat π).held i d o h1).2, hr _ (if_pos (by omega)),
          ((lt.mem π).held i d o h1).1.mono le_below (Subset.refl _), le_below (e' ▸ ((lt.mem π).held i d o h1).2)⟩
    refine ctxIn_same n (fun t a => ?_) fun n' hn t a => ag t (layer_below (n := n' + 2) (by omega) a)
    obtain ⟨rfl, h5⟩ := context_counted (hv ▸ a)
    exact cs h5
  | _ => rcases n with _ | n <;> rfl

/-- The draws with the digest g at the input a. -/
def setH (ω : w.Draws Y × Spare w Dg Y) (a : In w Dg) (g : Dg) : w.Draws Y × Spare w Dg Y :=
  (ω.1, { ω.2 with hash := Function.update ω.2.hash a g })
variable {ω : w.Draws Y × Spare w Dg Y} {xs ys : List (Call w Dg)} {a : In w Dg} {g : Dg}
theorem setH_same (ha : a ∉ L) : ∀ t ∈ L, (setH ω a g).2.hash t = ω.2.hash t :=
  fun t ht => Function.update_of_ne (fun e : t = a => ha (e ▸ ht)) _ _
theorem lite_at (hw : w.Ok N B ε η) : Lite c ω.2.hash ω.1 (hafter c rule ω xs).2.L (hafter c rule ω xs).2.J
    (hafter c rule ω xs).1 := ⟨hw.zero, hw.point, inv_hafter hw, (tame_after hw).mem⟩
theorem named_same (ag : ∀ t ∈ st.L, h' t = h t) : named h' st x = named h st x := by
  cases x with
  | hash a => cases a <;> simp only [named, upRun_same' ag]
  | _ => simp only [named, upRun_same' ag]
theorem postOf_same (ag : ∀ t ∈ st.L, h' t = h t) (b0 : .part none ∈ st.L ∧ .slice none ∈ st.L) :
    postOf c h' st z σ x = postOf c h st z σ x := by cases x <;> simp only [postOf, upX_same ag b0]
theorem below_same (lt : Lite c h z st.L st.J σ) (ht : Tame c h z (σ, st)) {e : Spare w Dg Y} (he : e.hash = h)
    (hi : Inv z (hstep c rule z e x (σ, st)).1) (n : ℕ)
    (ag : ∀ t ∈ below c h st x (postOf c h st z σ x) n, h' t = h t) :
    below c h' st x (postOf c h st z σ x) (n + 1) = below c h st x (postOf c h st z σ x) (n + 1) := by
  unfold below
  rw [biUnion_congr rfl fun m hm => layer_same lt ht he hi m fun t a =>
    ag t (below_mono (Nat.lt_succ_iff.1 (mem_range.1 hm)) a)]
theorem step_same (lt : Lite c h z st.L st.J σ) (ht : Tame c h z (σ, st)) {e e' : Spare w Dg Y} (he : e.hash = h)
    (he' : e'.hash = h') (hi : Inv z (hstep c rule z e x (σ, st)).1)
    (ag : ∀ t ∈ (hstep c rule z e x (σ, st)).2.L, h' t = h t) :
    hstep c rule z e' x (σ, st) = hstep c rule z e x (σ, st) := by
  rw [hstep, he] at ag
  have a0 : ∀ t ∈ st.L, h' t = h t := fun t a => ag t (le_below a)
  have e1 : lift c h' st x = lift c h st x := by
    cases x <;> simp only [lift, upRun_same' a0, upHdr_same a0, upX_same a0 ht.base]
  simp only [hstep, he, he', e1, postOf_same a0 ht.base, note, named_same a0,
    below_same lt ht he hi 4 fun t a => ag t (below_mono (by omega) a)]
  congr 3
  exact filter_congr fun δ _ => not_congr (exists_congr fun t => and_congr_right fun a => by rw [a0 t a])
theorem reply_same (lt : Lite c h z st.L st.J σ) (ht : Tame c h z (σ, st)) {e : Spare w Dg Y} (he : e.hash = h)
    (lt' : Lite c h z L J (hstep c rule z e x (σ, st)).1) (hL : st.L ⊆ L) (ag : ∀ t ∈ L, h' t = h t) :
    hreply c st rule real z { e with hash := h' } σ x = hreply c st rule real z e σ x ∨ ∃ a ∉ L, x = .hash a := by
  have a0 : ∀ t ∈ st.L, h' t = h t := fun t a => ag t (hL a)
  cases x with
  | hash a =>
    by_cases ha : a ∈ L
    · exact .inl ((ag a ha).trans (congrFun he a).symm)
    · exact .inr ⟨a, ha, rfl⟩
  | memory π =>
    left
    simp only [hreply, Frame.reply, he]
    split_ifs
    · exact congrArg some (dgM_same a0 ht.base lt)
    · rfl
  | round π u =>
    left
    simp only [hstep, he, lift, Option.map_some, Option.getD_some, Frame.step] at lt'
    simp only [hreply, he, postOf, upX_same a0 ht.base]
    rcases ho : Frame.out z σ π (upX c h st.L (w.attempt π) u) with _ | ⟨m, y⟩
    · rfl
    simp only [ho] at lt'
    have b0 := And.intro (hL ht.base.1) (hL ht.base.2)
    simp only [Option.map_some, dgPost, dgCtx_same ag b0 lt' (lt'.ctxOf List.mem_cons_self),
      dgB_same ag b0 lt' List.mem_cons_self]
  | _ => left; simp only [hreply, he, upRun_same' a0, upHdr_same a0]
attribute [local irreducible] hafter
theorem after_setH (hw : w.Ok N B ε η) (ha : a ∉ (hafter c rule ω xs).2.L) :
    hafter c rule (setH ω a g) xs = hafter c rule ω xs := by
  induction xs with
  | nil => rw [hafter_nil, hafter_nil]
  | cons x xs ih =>
    have hi := inv_hafter (c := c) (rule := rule) (ω := ω) (xs := x :: xs) hw
    rw [hafter_cons] at ha hi
    rw [hafter_cons, hafter_cons, ih fun b => ha (le_below b)]
    exact step_same (lite_at hw) (tame_after hw) rfl rfl hi (setH_same ha)
theorem rep_setH (hw : w.Ok N B ε η) (ha : a ∉ (hafter c rule ω xs).2.L) (hx : x :: ys <:+ xs) :
    hrep c rule real (setH ω a g) ys x = hrep c rule real ω ys x := by
  have h1 : a ∉ (hafter c rule ω (x :: ys)).2.L := fun b => ha ((dict_mono hx).1 b)
  have h2 := (dict_mono (c := c) (rule := rule) (ω := ω) (List.suffix_cons x ys)).1
  have lt := lite_at (c := c) (rule := rule) (ω := ω) (xs := x :: ys) hw
  unfold hrep
  rw [after_setH hw fun b => h1 (h2 b)]
  rw [hafter_cons] at lt h1 h2
  rcases reply_same (real := real) (x := x) (lite_at hw) (tame_after hw) rfl lt h2 (setH_same h1) with e | ⟨b, hb, rfl⟩
  · exact e
  · exact absurd (layer_sub (n := 0) (by omega) (mem_singleton_self b)) hb
end Seed.Session.Real
