import Seed.Proof.SessionInvStep
/-! # The invariant at the steps from the echo to the root -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

variable {π ρ : Pr} {i j : F} {x : Inbox p w.τ} {m : Member p w.τ} {y : Post p w.τ}

theorem counted_inj (e : countedCtx w.plan (w.env z π) (σ.mem π) = countedCtx w.plan (w.env z ρ) (σ.mem ρ)) :
    σ.run ρ = σ.run π ∧ (σ.mem ρ).counted = (σ.mem π).counted := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  refine ⟨e1.symm, funext fun i => ?_⟩
  have := congrFun e2 i
  rw [e1] at this
  exact (Option.map_injective (fun a b h => (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2) this).symm
/-- Two processes with one context of the echo are peers. -/
theorem peer_of (h6 : 6 ≤ (σ.mem ρ).rank) (hj : w.point ρ = j) (e : Ctx.echoed (S := S) (τ := w.τ)
    (echoCtx w.plan (w.env z π) (σ.mem π)) = .echoed (echoCtx w.plan (w.env z ρ) (σ.mem ρ))) : Peer σ π ρ j := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Ctx.echoed.inj e)
  refine ⟨⟨(counted_inj e1).1, hj, by omega⟩, h6, (counted_inj e1).2, funext fun h => ?_⟩
  have := congrFun e2 h
  rw [e1] at this
  exact (Option.map_injective (fun a b h => (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2) this).symm
theorem decoded_of {I : Type} {dec} (hs : Sound (p.f (w.attempt π)) dec) {posts : F → Option (I → F)} {W}
    (hd : dec posts = some W) (l : I) {Q : Pr → F → Prop}
    (hq : ∀ j y, posts j = some y → j ∈ σ.C (σ.run π) ∨ ∃ ρ, Peer σ π ρ j ∧ Q ρ (y l)) : Decoded σ π (W · l) Q := by
  obtain ⟨h1, J, h2, h3⟩ := hs posts W hd l
  refine ⟨h1, J, h2, fun j hj => ?_⟩
  obtain ⟨y, a, b⟩ := h3 j hj
  have := hq j y a
  rwa [b] at this

theorem good_echo (hw : w.Ok N B ε η) (hi : Inv z σ) (hle : σ.Le σ') (hl : (σ.mem π).last = some .file)
    (h5 : missing (w.env z π) (σ.mem π) ≠ ∅) (hx : ∀ j b, x j = some b → Counts z σ π j b.1)
    (ho : echo w.plan (w.env z π) (σ.mem π) x = some (m, y)) (hm : σ'.mem π = m) :
    Good z σ' π ∧ Said z σ' π y.1 y.2.1 := by
  have r0 : (σ.mem π).rank = 5 := rank_eq hl
  have er := hle.run (π := π) (by omega)
  unfold echo plain at ho
  dsimp only at ho
  split_ifs at ho with c1
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj ho)
  replace hm := hm.trans h1.symm
  have r1 : (σ'.mem π).rank = 6 := by rw [hm]; rfl
  obtain ⟨l1, l2⟩ := hw.low _ _ (not_lt.1 c1)
  refine ⟨good_extend hi hle ?_ ?_ ?_ ?_ ?_ (fun _ _ => ⟨fun j a e => ?_, fun _ => ?_⟩) ?_ ?_ ?_ ?_, ?_⟩
  · obtain ⟨-, -, -, -, z5, z6, z7⟩ := (hi.good π).zero
    unfold GZero
    rw [r1, hm]
    simp only [z5, z6, z7]
    omega
  any_goals omega
  · rw [hm] at e
    obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
    rw [er, missing_later hle r0.ge, (hle.mem π).counted r0.ge]
    split at e
    · rename_i b c hj
      obtain ⟨⟨e1, e2⟩, e⟩ := Option.ite_none_right_eq_some.1 e
      cases e
      refine ⟨e1, h5, e2, (counts_cases hi (by omega) (hx j _ hj)).2.imp (fun a => hle.C _ a) fun ⟨ρ, a1, a2⟩ => ?_⟩
      obtain ⟨b0, b1, b2⟩ := hi.log _ _ _ a2
      rw [context, hl] at b1
      obtain ⟨b3, b4⟩ := counted_inj (Ctx.counted.inj b1)
      exact ⟨ρ, At.mono hle ⟨b3, a1, by omega⟩, b0.trans (hle.mem ρ).rank, ((hle.mem ρ).counted b0).trans b4,
        by rw [fileOf_eq hle b0]; exact b2⟩
    · cases e
  · rw [hm]
    refine Eq.trans (congrArg card (Finset.ext fun h => ?_)) l2
    rw [mem_dom]
    refine ⟨fun a => by_contra fun b => ?_, fun a => ⟨(mem_dom.1 (l1 a)).1, ?_⟩⟩
    · exact absurd (a.2.symm.trans (congrArg Option.isSome (if_neg b))) nofun
    · exact (congrArg Option.isSome (if_pos a)).trans (mem_dom.1 (l1 a)).2
  subst h2
  exact ⟨r1.ge, by rw [hm]⟩

theorem good_coin (hi : Inv z σ) (hle : σ.Le σ') (hl : (σ.mem π).last = some .echo)
    (hx : ∀ j b, x j = some b → Counts z σ π j b.1)
    (ho : coin w.plan (w.env z π) (σ.mem π) x = some (m, y)) (hm : σ'.mem π = m) :
    Good z σ' π ∧ Said z σ' π y.1 y.2.1 := by
  have r0 : (σ.mem π).rank = 6 := rank_eq hl
  have er := hle.run (π := π) (by omega)
  unfold coin plain at ho
  by_cases c1 : #{j ∈ members (w.env z π) (σ.mem π) | ∃ a, x j = some (.echo, a)} < p.T (w.env z π).s
  · rw [if_pos c1] at ho
    cases ho
  rw [if_neg c1] at ho
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj ho)
  replace hm := hm.trans h1.symm
  have r1 : (σ'.mem π).rank = 7 := by rw [hm]; rfl
  refine ⟨good_extend hi hle ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => ⟨_, ?_, not_lt.1 c1, fun j hj => ?_⟩) ?_ ?_ ?_, ?_⟩
  · obtain ⟨-, -, -, -, z5, z6, z7⟩ := (hi.good π).zero
    unfold GZero
    rw [r1, hm]
    simp only [z6, z7, true_iff]
    omega
  any_goals omega
  · rw [er]
    exact filter_subset _ _
  · obtain ⟨-, a, e⟩ := mem_filter.1 hj
    rw [er]
    refine (counts_cases hi (by omega) (hx j _ e)).2.imp (fun a => hle.C _ a) fun ⟨ρ, a1, a2⟩ => ?_
    obtain ⟨b0, b1⟩ := hi.log _ _ _ a2
    rw [context, hl] at b1
    exact ⟨ρ, (peer_of b0 a1 b1).mono hle r0.ge⟩
  subst h2
  refine ⟨r1.ge, by rw [echoCtx_eq hle r0.ge], ?_⟩
  rw [whole_eq hle (by omega), coinPoint_eq hle (by omega)]
  rfl

theorem good_spread (hw : w.Ok N B ε η) (hi : Inv z σ) (hle : σ.Le σ') (hl : (σ.mem π).last = some .coin)
    (hx : ∀ j b, x j = some b → Counts z σ π j b.1)
    (ho : spread w.plan (w.env z π) (σ.mem π) x = some (m, y)) (hm : σ'.mem π = m) :
    Good z σ' π ∧ Said z σ' π y.1 y.2.1 := by
  have r0 : (σ.mem π).rank = 7 := rank_eq hl
  unfold spread at ho
  obtain ⟨W, hd, ho⟩ := Option.map_eq_some_iff.1 ho
  obtain ⟨h1, h2⟩ := Prod.mk.inj ho
  replace hm := hm.trans h1.symm
  have r1 : (σ'.mem π).rank = 8 := by rw [hm]; rfl
  refine ⟨good_extend hi hle ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ g hg l => ⟨(W · l), ?_, ?_⟩) ?_ ?_, ?_⟩
  · obtain ⟨-, -, -, -, z5, z6, z7⟩ := (hi.good π).zero
    unfold GZero
    rw [r1, hm]
    simp only [z5, z7, Option.isSome_some, true_iff]
    omega
  any_goals omega
  · rw [hm] at hg
    cases hg
    rfl
  · refine (decoded_of (hw.sound _ ∅).1 hd l (Q := fun ρ a =>
      Whole (w.env z ρ) (σ.mem ρ) ∧ coinPoint z σ ρ l = a ∧ 7 ≤ (σ.mem ρ).rank) fun j a e => ?_).mono hle (by omega) fun ρ a h6 b => by
        rw [whole_eq hle (by omega), coinPoint_eq hle (by omega)]
        exact ⟨b.1, b.2.1, b.2.2.trans (hle.mem ρ).rank⟩
    split at e
    · rename_i b c hj
      subst e
      refine (counts_cases hi (by omega) (hx j _ hj)).2.imp_right fun ⟨ρ, a1, a2⟩ => ?_
      obtain ⟨b0, b1, b2⟩ := hi.log _ _ _ a2
      rw [context, hl] at b1
      obtain ⟨b3, b4⟩ := Option.ite_none_right_eq_some.1 b2.symm
      exact ⟨ρ, peer_of (by omega) a1 b1, b3, congrFun (Option.some.inj b4) l, b0⟩
    · cases e
  subst h2
  refine ⟨r1.ge, by rw [echoCtx_eq hle (by omega)], W 0, by rw [hm], ?_⟩
  rw [whole_eq hle (by omega), slices_eq hle (by omega), shownOf_eq hle (by omega)]
  rfl

theorem good_gather (hw : w.Ok N B ε η) (hi : Inv z σ) (hle : σ.Le σ') (hl : (σ.mem π).last = some .spread)
    (hx : ∀ j b, x j = some b → Counts z σ π j b.1)
    (ho : gather w.plan (w.env z π) (σ.mem π) x = some (m, y)) (hm : σ'.mem π = m) :
    Good z σ' π ∧ Said z σ' π y.1 y.2.1 := by
  have r0 : (σ.mem π).rank = 8 := rank_eq hl
  have key : ∀ j b c, x j = some (.spread (some b), c) → j ∈ σ.C (σ.run π) ∨ ∃ ρ, Peer σ π ρ j ∧
      Whole (w.env z ρ) (σ.mem ρ) ∧ ∃ g, (σ.mem ρ).coin = some g ∧
        b = (slices w.plan (w.env z ρ) (σ.mem ρ) g, shownOf w.plan (w.env z ρ) (σ.mem ρ) g) := fun j b c hj =>
    (counts_cases hi (by omega) (hx j _ hj)).2.imp_right fun ⟨ρ, a1, a2⟩ => by
      obtain ⟨b0, b1, g, b2, b3⟩ := hi.log _ _ _ a2
      rw [context, hl] at b1
      obtain ⟨b4, b5⟩ := Option.ite_none_right_eq_some.1 b3.symm
      exact ⟨ρ, peer_of (by omega) a1 b1, b4, g, b2, (Option.some.inj b5).symm⟩
  unfold gather plain at ho
  obtain ⟨W, hd, ho⟩ := Option.bind_eq_some_iff.1 ho
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj ho)
  replace hm := hm.trans h1.symm
  have r1 : (σ'.mem π).rank = 9 := by rw [hm]; rfl
  have eW : (σ'.mem π).shown = W := by rw [hm]
  refine ⟨good_extend hi hle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => ?_) ?_, ?_⟩
  · obtain ⟨-, -, -, -, z5, z6, z7⟩ := (hi.good π).zero
    unfold GZero
    rw [r1, hm]
    simp only [z5, z6, z7]
    omega
  any_goals omega
  · unfold GShown
    rw [missing_later hle (by omega), eW]
    split_ifs at hd ⊢ with c
    · exact (Option.some.inj hd).symm
    · refine fun l => (decoded_of (hw.sound _ _).2.1 hd l (Q := fun ρ a => Whole (w.env z ρ) (σ.mem ρ) ∧
        ∃ g, (σ.mem ρ).coin = some g ∧ shownOf w.plan (w.env z ρ) (σ.mem ρ) g l = a) fun j a e => ?_).mono hle
        (by omega) fun ρ a h6 ⟨y1, g, y2, y3⟩ => ⟨by rwa [whole_eq hle (by omega)], g,
          ((hle.mem ρ).coin (rank_of_coin hi y2)).trans y2, by rwa [shownOf_eq hle (by omega)]⟩
      split at e
      · rename_i b c hj
        obtain ⟨b, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
        exact (key j b c hj).imp_right fun ⟨ρ, a1, a2, g, a3, a4⟩ => ⟨ρ, a1, a2, g, a3, by rw [a4]⟩
      · cases e
  subst h2
  refine ⟨r1.ge, by rw [echoCtx_eq hle (by omega)], fun y' hy col => ?_⟩
  obtain ⟨W', hd', rfl⟩ := Option.map_eq_some_iff.1 hy
  refine ⟨(W' · col), rfl, (decoded_of (hw.sound _ _).2.2 hd' col (Q := fun ρ a => Whole (w.env z ρ) (σ.mem ρ) ∧
    ∃ g sl, (σ.mem ρ).coin = some g ∧ slices w.plan (w.env z ρ) (σ.mem ρ) g (w.point π) = some sl ∧ sl col = a)
    fun j a e => ?_).mono hle (by omega) fun ρ a h6 ⟨y1, g, sl, y2, y3, y4⟩ => ⟨by rwa [whole_eq hle (by omega)], g, sl,
      ((hle.mem ρ).coin (rank_of_coin hi y2)).trans y2, by rwa [slices_eq hle (by omega)], y4⟩⟩
  split at e
  · rename_i b c c' hj
    have e2 : w.plan.slice (some a) = b.1 (w.env z π).me :=
      @of_decide_eq_true _ (propDecidable _) (Option.filter_eq_some_iff.1 e).2
    replace e2 : some a = b.1 (w.point π) := e2
    exact (key j b _ hj).imp_right fun ⟨ρ, a1, a2, g, a3, a4⟩ => ⟨ρ, a1, a2, g, a, a3, by rw [e2, a4], rfl⟩
  · cases e

theorem good_show (hw : w.Ok N B ε η) (hi : Inv z σ) (hle : σ.Le σ') (hl : (σ.mem π).last = some .gather)
    (hx : ∀ j b, x j = some b → Counts z σ π j b.1)
    (ho : «show» w.plan (w.env z π) (σ.mem π) x = some (m, y)) (hm : σ'.mem π = m) :
    Good z σ' π ∧ Said z σ' π y.1 y.2.1 := by
  have r0 : (σ.mem π).rank = 9 := rank_eq hl
  unfold «show» plain at ho
  obtain ⟨W, hd, ho⟩ := Option.bind_eq_some_iff.1 ho
  obtain ⟨g, hg, ho⟩ := Option.bind_eq_some_iff.1 ho
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj ho)
  replace hm := hm.trans h1.symm
  have r1 : (σ'.mem π).rank = 10 := by rw [hm]; rfl
  refine ⟨good_extend hi hle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ t ht => ⟨g, W, ?_, ?_, fun col => ?_⟩), ?_⟩
  · obtain ⟨-, -, -, -, z5, z6, z7⟩ := (hi.good π).zero
    unfold GZero
    rw [r1, hm]
    simp only [z5, z6, Option.isSome_some, true_iff]
    omega
  any_goals omega
  · rw [hm]
    exact hg
  · rw [hm] at ht ⊢
    exact (Option.some.inj ht).symm
  · refine (decoded_of (hw.sound _ _).2.2 hd col (Q := fun ρ a => ∃ c y, (ρ, c, .gather (some y)) ∈ σ.log ∧ y col = a)
      fun j a e => ?_).mono hle (by omega) fun ρ a _ ⟨c, y, y1, y2⟩ => ⟨c, y, hle.log y1, y2⟩
    split at e
    · rename_i b c hj
      subst e
      refine (counts_cases hi (by omega) (hx j _ hj)).2.imp_right fun ⟨ρ, a1, a2⟩ => ?_
      obtain ⟨b0, b1, -⟩ := hi.log _ _ _ a2
      rw [context, hl] at b1
      exact ⟨ρ, peer_of (by omega) a1 b1, _, _, a2, rfl⟩
    · cases e
  subst h2
  exact ⟨r1.ge, rfl, by rw [hm]; rfl⟩
end Seed.Session.Frame
