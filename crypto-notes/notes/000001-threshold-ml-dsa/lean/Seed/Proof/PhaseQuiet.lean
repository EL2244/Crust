import Seed.Proof.PhaseRel
/-! # Rounds on shifted draws, before and after the simulator moves -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}
variable {z' : w.Draws} {δ δs : w.Shift} {y : w.Data} {C : Finset F} {σ0 : w.State} {j : F} {x : Inbox F w.τ}

theorem frame_eq {m n : Member F w.τ} (h : runOf w.plan n = runOf w.plan m) : frameOf w.plan n = frameOf w.plan m :=
  show w.frameR (runOf w.plan n) = w.frameR (runOf w.plan m) from congrArg _ h
theorem active_eq {m n : Member F w.τ} (h : runOf w.plan n = runOf w.plan m) : active w.plan n = active w.plan m :=
  congrArg Frame.active (frame_eq h)
theorem name_eq {m n : Member F w.τ} (h : runOf w.plan n = runOf w.plan m) : nameOf w.plan n = nameOf w.plan m :=
  congrArg Prod.fst h
theorem amtA_off {m : Member F w.τ} (h : runOf w.plan m ≠ runOf w.plan δ.m) : amtA δ j m = 0 := if_neg h
theorem amtB_off {b} {m : Member F w.τ} (h : runOf w.plan m ≠ runOf w.plan δ.m) : amtB δ b j m = 0 := if_neg h
theorem map_zero_receive (r : Option (Dealing F w.τ × Option (Shares F w.τ) × Bool)) (i : F) :
    r = r.map fun r => (r.1, r.2.1.map (· + (0 : F → Shares F w.τ) i), r.2.2) := by
  cases r <;> simp
theorem extract_lift {M : Finset F} {m : Member F w.τ} {a b} (h : ∀ i ∈ M, (m.shares i).isSome) (κ pl) :
    extract M (lift a b m).shares κ pl = extract M m.shares κ pl + ∑ i ∈ M, i ^ pl.2 * a i κ pl.1 := by
  rw [extract, extract, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (h i hi)
  simp [lift, hu, mul_add]

theorem receive_shift (h : Shape z δ) {m : Member F w.τ} (e : runOf w.plan m = runOf w.plan δ.m)
    (hj : j ∈ active w.plan δ.m) {tl tl' : Option (Tl → F)} {x : Step → F → Option (Got F w.τ)} {i : F}
    (hd : ∀ d u v, x .deal i = some (.deal d, u, v) → (∀ κ, δ.poly κ i j = 0) ∨
      d = tdeal z (runOf w.plan δ.m) i (w.seed (nameOf w.plan δ.m) i) ∧
        (runOf w.plan δ.m).2 j = some (w.keyOf (nameOf w.plan δ.m) j)) :
    receive w.plan (tables z δ) ⟨j, (w.seed · j), tl'⟩ m x i = (receive w.plan (raw z) ⟨j, (w.seed · j), tl⟩ m x i).map
      fun r => (r.1, r.2.1.map (· + fun κ => δ.poly κ i j), r.2.2) := by
  unfold receive seedOf
  dsimp only
  rw [frame_eq e, name_eq e]
  by_cases hA : i ∉ active w.plan m
  · rw [if_pos hA, if_pos hA]; rfl
  rw [if_neg hA, if_neg hA]
  split
  · rename_i d u v hx
    by_cases e1 : i = j
    · rw [if_pos e1, if_pos e1]
      subst e1
      exact congrArg (fun s : Shares F w.τ => some (d, some s, true))
        (funext fun κ => congrArg Prod.fst (h.sharing κ hj i))
    rw [if_neg e1, if_neg e1]
    split_ifs with e2
    · refine congrArg (fun s : Option (Shares F w.τ) => some (d, s, true)) ?_
      cases u with
      | none => rfl
      | some u => exact h.checked hj ((hd d _ _ hx).imp id fun a => ⟨a.1, e2.symm, a.2⟩)
    · rfl
  · rfl

/-- What the trigger fixes: y holds its data, and δs is the whole shift. -/
structure Fixed (z : w.Draws) (σ0 : w.State) (y : w.Data) (δs : w.Shift) : Prop where
  inv : Inv z σ0
  settled : Settled z σ0 y.m
  family : y.W = family σ0 y.m
  exposed : y.C = σ0.exposed
  ok : y.Ok
  keeps : y.Keeps univ δs
  shape : Shape z δs
  shows : y.Shows δs.moved w.tail
  ends : y.W 0 + δs.moved 0 = y.t

theorem Fixed.keys (hw : w.Ok N B η) (h : Fixed z σ0 y δs) :
    ∀ i ∈ active w.plan δs.m, i ∈ y.C ∨ (runOf w.plan δs.m).2 i = some (w.keyOf (nameOf w.plan δs.m) i) := by
  rw [h.keeps.m]
  intro i hi
  obtain ⟨ek, a, b⟩ := (h.settled.quorum.said hw h.inv).2.1.1.2.2.2 i hi
  exact b.imp (h.exposed ▸ id) fun b => a.trans (congrArg some (h.inv.log i (.name _) (.join ek) b))

theorem quiet_pre (hw : w.Ok N B η) (h : Fixed z σ0 y δs) (hi : Inv z σ) (hle : σ.Le σ0) (hs : σ.secret = none)
    (tl : Option (Tl → F)) :
    Quiet w.plan (raw z) (tables z δs) (env0 z j) ⟨j, (w.seed · j), tl⟩ (amtA δs j (σ.mem j))
      (amtB δs δs.moved j (σ.mem j)) (σ.mem j) (heard σ j x) := by
  have hg := hi.good j
  have hx : Heard σ (σ.mem j) (heard σ j x) := Inv.heard x
  generalize heard σ j x = x at hx
  have hw' := hi.secret.1 hs j
  generalize σ.mem j = m at hg hx hw'
  have hm := h.keeps.m
  have hq := h.settled.quorum
  refine ⟨rfl, rfl, rfl, fun hl n e1 e2 e3 e4 _ => ?_, fun hl i => ?_, fun hl => ⟨?_, fun ha => ?_⟩,
    fun hl => absurd (hg.went.2 (by simp [Member.rank, hl, Step.rank])) hw',
    fun hl n en sd two => ?_⟩
  · by_cases e : runOf w.plan n = runOf w.plan δs.m
    · have : j ∈ active w.plan δs.m := by
        rw [← active_eq e, active, e2]; exact (joinsIn_eq e4).1
      have e5 : seedOf w.plan (env0 z j) m = w.seed (nameOf w.plan δs.m) j := by
        rw [← name_eq e, nameOf, e1, e2]; rfl
      rw [frame_eq e, e5]
      exact ⟨h.shape.dealing this, h.shape.parts this⟩
    · exact ⟨congrFun (congrFun (same_raw e).dealing _) _, congrFun (congrFun (same_raw e).parts _) _⟩
  · by_cases e : runOf w.plan m = runOf w.plan δs.m
    · have hj : j ∈ active w.plan δs.m := active_eq e ▸
        (hg.joins (hg.dealt (by simp [Member.rank, hl, Step.rank]) (by simp [Member.rank, hl, Step.rank]))).2
      rw [amtA, if_pos e]
      refine receive_shift h.shape e hj fun d u v hd => ?_
      rcases h.keys hw j hj with c | c
      · exact .inl fun κ => h.keeps.van κ i j c
      rcases (hx _ _ _ hd).2 with a | a
      · exact .inl fun κ => congrFun (h.keeps.off κ i fun b => (mem_sdiff.1 b).2 (h.exposed ▸ hle.exposed a)) j
      · exact .inr ⟨name_eq e ▸ e ▸ (hi.log i (.run (runOf w.plan m)) (.deal d) a).2.2, c⟩
    · rw [amtA_off e, (same_raw e).receive (e := env0 z j) (e' := ⟨j, (w.seed · j), tl⟩) rfl rfl]
      exact map_zero_receive _ i
  · exact Option.not_isSome_iff_eq_none.1 fun a => by
      have := (hg.spread a).1; simp [Member.rank, hl, Step.rank] at this
  · by_cases e : runOf w.plan m = runOf w.plan δs.m
    · have hA : active w.plan m = y.M := (active_eq e).trans (congrArg _ hm)
      have hsh : ∀ i ∈ y.M, (m.shares i).isSome := fun i hi => (ha i (hA ▸ hi)).1
      have hj : j ∈ y.M := hA ▸
        (hg.joins (hg.dealt (by simp [Member.rank, hl, Step.rank]) (by simp [Member.rank, hl, Step.rank]))).2
      rw [amtA, amtB, if_pos e, if_pos e, hA]
      have v1 : valuesOf w.plan y.M (lift (fun i κ => δs.poly κ i j) (δs.moved j) m).shares =
          valuesOf w.plan y.M m.shares + δs.moved j := funext fun v =>
        (extract_lift hsh _ _).trans (congrArg _ (h.keeps.values j v))
      refine ⟨v1, funext fun s => ?_⟩
      unfold maskedOf
      change ((w.base.square s).map _).getD 0 = ((w.base.square s).map _).getD 0
      cases hv : w.base.square s with
      | none => rfl
      | some v =>
        have k := h.keeps.masks j s (by simp [hv])
        simp only [Option.map_some, Option.getD_some]
        rw [v1, extract_lift hsh, Pi.add_apply]
        rw [show ∑ i ∈ y.M, i ^ (w.plan.mask y.M s).2 * δs.poly true i j (w.plan.mask y.M s).1 = _ from k]
        simp only [Data.gap, hv, Option.map_some, Option.getD_some, Pi.add_apply]
        by_cases hC : j ∈ y.C
        · have := h.keeps.values j v
          simp only [h.keeps.van false _ j hC, Pi.zero_apply, mul_zero, sum_const_zero, Pi.add_apply] at this
          rw [← this]; ring
        · have c : countedOf w.plan m = countedOf w.plan y.m := AllGood.unique hw h.inv ((hx.allGood hg hl ha).mono hle)
            (hq.said hw h.inv).2.1 ((name_eq e).trans (congrArg _ hm))
          obtain ⟨o1, o2⟩ := h.settled.holders j (mem_sdiff.2 ⟨hj, h.exposed ▸ hC⟩)
          have : valuesOf w.plan y.M m.shares = y.W j := by
            rw [h.family, ((h.inv.good j).values _ o1).1, o2, ← c, valuesC, show w.act (countedOf w.plan m).1.1 = y.M
                from hA]
            exact valuesOf_congr fun i hi => hg.shares_eq (hsh i hi)
          rw [this]; ring
    · rw [amtA_off e, amtB_off e, lift_zero, add_zero]
      exact ⟨rfl, rfl⟩
  · refine (same_raw fun e => ?_).replay sd two
    have := (quorum_one hw h.inv hq ((hg.revealed hl).mono hle) (congrArg Prod.fst (en.symm.trans ((name_eq e).trans
      (congrArg _ hm)))).symm).2
    cases this

theorem quiet_post (hw : w.Ok N B η) (h : Fixed z σ0 y δs) (hi : Inv z' σ') (hr : Rel δs (δs.moved - σ.shift.moved) σ
    σ')
    (hq : Quorum σ' (nameOf w.plan y.m) (some (countedOf w.plan y.m, w.squaresOf (y.W 0)))) 
    (hh : ∀ i ∈ y.M \ y.C, valuesC z' (countedOf w.plan y.m) i = y.W i + δs.moved i)
    (h0 : y.C ⊆ σ.exposed) (hm : σ.shift.m = y.m) (hj : j ∉ σ.corrupt)
    (ht : y.Tails σ.exposed σ.shift) :
    Quiet w.plan (tables z σ.shift) (tables z δs) (env σ.shift j) (env0 z' j) (amtA δs j (σ.mem j))
      (amtB δs (δs.moved - σ.shift.moved) j (σ.mem j)) (σ.mem j) (heard σ j x) := by
  obtain ⟨T, eT, -, -, sh⟩ := ht
  have hg := hi.good j
  have hx : Heard σ' (σ'.mem j) (heard σ j x) := hr.heard j x ▸ Inv.heard x
  have hh' : j ∈ y.M → 4 ≤ (σ'.mem j).rank := fun a => (hg.spread (by
    rw [(hq.holders hw hi (mem_sdiff.2 ⟨a, fun b => hj (hr.corrupt ▸ hi.exposed.2.1 b)⟩)).1]; rfl)).1
  rw [hr.mem] at hg hx hh'
  generalize heard σ j x = x at hx
  generalize σ.mem j = m at hg hx hh'
  have hm' := h.keeps.m
  have same : ∀ {ρ}, ρ ≠ runOf w.plan δs.m → Same (tables z σ.shift) (tables z δs) ρ := fun a =>
    same_tables (by rwa [hm, ← hm']) a
  have act : ∀ {n : Member F w.τ}, runOf w.plan n = runOf w.plan δs.m → active w.plan n = y.M := fun e =>
    (active_eq e).trans (congrArg _ hm')
  have early : m.rank ≤ 3 → j ∉ y.M := fun a b => by have : 4 ≤ m.rank := hh' b; omega
  have other : 2 ≤ m.rank → m.rank ≤ 3 → runOf w.plan m ≠ runOf w.plan δs.m := fun a b e =>
    early b (act e ▸ (hg.joins (hg.dealt a (b.trans (by omega)))).2)
  refine ⟨rfl, rfl, rfl, fun hl n e1 e2 e3 e4 _ => ?_, fun hl i => ?_, fun hl => ⟨?_, fun ha => ?_⟩,
    fun hl W v s hW hv hs => ⟨by simp only [env, env0]; split_ifs <;> rfl, ?_⟩, fun hl n en sd two => ?_⟩
  · have e : runOf w.plan n ≠ runOf w.plan δs.m := fun e => early (by simp [Member.rank, hl, Step.rank]) (by
      rw [← act e, active, e2]; exact (joinsIn_eq e4).1)
    exact ⟨congrFun (congrFun (same e).dealing _) _, congrFun (congrFun (same e).parts _) _⟩
  · have e := other (by simp [Member.rank, hl, Step.rank]) (by simp [Member.rank, hl, Step.rank])
    rw [amtA_off e, (same e).receive (e := env σ.shift j) (e' := env0 z' j) rfl rfl]
    exact map_zero_receive _ i
  · have : (up δs (δs.moved - σ.shift.moved) j m).values = none := Option.not_isSome_iff_eq_none.1 fun a => by
      have : 4 ≤ m.rank := (hg.spread a).1
      simp [Member.rank, hl, Step.rank] at this
    exact Option.map_eq_none_iff.1 this
  · have e := other (by simp [Member.rank, hl, Step.rank]) (by simp [Member.rank, hl, Step.rank])
    rw [amtA_off e, amtB_off e, lift_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · obtain ⟨s', hs', g⟩ := hg.gone (hg.went.2 (by simp [Member.rank, up, lift, hl, Step.rank]))
    obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
    have g := (quorum_go hw hi g hq).2
    have c : countedOf w.plan m = countedOf w.plan y.m := congrArg Prod.fst g
    obtain rfl : s' = w.squaresOf (y.W 0) := congrArg Prod.snd g
    have e : runOf w.plan m = runOf w.plan δs.m := hm' ▸ congrArg Prod.fst c
    have hω : W 0 = y.ω := by
      obtain ⟨lo, J, c1, hJ⟩ := hw.sound.1 _ _ hW
      have lo' : Low f fun x l => (y.W x + δs.moved x) (w.base.digit l) := low_all.2 fun l =>
        low_all.1 (h.ok.low.add h.keeps.low) _
      rw [lo.eq_of lo' (J := J \ σ'.exposed) (by
        have := le_card_sdiff σ'.exposed J
        have := hi.exposed.2.2.trans hw.sizes.2.2.2.2.1
        omega) fun i hi' => ?_]
      · exact funext fun l => congrFun h.ends _
      · obtain ⟨a1, a, a2⟩ := digitsIn_eq (hJ i (mem_sdiff.1 hi').1)
        have a3 := (hi.log _ _ _ ((hx _ _ _ a2).2.resolve_left (mem_sdiff.1 hi').2)).2
        rw [a3, ← hh i (mem_sdiff.2 ⟨act e ▸ a1, fun a => (mem_sdiff.1 hi').2 (hr.exposed ▸ h0 a)⟩)]
        exact congrArg (fun c l => valuesC z' c i (w.base.digit l)) c
    have hy : w.squaresOf (y.W 0) = y.m.squares.getD 0 := by rw [h.settled.squares, h.family]; rfl
    rw [amtB, if_pos e, hω, hy]
    unfold keyList env env0
    rw [eT]
    split_ifs
    · refine congrArg (fun u : Slot w.τ → F => slices (active w.plan m)
        (u + w.base.const (y.m.squares.getD 0) y.ω)) ?_
      have : ((v + (δs.moved - σ.shift.moved) j, w.tail j) : (V → F) × (Tl → F)) =
          (v, T j) + ((δs.moved j, w.tail j) - (σ.shift.moved j, T j)) := Prod.ext rfl (by simp)
      change y.lin _ = y.lin (v, T j)
      rw [this, map_add, map_sub, (h.shows j).2, (sh j).2, sub_self, add_zero]
    · rfl
  · refine (same fun e => ?_).replay sd two
    have := (quorum_one hw hi hq (hg.revealed hl) (congrArg Prod.fst (en.symm.trans ((name_eq e).trans
      (congrArg _ hm')))).symm).2
    cases this
end Seed.Phase.Game
